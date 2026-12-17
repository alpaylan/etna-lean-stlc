import EtnaLean.STLC.Claims.shift_var_leq.SbHelpers
/-!
# Soundness of `substSafe`, `substBreaks`, `usesVar0AtTop`, and `breaks`

Tracks surviving (`keep`) vs redex-eliminated (`drop`) binders above a subterm in `substBreaks`,
and proves `breaks_sound`: every well-typed term satisfying `breaks ctx e = true` steps under
`Sb_shift_var_leq.pstep` to a term whose type in `ctx` differs from `e`'s original type.
-/

namespace STLC.Claims.shift_var_leq
open STLC Typ Expr STLC.SpecLib

/-! ## 1. Surviving vs eliminated binders (`Binder`, `applyDropsAux`, `elimOk`) -/

/-- A binder above a subterm in `substBreaks`: either a surviving `Abs` (`keep`) or an
    unused redex binder eliminated by `App (Abs t body) _` (`drop`). -/
inductive Binder where
  | keep (t : Typ)
  | drop (t : Typ)

def allCtx : List Binder → Ctx
  | [] => []
  | .keep t :: bs => t :: allCtx bs
  | .drop t :: bs => t :: allCtx bs

def keepCtx : List Binder → Ctx
  | [] => []
  | .keep t :: bs => t :: keepCtx bs
  | .drop _ :: bs => keepCtx bs

theorem allCtx_length (bs : List Binder) : (allCtx bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [allCtx, ih]

/-- Every `drop` binder in `bs` (counted from index `k`) does not occur free in `e`. -/
def elimOk (k : Nat) : List Binder → Expr → Prop
  | [], _ => True
  | .keep _ :: bs, e => elimOk (k + 1) bs e
  | .drop _ :: bs, e => NoOcc k e ∧ elimOk (k + 1) bs e

/-- Apply the pending `Sb.shiftGo (-1)` shifts for all `drop` binders in `bs`. -/
def applyDropsAux (k : Nat) : List Binder → Expr → Expr
  | [], e => e
  | .keep _ :: bs, e => applyDropsAux (k + 1) bs e
  | .drop _ :: bs, e => applyDropsAux k bs (Sb_shift_var_leq.shiftGo (-1) (k : Int) e)

theorem noOcc_sb_shiftGo_neg {k j : Nat} (hle : k ≤ j) {e : Expr}
    (hk : NoOcc k e) (hj : NoOcc (j + 1) e) :
    NoOcc j (Sb_shift_var_leq.shiftGo (-1) (k : Int) e) := by
  induction e generalizing k j with
  | Var n =>
    simp only [NoOcc] at hk hj
    simp only [Sb_shift_var_leq.shiftGo]
    split <;> simp only [NoOcc] <;> omega
  | EBool _ => trivial
  | Abs t body ih =>
    simp only [NoOcc] at hk hj
    simp only [Sb_shift_var_leq.shiftGo, NoOcc]
    have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hc]
    exact ih (by omega) hk hj
  | App a b iha ihb =>
    simp only [NoOcc] at hk hj
    exact ⟨iha hle hk.1 hj.1, ihb hle hk.2 hj.2⟩

theorem elimOk_sb_shiftGo_neg_gen {k m : Nat} (hle : k ≤ m) (bs : List Binder) {e : Expr}
    (hk : NoOcc k e) (he : elimOk (m + 1) bs e) :
    elimOk m bs (Sb_shift_var_leq.shiftGo (-1) (k : Int) e) := by
  induction bs generalizing m with
  | nil => trivial
  | cons b bs ih =>
    cases b with
    | keep t =>
      simp only [elimOk] at he ⊢
      exact ih (by omega) he
    | drop t =>
      simp only [elimOk] at he ⊢
      exact ⟨noOcc_sb_shiftGo_neg hle hk he.1, ih (by omega) he.2⟩

theorem elimOk_fromMaybe_pstep {k : Nat} {bs : List Binder} {e : Expr}
    (h : elimOk k bs e) :
    elimOk k bs (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) := by
  induction bs generalizing k with
  | nil => trivial
  | cons b bs ih =>
    cases b with
    | keep _ => exact ih h
    | drop _ => exact ⟨noOcc_fromMaybe_pstep h.1, ih h.2⟩

theorem elimOk_abs_inv {k : Nat} {bs : List Binder} {t : Typ} {body : Expr}
    (h : elimOk k bs (Abs t body)) : elimOk (k + 1) bs body := by
  induction bs generalizing k with
  | nil => trivial
  | cons b bs ih =>
    cases b with
    | keep _ => exact ih h
    | drop _ => exact ⟨h.1, ih h.2⟩

theorem elimOk_app_inv {k : Nat} {bs : List Binder} {a b : Expr}
    (h : elimOk k bs (App a b)) : elimOk k bs a ∧ elimOk k bs b := by
  induction bs generalizing k with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd tl ih =>
    cases hd with
    | keep _ => exact ih h
    | drop _ =>
      have htl := ih h.2
      exact ⟨⟨h.1.1, htl.1⟩, ⟨h.1.2, htl.2⟩⟩

theorem applyDropsAux_abs (k : Nat) (bs : List Binder) (t : Typ) (body : Expr) :
    applyDropsAux k bs (Abs t body) = Abs t (applyDropsAux (k + 1) bs body) := by
  induction bs generalizing k body with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | keep _ => exact ih (k + 1) body
    | drop _ =>
      simp only [applyDropsAux, Sb_shift_var_leq.shiftGo]
      have hc : 1 + (k : Int) = ((k + 1 : Nat) : Int) := by omega
      rw [hc]
      exact ih k (Sb_shift_var_leq.shiftGo (-1) ((k + 1 : Nat) : Int) body)

theorem applyDropsAux_app (k : Nat) (bs : List Binder) (a b : Expr) :
    applyDropsAux k bs (App a b) =
      App (applyDropsAux k bs a) (applyDropsAux k bs b) := by
  induction bs generalizing k a b with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | keep _ => exact ih (k + 1) a b
    | drop _ => exact ih k _ _

theorem applyDropsAux_var_end (k : Nat) (bs : List Binder) :
    applyDropsAux k bs (Var (k + bs.length)) = Var (k + (keepCtx bs).length) := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | keep _ =>
      simp only [applyDropsAux, keepCtx, List.length_cons]
      have h1 : k + (bs.length + 1) = (k + 1) + bs.length := by omega
      have h2 : k + ((keepCtx bs).length + 1) = (k + 1) + (keepCtx bs).length := by omega
      rw [h1, h2]
      exact ih (k + 1)
    | drop _ =>
      simp only [applyDropsAux, keepCtx, List.length_cons, Sb_shift_var_leq.shiftGo]
      split
      · omega
      · have hidx : (((k + (bs.length + 1) : Nat) : Int) + -1).toNat = k + bs.length := by omega
        rw [hidx]
        exact ih k

theorem noOcc_applyDropsAux (k : Nat) (bs : List Binder) {e : Expr}
    (helim : elimOk k bs e) (hno : NoOcc (k + bs.length) e) :
    NoOcc (k + (keepCtx bs).length) (applyDropsAux k bs e) := by
  induction bs generalizing k e with
  | nil => simpa [applyDropsAux, keepCtx] using hno
  | cons b bs ih =>
    cases b with
    | keep _ =>
      simp only [applyDropsAux, keepCtx, List.length_cons] at hno ⊢
      have h1 : k + (bs.length + 1) = (k + 1) + bs.length := by omega
      have h2 : k + ((keepCtx bs).length + 1) = (k + 1) + (keepCtx bs).length := by omega
      rw [h2]
      exact ih (k + 1) helim (h1 ▸ hno)
    | drop _ =>
      simp only [applyDropsAux, keepCtx, List.length_cons] at hno ⊢
      have he' : elimOk k bs (Sb_shift_var_leq.shiftGo (-1) (k : Int) e) :=
        elimOk_sb_shiftGo_neg_gen (Nat.le_refl k) bs helim.1 helim.2
      have hno' : NoOcc (k + bs.length) (Sb_shift_var_leq.shiftGo (-1) (k : Int) e) :=
        noOcc_sb_shiftGo_neg (Nat.le_add_right k bs.length) helim.1
          (by simpa [Nat.add_assoc] using hno)
      exact ih k he' hno'

theorem noOtherAbs_sb_shiftGo (t0 : Typ) (d c : Int) {e : Expr}
    (h : noOtherAbs t0 e = true) :
    noOtherAbs t0 (Sb_shift_var_leq.shiftGo d c e) = true := by
  induction e generalizing c with
  | Var _ => simp only [Sb_shift_var_leq.shiftGo]; split <;> rfl
  | EBool _ => rfl
  | Abs t body ih =>
    simp only [noOtherAbs, Bool.and_eq_true] at h
    simp [Sb_shift_var_leq.shiftGo, noOtherAbs, h.1, ih (1 + c) h.2]
  | App a b iha ihb =>
    simp only [noOtherAbs, Bool.and_eq_true] at h
    simp [Sb_shift_var_leq.shiftGo, noOtherAbs, iha c h.1, ihb c h.2]

theorem noOtherAbs_applyDropsAux (t0 : Typ) (k : Nat) (bs : List Binder) {e : Expr}
    (h : noOtherAbs t0 e = true) :
    noOtherAbs t0 (applyDropsAux k bs e) = true := by
  induction bs generalizing k e with
  | nil => exact h
  | cons b bs ih =>
    cases b with
    | keep _ => exact ih (k + 1) h
    | drop _ => exact ih k (noOtherAbs_sb_shiftGo t0 (-1) (k : Int) h)

theorem getTyp_applyDropsAux (D : Ctx) (bs : List Binder) (G' : Ctx) {e : Expr}
    (helim : elimOk D.length bs e) :
    getTyp (D ++ keepCtx bs ++ G') (applyDropsAux D.length bs e) =
      getTyp (D ++ allCtx bs ++ G') e := by
  induction bs generalizing D e with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | keep t =>
      simp only [applyDropsAux, keepCtx, allCtx]
      have hlen : (D ++ [t]).length = D.length + 1 := by simp
      have h1 : D ++ (t :: keepCtx bs) ++ G' = (D ++ [t]) ++ keepCtx bs ++ G' := by simp
      have h2 : D ++ (t :: allCtx bs) ++ G' = (D ++ [t]) ++ allCtx bs ++ G' := by simp
      rw [h1, h2, ← hlen]
      exact ih (D ++ [t]) (hlen ▸ helim)
    | drop t =>
      simp only [applyDropsAux, keepCtx, allCtx]
      have he' : elimOk D.length bs (Sb_shift_var_leq.shiftGo (-1) (D.length : Int) e) :=
        elimOk_sb_shiftGo_neg_gen (Nat.le_refl D.length) bs helim.1 helim.2
      rw [ih D he']
      have h1 : D ++ allCtx bs ++ G' = D ++ (allCtx bs ++ G') := by simp
      have h2 : D ++ (t :: allCtx bs) ++ G' = D ++ t :: (allCtx bs ++ G') := by simp
      rw [h1, h2]
      exact getTyp_sb_shiftGo_neg_eq D (allCtx bs ++ G') t helim.1

/-! ## 2. Soundness of `substSafe`, `substBreaks`, `usesVar0AtTop`, and `breaks` -/

theorem substSafe_sound (bs : List Binder) (t0 t1 : Typ) (G : Ctx) {s u : Expr} {T : Typ}
    (hs : getTyp (t0 :: G) s = some t1)
    (ht : getTyp (allCtx bs ++ t1 :: t0 :: G) u = some T)
    (helim : elimOk 0 bs u)
    (hsafe : substSafe t0 (allCtx bs ++ t1 :: t0 :: G) (keepCtx bs).head? bs.length u = true) :
    getTyp (keepCtx bs ++ t0 :: G)
      (sbSubstTopAt (keepCtx bs).length s
        (applyDropsAux 0 bs (Sb_shift_var_leq.fromMaybe u (Sb_shift_var_leq.pstep u)))) =
      some T := by
  let u' := Sb_shift_var_leq.fromMaybe u (Sb_shift_var_leq.pstep u)
  change getTyp (keepCtx bs ++ t0 :: G) (sbSubstTopAt (keepCtx bs).length s (applyDropsAux 0 bs u')) = some T
  simp only [substSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsafe
  rcases hsafe with ⟨hbf, hcond⟩
  have hu' : getTyp (allCtx bs ++ t1 :: t0 :: G) u' = some T :=
    getTyp_fromMaybe_pstep_of_bugFree hbf ht
  have helim' : elimOk 0 bs u' := elimOk_fromMaybe_pstep helim
  have hdrop : getTyp (keepCtx bs ++ t1 :: t0 :: G) (applyDropsAux 0 bs u') = some T := by
    have h := getTyp_applyDropsAux [] bs (t1 :: t0 :: G) helim'
    simpa [hu'] using h
  rcases hcond with hf | hmatch
  · have hno : NoOcc bs.length u' :=
      noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc bs.length u).mp hf)
    have hno' : NoOcc (keepCtx bs).length (applyDropsAux 0 bs u') := by
      simpa using noOcc_applyDropsAux 0 bs helim' (by simpa using hno)
    rw [getTyp_sbSubstTopAt_of_noOcc_body (keepCtx bs) (t0 :: G) t1 s hno', hdrop]
  · cases hk : keepCtx bs with
    | nil =>
      rw [hk] at hmatch hdrop
      simp only [List.head?, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at hmatch
      rcases hmatch with ⟨hblen, hfu⟩ | hnoa
      · have hbs : bs = [] := List.eq_nil_of_length_eq_zero hblen
        subst hbs
        have hfu' : hasFreeVarUnderAbs false 0 u' = false :=
          hasFreeVarUnderAbs_false_fromMaybe_pstep hfu
        simp only [List.nil_append, List.length_nil, applyDropsAux, allCtx] at hu' ⊢
        rw [getTyp_sbSubstTopAt_of_noUnderAbs G hs hfu', hu']
      · have hnoa' : noOtherAbs t0 (applyDropsAux 0 bs u') = true :=
          noOtherAbs_applyDropsAux t0 0 bs (noOtherAbs_fromMaybe_pstep t0 hnoa)
        have hsub := getTyp_sbSubstTopAt_of_noOtherAbs [] G hs
          (fun _ h => by simp at h) hnoa'
        simp only [List.nil_append, List.length_nil] at hsub hdrop ⊢
        rw [hsub, hdrop]
    | cons tk D' =>
      rw [hk] at hmatch hdrop
      simp only [List.head?, Bool.and_eq_true, decide_eq_true_eq] at hmatch
      rcases hmatch with ⟨htk, hnoa⟩
      have hnoa' : noOtherAbs t0 (applyDropsAux 0 bs u') = true :=
        noOtherAbs_applyDropsAux t0 0 bs (noOtherAbs_fromMaybe_pstep t0 hnoa)
      have hhead : ∀ tk', (tk :: D').head? = some tk' → tk' = t0 := by
        intro tk' h
        simp only [List.head?_cons, Option.some.injEq] at h
        exact h ▸ htk
      rw [getTyp_sbSubstTopAt_of_noOtherAbs (tk :: D') G hs hhead hnoa', hdrop]

theorem substBreaks_app_nonabs (t0 : Typ) (ctx : Ctx) (inner : Option Typ) (d : Nat)
    {e1 e2 : Expr} (h : ∀ t b, e1 ≠ Abs t b) :
    substBreaks t0 ctx inner d (App e1 e2) =
      ((substBreaks t0 ctx inner d e1 && substSafe t0 ctx inner d e2) ||
       (substSafe t0 ctx inner d e1 && substBreaks t0 ctx inner d e2)) := by
  cases e1 with
  | Abs t b => exact absurd rfl (h t b)
  | Var _ => rfl
  | EBool _ => rfl
  | App _ _ => rfl

theorem substBreaks_sound (bs : List Binder) (t0 t1 : Typ) (G : Ctx) {s u : Expr} {T : Typ}
    (hs : getTyp (t0 :: G) s = some t1)
    (hfree : hasFreeVar 0 s = true)
    (ht : getTyp (allCtx bs ++ t1 :: t0 :: G) u = some T)
    (helim : elimOk 0 bs u)
    (hbr : substBreaks t0 (allCtx bs ++ t1 :: t0 :: G) (keepCtx bs).head? bs.length u = true) :
    getTyp (keepCtx bs ++ t0 :: G)
      (sbSubstTopAt (keepCtx bs).length s
        (applyDropsAux 0 bs (Sb_shift_var_leq.fromMaybe u (Sb_shift_var_leq.pstep u)))) ≠
      some T := by
  match u with
  | Var m =>
    simp only [substBreaks, Bool.and_eq_true, beq_iff_eq] at hbr
    rcases hbr with ⟨rfl, hinner⟩
    cases hk : keepCtx bs with
    | nil =>
      rw [hk] at hinner
      simp [List.head?] at hinner
    | cons tk D' =>
      rw [hk] at hinner
      simp only [List.head?, decide_eq_true_eq] at hinner
      have hT : T = t1 := by
        simp only [getTyp_var] at ht
        rw [← allCtx_length bs] at ht
        simp at ht
        exact ht.symm
      subst hT
      have hvar : applyDropsAux 0 bs (Var bs.length) = Var (keepCtx bs).length := by
        simpa using applyDropsAux_var_end 0 bs
      have hl := getTyp_sbLiftGo [] (tk :: D') t0 G s
      simp only [List.nil_append, List.length_nil] at hl
      simp only [Sb_shift_var_leq.pstep, Sb_shift_var_leq.fromMaybe, hvar, hk, sbSubstTopAt,
        ↓reduceIte, hl]
      have hne : t0 ≠ tk := fun h => hinner h.symm
      exact getTyp_ne_of_ctx_diff_at [] G hne hfree hs
  | EBool _ =>
    simp [substBreaks] at hbr
  | Abs t body =>
    obtain ⟨U, rfl, hb⟩ := getTyp_abs_some ht
    simp only [substBreaks] at hbr
    rw [sb_fromMaybe_pstep_abs, applyDropsAux_abs]
    simp only [sbSubstTopAt, getTyp_abs]
    have hih := substBreaks_sound (.keep t :: bs) t0 t1 G hs hfree hb (elimOk_abs_inv helim) hbr
    intro heq
    obtain ⟨U', hfun, hbody⟩ := getTyp_abs_some (by rw [getTyp_abs]; exact heq)
    injection hfun with _ hU
    subst hU
    exact hih hbody
  | App e1 e2 =>
    match e1, ht, helim, hbr with
    | Abs t body, ht, helim, hbr =>
      obtain ⟨A, h1, _⟩ := getTyp_app_some ht
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with htA hUT
      subst htA; subst hUT
      simp only [substBreaks, Bool.and_eq_true, Bool.not_eq_true'] at hbr
      rcases hbr with ⟨hno0, hbr_body⟩
      rw [sb_fromMaybe_pstep_beta]
      have hno0' : NoOcc 0 (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) :=
        noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 body).mp hno0)
      rw [sb_substTop_eq_shift_neg_of_noOcc _ hno0']
      have helim_body : elimOk 0 (.drop A :: bs) body :=
        ⟨(hasFreeVar_eq_false_iff_noOcc 0 body).mp hno0,
         elimOk_abs_inv (elimOk_app_inv helim).1⟩
      exact substBreaks_sound (.drop A :: bs) t0 t1 G hs hfree hb helim_body hbr_body
    | Var n, ht, helim, hbr =>
      have hnonabs : ∀ t b, Var n ≠ Abs t b := fun _ _ h => by cases h
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      rw [substBreaks_app_nonabs _ _ _ _ hnonabs] at hbr
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs hnonabs, applyDropsAux_app]
      simp only [sbSubstTopAt]
      have ⟨he1, he2⟩ := elimOk_app_inv helim
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, hsafe2⟩ | ⟨hsafe1, hbr2⟩
      · have hs2 := substSafe_sound bs t0 t1 G hs h2 he2 hsafe2
        rw [hb'] at hs2
        injection hs2 with hA
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h1 he1 hbr1 ha'
      · have hs1 := substSafe_sound bs t0 t1 G hs h1 he1 hsafe1
        rw [ha'] at hs1
        injection hs1 with hfun
        injection hfun with hA _
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h2 he2 hbr2 hb'
    | EBool b, ht, helim, hbr =>
      have hnonabs : ∀ t e, EBool b ≠ Abs t e := fun _ _ h => by cases h
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      rw [substBreaks_app_nonabs _ _ _ _ hnonabs] at hbr
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs hnonabs, applyDropsAux_app]
      simp only [sbSubstTopAt]
      have ⟨he1, he2⟩ := elimOk_app_inv helim
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, hsafe2⟩ | ⟨hsafe1, hbr2⟩
      · have hs2 := substSafe_sound bs t0 t1 G hs h2 he2 hsafe2
        rw [hb'] at hs2
        injection hs2 with hA
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h1 he1 hbr1 ha'
      · have hs1 := substSafe_sound bs t0 t1 G hs h1 he1 hsafe1
        rw [ha'] at hs1
        injection hs1 with hfun
        injection hfun with hA _
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h2 he2 hbr2 hb'
    | App f a, ht, helim, hbr =>
      have hnonabs : ∀ t e, App f a ≠ Abs t e := fun _ _ h => by cases h
      obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
      rw [substBreaks_app_nonabs _ _ _ _ hnonabs] at hbr
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs hnonabs, applyDropsAux_app]
      simp only [sbSubstTopAt]
      have ⟨he1, he2⟩ := elimOk_app_inv helim
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, hsafe2⟩ | ⟨hsafe1, hbr2⟩
      · have hs2 := substSafe_sound bs t0 t1 G hs h2 he2 hsafe2
        rw [hb'] at hs2
        injection hs2 with hA
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h1 he1 hbr1 ha'
      · have hs1 := substSafe_sound bs t0 t1 G hs h1 he1 hsafe1
        rw [ha'] at hs1
        injection hs1 with hfun
        injection hfun with hA _
        subst hA
        exact substBreaks_sound bs t0 t1 G hs hfree h2 he2 hbr2 hb'

theorem usesVar0AtTop_sound (ctx : Ctx) {t1 T : Typ} {s u : Expr}
    (hs : getTyp ctx s ≠ some t1)
    (ht : getTyp (t1 :: ctx) u = some T)
    (huse : usesVar0AtTop (t1 :: ctx) u = true) :
    getTyp ctx (sbSubstTopAt 0 s (Sb_shift_var_leq.fromMaybe u (Sb_shift_var_leq.pstep u))) ≠
      some T := by
  induction u generalizing T with
  | Var m =>
    simp only [usesVar0AtTop, beq_iff_eq] at huse
    subst huse
    simp only [getTyp_var, List.getElem?_cons_zero, Option.some.injEq] at ht
    subst ht
    simpa [Sb_shift_var_leq.pstep, Sb_shift_var_leq.fromMaybe, sbSubstTopAt, sbLiftGo_zero]
      using hs
  | EBool _ => simp [usesVar0AtTop] at huse
  | Abs _ _ => simp [usesVar0AtTop] at huse
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs _ _ => simp [usesVar0AtTop] at huse
    | Var n =>
      simp only [usesVar0AtTop, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huse
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [sbSubstTopAt]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases huse with ⟨⟨hu1, hbf2⟩, hf2⟩ | ⟨⟨hbf1, hf1⟩, hu2⟩
      · have h2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
        have hno2 : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 e2).mp hf2)
        have hsub2 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno2
        simp only [List.nil_append, List.length_nil, h2'] at hsub2
        rw [hb'] at hsub2
        injection hsub2 with hA
        subst hA
        exact ih1 h1 hu1 ha'
      · have h1' := getTyp_fromMaybe_pstep_of_bugFree hbf1 h1
        have hno1 : NoOcc 0 (Sb_shift_var_leq.fromMaybe (Var n) (Sb_shift_var_leq.pstep (Var n))) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 (Var n)).mp hf1)
        have hsub1 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno1
        simp only [List.nil_append, List.length_nil, h1'] at hsub1
        rw [ha'] at hsub1
        injection hsub1 with hfun
        injection hfun with hA _
        subst hA
        exact ih2 h2 hu2 hb'
    | EBool b =>
      simp only [usesVar0AtTop, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huse
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [sbSubstTopAt]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases huse with ⟨⟨hu1, hbf2⟩, hf2⟩ | ⟨⟨hbf1, hf1⟩, hu2⟩
      · have h2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
        have hno2 : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 e2).mp hf2)
        have hsub2 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno2
        simp only [List.nil_append, List.length_nil, h2'] at hsub2
        rw [hb'] at hsub2
        injection hsub2 with hA
        subst hA
        exact ih1 h1 hu1 ha'
      · have h1' := getTyp_fromMaybe_pstep_of_bugFree hbf1 h1
        have hno1 : NoOcc 0 (Sb_shift_var_leq.fromMaybe (EBool b) (Sb_shift_var_leq.pstep (EBool b))) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 (EBool b)).mp hf1)
        have hsub1 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno1
        simp only [List.nil_append, List.length_nil, h1'] at hsub1
        rw [ha'] at hsub1
        injection hsub1 with hfun
        injection hfun with hA _
        subst hA
        exact ih2 h2 hu2 hb'
    | App f a =>
      simp only [usesVar0AtTop, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huse
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      simp only [sbSubstTopAt]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases huse with ⟨⟨hu1, hbf2⟩, hf2⟩ | ⟨⟨hbf1, hf1⟩, hu2⟩
      · have h2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
        have hno2 : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 e2).mp hf2)
        have hsub2 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno2
        simp only [List.nil_append, List.length_nil, h2'] at hsub2
        rw [hb'] at hsub2
        injection hsub2 with hA
        subst hA
        exact ih1 h1 hu1 ha'
      · have h1' := getTyp_fromMaybe_pstep_of_bugFree hbf1 h1
        have hno1 : NoOcc 0 (Sb_shift_var_leq.fromMaybe (App f a) (Sb_shift_var_leq.pstep (App f a))) :=
          noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 (App f a)).mp hf1)
        have hsub1 := getTyp_sbSubstTopAt_of_noOcc_body [] ctx t1 s hno1
        simp only [List.nil_append, List.length_nil, h1'] at hsub1
        rw [ha'] at hsub1
        injection hsub1 with hfun
        injection hfun with hA _
        subst hA
        exact ih2 h2 hu2 hb'

theorem breaks_pstep_isSome {ctx : Ctx} {e : Expr} (h : breaks ctx e = true) :
    ∃ e', Sb_shift_var_leq.pstep e = some e' := by
  induction e generalizing ctx with
  | Var _ => simp [breaks] at h
  | EBool _ => simp [breaks] at h
  | Abs t body ih =>
    obtain ⟨b', hb'⟩ := ih h
    exact ⟨Abs t b', by simp [Sb_shift_var_leq.pstep, hb']⟩
  | App e1 e2 ih1 ih2 =>
    cases e1 with
    | Abs t body =>
      exact ⟨_, rfl⟩
    | Var n =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · obtain ⟨e2', he2'⟩ := ih2 h2
        exact ⟨App (Var n) e2', by simp [Sb_shift_var_leq.pstep, he2', Sb_shift_var_leq.fromMaybe]⟩
    | EBool b =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · obtain ⟨e2', he2'⟩ := ih2 h2
        exact ⟨App (EBool b) e2', by simp [Sb_shift_var_leq.pstep, he2', Sb_shift_var_leq.fromMaybe]⟩
    | App f a =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · obtain ⟨e1', he1'⟩ := ih1 h1
        cases he2 : Sb_shift_var_leq.pstep e2 with
        | none =>
          exact ⟨App e1' e2, by simp [Sb_shift_var_leq.pstep, he1', he2, Sb_shift_var_leq.fromMaybe]⟩
        | some e2' =>
          exact ⟨App e1' e2', by simp [Sb_shift_var_leq.pstep, he1', he2, Sb_shift_var_leq.fromMaybe]⟩
      · obtain ⟨e2', he2'⟩ := ih2 h2
        cases he1 : Sb_shift_var_leq.pstep (App f a) with
        | none =>
          exact ⟨App (App f a) e2', by simp [Sb_shift_var_leq.pstep, he1, he2', Sb_shift_var_leq.fromMaybe]⟩
        | some e1' =>
          exact ⟨App e1' e2', by simp [Sb_shift_var_leq.pstep, he1, he2', Sb_shift_var_leq.fromMaybe]⟩

theorem breaks_sound {ctx : Ctx} {e : Expr} {T : Typ}
    (hbr : breaks ctx e = true) (ht : getTyp ctx e = some T) :
    getTyp ctx (Sb_shift_var_leq.fromMaybe e (Sb_shift_var_leq.pstep e)) ≠ some T := by
  induction e generalizing ctx T with
  | Var _ => simp [breaks] at hbr
  | EBool _ => simp [breaks] at hbr
  | Abs t body ih =>
    obtain ⟨U, rfl, hb⟩ := getTyp_abs_some ht
    rw [sb_fromMaybe_pstep_abs]
    intro heq
    obtain ⟨U', hfun, hb'⟩ := getTyp_abs_some heq
    injection hfun with _ hU
    subst hU
    exact ih hbr hb hb'
  | App e1 e2 ih1 ih2 =>
    obtain ⟨A, h1, h2⟩ := getTyp_app_some ht
    cases e1 with
    | Abs t body =>
      obtain ⟨U, hfun, hb⟩ := getTyp_abs_some h1
      injection hfun with htA hUT
      subst htA; subst hUT
      rw [sb_fromMaybe_pstep_beta, sb_substTop_eq_sbSubstTopAt]
      simp only [breaks, Bool.or_eq_true] at hbr
      rcases hbr with (hdir | hbody) | harg
      · cases ctx with
        | nil => simp at hdir
        | cons t0 G =>
          simp only [Bool.and_eq_true] at hdir
          rcases hdir with ⟨⟨hbf2, hmk2⟩, hsb⟩
          have he2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
          have hfree2 := hasFreeVar_fromMaybe_pstep_of_mustKeep hmk2
          have h := substBreaks_sound [] t0 A G he2' hfree2 hb trivial hsb
          simpa [applyDropsAux, keepCtx] using h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hbody
        rcases hbody with ⟨hbr1, hno1 | ⟨hbf2, hno2⟩⟩
        · have hb'_ne : getTyp (A :: ctx) (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) ≠ some T := by
            intro heq
            have h1' := ih1 hbr1 h1
            rw [sb_fromMaybe_pstep_abs, getTyp_abs, heq] at h1'
            exact h1' rfl
          have hno1' : NoOcc 0 (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) :=
            noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 body).mp hno1)
          have hsub := getTyp_sbSubstTopAt_of_noOcc_body [] ctx A
            (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) hno1'
          simp only [List.nil_append, List.length_nil] at hsub
          rw [hsub]
          exact hb'_ne
        · have hb'_ne : getTyp (A :: ctx) (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body)) ≠ some T := by
            intro heq
            have h1' := ih1 hbr1 h1
            rw [sb_fromMaybe_pstep_abs, getTyp_abs, heq] at h1'
            exact h1' rfl
          have he2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
          have hno2' : NoOcc 0 (Sb_shift_var_leq.fromMaybe e2 (Sb_shift_var_leq.pstep e2)) :=
            noOcc_fromMaybe_pstep ((hasFreeVar_eq_false_iff_noOcc 0 e2).mp hno2)
          have hsub := getTyp_sbSubstTopAt_of_noOcc_arg [] ctx hno2' he2'
            (Sb_shift_var_leq.fromMaybe body (Sb_shift_var_leq.pstep body))
          simp only [List.nil_append, List.length_nil] at hsub
          rw [hsub]
          exact hb'_ne
      · simp only [Bool.and_eq_true] at harg
        exact usesVar0AtTop_sound ctx (ih2 harg.1 h2) hb harg.2
    | Var n =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, _⟩ | ⟨_, hbr2⟩
      · simp at hbr1
      · have h1' : getTyp ctx (Sb_shift_var_leq.fromMaybe (Var n) (Sb_shift_var_leq.pstep (Var n))) = some (TFun A T) := h1
        rw [ha'] at h1'
        injection h1' with hfun
        injection hfun with hA _
        subst hA
        exact ih2 hbr2 h2 hb'
    | EBool b =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, _⟩ | ⟨_, hbr2⟩
      · simp at hbr1
      · have h1' : getTyp ctx (Sb_shift_var_leq.fromMaybe (EBool b) (Sb_shift_var_leq.pstep (EBool b))) = some (TFun A T) := h1
        rw [ha'] at h1'
        injection h1' with hfun
        injection hfun with hA _
        subst hA
        exact ih2 hbr2 h2 hb'
    | App f a =>
      simp only [breaks, Bool.or_eq_true, Bool.and_eq_true] at hbr
      rw [sb_fromMaybe_pstep_app_nonabs (fun _ _ => by simp)]
      intro heq
      obtain ⟨A', ha', hb'⟩ := getTyp_app_some heq
      rcases hbr with ⟨hbr1, hbf2⟩ | ⟨hbf1, hbr2⟩
      · have h2' := getTyp_fromMaybe_pstep_of_bugFree hbf2 h2
        rw [hb'] at h2'
        injection h2' with hA
        subst hA
        exact ih1 hbr1 h1 ha'
      · have h1' := getTyp_fromMaybe_pstep_of_bugFree hbf1 h1
        rw [ha'] at h1'
        injection h1' with hfun
        injection hfun with hA _
        subst hA
        exact ih2 hbr2 h2 hb'

end STLC.Claims.shift_var_leq
