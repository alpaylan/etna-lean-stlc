import EtnaLean.STLC.Registry
import EtnaLean.Runner

def main (args : List String) : IO UInt32 := Etna.runMain [STLC.workload] args
