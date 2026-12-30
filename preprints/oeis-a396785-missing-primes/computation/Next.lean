module

public import Math.NumberTheory.OEISA396785.Main
meta import Math.NumberTheory.OEISA396785.Main

/-- Run `lake env lean --run Next.lean 17 103` to compute least larger members.
With `--test` as the first argument, test membership instead. -/
public def main (args : List String) : IO UInt32 := do
  let testing := args.head? == some "--test"
  let values := if testing then args.drop 1 else args
  if values.isEmpty then
    IO.eprintln "Usage: lean --run Next.lean [--test] p [q ...]"
    return 2
  for arg in values do
    match arg.toNat? with
    | none =>
      IO.eprintln s!"Expected a natural number, got {arg}"
      return 2
    | some p =>
      if testing then IO.println s!"{p}  {OEISA396785.member p}"
      else IO.println s!"{p} -> {OEISA396785.nextMember p}"
  return 0
