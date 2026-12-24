/-
Copyright 2026 Chen Yanxi. Licensed under Apache-2.0.
Adapted from planar-cosine-sums v1.1.1 for Math. Uses module mode and a public entry point.
The comparison uses the public interfaces of Lake.Check in Lean 4.35.0.
The primitive list follows Lake/CLI/Check.lean in that version.
-/
module

import Lake.Check.Compare
import Lake.Check.Axioms

open Lean Lake.Check

private def primitives : Array Name :=
  "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam".splitOn " "
    |>.toArray.map String.toName

private def legal : Array Name := #[`propext, `Quot.sound, `Classical.choice]

private def loadExport (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun handle => LeanExport.parseStream (.ofHandle handle)

/-- Read two exports without importing either submission. Only the named theorems
may change proof terms. All definitions used in their types must match. -/
public def main (args : List String) : IO Unit := do
  let source :: answer :: more :: names := args
    | throw (IO.userError "expected challenge, solution, audit-list and theorem names")
  if names.isEmpty then throw (IO.userError "empty theorem list")
  let challenge ← loadExport source
  let solution ← loadExport answer
  let targets := names.toArray.map String.toName
  let audit := if more.isEmpty then #[] else (more.splitOn ",").toArray.map String.toName
  IO.ofExcept <| compareAt challenge solution (targets ++ legal) #[] primitives
  IO.ofExcept <| checkAxioms solution (targets ++ audit) #[] legal
  let illegal := (usedAxioms solution).filter (fun pair => !legal.contains pair.1)
  unless illegal.isEmpty do
    throw (IO.userError s!"Unexpected axioms {illegal.map Prod.fst}")
  IO.println s!"Lake.Check matched {targets.size} statements and checked {targets.size + audit.size} theorem dependencies."
