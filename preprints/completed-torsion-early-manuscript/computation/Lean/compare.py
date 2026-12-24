"""Recreate the focused source from the exact statement and the local Lean pair."""
from pathlib import Path
import sys,hashlib
here=Path(__file__).resolve().parent
st=Path(sys.argv[1]).read_bytes()
pr=(here/"mo-300445.lean").read_bytes()
ext=(here/"Extension/InfiniteBinaryTorsion.lean").read_bytes()
imports="""import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Countable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated""".splitlines()
get=lambda b:hashlib.sha256(b).hexdigest()
assert get(pr)=="235ea2182740f2d522c90aa69726516fa863435c5b88da823f1f4527a55635c1"
assert get(st)=="b03d5ea901315dc5a1ad2a68c5a19c61229272eec22e648e105ef4fa4678d2b1"
assert get(ext)=="c464d8f22c3b422502e687b8512527cab093a1960096db785091d72e0e585287"
def no_import(b):
    return b.decode("utf8").replace("\r\n","\n").split("\n",1)[1]
declaration=no_import(st)
assert "theorem main :" in declaration and declaration.count("  sorry")==1
declaration=declaration.replace("theorem main :", "def Target : Prop :=").replace(" := by\n  sorry\n\nend OMA.S_mo_300445","\n\nend OMA.S_mo_300445")
assert "sorry" not in declaration
proof=no_import(pr)
assert proof.count("(type_of% @OMA.S_mo_300445.main)")==1
proof=proof.replace("(type_of% @OMA.S_mo_300445.main)","OMA.S_mo_300445.Target")
body="\n".join(imports)+declaration+proof+"\n#print axioms OMA.disproof\n"+no_import(ext)
dest=here/"Standalone/TorsionStandalone.lean"
assert get(dest.read_bytes())=="2dc1d117954ab161503985b75c994dc923056c9be5dff6285b6aae533f580894"
if body.encode("utf8") != dest.read_bytes():
    raise RuntimeError("assembled text differs")
print("reconstruction OK",get(dest.read_bytes()))
