import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61810

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [13, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246112 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61810

theorem PEqualNP.Outside.L_meta_61810 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3246112 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61810.C0, PEqualNP.Outside.L_meta_61810.m0, PEqualNP.Outside.L_meta_61810.r0, by decide, PEqualNP.Outside.L_meta_61810.e0⟩
