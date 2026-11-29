import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61824

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247201 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61824

theorem PEqualNP.Outside.L_meta_61824 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247201 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61824.C0, PEqualNP.Outside.L_meta_61824.m0, PEqualNP.Outside.L_meta_61824.r0, by decide, PEqualNP.Outside.L_meta_61824.e0⟩
