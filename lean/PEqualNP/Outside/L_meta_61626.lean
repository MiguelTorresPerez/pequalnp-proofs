import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61626

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 11]⟩, ⟨GateOp.and, [12, 12]⟩], 14⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61626

theorem PEqualNP.Outside.L_meta_61626 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61626.C0, PEqualNP.Outside.L_meta_61626.m0, PEqualNP.Outside.L_meta_61626.r0, by decide, PEqualNP.Outside.L_meta_61626.e0⟩
