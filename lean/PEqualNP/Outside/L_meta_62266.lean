import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62266

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [12, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.Monotone2 C0 := by
  simp [PEqualNP.MetaComplexity.Monotone2, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572513 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_62266

theorem PEqualNP.Outside.L_meta_62266 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7572513 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62266.C0, PEqualNP.Outside.L_meta_62266.m0, PEqualNP.Outside.L_meta_62266.r0, by decide, PEqualNP.Outside.L_meta_62266.e0⟩
