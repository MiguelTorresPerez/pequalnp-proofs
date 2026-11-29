import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61880

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [13, 14]⟩], 15⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329603 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61880

theorem PEqualNP.Outside.L_meta_61880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329603 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61880.C0, PEqualNP.Outside.L_meta_61880.m0, PEqualNP.Outside.L_meta_61880.r0, by decide, PEqualNP.Outside.L_meta_61880.e0⟩
