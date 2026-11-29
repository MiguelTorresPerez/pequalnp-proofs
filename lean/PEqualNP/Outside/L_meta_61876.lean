import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61876

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [13, 15]⟩], 16⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329569 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_61876

theorem PEqualNP.Outside.L_meta_61876 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4329569 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61876.C0, PEqualNP.Outside.L_meta_61876.m0, PEqualNP.Outside.L_meta_61876.r0, by decide, PEqualNP.Outside.L_meta_61876.e0⟩
