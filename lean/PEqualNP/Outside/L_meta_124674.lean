import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124674

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

theorem e0 : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608877 (5 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_124674

theorem PEqualNP.Outside.L_meta_124674 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608877 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_124674.C0, PEqualNP.Outside.L_meta_124674.m0, PEqualNP.Outside.L_meta_124674.r0, by decide, PEqualNP.Outside.L_meta_124674.e0⟩
