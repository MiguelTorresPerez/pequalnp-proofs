import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58086
open PEqualNP.CircuitLowerBounds
deriving instance DecidableEq for GateOp
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [0, 14]⟩,
    ⟨GateOp.and, [11, 16]⟩,
    ⟨GateOp.or, [15, 17]⟩]
  output := 18
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312634 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩
end PEqualNP.Outside.L_meta_58086
theorem PEqualNP.Outside.L_meta_58086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4312634 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58086.main
