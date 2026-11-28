import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58525
open PEqualNP.CircuitLowerBounds
deriving instance DecidableEq for GateOp
def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [14, 15]⟩]
  output := 16
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182461 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩
end PEqualNP.Outside.L_meta_58525
theorem PEqualNP.Outside.L_meta_58525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182461 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58525.main
