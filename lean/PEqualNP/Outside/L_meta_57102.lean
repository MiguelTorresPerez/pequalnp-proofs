import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_57102
open PEqualNP.CircuitLowerBounds
deriving instance DecidableEq for GateOp
def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [2, 7]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [5, 11]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [13, 16]⟩]
  output := 17
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181811 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩
end PEqualNP.Outside.L_meta_57102
theorem PEqualNP.Outside.L_meta_57102 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181811 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_57102.main
