import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_56885
open PEqualNP.CircuitLowerBounds
deriving instance DecidableEq for GateOp
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [9, 11]⟩,
    ⟨GateOp.or, [3, 11]⟩,
    ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [10, 15]⟩,
    ⟨GateOp.and, [13, 16]⟩]
  output := 17
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164903 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩
end PEqualNP.Outside.L_meta_56885
theorem PEqualNP.Outside.L_meta_56885 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164903 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_56885.main
