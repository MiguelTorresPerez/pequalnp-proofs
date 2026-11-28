import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54924

open PEqualNP.CircuitLowerBounds

deriving instance DecidableEq for GateOp

def c1 : Circuit where
  gates := [
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [9, 15]⟩]
  output := 16

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50730 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩

end PEqualNP.Outside.L_meta_54924

theorem PEqualNP.Outside.L_meta_54924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50730 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_54924.main
