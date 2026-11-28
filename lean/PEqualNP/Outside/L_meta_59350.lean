import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59350

open PEqualNP.CircuitLowerBounds

deriving instance DecidableEq for GateOp

def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [2, 9]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.or, [5, 11]⟩,
    ⟨GateOp.or, [3, 13]⟩,
    ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.not, [16]⟩,
    ⟨GateOp.and, [17, 18]⟩]
  output := 19

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩

end PEqualNP.Outside.L_meta_59350

theorem PEqualNP.Outside.L_meta_59350 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 18 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279070910 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_59350.main
