import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_58386
open PEqualNP.CircuitLowerBounds
deriving instance DecidableEq for GateOp
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.or, [13, 16]⟩]
  output := 17
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113718 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  have hm : ∀ g ∈ c1.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by decide
  refine ⟨c1, fun g hg => ?_, by decide, by decide +kernel⟩
  obtain ⟨h1, h2⟩ := hm g hg
  exact ⟨by rcases h1 with h | h | h <;> simp [h], h2⟩
end PEqualNP.Outside.L_meta_58386
theorem PEqualNP.Outside.L_meta_58386 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113718 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58386.main
