import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115971.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_115971.Helpers

theorem PEqualNP.Outside.L_meta_115971 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (3 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_115971.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_115971.Helpers.witness]
