import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115996.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_115996.Helpers

theorem PEqualNP.Outside.L_meta_115996 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (267 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_115996.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_115996.Helpers.witness]
