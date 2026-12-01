import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115968.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_115968.Helpers

theorem PEqualNP.Outside.L_meta_115968 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 4 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (1855 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_115968.Helpers.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_115968.Helpers.witness]
