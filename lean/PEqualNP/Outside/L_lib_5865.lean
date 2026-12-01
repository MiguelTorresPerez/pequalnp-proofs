import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5865 :
let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3884628651 : Nat) + (2660697597 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  refine ⟨([![1, 2, 2, 2, 0, 0], ![2, 0, 1, 1, 0, 0], ![0, 2, 0, 2, 0, 1], ![0, 0, 1, 2, 1, 1], ![0, 0, 0, 0, 0, 2], ![1, 1, 2, 0, 2, 0], ![0, 2, 0, 1, 1, 0], ![1, 0, 2, 1, 2, 0], ![2, 1, 2, 0, 0, 1], ![2, 2, 1, 0, 0, 1], ![0, 2, 0, 0, 2, 1], ![1, 0, 0, 2, 1, 2], ![1, 1, 1, 2, 1, 2], ![0, 1, 2, 1, 1, 0], ![2, 1, 0, 1, 1, 1]] : List (Fin 6 → Fin 3)).toFinset, (List.toFinset_card_le _).trans (by decide), ?_⟩
  decide +kernel
