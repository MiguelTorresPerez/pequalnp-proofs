import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25949 :
∀ (Cl : List (List ℕ)),
  Cl = [[6, 8, 10], [12, 14, 16], [18, 2, 20], [18, 8, 4], [22, 24, 14], [22, 12, 8], [18, 14, 10], [2, 8, 16], [4, 10, 12], [0, 24, 8], [4, 20, 6], [4, 16, 22], [8, 14, 20], [10, 16, 24], [20, 16, 0]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [true, true, true, false, true, true, false, true, false, false, false, false, false].getD v false, ?_⟩
  decide +kernel
