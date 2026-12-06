import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25948 :
∀ (Cl : List (List ℕ)),
  Cl = [[2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [true, true, true, true, false, true, true, false, true, false, false, false].getD v false, ?_⟩
  decide +kernel
