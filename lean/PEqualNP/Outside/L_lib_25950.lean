import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25950 :
∀ (Cl : List (List ℕ)),
  Cl = [[2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [false, false, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true].getD v false, ?_⟩
  decide +kernel
