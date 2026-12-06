import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25953 :
∀ (Cl : List (List ℕ)),
  Cl = [[6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [true, true, true, true, false, true, false, false, true, true, false, false, false, true, true, false, true, false, true, false, false, true, false, false, false, false, true].getD v false, ?_⟩
  decide +kernel
