import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25959 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl := by
  intro Cl hCl naeL minl
  subst hCl
  simp only [minl, naeL]
  have h : ∀ c : ℕ, c < 4 → ∀ d : ℕ, d < 4 → d ≠ c → ∃ p : ℕ, p < ([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).length ∧ ∃ q : ℕ, q < ([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).length ∧
      (([[false, false, false], [true, true, false], [true, false, true], [true, false, false]].getD c []).getD (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).getD p 0 / 2) false != (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).getD p 0 % 2 == 1)) ≠
      (([[false, false, false], [true, true, false], [true, false, true], [true, false, false]].getD c []).getD (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).getD q 0 / 2) false != (([[0, 2, 4], [0, 2, 5], [0, 3, 4], [1, 2, 4]].getD d []).getD q 0 % 2 == 1)) := by
    decide +kernel
  exact fun c hc => ⟨fun v => ([[false, false, false], [true, true, false], [true, false, true], [true, false, false]].getD c []).getD v false, h c hc⟩
