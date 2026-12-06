import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26192 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (2, 6), (2, 8), (3, 4), (3, 8), (3, 9), (3, 10), (4, 11), (5, 11), (5, 12), (6, 10), (6, 11), (7, 9), (7, 13), (8, 11), (8, 12), (9, 13), (10, 12), (12, 13)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([0, 0, 1, 1, 2, 2, 2, 1, 2, 2, 0, 0, 1, 0] : List (Fin 3)).getD v 0, by decide +kernel⟩
