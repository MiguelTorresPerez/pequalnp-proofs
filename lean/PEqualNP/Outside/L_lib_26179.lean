import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26179 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 4), (3, 8), (3, 9), (4, 10), (4, 11), (5, 6), (5, 8), (5, 11), (6, 7), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([2, 2, 1, 1, 0, 1, 0, 2, 2, 0, 1, 2] : List (Fin 3)).getD v 0, by decide +kernel⟩
