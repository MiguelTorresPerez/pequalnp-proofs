import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26175 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([2, 2, 1, 2, 1, 0, 0, 1, 0, 1, 2] : List (Fin 3)).getD v 0, by decide +kernel⟩
