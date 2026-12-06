import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26191 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 10), (4, 10), (4, 11), (5, 9), (5, 11), (5, 12), (6, 9), (6, 13), (7, 8), (7, 10), (9, 10), (9, 11), (10, 12), (11, 13), (12, 13)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([0, 0, 1, 2, 2, 1, 1, 2, 0, 2, 1, 0, 0, 2] : List (Fin 3)).getD v 0, by decide +kernel⟩
