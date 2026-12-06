import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26164 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([2, 1, 2, 1, 0] : List (Fin 3)).getD v 0, by decide +kernel⟩
