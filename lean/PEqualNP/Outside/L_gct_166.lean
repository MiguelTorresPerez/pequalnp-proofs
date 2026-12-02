import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 :
∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := by
  intro d q g hq hconst hsum
  let V : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range g)
  let W : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range fun j => g j - 1)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1V : (1 : MvPolynomial (Fin d) ℂ) ∈ V := by
    have hsumV : (∑ j, g j) ∈ V := V.sum_mem fun j _ => Submodule.subset_span ⟨j, rfl⟩
    rw [hsum] at hsumV
    have hsmul : (q : ℂ)⁻¹ • MvPolynomial.C (q : ℂ) = (1 : MvPolynomial (Fin d) ℂ) := by
      rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, ← map_mul, inv_mul_cancel₀ hq0, map_one]
    rw [← hsmul]
    exact V.smul_mem (q : ℂ)⁻¹ hsumV
  have hWV : W ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact V.sub_mem (Submodule.subset_span ⟨j, rfl⟩) h1V
  have hWconst : ∀ p ∈ W, MvPolynomial.constantCoeff p = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      simp [hconst j]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [smul_eq_mul, hx]
  have h1nW : (1 : MvPolynomial (Fin d) ℂ) ∉ W := by
    intro h1W
    have hc := hWconst 1 h1W
    simp at hc
  have hlt : W < V := lt_of_le_of_ne hWV fun h => h1nW (h ▸ h1V)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range fun j => g j - 1)
  have hrank : Module.finrank ℂ W + 1 ≤ Module.finrank ℂ V :=
    Submodule.finrank_lt_finrank_of_lt hlt
  let b := Module.finBasis ℂ W
  let s : Finset (MvPolynomial (Fin d) ℂ) := Finset.univ.image fun i => (b i : MvPolynomial (Fin d) ℂ)
  refine ⟨s, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hmemW : (b i : MvPolynomial (Fin d) ℂ) ∈ W := (b i).2
      have hWI : ∀ p ∈ W, p ∈ Ideal.span (Set.range fun j => g j - 1) := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem y hy => exact Ideal.subset_span hy
        | zero => exact Ideal.zero_mem _
        | add y z _ _ hy hz => exact Ideal.add_mem _ hy hz
        | smul a y _ hy =>
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ hy
      exact hWI _ hmemW
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hjW : g j - 1 ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hjSpan : (⟨g j - 1, hjW⟩ : W) ∈ Submodule.span ℂ (Set.range b) := by
        rw [b.span_eq]
        trivial
      have hsub : ∀ w : W, w ∈ Submodule.span ℂ (Set.range b) →
          (w : MvPolynomial (Fin d) ℂ) ∈ Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨i, rfl⟩
          exact Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        | zero => exact Ideal.zero_mem _
        | add y z _ _ hy hz => exact Ideal.add_mem _ hy hz
        | smul a y _ hy =>
          change a • (y : MvPolynomial (Fin d) ℂ) ∈ _
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ hy
      exact hsub ⟨g j - 1, hjW⟩ hjSpan
  · have hscard : s.card ≤ Module.finrank ℂ W :=
      Finset.card_image_le.trans (by simp)
    change s.card + 1 ≤ Module.finrank ℂ V
    omega
