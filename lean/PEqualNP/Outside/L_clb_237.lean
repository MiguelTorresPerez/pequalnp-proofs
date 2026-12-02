import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_237

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card = s.card - t.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card h
  omega

private lemma filter_card_split {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simp only [Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

private lemma insert_inter_insert {α : Type*} [DecidableEq α] (a : α) (s t : Finset α) :
    insert a s ∩ insert a t = insert a (s ∩ t) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert]
  tauto

private lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r =>
      have h0 : Nat.choose 1 (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ m ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      have h3 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
      calc (m + 1 + 1) * (m + 1).choose (r + 1)
          = (m + 1) * (m + 1).choose (r + 1) + (m + 1).choose (r + 1) := by ring
        _ = (m + 1) * (m.choose r + m.choose (r + 1)) + (m + 1).choose (r + 1) := by rw [h3]
        _ = (m + 1) * m.choose r + (m + 1) * m.choose (r + 1) + (m + 1).choose (r + 1) := by ring
        _ = (r + 1) * (m + 1).choose (r + 1) + (r + 1 + 1) * (m + 1).choose (r + 1 + 1) +
            (m + 1).choose (r + 1) := by rw [h1, h2]
        _ = (r + 1 + 1) * ((m + 1).choose (r + 1) + (m + 1).choose (r + 1 + 1)) := by ring
        _ = (r + 1 + 1) * (m + 1 + 1).choose (r + 1 + 1) := by rw [← Nat.choose_succ_succ]

private def edgeIdx {n : ℕ} (i j : Fin n) : ℕ :=
  j.1 * (j.1 - 1) / 2 + i.1

private lemma tri_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ r =>
    have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    simp [Nat.add_sub_cancel]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  have h1 : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  exact Nat.div_le_div_right h1

private lemma edgeIdx_lt {n : ℕ} (i j : Fin n) (hij : i.1 < j.1) :
    edgeIdx i j < n * (n - 1) / 2 := by
  unfold edgeIdx
  have h1 : j.1 * (j.1 - 1) / 2 + i.1 < (j.1 + 1) * j.1 / 2 := by
    rw [tri_succ]
    omega
  have h2 : (j.1 + 1) * j.1 / 2 ≤ n * (n - 1) / 2 := by
    have hj : j.1 + 1 ≤ n := j.2
    have hsub : (j.1 + 1) - 1 = j.1 := Nat.add_sub_cancel j.1 1
    simpa [hsub] using tri_mono hj
  omega

private lemma edgeIdx_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁.1 < j₁.1) (h₂ : i₂.1 < j₂.1)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold edgeIdx at heq
  have hj : j₁.1 = j₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : j₁.1 * (j₁.1 - 1) / 2 + i₁.1 < (j₁.1 + 1) * j₁.1 / 2 := by
        rw [tri_succ]; omega
      have hb : (j₁.1 + 1) * j₁.1 / 2 ≤ j₂.1 * (j₂.1 - 1) / 2 := by
        have hsub : (j₁.1 + 1) - 1 = j₁.1 := Nat.add_sub_cancel j₁.1 1
        simpa [hsub] using tri_mono (Nat.succ_le_of_lt hlt)
      omega
    · have ha : j₂.1 * (j₂.1 - 1) / 2 + i₂.1 < (j₂.1 + 1) * j₂.1 / 2 := by
        rw [tri_succ]; omega
      have hb : (j₂.1 + 1) * j₂.1 / 2 ≤ j₁.1 * (j₁.1 - 1) / 2 := by
        have hsub : (j₂.1 + 1) - 1 = j₂.1 := Nat.add_sub_cancel j₂.1 1
        simpa [hsub] using tri_mono (Nat.succ_le_of_lt hgt)
      omega
  have hi : i₁.1 = i₂.1 := by rw [hj] at heq; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

private lemma edgeIdx_surj (n e : ℕ) (he : e < n * (n - 1) / 2) :
    ∃ i j : Fin n, i.1 < j.1 ∧ edgeIdx i j = e := by
  induction n with
  | zero => simp at he
  | succ m ih =>
    have htri : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
      simpa [Nat.add_sub_cancel] using tri_succ m
    rw [htri] at he
    by_cases hlt : e < m * (m - 1) / 2
    · rcases ih hlt with ⟨i, j, hij, heq⟩
      exact ⟨i.castSucc, j.castSucc, hij, heq⟩
    · refine ⟨⟨e - m * (m - 1) / 2, by omega⟩, ⟨m, by omega⟩, ?_, ?_⟩
      · change e - m * (m - 1) / 2 < m
        omega
      · unfold edgeIdx
        change m * (m - 1) / 2 + (e - m * (m - 1) / 2) = e
        omega

private lemma getD_ofFn {m : ℕ} (x : Fin m → Bool) (e : ℕ) (he : e < m) :
    (List.ofFn x).getD e false = x ⟨e, he⟩ := by
  have hlen : e < (List.ofFn x).length := by simp [he]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]

private lemma getD_ofFn_ge {m : ℕ} (x : Fin m → Bool) (e : ℕ) (he : m ≤ e) :
    (List.ofFn x).getD e false = false := by
  have hlen : (List.ofFn x).length ≤ e := by simp [he]
  exact List.getD_eq_default _ _ hlen

private def cliqueInput {n : ℕ} (S : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun e => decide (∃ i ∈ S, ∃ j ∈ S, i.1 < j.1 ∧ edgeIdx i j = e.1)

private lemma cliqueInput_edge {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : i.1 < j.1) :
    (List.ofFn (cliqueInput S)).getD (edgeIdx i j) false = decide (i ∈ S ∧ j ∈ S) := by
  rw [getD_ofFn (cliqueInput S) (edgeIdx i j) (edgeIdx_lt i j hij)]
  unfold cliqueInput
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', hi', j', hj', hij', heq⟩
    rcases edgeIdx_inj hij' hij heq with ⟨rfl, rfl⟩
    exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, hj, hij, rfl⟩

private def colInput {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun e => decide (∃ i j : Fin n, i.1 < j.1 ∧ edgeIdx i j = e.1 ∧ f i ≠ f j)

private lemma colInput_edge {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : i.1 < j.1) :
    (List.ofFn (colInput f)).getD (edgeIdx i j) false = decide (f i ≠ f j) := by
  rw [getD_ofFn (colInput f) (edgeIdx i j) (edgeIdx_lt i j hij)]
  unfold colInput
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hij', heq, hne⟩
    rcases edgeIdx_inj hij' hij heq with ⟨rfl, rfl⟩
    exact hne
  · intro hne
    exact ⟨i, j, hij, rfl, hne⟩

private def isColorful {n c : ℕ} (f : Fin n → Fin c) (X : Finset (Fin n)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → f u ≠ f v

private lemma isColorful_mono {n c : ℕ} {f : Fin n → Fin c} {X Y : Finset (Fin n)}
    (hXY : X ⊆ Y) (hY : isColorful f Y) : isColorful f X :=
  fun u hu v hv => hY u (hXY hu) v (hXY hv)

private lemma isColorful_pair {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : i ≠ j) :
    isColorful f {i, j} ↔ f i ≠ f j := by
  constructor
  · intro h
    exact h i (by simp) j (by simp) hij
  · intro hne u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hne
    · exact hne.symm
    · exact absurd rfl huv

private def evalPos {n : ℕ} (M : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ X ∈ M, X ⊆ S

private def evalNeg {n c : ℕ} (M : Finset (Finset (Fin n))) (f : Fin n → Fin c) : Prop :=
  ∃ X ∈ M, isColorful f X

private lemma sunflower_lemma {n : ℕ} :
    ∀ (l p : ℕ) (F : Finset (Finset (Fin n))),
      2 ≤ p →
      (∀ A ∈ F, A.card ≤ l) →
      (p - 1) ^ l * l.factorial < F.card →
      ∃ (Y : Finset (Fin n)) (S : Finset (Finset (Fin n))),
        Y.card < l ∧ S ⊆ F ∧ S.card = p ∧
        (∀ A ∈ S, Y ⊆ A) ∧
        (∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y) := by
  intro l
  induction l with
  | zero =>
    intro p F _ hle hcard
    have hsub : F ⊆ {∅} := by
      intro A hA
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hle A hA)))
    have hle1 : F.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    simp at hcard
    omega
  | succ l ih =>
    intro p F hp hle hcard
    let Fne := F.erase ∅
    have hFne_sub : Fne ⊆ F := Finset.erase_subset ∅ F
    have hFne_ne : ∀ A ∈ Fne, A.Nonempty := fun A hA =>
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
    let DisjFams : Finset (Finset (Finset (Fin n))) :=
      Fne.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    have hDne : DisjFams.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Fne, ?_⟩⟩
      intro A hA; exact absurd hA (Finset.notMem_empty A)
    rcases Finset.exists_max_image DisjFams Finset.card hDne with ⟨D, hDmem, hDmax⟩
    have hDsub : D ⊆ Fne := Finset.mem_powerset.mp (Finset.mem_filter.mp hDmem).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDmem).2
    have hhit : ∀ A ∈ Fne, ∃ v ∈ D.biUnion id, v ∈ A := by
      intro A hA
      by_contra hno
      have hdisjA : ∀ B ∈ D, Disjoint A B := fun B hB =>
        Finset.disjoint_left.mpr fun v hvA hvB =>
          hno ⟨v, Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩, hvA⟩
      have hAnot : A ∉ D := by
        intro hAD
        rcases hFne_ne A hA with ⟨v, hv⟩
        exact Finset.disjoint_left.mp (hdisjA A hAD) hv hv
      have hmem_ins : insert A D ∈ DisjFams := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hDsub), ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXD <;>
        rcases Finset.mem_insert.mp hY with rfl | hYD
        · exact absurd rfl hXY
        · exact hdisjA Y hYD
        · exact (hdisjA X hXD).symm
        · exact hDdisj X hXD Y hYD hXY
      have hle_max := hDmax (insert A D) hmem_ins
      rw [Finset.card_insert_of_notMem hAnot] at hle_max
      omega
    let U : Finset (Fin n) := D.biUnion id
    have hsum_ge : Fne.card ≤ U.sum (fun v => (Fne.filter (fun A => v ∈ A)).card) := by
      have h1 : Fne.card = Fne.sum (fun _ => 1) := by simp
      rw [h1]
      have h2 : Fne.sum (fun _ => 1) ≤ Fne.sum (fun A => (U.filter (fun v => v ∈ A)).card) := by
        refine Finset.sum_le_sum fun A hA => ?_
        rcases hhit A hA with ⟨v, hvU, hvA⟩
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, hvA⟩⟩
      refine le_trans h2 (le_of_eq ?_)
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have hfrom_v : ∀ v : Fin n, (p - 1) ^ l * l.factorial < (Fne.filter (fun A => v ∈ A)).card →
        ∃ (Y : Finset (Fin n)) (S : Finset (Finset (Fin n))),
          Y.card < l + 1 ∧ S ⊆ F ∧ S.card = p ∧
          (∀ A ∈ S, Y ⊆ A) ∧
          (∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y) := by
      intro v hvcard
      let Fv := Fne.filter (fun A => v ∈ A)
      let G := Fv.image (fun A => A.erase v)
      have hinj : Set.InjOn (fun A : Finset (Fin n) => A.erase v) (Fv : Set (Finset (Fin n))) := by
        intro A hA B hB heq
        dsimp only at heq
        have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
        have hvB : v ∈ B := (Finset.mem_filter.mp hB).2
        rw [← Finset.insert_erase hvA, ← Finset.insert_erase hvB, heq]
      have hGcard : G.card = Fv.card := Finset.card_image_of_injOn hinj
      have hGgt : (p - 1) ^ l * l.factorial < G.card := by
        rw [hGcard]; exact hvcard
      have hGle : ∀ B ∈ G, B.card ≤ l := by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨A, hAFv, rfl⟩
        have hvA : v ∈ A := (Finset.mem_filter.mp hAFv).2
        have hAl : A.card ≤ l + 1 := hle A (hFne_sub (Finset.mem_filter.mp hAFv).1)
        rw [Finset.card_erase_of_mem hvA]; omega
      rcases ih p G hp hGle hGgt with ⟨Y', S', hY'lt, hS'sub, hS'card, hY'sub, hS'inter⟩
      let S := S'.image (fun B => insert v B)
      have hvnot : ∀ B ∈ S', v ∉ B := by
        intro B hB
        rcases Finset.mem_image.mp (hS'sub hB) with ⟨A, _, rfl⟩
        exact Finset.notMem_erase v A
      have hvnotY : v ∉ Y' := by
        rcases Finset.card_pos.mp (by omega : 0 < S'.card) with ⟨B, hB⟩
        exact fun hvY => hvnot B hB (hY'sub B hB hvY)
      have hSinj : Set.InjOn (fun B : Finset (Fin n) => insert v B) (S' : Set (Finset (Fin n))) := by
        intro B₁ hB₁ B₂ hB₂ heq
        dsimp only at heq
        have h1 := congrArg (fun X => X.erase v) heq
        simpa [Finset.erase_insert (hvnot B₁ hB₁), Finset.erase_insert (hvnot B₂ hB₂)] using h1
      refine ⟨insert v Y', S, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvnotY]; omega
      · intro A hA
        rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
        rcases Finset.mem_image.mp (hS'sub hB) with ⟨A₀, hA₀, hAB⟩
        rw [← hAB, Finset.insert_erase (Finset.mem_filter.mp hA₀).2]
        exact hFne_sub (Finset.mem_filter.mp hA₀).1
      · rw [Finset.card_image_of_injOn hSinj, hS'card]
      · intro A hA
        rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
        exact Finset.insert_subset_insert v (hY'sub B hB)
      · intro A₁ hA₁ A₂ hA₂ hneA
        rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
        have hneB : B₁ ≠ B₂ := fun h => hneA (by rw [h])
        rw [insert_inter_insert, hS'inter B₁ hB₁ B₂ hB₂ hneB]
    by_cases h0 : ∅ ∈ F
    · by_cases hDp : p - 1 ≤ D.card
      · rcases Finset.exists_subset_card_eq hDp with ⟨S', hS'D, hS'card⟩
        have h0not : (∅ : Finset (Fin n)) ∉ S' := fun h => (Finset.mem_erase.mp (hDsub (hS'D h))).1 rfl
        refine ⟨∅, insert ∅ S', by simp, Finset.insert_subset h0 (hS'D.trans (hDsub.trans hFne_sub)),
          by rw [Finset.card_insert_of_notMem h0not, hS'card]; omega,
          fun _ _ => Finset.empty_subset _, ?_⟩
        intro A hA B hB hAB
        rcases Finset.mem_insert.mp hA with rfl | hAS' <;>
        rcases Finset.mem_insert.mp hB with rfl | hBS'
        · exact absurd rfl hAB
        · simp
        · simp
        · exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hS'D hAS') B (hS'D hBS') hAB)
      · have hDlt : D.card ≤ p - 2 := by omega
        have hUcard : U.card ≤ (p - 2) * (l + 1) := by
          calc U.card ≤ D.sum Finset.card := Finset.card_biUnion_le
            _ ≤ D.sum (fun _ => l + 1) := Finset.sum_le_sum fun A hA => hle A (hFne_sub (hDsub hA))
            _ = D.card * (l + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (p - 2) * (l + 1) := Nat.mul_le_mul_right _ hDlt
        have hFne_card : (p - 1) ^ (l + 1) * (l + 1).factorial ≤ Fne.card := by
          have hc := Finset.card_erase_of_mem h0
          change (F.erase ∅).card ≥ _
          omega
        have hstrict : U.card * ((p - 1) ^ l * l.factorial) < (p - 1) ^ (l + 1) * (l + 1).factorial := by
          have hpos : 0 < (p - 1) ^ l * l.factorial :=
            Nat.mul_pos (pow_pos (by omega) l) (Nat.factorial_pos l)
          have hltp : (p - 2) * (l + 1) < (p - 1) * (l + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          calc U.card * ((p - 1) ^ l * l.factorial)
              ≤ ((p - 2) * (l + 1)) * ((p - 1) ^ l * l.factorial) := Nat.mul_le_mul_right _ hUcard
            _ < ((p - 1) * (l + 1)) * ((p - 1) ^ l * l.factorial) := Nat.mul_lt_mul_of_pos_right hltp hpos
            _ = ((p - 1) ^ l * (p - 1)) * ((l + 1) * l.factorial) := by ring
            _ = (p - 1) ^ (l + 1) * (l + 1).factorial := by rw [pow_succ, Nat.factorial_succ]
        have hex_v : ∃ v ∈ U, (p - 1) ^ l * l.factorial < (Fne.filter (fun A => v ∈ A)).card := by
          by_contra hall
          have hle_v : ∀ v ∈ U, (Fne.filter (fun A => v ∈ A)).card ≤ (p - 1) ^ l * l.factorial := by
            intro v hv; by_contra hgt; exact hall ⟨v, hv, by omega⟩
          have hsum_le : U.sum (fun v => (Fne.filter (fun A => v ∈ A)).card) ≤
              U.card * ((p - 1) ^ l * l.factorial) := by
            calc U.sum (fun v => (Fne.filter (fun A => v ∈ A)).card)
                ≤ U.sum (fun _ => (p - 1) ^ l * l.factorial) := Finset.sum_le_sum hle_v
              _ = U.card * ((p - 1) ^ l * l.factorial) := by rw [Finset.sum_const, smul_eq_mul]
          omega
        rcases hex_v with ⟨v, _, hvcard⟩
        exact hfrom_v v hvcard
    · have hFne_eq : Fne = F := Finset.erase_eq_of_notMem h0
      by_cases hDp : p ≤ D.card
      · rcases Finset.exists_subset_card_eq hDp with ⟨S, hSD, hScard⟩
        refine ⟨∅, S, by simp, hSD.trans (hDsub.trans hFne_sub), hScard,
          fun _ _ => Finset.empty_subset _, ?_⟩
        intro A hA B hB hAB
        exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hSD hA) B (hSD hB) hAB)
      · have hDlt : D.card ≤ p - 1 := by omega
        have hUcard : U.card ≤ (p - 1) * (l + 1) := by
          calc U.card ≤ D.sum Finset.card := Finset.card_biUnion_le
            _ ≤ D.sum (fun _ => l + 1) := Finset.sum_le_sum fun A hA => hle A (hFne_sub (hDsub hA))
            _ = D.card * (l + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (p - 1) * (l + 1) := Nat.mul_le_mul_right _ hDlt
        have hex_v : ∃ v ∈ U, (p - 1) ^ l * l.factorial < (Fne.filter (fun A => v ∈ A)).card := by
          by_contra hall
          have hle_v : ∀ v ∈ U, (Fne.filter (fun A => v ∈ A)).card ≤ (p - 1) ^ l * l.factorial := by
            intro v hv; by_contra hgt; exact hall ⟨v, hv, by omega⟩
          have hsum_le : U.sum (fun v => (Fne.filter (fun A => v ∈ A)).card) ≤
              U.card * ((p - 1) ^ l * l.factorial) := by
            calc U.sum (fun v => (Fne.filter (fun A => v ∈ A)).card)
                ≤ U.sum (fun _ => (p - 1) ^ l * l.factorial) := Finset.sum_le_sum hle_v
              _ = U.card * ((p - 1) ^ l * l.factorial) := by rw [Finset.sum_const, smul_eq_mul]
          have hbound : U.card * ((p - 1) ^ l * l.factorial) ≤
              (p - 1) ^ (l + 1) * (l + 1).factorial := by
            calc U.card * ((p - 1) ^ l * l.factorial)
                ≤ ((p - 1) * (l + 1)) * ((p - 1) ^ l * l.factorial) := Nat.mul_le_mul_right _ hUcard
              _ = ((p - 1) ^ l * (p - 1)) * ((l + 1) * l.factorial) := by ring
              _ = (p - 1) ^ (l + 1) * (l + 1).factorial := by rw [pow_succ, Nat.factorial_succ]
          rw [hFne_eq] at hsum_ge hsum_le
          omega
        rcases hex_v with ⟨v, _, hvcard⟩
        exact hfrom_v v hvcard

private def Agree {n c : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin c) : Finset (Fin n → Fin c) :=
  (Finset.univ : Finset (Fin n → Fin c)).filter (fun f => ∀ x, x ∉ S → f x = g x)

private lemma mem_agree {n c : ℕ} {S : Finset (Fin n)} {g f : Fin n → Fin c} :
    f ∈ Agree S g ↔ ∀ x, x ∉ S → f x = g x := by
  simp [Agree]

private lemma card_agree {n c : ℕ} (S : Finset (Fin n)) (g : Fin n → Fin c) :
    (Agree S g).card = c ^ S.card := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have heq : Agree (∅ : Finset (Fin n)) g = {g} := by
      ext f
      simp only [mem_agree, Finset.notMem_empty, not_false_eq_true, forall_const,
        Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h x => congrFun h x⟩
    rw [heq, Finset.card_singleton, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    let upd (col : Fin c) (f : Fin n → Fin c) : Fin n → Fin c :=
      fun x => if x = a then col else f x
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c))
        (fun col => (Agree s g).image (upd col)) := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
      rcases Finset.mem_image.mp hf₁ with ⟨f₁, _, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨f₂, _, heq⟩
      have ha_eq := congrFun heq a
      simp [upd] at ha_eq
      exact hne ha_eq.symm
    have hEq : Agree (insert a s) g =
        (Finset.univ : Finset (Fin c)).biUnion (fun col => (Agree s g).image (upd col)) := by
      ext f
      simp only [mem_agree, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨f a, fun x => if x = a then g a else f x, ?_, ?_⟩
        · intro x hx
          by_cases hxa : x = a
          · simp [hxa]
          · simp [hxa, hf x (by simp [Finset.mem_insert, hxa, hx])]
        · funext x
          by_cases hxa : x = a <;> simp [upd, hxa]
      · rintro ⟨col, f₀, hf₀, rfl⟩ x hx
        have hxa : x ≠ a := fun h => hx (h ▸ Finset.mem_insert_self a s)
        have hxs : x ∉ s := fun h => hx (Finset.mem_insert_of_mem h)
        simp [upd, hxa, hf₀ x hxs]
    rw [hEq, Finset.card_biUnion hdisj]
    have hcard_img : ∀ col : Fin c, ((Agree s g).image (upd col)).card = c ^ s.card := by
      intro col
      rw [Finset.card_image_of_injOn, ih g]
      intro f₁ hf₁ f₂ hf₂ heq
      funext x
      by_cases hxa : x = a
      · rw [hxa, mem_agree.mp hf₁ a ha, mem_agree.mp hf₂ a ha]
      · have hx := congrFun heq x
        simpa [upd, hxa] using hx
    simp_rw [hcard_img]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_agree_eq_pair {n c : ℕ} (B : Finset (Fin n)) (g : Fin n → Fin c)
    (u w : Fin n) (hw : w ∈ B) (huw : u ≠ w) :
    ((Agree B g).filter (fun f => f u = f w)).card ≤ c ^ (B.card - 1) := by
  let proj : (Fin n → Fin c) → (Fin n → Fin c) := fun f x => if x = w then g w else f x
  have hmaps : ∀ f ∈ (Agree B g).filter (fun f => f u = f w), proj f ∈ Agree (B.erase w) g := by
    intro f hf
    have hfA := mem_agree.mp (Finset.mem_filter.mp hf).1
    refine mem_agree.mpr fun x hx => ?_
    by_cases hxw : x = w
    · simp [proj, hxw]
    · have hxB : x ∉ B := fun h => hx (Finset.mem_erase.mpr ⟨hxw, h⟩)
      simp [proj, hxw, hfA x hxB]
  have hinj : Set.InjOn proj (((Agree B g).filter (fun f => f u = f w)) : Set (Fin n → Fin c)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have heq₁ : f₁ u = f₁ w := (Finset.mem_filter.mp hf₁).2
    have heq₂ : f₂ u = f₂ w := (Finset.mem_filter.mp hf₂).2
    have hother : ∀ x, x ≠ w → f₁ x = f₂ x := by
      intro x hxw
      have hx := congrFun heq x
      simpa [proj, hxw] using hx
    funext x
    by_cases hxw : x = w
    · subst hxw
      rw [← heq₁, ← heq₂]
      exact hother u huw
    · exact hother x hxw
  calc ((Agree B g).filter (fun f => f u = f w)).card
      ≤ (Agree (B.erase w) g).card := Finset.card_le_card_of_injOn proj hmaps hinj
    _ = c ^ (B.erase w).card := card_agree (B.erase w) g
    _ = c ^ (B.card - 1) := by rw [Finset.card_erase_of_mem hw]

private lemma single_petal_bad {n c l : ℕ} (hc : 0 < c) (hlc : l * (l - 1) ≤ c)
    (Y B : Finset (Fin n)) (hdisj : Disjoint Y B) (hcard : (Y ∪ B).card ≤ l)
    (g : Fin n → Fin c) (hgY : isColorful g Y) :
    2 * ((Agree B g).filter (fun f => ¬ isColorful f (Y ∪ B))).card ≤ c ^ B.card := by
  by_cases hBe : B = ∅
  · subst hBe
    have hfilt : (Agree (∅ : Finset (Fin n)) g).filter (fun f => ¬ isColorful f (Y ∪ ∅)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
      have hfA := mem_agree.mp (Finset.mem_filter.mp hf).1
      have hbad := (Finset.mem_filter.mp hf).2
      apply hbad
      rw [Finset.union_empty]
      intro u hu v hv huv
      rw [hfA u (Finset.notMem_empty u), hfA v (Finset.notMem_empty v)]
      exact hgY u hu v hv huv
    rw [hfilt, Finset.card_empty]
    simp
  · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBe)
    let A := Y ∪ B
    let Pairs := (A ×ˢ A).filter (fun p => p.1.1 < p.2.1)
    have hPcard : 2 * Pairs.card ≤ l * (l - 1) := by
      let Pairs2 := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
      let PairsGt := (A ×ˢ A).filter (fun p => p.2.1 < p.1.1)
      have hdisjP : Disjoint Pairs PairsGt := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      have hunion : Pairs ∪ PairsGt = Pairs2 := by
        ext ⟨u, v⟩
        simp only [Pairs, PairsGt, Pairs2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨huv, hlt⟩ | ⟨huv, hgt⟩)
          · exact ⟨huv, fun h => by rw [h] at hlt; omega⟩
          · exact ⟨huv, fun h => by rw [h] at hgt; omega⟩
        · rintro ⟨huv, hne⟩
          have hne' : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact Or.inl ⟨huv, hlt⟩
          · exact Or.inr ⟨huv, hgt⟩
      have hswap : PairsGt.card = Pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [PairsGt, Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨u, v⟩ hp
          simp only [PairsGt, Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(v, u), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have hP2card : Pairs2.card = A.card * (A.card - 1) := by
        have hdiag : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun x => (x, x)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        have hdisj_d : Disjoint ((A ×ˢ A).filter (fun p => p.1 = p.2)) Pairs2 := by
          refine Finset.disjoint_left.mpr fun p h1 h2 =>
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion_d : (A ×ˢ A).filter (fun p => p.1 = p.2) ∪ Pairs2 = A ×ˢ A := by
          ext p; simp only [Pairs2, Finset.mem_union, Finset.mem_filter]; tauto
        have hsplit : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card + Pairs2.card = (A ×ˢ A).card := by
          rw [← Finset.card_union_of_disjoint hdisj_d, hunion_d]
        have hdiag_c : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
          rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have hprod_c : (A ×ˢ A).card = A.card * A.card := Finset.card_product A A
        have hsub : A.card * A.card = A.card + A.card * (A.card - 1) := by
          cases hAc : A.card with
          | zero => simp
          | succ r => simp [Nat.mul_succ, Nat.add_comm]
        omega
      have h2eq : 2 * Pairs.card = A.card * (A.card - 1) := by
        have hu := Finset.card_union_of_disjoint hdisjP
        rw [hunion, hswap, hP2card] at hu
        omega
      rw [h2eq]
      exact Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)
    let Bad := (Agree B g).filter (fun f => ¬ isColorful f A)
    have hcover : Bad ⊆ Pairs.biUnion (fun p => (Agree B g).filter (fun f => f p.1 = f p.2)) := by
      intro f hf
      have hfA := (Finset.mem_filter.mp hf).1
      have hnot := (Finset.mem_filter.mp hf).2
      unfold isColorful at hnot
      push_neg at hnot
      rcases hnot with ⟨u, huA, v, hvA, huv, heqf⟩
      have hne_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt⟩,
          Finset.mem_filter.mpr ⟨hfA, heqf⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(v, u),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt⟩,
          Finset.mem_filter.mpr ⟨hfA, heqf.symm⟩⟩
    have hpair_le : ∀ p ∈ Pairs, ((Agree B g).filter (fun f => f p.1 = f p.2)).card ≤ c ^ (B.card - 1) := by
      intro ⟨u, v⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have huA : u ∈ Y ∪ B := (Finset.mem_product.mp hp'.1).1
      have hvA : v ∈ Y ∪ B := (Finset.mem_product.mp hp'.1).2
      have huv : u ≠ v := fun h => by rw [h] at hp'; exact lt_irrefl _ hp'.2
      by_cases hvB : v ∈ B
      · exact card_agree_eq_pair B g u v hvB huv
      · by_cases huB : u ∈ B
        · have hsym : (Agree B g).filter (fun f => f u = f v) =
              (Agree B g).filter (fun f => f v = f u) := by
            ext f; simp [eq_comm]
          rw [hsym]
          exact card_agree_eq_pair B g v u huB huv.symm
        · have huY : u ∈ Y := (Finset.mem_union.mp huA).resolve_right huB
          have hvY : v ∈ Y := (Finset.mem_union.mp hvA).resolve_right hvB
          have hempty : (Agree B g).filter (fun f => f u = f v) = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
            have hfA := mem_agree.mp (Finset.mem_filter.mp hf).1
            have heqf : f u = f v := (Finset.mem_filter.mp hf).2
            rw [hfA u huB, hfA v hvB] at heqf
            exact hgY u huY v hvY huv heqf
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
    have hBad_le : Bad.card ≤ Pairs.card * c ^ (B.card - 1) := by
      calc Bad.card
          ≤ (Pairs.biUnion (fun p => (Agree B g).filter (fun f => f p.1 = f p.2))).card :=
            Finset.card_le_card hcover
        _ ≤ Pairs.sum (fun p => ((Agree B g).filter (fun f => f p.1 = f p.2)).card) :=
            Finset.card_biUnion_le
        _ ≤ Pairs.sum (fun _ => c ^ (B.card - 1)) := Finset.sum_le_sum hpair_le
        _ = Pairs.card * c ^ (B.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hpow : c * c ^ (B.card - 1) = c ^ B.card := by
      cases hBc : B.card with
      | zero => omega
      | succ r => rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    calc 2 * Bad.card
        ≤ 2 * (Pairs.card * c ^ (B.card - 1)) := Nat.mul_le_mul_left 2 hBad_le
      _ = (2 * Pairs.card) * c ^ (B.card - 1) := by ring
      _ ≤ (l * (l - 1)) * c ^ (B.card - 1) := Nat.mul_le_mul_right _ hPcard
      _ ≤ c * c ^ (B.card - 1) := Nat.mul_le_mul_right _ hlc
      _ = c ^ B.card := hpow

private lemma petals_bad_count {n c l : ℕ} (hc : 0 < c) (hlc : l * (l - 1) ≤ c)
    (Y : Finset (Fin n)) (P : Finset (Finset (Fin n)))
    (hdisjY : ∀ B ∈ P, Disjoint Y B)
    (hdisjP : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hcardP : ∀ B ∈ P, (Y ∪ B).card ≤ l) :
    ∀ g : Fin n → Fin c, isColorful g Y →
      2 ^ P.card * ((Agree (P.biUnion id) g).filter (fun f => ∀ B ∈ P, ¬ isColorful f (Y ∪ B))).card ≤
      c ^ (P.biUnion id).card := by
  induction P using Finset.induction_on with
  | empty =>
    intro g _
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.biUnion_empty]
    have hle : ((Agree (∅ : Finset (Fin n)) g).filter (fun f => ∀ B ∈ (∅ : Finset (Finset (Fin n))),
        ¬ isColorful f (Y ∪ B))).card ≤ (Agree (∅ : Finset (Fin n)) g).card :=
      Finset.card_filter_le _ _
    rw [card_agree, Finset.card_empty, pow_zero] at hle
    exact hle
  | insert B P' hBnot ih =>
    intro g hgY
    have hdisjY' : ∀ B' ∈ P', Disjoint Y B' := fun B' hB' => hdisjY B' (Finset.mem_insert_of_mem hB')
    have hdisjP' : ∀ B₁ ∈ P', ∀ B₂ ∈ P', B₁ ≠ B₂ → Disjoint B₁ B₂ :=
      fun B₁ h₁ B₂ h₂ => hdisjP B₁ (Finset.mem_insert_of_mem h₁) B₂ (Finset.mem_insert_of_mem h₂)
    have hcardP' : ∀ B' ∈ P', (Y ∪ B').card ≤ l := fun B' hB' => hcardP B' (Finset.mem_insert_of_mem hB')
    let S' := P'.biUnion id
    have hdisjBS' : Disjoint B S' := by
      refine Finset.disjoint_left.mpr fun x hxB hxS' => ?_
      rcases Finset.mem_biUnion.mp hxS' with ⟨B', hB', hxB'⟩
      have hne : B ≠ B' := fun h => hBnot (h ▸ hB')
      exact Finset.disjoint_left.mp (hdisjP B (Finset.mem_insert_self B P')
        B' (Finset.mem_insert_of_mem hB') hne) hxB hxB'
    have hSunion : (insert B P').biUnion id = B ∪ S' := by
      rw [Finset.biUnion_insert]; rfl
    have hScard : ((insert B P').biUnion id).card = B.card + S'.card := by
      rw [hSunion, Finset.card_union_of_disjoint hdisjBS']
    let BadB := (Agree B g).filter (fun f₁ => ¬ isColorful f₁ (Y ∪ B))
    let BadAll := (Agree (B ∪ S') g).filter (fun f => ∀ B' ∈ insert B P', ¬ isColorful f (Y ∪ B'))
    have hpart : BadAll ⊆ BadB.biUnion (fun f₁ =>
        (Agree S' f₁).filter (fun f => ∀ B' ∈ P', ¬ isColorful f (Y ∪ B'))) := by
      intro f hf
      have hfA := mem_agree.mp (Finset.mem_filter.mp hf).1
      have hfBad := (Finset.mem_filter.mp hf).2
      let f₁ : Fin n → Fin c := fun x => if x ∈ S' then g x else f x
      refine Finset.mem_biUnion.mpr ⟨f₁, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_agree.mpr fun x hxB => ?_, ?_⟩
        · by_cases hxS' : x ∈ S'
          · simp [f₁, hxS']
          · simp [f₁, hxS', hfA x (by simp [Finset.mem_union, hxB, hxS'])]
        · intro hcol
          apply hfBad B (Finset.mem_insert_self B P')
          intro u hu v hv huv
          have huS' : u ∉ S' := by
            rcases Finset.mem_union.mp hu with huY | huB
            · intro huS
              rcases Finset.mem_biUnion.mp huS with ⟨B', hB', huB'⟩
              exact Finset.disjoint_left.mp (hdisjY' B' hB') huY huB'
            · exact Finset.disjoint_left.mp hdisjBS' huB
          have hvS' : v ∉ S' := by
            rcases Finset.mem_union.mp hv with hvY | hvB
            · intro hvS
              rcases Finset.mem_biUnion.mp hvS with ⟨B', hB', hvB'⟩
              exact Finset.disjoint_left.mp (hdisjY' B' hB') hvY hvB'
            · exact Finset.disjoint_left.mp hdisjBS' hvB
          have h1 := hcol u hu v hv huv
          simpa [f₁, huS', hvS'] using h1
      · refine Finset.mem_filter.mpr ⟨mem_agree.mpr fun x hxS' => ?_, ?_⟩
        · simp [f₁, hxS']
        · intro B' hB'
          exact hfBad B' (Finset.mem_insert_of_mem hB')
    have hBadAll_le : 2 ^ P'.card * BadAll.card ≤ BadB.card * c ^ S'.card := by
      calc 2 ^ P'.card * BadAll.card
          ≤ 2 ^ P'.card * (BadB.biUnion (fun f₁ =>
              (Agree S' f₁).filter (fun f => ∀ B' ∈ P', ¬ isColorful f (Y ∪ B')))).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hpart)
        _ ≤ 2 ^ P'.card * BadB.sum (fun f₁ =>
              ((Agree S' f₁).filter (fun f => ∀ B' ∈ P', ¬ isColorful f (Y ∪ B'))).card) :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = BadB.sum (fun f₁ =>
              2 ^ P'.card * ((Agree S' f₁).filter (fun f => ∀ B' ∈ P', ¬ isColorful f (Y ∪ B'))).card) :=
            Finset.mul_sum _ _ _
        _ ≤ BadB.sum (fun _ => c ^ S'.card) := by
            refine Finset.sum_le_sum fun f₁ hf₁ => ?_
            have hf₁A := mem_agree.mp (Finset.mem_filter.mp hf₁).1
            have hf₁Y : isColorful f₁ Y := by
              intro u hu v hv huv
              have huB : u ∉ B := Finset.disjoint_left.mp (hdisjY B (Finset.mem_insert_self B P')) hu
              have hvB : v ∉ B := Finset.disjoint_left.mp (hdisjY B (Finset.mem_insert_self B P')) hv
              rw [hf₁A u huB, hf₁A v hvB]
              exact hgY u hu v hv huv
            exact ih hdisjY' hdisjP' hcardP' f₁ hf₁Y
        _ = BadB.card * c ^ S'.card := by rw [Finset.sum_const, smul_eq_mul]
    have hBadB : 2 * BadB.card ≤ c ^ B.card :=
      single_petal_bad hc hlc Y B (hdisjY B (Finset.mem_insert_self B P'))
        (hcardP B (Finset.mem_insert_self B P')) g hgY
    rw [Finset.card_insert_of_notMem hBnot, pow_succ, hScard, pow_add, hSunion]
    calc 2 ^ P'.card * 2 * BadAll.card
        = 2 * (2 ^ P'.card * BadAll.card) := by ring
      _ ≤ 2 * (BadB.card * c ^ S'.card) := Nat.mul_le_mul_left 2 hBadAll_le
      _ = (2 * BadB.card) * c ^ S'.card := by ring
      _ ≤ c ^ B.card * c ^ S'.card := Nat.mul_le_mul_right _ hBadB

private lemma sunflower_fp_bound {n c l p : ℕ} (hc : 0 < c) (hlc : l * (l - 1) ≤ c)
    (Y : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hScard : S.card = p)
    (hYsub : ∀ A ∈ S, Y ⊆ A)
    (hSinter : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y)
    (hSlen : ∀ A ∈ S, A.card ≤ l) :
    2 ^ p * ((Finset.univ : Finset (Fin n → Fin c)).filter
      (fun f => isColorful f Y ∧ ∀ A ∈ S, ¬ isColorful f A)).card ≤ c ^ n := by
  let P := S.image (fun A => A \ Y)
  have hPinj : Set.InjOn (fun A : Finset (Fin n) => A \ Y) (S : Set (Finset (Fin n))) := by
    intro A hA B hB heq
    dsimp only at heq
    have h1 := Finset.sdiff_union_of_subset (hYsub A hA)
    have h2 := Finset.sdiff_union_of_subset (hYsub B hB)
    rw [← h1, ← h2, heq]
  have hPcard : P.card = p := by rw [Finset.card_image_of_injOn hPinj, hScard]
  have hdisjY : ∀ B ∈ P, Disjoint Y B := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
    exact Finset.disjoint_sdiff
  have hdisjP : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, hA₂, rfl⟩
    have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hxA₁ := (Finset.mem_sdiff.mp hx₁).1
    have hxnotY := (Finset.mem_sdiff.mp hx₁).2
    have hxA₂ := (Finset.mem_sdiff.mp hx₂).1
    have hxinter : x ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hxA₁, hxA₂⟩
    rw [hSinter A₁ hA₁ A₂ hA₂ hneA] at hxinter
    exact hxnotY hxinter
  have hcardP : ∀ B ∈ P, (Y ∪ B).card ≤ l := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    rw [Finset.union_sdiff_of_subset (hYsub A hA)]
    exact hSlen A hA
  let T := P.biUnion id
  let c0 : Fin c := ⟨0, hc⟩
  let canon : (Fin n → Fin c) → (Fin n → Fin c) := fun f x => if x ∈ T then c0 else f x
  let Reps := (Finset.univ : Finset (Fin n → Fin c)).image canon
  have hReps_card : Reps.card ≤ c ^ (n - T.card) := by
    have hsub : Reps ⊆ Agree (Finset.univ \ T) (fun _ => c0) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, _, rfl⟩
      refine mem_agree.mpr fun x hx => ?_
      have hxT : x ∈ T := by
        by_contra hnot
        exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
      simp [canon, hxT]
    have hcard_sdiff : (Finset.univ \ T).card = n - T.card := by
      rw [card_sdiff_eq (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    calc Reps.card
        ≤ (Agree (Finset.univ \ T) (fun _ => c0)).card := Finset.card_le_card hsub
      _ = c ^ (Finset.univ \ T).card := card_agree _ _
      _ = c ^ (n - T.card) := by rw [hcard_sdiff]
  let Target := (Finset.univ : Finset (Fin n → Fin c)).filter
    (fun f => isColorful f Y ∧ ∀ A ∈ S, ¬ isColorful f A)
  have hTdisjY : Disjoint Y T := by
    refine Finset.disjoint_left.mpr fun x hxY hxT => ?_
    rcases Finset.mem_biUnion.mp hxT with ⟨B, hB, hxB⟩
    exact Finset.disjoint_left.mp (hdisjY B hB) hxY hxB
  have hcover : Target ⊆ (Reps.filter (fun g => isColorful g Y)).biUnion (fun g =>
      (Agree T g).filter (fun f => ∀ B ∈ P, ¬ isColorful f (Y ∪ B))) := by
    intro f hf
    have hfY : isColorful f Y := (Finset.mem_filter.mp hf).2.1
    have hfS : ∀ A ∈ S, ¬ isColorful f A := (Finset.mem_filter.mp hf).2.2
    refine Finset.mem_biUnion.mpr ⟨canon f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩, ?_⟩
      intro u hu v hv huv
      have huT : u ∉ T := Finset.disjoint_left.mp hTdisjY hu
      have hvT : v ∉ T := Finset.disjoint_left.mp hTdisjY hv
      simp [canon, huT, hvT, hfY u hu v hv huv]
    · refine Finset.mem_filter.mpr ⟨mem_agree.mpr fun x hxT => ?_, ?_⟩
      · simp [canon, hxT]
      · intro B hB
        rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
        rw [Finset.union_sdiff_of_subset (hYsub A hA)]
        exact hfS A hA
  have hTle : T.card ≤ n := by
    calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ T)
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  calc 2 ^ p * Target.card
      = 2 ^ P.card * Target.card := by rw [hPcard]
    _ ≤ 2 ^ P.card * ((Reps.filter (fun g => isColorful g Y)).biUnion (fun g =>
          (Agree T g).filter (fun f => ∀ B ∈ P, ¬ isColorful f (Y ∪ B)))).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ 2 ^ P.card * (Reps.filter (fun g => isColorful g Y)).sum (fun g =>
          ((Agree T g).filter (fun f => ∀ B ∈ P, ¬ isColorful f (Y ∪ B))).card) :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = (Reps.filter (fun g => isColorful g Y)).sum (fun g =>
          2 ^ P.card * ((Agree T g).filter (fun f => ∀ B ∈ P, ¬ isColorful f (Y ∪ B))).card) :=
        Finset.mul_sum _ _ _
    _ ≤ (Reps.filter (fun g => isColorful g Y)).sum (fun _ => c ^ T.card) :=
        Finset.sum_le_sum fun g hg =>
          petals_bad_count hc hlc Y P hdisjY hdisjP hcardP g (Finset.mem_filter.mp hg).2
    _ = (Reps.filter (fun g => isColorful g Y)).card * c ^ T.card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Reps.card * c ^ T.card := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ ≤ c ^ (n - T.card) * c ^ T.card := Nat.mul_le_mul_right _ hReps_card
    _ = c ^ n := by rw [← pow_add, Nat.sub_add_cancel hTle]

private lemma nonempty_accept_lb {n c l : ℕ} (hc : 0 < c) (hlc : l * (l - 1) ≤ c)
    (X : Finset (Fin n)) (hXl : X.card ≤ l) :
    c ^ n ≤ 2 * ((Finset.univ : Finset (Fin n → Fin c)).filter (fun f => isColorful f X)).card := by
  let c0 : Fin c := ⟨0, hc⟩
  have h1 := single_petal_bad hc hlc ∅ X (Finset.disjoint_empty_left X) (by simpa using hXl)
    (fun _ => c0) (fun _ h => absurd h (Finset.notMem_empty _))
  have h2 := sunflower_fp_bound (n := n) (c := c) (l := l) (p := 1) hc hlc ∅ {X}
    (by simp) (fun _ _ => Finset.empty_subset _)
    (fun A hA B hB hne => by simp at hA hB; exact absurd (hA.trans hB.symm) hne)
    (fun A hA => by simp at hA; simpa [hA] using hXl)
  have hbad_eq : ((Finset.univ : Finset (Fin n → Fin c)).filter
      (fun f => isColorful f (∅ : Finset (Fin n)) ∧ ∀ A ∈ ({X} : Finset (Finset (Fin n))), ¬ isColorful f A)).card =
      ((Finset.univ : Finset (Fin n → Fin c)).filter (fun f => ¬ isColorful f X)).card := by
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
    exact ⟨fun h => h.2, fun h => ⟨fun _ h0 => absurd h0 (Finset.notMem_empty _), h⟩⟩
  rw [pow_one, hbad_eq] at h2
  have hsplit := filter_card_split (Finset.univ : Finset (Fin n → Fin c)) (fun f => isColorful f X)
  have htot : (Finset.univ : Finset (Fin n → Fin c)).card = c ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma exists_pluck {n c l p : ℕ} (hc : 0 < c) (hlc : l * (l - 1) ≤ c) (hp : 2 ≤ p)
    (F : Finset (Finset (Fin n))) (hFl : ∀ A ∈ F, A.card ≤ l) :
    ∃ F' : Finset (Finset (Fin n)),
      (∀ A ∈ F', A.card ≤ l) ∧
      F'.card ≤ (p - 1) ^ l * l.factorial ∧
      (∀ S : Finset (Fin n), evalPos F S → evalPos F' S) ∧
      2 ^ p * ((Finset.univ : Finset (Fin n → Fin c)).filter
        (fun f => evalNeg F' f ∧ ¬ evalNeg F f)).card ≤ F.card * c ^ n := by
  let m := (p - 1) ^ l * l.factorial
  suffices h : ∀ N : ℕ, ∀ F : Finset (Finset (Fin n)),
      F.card ≤ N → (∀ A ∈ F, A.card ≤ l) →
      ∃ F' : Finset (Finset (Fin n)),
        (∀ A ∈ F', A.card ≤ l) ∧
        F'.card ≤ m ∧
        (∀ S : Finset (Fin n), evalPos F S → evalPos F' S) ∧
        2 ^ p * ((Finset.univ : Finset (Fin n → Fin c)).filter
          (fun f => evalNeg F' f ∧ ¬ evalNeg F f)).card ≤ F.card * c ^ n by
    exact h F.card F le_rfl hFl
  intro N
  induction N with
  | zero =>
    intro F hFN hFl'
    have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hFN)
    refine ⟨F, hFl', by rw [hFe]; simp, fun _ h => h, ?_⟩
    have hf0 : ((Finset.univ : Finset (Fin n → Fin c)).filter
        (fun f => evalNeg F f ∧ ¬ evalNeg F f)) = ∅ := by
      ext f; simp
    rw [hf0, Finset.card_empty]; simp
  | succ N ih =>
    intro F hFN hFl'
    by_cases hFm : F.card ≤ m
    · refine ⟨F, hFl', hFm, fun _ h => h, ?_⟩
      have hf0 : ((Finset.univ : Finset (Fin n → Fin c)).filter
          (fun f => evalNeg F f ∧ ¬ evalNeg F f)) = ∅ := by
        ext f; simp
      rw [hf0, Finset.card_empty]; simp
    · by_cases h0 : ∅ ∈ F
      · have hm1 : 1 ≤ m := Nat.mul_pos (pow_pos (by omega) l) (Nat.factorial_pos l)
        refine ⟨{∅}, ?_, by simpa using hm1, ?_, ?_⟩
        · intro A hA; simp at hA; subst hA; simp
        · intro S _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
        · have hf0 : ((Finset.univ : Finset (Fin n → Fin c)).filter
              (fun f => evalNeg ({∅} : Finset (Finset (Fin n))) f ∧ ¬ evalNeg F f)) = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
            exact (Finset.mem_filter.mp hf).2.2 ⟨∅, h0, fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [hf0, Finset.card_empty]; simp
      · have hgt : m < F.card := by omega
        rcases sunflower_lemma l p F hp hFl' hgt with
          ⟨Y, S, hYlt, hSsub, hScard, hYsub, hSinter⟩
        let F₁ := insert Y (F \ S)
        have hF₁card : F₁.card + 1 ≤ F.card := by
          have hsdiff : (F \ S).card = F.card - S.card := card_sdiff_eq hSsub
          have hins : F₁.card ≤ (F \ S).card + 1 := Finset.card_insert_le Y (F \ S)
          have hSle : S.card ≤ F.card := Finset.card_le_card hSsub
          omega
        have hF₁N : F₁.card ≤ N := by omega
        have hF₁l : ∀ A ∈ F₁, A.card ≤ l := by
          intro A hA
          rcases Finset.mem_insert.mp hA with rfl | hAdiff
          · omega
          · exact hFl' A (Finset.mem_sdiff.mp hAdiff).1
        rcases ih F₁ hF₁N hF₁l with ⟨F', hF'l, hF'm, hF'pos, hF'fp⟩
        refine ⟨F', hF'l, hF'm, ?_, ?_⟩
        · intro Q hQ
          apply hF'pos
          rcases hQ with ⟨A, hAF, hAQ⟩
          by_cases hAS : A ∈ S
          · exact ⟨Y, Finset.mem_insert_self Y (F \ S), (hYsub A hAS).trans hAQ⟩
          · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAF, hAS⟩), hAQ⟩
        · let E1 := (Finset.univ : Finset (Fin n → Fin c)).filter
            (fun f => evalNeg F' f ∧ ¬ evalNeg F₁ f)
          let E2 := (Finset.univ : Finset (Fin n → Fin c)).filter
            (fun f => isColorful f Y ∧ ∀ A ∈ S, ¬ isColorful f A)
          have hsubE : (Finset.univ : Finset (Fin n → Fin c)).filter
              (fun f => evalNeg F' f ∧ ¬ evalNeg F f) ⊆ E1 ∪ E2 := by
            intro f hf
            have h1 : evalNeg F' f := (Finset.mem_filter.mp hf).2.1
            have h2 : ¬ evalNeg F f := (Finset.mem_filter.mp hf).2.2
            by_cases hF₁f : evalNeg F₁ f
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, ?_⟩)
              · rcases hF₁f with ⟨A, hAF₁, hcolA⟩
                rcases Finset.mem_insert.mp hAF₁ with rfl | hAdiff
                · exact hcolA
                · exact absurd ⟨A, (Finset.mem_sdiff.mp hAdiff).1, hcolA⟩ h2
              · intro A hAS hcolA
                exact h2 ⟨A, hSsub hAS, hcolA⟩
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h1, hF₁f⟩)
          have hE2 := sunflower_fp_bound hc hlc Y S hScard hYsub hSinter (fun A hA => hFl' A (hSsub hA))
          calc 2 ^ p * ((Finset.univ : Finset (Fin n → Fin c)).filter
                (fun f => evalNeg F' f ∧ ¬ evalNeg F f)).card
              ≤ 2 ^ p * (E1 ∪ E2).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsubE)
            _ ≤ 2 ^ p * (E1.card + E2.card) := Nat.mul_le_mul_left _ (Finset.card_union_le E1 E2)
            _ = 2 ^ p * E1.card + 2 ^ p * E2.card := by ring
            _ ≤ F₁.card * c ^ n + c ^ n := Nat.add_le_add hF'fp hE2
            _ = (F₁.card + 1) * c ^ n := by ring
            _ ≤ F.card * c ^ n := Nat.mul_le_mul_right _ hF₁card

private lemma card_superset_choose {n k r : ℕ} (Z : Finset (Fin n)) (hZr : Z.card = r) (hrk : r ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => Z ⊆ S)).card ≤
    (n - r).choose (k - r) := by
  let T := (Finset.univ \ Z).powersetCard (k - r)
  have hTcard : T.card = (n - r).choose (k - r) := by
    rw [Finset.card_powersetCard, card_sdiff_eq (Finset.subset_univ Z),
      Finset.card_univ, Fintype.card_fin, hZr]
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn (fun S => S \ Z) ?_ ?_
  · intro S hS
    have hSk := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hZS : Z ⊆ S := (Finset.mem_filter.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_eq hZS, hSk.2, hZr]
  · intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have h1 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2
    have h2 := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2
    rw [← h1, ← h2, heq]

private lemma choose_ratio_le (n k : ℕ) :
    ∀ r : ℕ, r ≤ k → k ≤ n →
      n ^ r * (n - r).choose (k - r) ≤ k ^ r * n.choose k := by
  intro r
  induction r with
  | zero =>
    intro _ _
    simp
  | succ r ih =>
    intro hrk hkn
    have hih := ih (by omega) hkn
    have hstep_eq : (n - r) * (n - (r + 1)).choose (k - (r + 1)) =
        (k - r) * (n - r).choose (k - r) := by
      have hn1 : n - r = (n - (r + 1)) + 1 := by omega
      have hk1 : k - r = (k - (r + 1)) + 1 := by omega
      have h := succ_mul_choose (n - (r + 1)) (k - (r + 1))
      rw [← hn1, ← hk1] at h
      exact h
    have hnk : n * (k - r) ≤ k * (n - r) := by
      have h1 : n * (k - r) + n * r = n * k := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : k * (n - r) + k * r = k * n := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h3 : k * r ≤ n * r := Nat.mul_le_mul_right r hkn
      have h4 : n * k = k * n := Nat.mul_comm n k
      omega
    have hstep : n * (n - (r + 1)).choose (k - (r + 1)) ≤ k * (n - r).choose (k - r) := by
      have hpos : 0 < k - r := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc n * (n - (r + 1)).choose (k - (r + 1)) * (k - r)
          = (n * (k - r)) * (n - (r + 1)).choose (k - (r + 1)) := by ring
        _ ≤ (k * (n - r)) * (n - (r + 1)).choose (k - (r + 1)) := Nat.mul_le_mul_right _ hnk
        _ = k * ((n - r) * (n - (r + 1)).choose (k - (r + 1))) := by ring
        _ = k * ((k - r) * (n - r).choose (k - r)) := by rw [hstep_eq]
        _ = k * (n - r).choose (k - r) * (k - r) := by ring
    rw [pow_succ, pow_succ]
    calc n ^ r * n * (n - (r + 1)).choose (k - (r + 1))
        = n ^ r * (n * (n - (r + 1)).choose (k - (r + 1))) := by ring
      _ ≤ n ^ r * (k * (n - r).choose (k - r)) := Nat.mul_le_mul_left _ hstep
      _ = k * (n ^ r * (n - r).choose (k - r)) := by ring
      _ ≤ k * (k ^ r * n.choose k) := Nat.mul_le_mul_left _ hih
      _ = k ^ r * k * n.choose k := by ring

private def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [evalGates]
  | append_singleton gs g ih =>
    simp only [evalGates, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    change (evalGates gs x).length + 1 = x.length + (gs.length + 1)
    omega

private lemma evalGates_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    evalGates (gs ++ [g]) x =
      evalGates gs x ++ [g.op.eval (g.inputs.map fun i => (evalGates gs x).getD i false)] := by
  simp [evalGates, List.foldl_append]

private lemma getD_append_singleton (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i < w.length then w.getD i false else if i = w.length then b else false := by
  by_cases hlt : i < w.length
  · rw [if_pos hlt]
    have h1 : i < (w ++ [b]).length := by simp; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
  · rw [if_neg hlt]
    by_cases heq : i = w.length
    · subst heq
      rw [if_pos rfl]
      have h1 : w.length < (w ++ [b]).length := by simp
      rw [List.getD_eq_getElem _ _ h1, List.getElem_append_right le_rfl]
      simp
    · rw [if_neg heq]
      have hge : (w ++ [b]).length ≤ i := by simp; omega
      exact List.getD_eq_default _ _ hge

private lemma approx_gates {n c k l p : ℕ}
    (hl : 2 ≤ l) (hc : 0 < c) (hlc : l * (l - 1) ≤ c) (hlk : l + 1 ≤ k) (hp : 2 ≤ p)
    (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let m := (p - 1) ^ l * l.factorial
    ∃ (A : ℕ → Finset (Finset (Fin n)))
      (ErrPos : Finset (Finset (Fin n)))
      (ErrNeg : Finset (Fin n → Fin c)),
      (∀ w, ∀ X ∈ A w, X.card ≤ l) ∧
      (∀ w, (A w).card ≤ m) ∧
      ErrPos.card ≤ gs.length * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) ∧
      2 ^ p * ErrNeg.card ≤ gs.length * m ^ 2 * c ^ n ∧
      (∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, S ∉ ErrPos →
        ∀ w, (evalGates gs (List.ofFn (cliqueInput S))).getD w false = true → evalPos (A w) S) ∧
      (∀ f : Fin n → Fin c, f ∉ ErrNeg →
        ∀ w, evalNeg (A w) f → (evalGates gs (List.ofFn (colInput f))).getD w false = true) := by
  intro m
  have hm2 : 2 ≤ m := by
    have h1 : 1 ≤ (p - 1) ^ l := Nat.one_le_pow l (p - 1) (by omega)
    have h2 : 2 ≤ l.factorial := by
      have : Nat.factorial 2 ≤ l.factorial := Nat.factorial_le hl
      simpa using this
    exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
  have hm_sq : 2 * m ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right m hm2
  induction gs using List.reverseRecOn with
  | nil =>
    let A0 : ℕ → Finset (Finset (Fin n)) := fun w =>
      if h : w < n * (n - 1) / 2 then
        let pair := Classical.choose (edgeIdx_surj n w h)
        let j := Classical.choose (Classical.choose_spec (edgeIdx_surj n w h))
        {{pair, j}}
      else ∅
    refine ⟨A0, ∅, ∅, ?_, ?_, by simp, by simp, ?_, ?_⟩
    · intro w X hX
      dsimp only [A0] at hX
      split_ifs at hX with hw
      · simp only [Finset.mem_singleton] at hX
        subst hX
        exact le_trans (Finset.card_le_two) hl
      · exact absurd hX (Finset.notMem_empty X)
    · intro w
      dsimp only [A0]
      split_ifs with hw
      · rw [Finset.card_singleton]; omega
      · simp
    · intro S _ _ w hw
      simp only [evalGates, List.foldl_nil] at hw
      by_cases hlt : w < n * (n - 1) / 2
      · let i := Classical.choose (edgeIdx_surj n w hlt)
        let hspec1 := Classical.choose_spec (edgeIdx_surj n w hlt)
        let j := Classical.choose hspec1
        let hspec2 := Classical.choose_spec hspec1
        have hij : i.1 < j.1 := hspec2.1
        have heq : edgeIdx i j = w := hspec2.2
        rw [← heq, cliqueInput_edge S i j hij] at hw
        simp only [decide_eq_true_eq] at hw
        refine ⟨{i, j}, ?_, ?_⟩
        · simp [A0, hlt, i, j]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hw.1
          · exact hw.2
      · rw [getD_ofFn_ge (cliqueInput S) w (by omega)] at hw
        exact absurd hw (by decide)
    · intro f _ w hAw
      simp only [evalGates, List.foldl_nil]
      dsimp only [evalNeg, A0] at hAw
      rcases hAw with ⟨X, hX, hcolX⟩
      split_ifs at hX with hlt
      · simp only [Finset.mem_singleton] at hX
        subst hX
        let i := Classical.choose (edgeIdx_surj n w hlt)
        let hspec1 := Classical.choose_spec (edgeIdx_surj n w hlt)
        let j := Classical.choose hspec1
        let hspec2 := Classical.choose_spec hspec1
        have hij : i.1 < j.1 := hspec2.1
        have heq : edgeIdx i j = w := hspec2.2
        have hne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
        have hfne : f i ≠ f j := (isColorful_pair f i j hne).mp hcolX
        rw [← heq, colInput_edge f i j hij]
        simp [hfne]
      · exact absurd hX (Finset.notMem_empty X)
  | append_singleton gs g ih =>
    have hmono_gs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hmono g' (List.mem_append_left [g] hg')
    have hmono_g := hmono g (List.mem_append_right gs (List.mem_singleton_self g))
    rcases ih hmono_gs with ⟨A, EP, EN, hAl, hAm, hEPc, hENc, hPos, hNeg⟩
    let W := n * (n - 1) / 2 + gs.length
    have hlen_pos : ∀ S : Finset (Fin n), (evalGates gs (List.ofFn (cliqueInput S))).length = W := by
      intro S; rw [evalGates_length, List.length_ofFn]
    have hlen_neg : ∀ f : Fin n → Fin c, (evalGates gs (List.ofFn (colInput f))).length = W := by
      intro f; rw [evalGates_length, List.length_ofFn]
    have hstep_gate : ∃ (Ag : Finset (Finset (Fin n)))
        (dEP : Finset (Finset (Fin n)))
        (dEN : Finset (Fin n → Fin c)),
        (∀ X ∈ Ag, X.card ≤ l) ∧
        Ag.card ≤ m ∧
        dEP.card ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) ∧
        2 ^ p * dEN.card ≤ m ^ 2 * c ^ n ∧
        (∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, S ∉ EP → S ∉ dEP →
          g.op.eval (g.inputs.map fun i => (evalGates gs (List.ofFn (cliqueInput S))).getD i false) = true →
          evalPos Ag S) ∧
        (∀ f : Fin n → Fin c, f ∉ EN → f ∉ dEN →
          evalNeg Ag f →
          g.op.eval (g.inputs.map fun i => (evalGates gs (List.ofFn (colInput f))).getD i false) = true) := by
      have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmono_g.1
      rcases hop with hop_eq | hop_eq
      · rw [hop_eq]
        rcases hlist : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c', rest⟩⟩⟩
        · refine ⟨{∅}, ∅, ∅, ?_, by simp; omega, by simp, by simp, ?_, ?_⟩
          · intro X hX; simp at hX; subst hX; simp
          · intro S _ _ _ _; exact ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
          · intro f _ _ _; rfl
        · refine ⟨A a, ∅, ∅, hAl a, hAm a, by simp, by simp, ?_, ?_⟩
          · intro S hSk hSEP _ hval
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
              id_eq, Bool.and_true] at hval
            exact hPos S hSk hSEP a hval
          · intro f hEN _ hAf
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
              id_eq, Bool.and_true]
            exact hNeg f hEN a hAf
        · let Raw := (A a ×ˢ A b).image (fun q => q.1 ∪ q.2)
          let Trunc := Raw.filter (fun Z => Z.card ≤ l)
          have hTrunc_card : Trunc.card ≤ m ^ 2 := by
            calc Trunc.card
                ≤ Raw.card := Finset.card_filter_le _ _
              _ ≤ (A a ×ˢ A b).card := Finset.card_image_le
              _ = (A a).card * (A b).card := Finset.card_product _ _
              _ ≤ m * m := Nat.mul_le_mul (hAm a) (hAm b)
              _ = m ^ 2 := (sq m).symm
          rcases exists_pluck (c := c) hc hlc hp Trunc (fun Z hZ => (Finset.mem_filter.mp hZ).2) with
            ⟨Ag, hAgl, hAgm, hAgpos, hAgfp⟩
          let Big := Raw.filter (fun Z => l + 1 ≤ Z.card)
          have hBig_card : Big.card ≤ m ^ 2 := by
            calc Big.card ≤ Raw.card := Finset.card_filter_le _ _
              _ ≤ (A a ×ˢ A b).card := Finset.card_image_le
              _ = (A a).card * (A b).card := Finset.card_product _ _
              _ ≤ m * m := Nat.mul_le_mul (hAm a) (hAm b)
              _ = m ^ 2 := (sq m).symm
          let dEP := Big.biUnion (fun Z =>
            ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => Z ⊆ S))
          let dEN := (Finset.univ : Finset (Fin n → Fin c)).filter
            (fun f => evalNeg Ag f ∧ ¬ evalNeg Trunc f)
          refine ⟨Ag, dEP, dEN, hAgl, hAgm, ?_, ?_, ?_, ?_⟩
          · calc dEP.card
                ≤ Big.sum (fun Z => (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => Z ⊆ S)).card) :=
                  Finset.card_biUnion_le
              _ ≤ Big.sum (fun _ => (n - (l + 1)).choose (k - (l + 1))) := by
                  refine Finset.sum_le_sum fun Z hZ => ?_
                  have hZbig : l + 1 ≤ Z.card := (Finset.mem_filter.mp hZ).2
                  rcases Finset.exists_subset_card_eq hZbig with ⟨Z₀, hZ₀sub, hZ₀card⟩
                  have hsubF : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => Z ⊆ S) ⊆
                      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => Z₀ ⊆ S) := by
                    intro S hS
                    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
                      hZ₀sub.trans (Finset.mem_filter.mp hS).2⟩
                  exact le_trans (Finset.card_le_card hsubF) (card_superset_choose Z₀ hZ₀card hlk)
              _ = Big.card * (n - (l + 1)).choose (k - (l + 1)) := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := Nat.mul_le_mul_right _ hBig_card
          · exact le_trans hAgfp (Nat.mul_le_mul_right _ hTrunc_card)
          · intro S hSk hSEP hSdEP hval
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, Bool.and_eq_true] at hval
            rcases hPos S hSk hSEP a hval.1 with ⟨X, hXa, hXS⟩
            rcases hPos S hSk hSEP b hval.2 with ⟨Y, hYb, hYS⟩
            have hXY_raw : X ∪ Y ∈ Raw :=
              Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXa, hYb⟩, rfl⟩
            have hXY_sub : X ∪ Y ⊆ S := Finset.union_subset hXS hYS
            by_cases hleZ : (X ∪ Y).card ≤ l
            · exact hAgpos S ⟨X ∪ Y, Finset.mem_filter.mpr ⟨hXY_raw, hleZ⟩, hXY_sub⟩
            · exfalso
              apply hSdEP
              exact Finset.mem_biUnion.mpr ⟨X ∪ Y,
                Finset.mem_filter.mpr ⟨hXY_raw, by omega⟩,
                Finset.mem_filter.mpr ⟨hSk, hXY_sub⟩⟩
          · intro f hEN hSdEN hAgf
            have hTf : evalNeg Trunc f := by
              by_contra hnot
              exact hSdEN (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hAgf, hnot⟩)
            rcases hTf with ⟨Z, hZT, hcolZ⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hZT).1 with ⟨⟨X, Y⟩, hXY, rfl⟩
            have hXa : X ∈ A a := (Finset.mem_product.mp hXY).1
            have hYb : Y ∈ A b := (Finset.mem_product.mp hXY).2
            have ha_t := hNeg f hEN a ⟨X, hXa, isColorful_mono Finset.subset_union_left hcolZ⟩
            have hb_t := hNeg f hEN b ⟨Y, hYb, isColorful_mono Finset.subset_union_right hcolZ⟩
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
              id_eq, Bool.and_true, Bool.and_eq_true]
            exact ⟨ha_t, hb_t⟩
        · have hlen := hmono_g.2; rw [hlist] at hlen; simp at hlen
      · rw [hop_eq]
        rcases hlist : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c', rest⟩⟩⟩
        · refine ⟨∅, ∅, ∅, fun _ h => absurd h (Finset.notMem_empty _), by simp, by simp, by simp, ?_, ?_⟩
          · intro S _ _ _ hval; simp [GateOp.eval] at hval
          · intro f _ _ ⟨X, hX, _⟩; exact absurd hX (Finset.notMem_empty X)
        · refine ⟨A a, ∅, ∅, hAl a, hAm a, by simp, by simp, ?_, ?_⟩
          · intro S hSk hSEP _ hval
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
              id_eq, Bool.or_false] at hval
            exact hPos S hSk hSEP a hval
          · intro f hEN _ hAf
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
              id_eq, Bool.or_false]
            exact hNeg f hEN a hAf
        · let U := A a ∪ A b
          have hUl : ∀ X ∈ U, X.card ≤ l := fun X hX => by
            rcases Finset.mem_union.mp hX with h | h
            · exact hAl a X h
            · exact hAl b X h
          have hUc : U.card ≤ m ^ 2 := by
            calc U.card ≤ (A a).card + (A b).card := Finset.card_union_le _ _
              _ ≤ m + m := Nat.add_le_add (hAm a) (hAm b)
              _ = 2 * m := by ring
              _ ≤ m ^ 2 := hm_sq
          rcases exists_pluck (c := c) hc hlc hp U hUl with ⟨Ag, hAgl, hAgm, hAgpos, hAgfp⟩
          let dEN := (Finset.univ : Finset (Fin n → Fin c)).filter
            (fun f => evalNeg Ag f ∧ ¬ evalNeg U f)
          refine ⟨Ag, ∅, dEN, hAgl, hAgm, by simp, le_trans hAgfp (Nat.mul_le_mul_right _ hUc), ?_, ?_⟩
          · intro S hSk hSEP _ hval
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
              id_eq, Bool.or_false, Bool.or_eq_true] at hval
            apply hAgpos
            rcases hval with ha | hb
            · rcases hPos S hSk hSEP a ha with ⟨X, hXa, hXS⟩
              exact ⟨X, Finset.mem_union_left _ hXa, hXS⟩
            · rcases hPos S hSk hSEP b hb with ⟨Y, hYb, hYS⟩
              exact ⟨Y, Finset.mem_union_right _ hYb, hYS⟩
          · intro f hEN hSdEN hAgf
            have hUf : evalNeg U f := by
              by_contra hnot
              exact hSdEN (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hAgf, hnot⟩)
            rcases hUf with ⟨X, hXU, hcolX⟩
            simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
              id_eq, Bool.or_false, Bool.or_eq_true]
            rcases Finset.mem_union.mp hXU with hXa | hXb
            · exact Or.inl (hNeg f hEN a ⟨X, hXa, hcolX⟩)
            · exact Or.inr (hNeg f hEN b ⟨X, hXb, hcolX⟩)
        · have hlen := hmono_g.2; rw [hlist] at hlen; simp at hlen
    rcases hstep_gate with ⟨Ag, dEP, dEN, hAgl, hAgm, hdEPc, hdENc, hstepPos, hstepNeg⟩
    let A' : ℕ → Finset (Finset (Fin n)) := fun w => if w = W then Ag else A w
    refine ⟨A', EP ∪ dEP, EN ∪ dEN, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w X hX
      dsimp only [A'] at hX
      split_ifs at hX with hw
      · exact hAgl X hX
      · exact hAl w X hX
    · intro w
      dsimp only [A']
      split_ifs with hw
      · exact hAgm
      · exact hAm w
    · rw [List.length_append, List.length_singleton]
      calc (EP ∪ dEP).card
          ≤ EP.card + dEP.card := Finset.card_union_le EP dEP
        _ ≤ gs.length * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) +
            m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := Nat.add_le_add hEPc hdEPc
        _ = (gs.length + 1) * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := by ring
    · rw [List.length_append, List.length_singleton]
      calc 2 ^ p * (EN ∪ dEN).card
          ≤ 2 ^ p * (EN.card + dEN.card) := Nat.mul_le_mul_left _ (Finset.card_union_le EN dEN)
        _ = 2 ^ p * EN.card + 2 ^ p * dEN.card := by ring
        _ ≤ gs.length * m ^ 2 * c ^ n + m ^ 2 * c ^ n := Nat.add_le_add hENc hdENc
        _ = (gs.length + 1) * m ^ 2 * c ^ n := by ring
    · intro S hSk hnot w hw
      have hnotEP : S ∉ EP := fun h => hnot (Finset.mem_union_left _ h)
      have hnotdEP : S ∉ dEP := fun h => hnot (Finset.mem_union_right _ h)
      rw [evalGates_append_singleton, getD_append_singleton, hlen_pos S] at hw
      dsimp only [A']
      by_cases hlt : w < W
      · rw [if_pos hlt] at hw
        rw [if_neg (by omega)]
        exact hPos S hSk hnotEP w hw
      · rw [if_neg hlt] at hw
        by_cases heq : w = W
        · rw [if_pos heq] at hw
          rw [if_pos heq]
          exact hstepPos S hSk hnotEP hnotdEP hw
        · rw [if_neg heq] at hw
          exact absurd hw (by decide)
    · intro f hnot w hAw
      have hnotEN : f ∉ EN := fun h => hnot (Finset.mem_union_left _ h)
      have hnotdEN : f ∉ dEN := fun h => hnot (Finset.mem_union_right _ h)
      rw [evalGates_append_singleton, getD_append_singleton, hlen_neg f]
      dsimp only [A'] at hAw
      by_cases heq : w = W
      · rw [if_pos heq] at hAw
        rw [if_neg (by omega), if_pos heq]
        exact hstepNeg f hnotEN hnotdEN hAw
      · rw [if_neg heq] at hAw
        have hprev := hNeg f hnotEN w hAw
        by_cases hlt : w < W
        · rw [if_pos hlt]; exact hprev
        · exfalso
          have hge : (evalGates gs (List.ofFn (colInput f))).length ≤ w := by
            rw [hlen_neg f]; omega
          rw [List.getD_eq_default _ _ hge] at hprev
          exact absurd hprev (by decide)

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm ((r + 1) ^ r) (r + 1)]
    have h1 : r ^ r ≤ (r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    exact Nat.mul_le_mul_left (r + 1) (le_trans ih h1)

theorem main :
    ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
      2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C →
      (∀ x : Fin (n * (n - 1) / 2) → Bool,
        (∃ S : Finset (Fin n), S.card = k ∧
          ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (List.ofFn x) = true) →
      (∀ x : Fin (n * (n - 1) / 2) → Bool,
        (∃ f : Fin n → Fin c,
          ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) →
        C.eval (List.ofFn x) = false) →
      (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  intro n c k l C hl hlc hck hmono hacc hrej
  let L := Nat.log 2 n + 1
  let D := 16 * k * l ^ 4 * L ^ 2
  let B := n / D
  by_cases hnD : n < D
  · have hB0 : B = 0 := Nat.div_eq_of_lt hnD
    change B ^ l ≤ C.size
    rw [hB0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hDn : D ≤ n := by omega
    have hcpos : 0 < c := by
      have h1 : 2 ≤ l * (l - 1) := by
        calc 2 = 2 * 1 := by decide
          _ ≤ l * (l - 1) := Nat.mul_le_mul hl (by omega)
      omega
    have hlk : l + 1 ≤ k := by
      have h1 : l ≤ l * (l - 1) := by
        calc l = l * 1 := by ring
          _ ≤ l * (l - 1) := Nat.mul_le_mul_left l (by omega)
      omega
    have hkpos : 0 < k := by omega
    have hkn : k ≤ n := by
      have h1 : k ≤ D := by
        have h16 : 1 ≤ 16 * l ^ 4 * L ^ 2 := by
          have hl4 : 1 ≤ l ^ 4 := Nat.one_le_pow 4 l (by omega)
          have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
          nlinarith
        calc k = k * 1 := by ring
          _ ≤ k * (16 * l ^ 4 * L ^ 2) := Nat.mul_le_mul_left k h16
          _ = D := by ring
      omega
    let p := 4 * l * L
    have hp : 2 ≤ p := by
      have hL1 : 1 ≤ L := by omega
      dsimp only [p]
      nlinarith
    let m := (p - 1) ^ l * l.factorial
    have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by omega) l) (Nat.factorial_pos l)
    have hm_le : m ≤ (4 * l ^ 2 * L) ^ l := by
      have hp1 : p - 1 ≤ 4 * l * L := by omega
      calc m = (p - 1) ^ l * l.factorial := rfl
        _ ≤ (4 * l * L) ^ l * l ^ l :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hp1 l) (factorial_le_pow_self l)
        _ = (4 * l * L * l) ^ l := (mul_pow _ _ l).symm
        _ = (4 * l ^ 2 * L) ^ l := by congr 1; ring
    have hm2_le : m ^ 2 ≤ (16 * l ^ 4 * L ^ 2) ^ l := by
      calc m ^ 2 ≤ ((4 * l ^ 2 * L) ^ l) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = ((4 * l ^ 2 * L) ^ 2) ^ l := by rw [← pow_mul, ← pow_mul, mul_comm l 2]
        _ = (16 * l ^ 4 * L ^ 2) ^ l := by congr 1; ring
    have hBD : B * D ≤ n := Nat.div_mul_le_self n D
    rcases approx_gates (n := n) (c := c) (k := k) (l := l) (p := p)
        hl hcpos hlc hlk hp C.gates hmono with
      ⟨A, EP, EN, hAl, hAm, hEPc, hENc, hPos, hNeg⟩
    change B ^ l ≤ C.size
    by_cases hout : A C.output = ∅
    · have hall_EP : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ EP := by
        intro S hSk
        by_contra hnot
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
        have hCtrue : C.eval (List.ofFn (cliqueInput S)) = true := by
          apply hacc (cliqueInput S)
          refine ⟨S, hScard, fun i hi j hj hij => ?_⟩
          change (List.ofFn (cliqueInput S)).getD (edgeIdx i j) false = true
          rw [cliqueInput_edge S i j hij]
          simp [hi, hj]
        have hEv : evalPos (A C.output) S := hPos S hSk hnot C.output hCtrue
        rw [hout] at hEv
        rcases hEv with ⟨X, hX, _⟩
        exact Finset.notMem_empty X hX
      have hchoose_le : n.choose k ≤ C.size * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := by
        have hcardP : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← hcardP]
        exact le_trans (Finset.card_le_card hall_EP) hEPc
      have hrat := choose_ratio_le n k (l + 1) hlk hkn
      have hrat_l : n ^ l * (n - (l + 1)).choose (k - (l + 1)) ≤ k ^ l * n.choose k := by
        have h1 : n ^ l * k * (n - (l + 1)).choose (k - (l + 1)) ≤
            n ^ (l + 1) * (n - (l + 1)).choose (k - (l + 1)) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkn)
        have h2 : n ^ l * (n - (l + 1)).choose (k - (l + 1)) * k ≤ k ^ l * n.choose k * k := by
          calc n ^ l * (n - (l + 1)).choose (k - (l + 1)) * k
              = n ^ l * k * (n - (l + 1)).choose (k - (l + 1)) := by ring
            _ ≤ n ^ (l + 1) * (n - (l + 1)).choose (k - (l + 1)) := h1
            _ ≤ k ^ (l + 1) * n.choose k := hrat
            _ = k ^ l * n.choose k * k := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_right h2 hkpos
      have hch_pos : 0 < (n - (l + 1)).choose (k - (l + 1)) :=
        Nat.choose_pos (by omega)
      have hBl_bound : B ^ l * k ^ l * m ^ 2 ≤ n ^ l := by
        calc B ^ l * k ^ l * m ^ 2
            ≤ B ^ l * k ^ l * (16 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul_left _ hm2_le
          _ = (B * (16 * k * l ^ 4 * L ^ 2)) ^ l := by
              rw [← mul_pow, ← mul_pow]; congr 1; ring
          _ ≤ n ^ l := Nat.pow_le_pow_left hBD l
      have hprod_le :
          B ^ l * (k ^ l * m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) ≤
          C.size * (k ^ l * m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) := by
        calc B ^ l * (k ^ l * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)))
            = (B ^ l * k ^ l * m ^ 2) * (n - (l + 1)).choose (k - (l + 1)) := by ring
          _ ≤ n ^ l * (n - (l + 1)).choose (k - (l + 1)) := Nat.mul_le_mul_right _ hBl_bound
          _ ≤ k ^ l * n.choose k := hrat_l
          _ ≤ k ^ l * (C.size * m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) :=
              Nat.mul_le_mul_left _ hchoose_le
          _ = C.size * (k ^ l * m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) := by ring
      have hfac_pos : 0 < k ^ l * m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hkpos l) (pow_pos hm_pos 2)) hch_pos
      exact Nat.le_of_mul_le_mul_right hprod_le hfac_pos
    · rcases Finset.nonempty_iff_ne_empty.mpr hout with ⟨X, hX⟩
      have hAcc_sub : (Finset.univ : Finset (Fin n → Fin c)).filter (fun f => isColorful f X) ⊆ EN := by
        intro f hf
        by_contra hnot
        have hcolX : isColorful f X := (Finset.mem_filter.mp hf).2
        have hCtrue : C.eval (List.ofFn (colInput f)) = true :=
          hNeg f hnot C.output ⟨X, hX, hcolX⟩
        have hCfalse : C.eval (List.ofFn (colInput f)) = false := by
          apply hrej (colInput f)
          refine ⟨f, fun i j hij hedge => ?_⟩
          change (List.ofFn (colInput f)).getD (edgeIdx i j) false = true at hedge
          rw [colInput_edge f i j hij] at hedge
          simpa using hedge
        rw [hCtrue] at hCfalse
        exact absurd hCfalse (by decide)
      have hlb := nonempty_accept_lb hcpos hlc X (hAl C.output X hX)
      have hEN_lb : c ^ n ≤ 2 * EN.card :=
        le_trans hlb (Nat.mul_le_mul_left 2 (Finset.card_le_card hAcc_sub))
      have h2p_eq : 2 ^ p = 2 ^ (p - 1) * 2 := by
        cases hp0 : p with
        | zero => omega
        | succ r => rw [Nat.add_sub_cancel, pow_succ]
      have h2pm : 2 ^ (p - 1) * c ^ n ≤ C.size * m ^ 2 * c ^ n := by
        calc 2 ^ (p - 1) * c ^ n
            ≤ 2 ^ (p - 1) * (2 * EN.card) := Nat.mul_le_mul_left _ hEN_lb
          _ = (2 ^ (p - 1) * 2) * EN.card := by ring
          _ = 2 ^ p * EN.card := by rw [← h2p_eq]
          _ ≤ C.size * m ^ 2 * c ^ n := hENc
      have h2p_le : 2 ^ (p - 1) ≤ C.size * m ^ 2 :=
        Nat.le_of_mul_le_mul_right h2pm (pow_pos hcpos n)
      have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) n
      have hBl_m2 : B ^ l * m ^ 2 ≤ 2 ^ (p - 1) := by
        have hBk : B * (16 * l ^ 4 * L ^ 2) ≤ n := by
          calc B * (16 * l ^ 4 * L ^ 2)
              ≤ B * (16 * k * l ^ 4 * L ^ 2) := by
                have : 16 * l ^ 4 * L ^ 2 ≤ 16 * k * l ^ 4 * L ^ 2 := by
                  have hk1 : 1 ≤ k := hkpos
                  calc 16 * l ^ 4 * L ^ 2 = 1 * (16 * l ^ 4 * L ^ 2) := by ring
                    _ ≤ k * (16 * l ^ 4 * L ^ 2) := Nat.mul_le_mul_right _ hk1
                    _ = 16 * k * l ^ 4 * L ^ 2 := by ring
                exact Nat.mul_le_mul_left B this
            _ ≤ n := hBD
        have hexp : l * L ≤ p - 1 := by
          have hL1 : 1 ≤ L := by omega
          have : p = 4 * (l * L) := by dsimp only [p]; ring
          have hlL : 2 ≤ l * L := by nlinarith
          omega
        calc B ^ l * m ^ 2
            ≤ B ^ l * (16 * l ^ 4 * L ^ 2) ^ l := Nat.mul_le_mul_left _ hm2_le
          _ = (B * (16 * l ^ 4 * L ^ 2)) ^ l := (mul_pow _ _ l).symm
          _ ≤ n ^ l := Nat.pow_le_pow_left hBk l
          _ ≤ (2 ^ L) ^ l := Nat.pow_le_pow_left (le_of_lt hn_lt_2L) l
          _ = 2 ^ (l * L) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) hexp
      exact Nat.le_of_mul_le_mul_right (le_trans hBl_m2 h2p_le) (pow_pos hm_pos 2)

end PEqualNP.Outside.L_clb_237

theorem PEqualNP.Outside.L_clb_237 :
    ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
      2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C →
      (∀ x : Fin (n * (n - 1) / 2) → Bool,
        (∃ S : Finset (Fin n), S.card = k ∧
          ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (List.ofFn x) = true) →
      (∀ x : Fin (n * (n - 1) / 2) → Bool,
        (∃ f : Fin n → Fin c,
          ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) →
        C.eval (List.ofFn x) = false) →
      (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  exact PEqualNP.Outside.L_clb_237.main
