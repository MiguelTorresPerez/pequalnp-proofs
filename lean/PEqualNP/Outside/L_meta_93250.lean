import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93250

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

def pk (n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, d i * 32 ^ i

theorem pk_succ (n : ℕ) (d : ℕ → ℕ) : pk (n + 1) d = 2 ^ (5 * n) * d n + pk n d := by
  unfold pk
  rw [Finset.sum_range_succ, pow_mul]
  norm_num
  ring

theorem pk_lt (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) : pk n d < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ]
    have h1 := ih (fun i hi => hd i (by omega))
    have h2 : d n < 32 := hd n (by omega)
    have h3 : 2 ^ (5 * (n + 1)) = 2 ^ (5 * n) * 32 := by rw [Nat.mul_succ, pow_add]; norm_num
    rw [h3]
    have h4 : 2 ^ (5 * n) * d n + 2 ^ (5 * n) ≤ 2 ^ (5 * n) * 32 := by
      have : d n + 1 ≤ 32 := h2
      calc 2 ^ (5 * n) * d n + 2 ^ (5 * n) = 2 ^ (5 * n) * (d n + 1) := by ring
        _ ≤ 2 ^ (5 * n) * 32 := Nat.mul_le_mul_left _ this
    omega

theorem tb_small (x j : ℕ) (hx : x < 32) (hj : 5 ≤ j) : Nat.testBit x j = false := by
  apply Nat.testBit_eq_false_of_lt
  calc x < 32 := hx
    _ = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

theorem tb_pk (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) (j : ℕ) :
    Nat.testBit (pk n d) j = (decide (j < 5 * n) && Nat.testBit (d (j / 5)) (j % 5)) := by
  induction n generalizing j with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, Nat.testBit_two_pow_mul_add _ (pk_lt n d (fun i hi => hd i (by omega)))]
    by_cases h : j < 5 * n
    · rw [if_pos h, ih (fun i hi => hd i (by omega)) j]
      simp [h, show j < 5 * (n + 1) by omega]
    · rw [if_neg h]
      by_cases h' : j < 5 * (n + 1)
      · have e1 : j / 5 = n := by omega
        have e2 : j % 5 = j - 5 * n := by omega
        simp [h', e1, e2]
      · have e : Nat.testBit (d n) (j - 5 * n) = false := tb_small _ _ (hd n (by omega)) (by omega)
        simp [h', e]

theorem pk_add (n : ℕ) (d e : ℕ → ℕ) : pk n d + pk n e = pk n (fun i => d i + e i) := by
  unfold pk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pk_sub (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, e i ≤ d i) :
    pk n d - pk n e = pk n (fun i => d i - e i) := by
  have : pk n (fun i => d i - e i) + pk n e = pk n d := by
    rw [pk_add]
    unfold pk
    apply Finset.sum_congr rfl
    intro i hi
    have := h i (Finset.mem_range.mp hi)
    show (d i - e i + e i) * 32 ^ i = d i * 32 ^ i
    rw [Nat.sub_add_cancel this]
  omega

theorem pk_congr (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, d i = e i) : pk n d = pk n e := by
  unfold pk
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by simp [pk]

def sprd (n c : ℕ) : Prop := ∀ j, Nat.testBit c j = true → j % 5 = 0 ∧ j < 5 * n

theorem tb_toNat (b : Bool) (r : ℕ) : Nat.testBit b.toNat r = (b && decide (r = 0)) := by
  cases b
  · simp
  · rcases r with _ | r
    · decide
    · simp [Nat.testBit_succ]

theorem sprd_pk (n c : ℕ) (h : sprd n c) : c = pk n (fun i => (Nat.testBit c (5 * i)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [tb_pk n _ (fun i _ => by cases Nat.testBit c (5 * i) <;> simp) j, tb_toNat]
  cases hc : Nat.testBit c j
  · by_cases h1 : j < 5 * n
    · by_cases h2 : j % 5 = 0
      · have e : 5 * (j / 5) = j := by omega
        simp [e, hc]
      · simp [h2]
    · simp [h1]
  · obtain ⟨h1, h2⟩ := h j hc
    have e : 5 * (j / 5) = j := by omega
    simp [e, hc, h1, h2]

theorem sprd_lor (n a b : ℕ) (ha : sprd n a) (hb : sprd n b) : sprd n (Nat.lor a b) := by
  intro j hj
  rw [lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with h | h
  · exact ha j h
  · exact hb j h

theorem sprd_land (n a b : ℕ) (ha : sprd n a) : sprd n (Nat.land a b) := by
  intro j hj
  rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
  exact ha j hj.1

theorem sprd_zero (n : ℕ) : sprd n 0 := by
  intro j hj; simp at hj

theorem tb4 : ∀ y, y < 32 → 16 ≤ y → Nat.testBit y 4 = true := by decide

theorem tb16 : ∀ r, r < 5 → Nat.testBit 16 r = true → r = 4 := by decide

def chk (LIM GD X : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub LIM X) GD) GD

theorem chk_ok (n : ℕ) (κ x : ℕ → ℕ) (hκ : ∀ i < n, κ i ≤ 15) (hx : ∀ i < n, x i ≤ κ i) :
    chk (pk n (fun i => κ i + 16)) (pk n (fun _ => 16)) (pk n x) = true := by
  unfold chk
  rw [Nat.beq_eq]
  have e1 : Nat.sub (pk n (fun i => κ i + 16)) (pk n x) = pk n (fun i => κ i + 16 - x i) :=
    pk_sub n _ _ (fun i hi => by have := hx i hi; omega)
  rw [e1, land_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  have hy : ∀ i < n, κ i + 16 - x i < 32 := fun i hi => by have := hκ i hi; omega
  rw [Nat.testBit_and, tb_pk n _ hy j, tb_pk n _ (fun _ _ => by norm_num) j]
  by_cases h1 : j < 5 * n
  · simp only [h1, decide_true, Bool.true_and]
    cases h2 : Nat.testBit 16 (j % 5)
    · simp
    · have e : j % 5 = 4 := tb16 _ (Nat.mod_lt _ (by norm_num)) h2
      have hi : j / 5 < n := by omega
      rw [e, tb4 _ (hy _ hi) (by have := hx _ hi; omega)]
      simp
  · simp [h1]

abbrev Rec := ℕ × ℕ × ℕ

def cvr (r : Rec) : ℕ := Nat.lor r.2.1 r.2.2

def dt (i : ℕ) (r : Rec) : Bool := Nat.testBit (cvr r) (5 * i)

def kl (a b : Rec) (i : ℕ) : ℕ := (dt i a || dt i b).toNat

def rAnd (a b : Rec) : Rec := (Nat.land a.1 b.1, Nat.lor a.2.1 b.2.1, Nat.land a.2.2 b.2.2)
def rOr (a b : Rec) : Rec := (Nat.lor a.1 b.1, Nat.land a.2.1 b.2.1, Nat.lor a.2.2 b.2.2)
def rAn (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land a.1 (Nat.xor M b.1), Nat.lor a.2.1 b.2.2, Nat.land a.2.2 b.2.1)
def rNa (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land (Nat.xor M a.1) b.1, Nat.lor a.2.2 b.2.1, Nat.land a.2.1 b.2.2)

def ops3 (M : ℕ) (a b : Rec) : List Rec := [rAnd a b, rOr a b, rAn M a b, rNa M a b]

def VR (M n : ℕ) (es : ℕ → ℕ) (r : Rec) : Prop :=
  Nat.land r.1 M = r.1 ∧ sprd n r.2.1 ∧ sprd n r.2.2 ∧
  (∀ i < n, Nat.testBit r.2.1 (5 * i) = true → Nat.land r.1 (es i) = 0) ∧
  (∀ i < n, Nat.testBit r.2.2 (5 * i) = true → Nat.land r.1 (es i) = es i)

theorem land_zero_iff (v E : ℕ) : Nat.land v E = 0 ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = false := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]

theorem land_self_iff (v E : ℕ) : Nat.land v E = E ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = true := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]

theorem sub_mask (M E : ℕ) (h : Nat.land E M = E) : ∀ j, Nat.testBit E j = true → Nat.testBit M j = true := by
  intro j hj
  have := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at this
  exact this

theorem VR_ops (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) : ∀ z ∈ ops3 M a b, VR M n es z := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hm : ∀ v, Nat.land v M = v ↔ ∀ j, Nat.testBit v j = true → Nat.testBit M j = true := by
    intro v
    constructor
    · intro h j hj
      have := congrArg (fun t => Nat.testBit t j) h
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, hj] at this
      simpa using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      rw [land_eq, Nat.testBit_and]
      cases hv : Nat.testBit v j
      · simp
      · simp [h j hv]
  rw [hm] at ha1 hb1
  intro z hz
  simp only [rAnd, rOr, rAn, rNa, ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb2, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
  · refine ⟨?_, sprd_land _ _ _ ha2, sprd_lor _ _ _ ha3 hb3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact ha1 j h
      · exact hb1 j h
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨(land_zero_iff _ _).mp (ha4 i hi h.1) j hj, (land_zero_iff _ _).mp (hb4 i hi h.2) j hj⟩
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl ((land_self_iff _ _).mp (ha5 i hi h) j hj)
      · exact Or.inr ((land_self_iff _ _).mp (hb5 i hi h) j hj)
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb3, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · right; rw [(land_self_iff _ _).mp (hb5 i hi h) j hj]; rfl
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, ?_⟩
      rw [(land_zero_iff _ _).mp (hb4 i hi h.2) j hj]; rfl
  · refine ⟨?_, sprd_lor _ _ _ ha3 hb2, sprd_land _ _ _ ha2, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact hb1 j hj.2
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · left; rw [(land_self_iff _ _).mp (ha5 i hi h) j hj]; rfl
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨?_, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
      rw [(land_zero_iff _ _).mp (ha4 i hi h.1) j hj]; rfl

theorem dt_both (M : ℕ) (a b z : Rec) (i : ℕ) (hz : z ∈ ops3 M a b)
    (ha : dt i a = true) (hb : dt i b = true) : dt i z = true := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at ha hb ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or,
      Bool.and_eq_true, Bool.or_eq_true] <;> tauto

theorem dt_sound (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) (i : ℕ) (hi : i < n)
    (hd : dt i r = true) : Nat.land r.1 (es i) = 0 ∨ Nat.land r.1 (es i) = es i := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · exact Or.inl (h.2.2.2.1 i hi hd)
  · exact Or.inr (h.2.2.2.2 i hi hd)

theorem cvr_pk (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) :
    cvr r = pk n (fun i => (dt i r).toNat) := sprd_pk n _ (sprd_lor _ _ _ h.2.1 h.2.2.1)

theorem kl_pk (M n : ℕ) (es : ℕ → ℕ) (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) :
    Nat.lor (cvr a) (cvr b) = pk n (kl a b) := by
  have hs : sprd n (Nat.lor (cvr a) (cvr b)) :=
    sprd_lor _ _ _ (sprd_lor _ _ _ ha.2.1 ha.2.2.1) (sprd_lor _ _ _ hb.2.1 hb.2.2.1)
  rw [sprd_pk n _ hs]
  apply pk_congr
  intro i _
  simp [kl, dt, lor_eq, Nat.testBit_or]


def fresh (M : ℕ) (z : Rec) (A : Finset Rec) : Prop :=
  z.1 ≠ 0 ∧ z.1 ≠ M ∧ ∀ w ∈ A, w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1

def fwd (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, A, _ => ∃ r ∈ A, G r
  | k + 1, A, κ => fwd M n G k A κ ∨ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z A ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ fwd M n G k (insert z A) (fun i => κ i - kl a b i)

def lv (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, S, _ => ∃ g, S = {g} ∧ G g
  | k + 1, S, κ => lv M n G k S κ ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z S ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i)

theorem fresh_sub {M : ℕ} {z : Rec} {A B : Finset Rec} (h : fresh M z A) (hs : B ⊆ A) : fresh M z B :=
  ⟨h.1, h.2.1, fun w hw => h.2.2 w (hs hw)⟩

theorem fresh_not_mem {M : ℕ} {z : Rec} {A : Finset Rec} (h : fresh M z A) : z ∉ A :=
  fun hz => (h.2.2 z hz).1 rfl

theorem lv_mono {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ κ' : ℕ → ℕ),
    lv M n G k S κ → (∀ i < n, κ i ≤ κ' i) → lv M n G k S κ' := by
  induction k with
  | zero => intro S κ κ' h _; exact h
  | succ k ih =>
    intro S κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
    · exact Or.inl (ih S κ κ' h hle)
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi), R, hS, ?_⟩
      exact ih _ _ _ hl (fun i hi => Nat.sub_le_sub_right (hle i hi) _)

theorem fwd_lv {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ : ℕ → ℕ),
    fwd M n G k A κ → ∃ S ⊆ A, lv M n G k S κ := by
  induction k with
  | zero =>
    intro A κ h
    obtain ⟨r, hr, hg⟩ := h
    exact ⟨{r}, Finset.singleton_subset_iff.mpr hr, r, rfl, hg⟩
  | succ k ih =>
    intro A κ h
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · obtain ⟨S, hS, hl⟩ := ih A κ h
      exact ⟨S, hS, Or.inl hl⟩
    · obtain ⟨T, hT, hl⟩ := ih _ _ h
      by_cases hsub : T ⊆ A
      · exact ⟨T, hsub, Or.inl (lv_mono k T _ κ hl (fun i _ => Nat.sub_le _ _))⟩
      · have hzA : z ∉ A := fresh_not_mem hf
        have hzT : z ∈ T := by
          by_contra hn
          apply hsub
          intro u hu
          rcases Finset.mem_insert.mp (hT hu) with e | e
          · exact absurd (e ▸ hu) hn
          · exact e
        have hS : insert a (insert b (T.erase z)) ⊆ A := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ha
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hb
          obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hT hu)).resolve_left hne
        refine ⟨_, hS, Or.inr ⟨a, Finset.mem_insert_self _ _, b,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hab, z, hz, fresh_sub hf hS, hk,
          T.erase z, rfl, ?_⟩⟩
        rwa [Finset.insert_erase hzT]

theorem lv_card {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G k S κ → S.card ≤ k + 1 := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, _⟩ := h; simp
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, -, b, -, -, z, -, hf, -, R, rfl, h⟩
    · exact (ih S κ h).trans (Nat.le_succ _)
    · have h1 := ih _ _ h
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzR] at h1
      have h2 := Finset.card_insert_le a (insert b R)
      have h3 := Finset.card_insert_le b R
      omega

theorem lv_cut {M n : ℕ} {G : Rec → Prop} (D : Rec → Prop) (hg : ∀ g, G g → D g)
    (hD : ∀ a b z, z ∈ ops3 M a b → D z → D a ∨ D b) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ → ∃ w ∈ S, D w := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, hg'⟩ := h; exact ⟨g, by simp, hg g hg'⟩
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, -, -, R, rfl, h⟩
    · exact ih S κ h
    · obtain ⟨w, hw, hDw⟩ := ih _ _ h
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hD a b w hz hDw with h' | h'
        · exact ⟨a, ha, h'⟩
        · exact ⟨b, hb, h'⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), hDw⟩

theorem card_filter_insert_le (p : Rec → Bool) (a : Rec) (X : Finset Rec) :
    ((insert a X).filter (fun w => p w = true)).card ≤ (p a).toNat + (X.filter (fun w => p w = true)).card := by
  rw [Finset.filter_insert]
  cases h : p a
  · simp
  · simp only [if_true, Bool.toNat_true]
    have := Finset.card_insert_le a (X.filter (fun w => p w = true))
    omega

theorem lv_token {M n : ℕ} {G : Rec → Prop} (hG : ∀ g, G g → ∀ i < n, dt i g = false) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ →
      ∀ i < n, (S.filter (fun w => dt i w = true)).card ≤ κ i := by
  induction k with
  | zero =>
    intro S κ h i hi
    obtain ⟨g, rfl, hg⟩ := h
    have := hG g hg i hi
    simp [Finset.filter_singleton, this]
  | succ k ih =>
    intro S κ h i hi
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, hf, hk, R, rfl, h⟩
    · exact ih S κ h i hi
    · have h1 := ih _ _ h i hi
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have e1 : ((insert z R).filter (fun w => dt i w = true)).card =
          (dt i z).toNat + (R.filter (fun w => dt i w = true)).card := by
        rw [Finset.filter_insert]
        cases h : dt i z
        · simp
        · simp only [if_true, Bool.toNat_true]
          rw [Finset.card_insert_of_notMem (by simp [hzR])]
          omega
      have h2 := card_filter_insert_le (dt i) a (insert b R)
      have h3 := card_filter_insert_le (dt i) b R
      have hk' := hk i hi
      unfold kl at hk' h1
      cases hA : dt i a <;> cases hB : dt i b <;> simp only [hA, hB, Bool.toNat_true, Bool.toNat_false,
        Bool.or_true, Bool.or_false, Bool.false_or] at h1 h2 h3 hk' e1 ⊢
      · omega
      · omega
      · omega
      · have := dt_both M a b z i hz hA hB
        rw [this] at e1
        simp at e1
        omega


def sepN (Q PA v : ℕ) : ℕ := Nat.land (Nat.xor v (Nat.shiftRight v Q)) PA

def coverN (Q PA : ℕ) (l : List Rec) : ℕ := l.foldr (fun w c => Nat.lor (sepN Q PA w.1) c) 0

def cntN (l : List Rec) : ℕ := l.foldr (fun w c => cvr w + c) 0

def finN (Tg Tn : ℕ) : List Rec → Bool
  | [w] => Nat.beq w.1 Tg || Nat.beq w.1 Tn
  | _ => false

def frN (M : ℕ) (z : Rec) (S : List Rec) : Bool :=
  !(Nat.beq z.1 0) && (!(Nat.beq z.1 M) &&
    S.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))))

def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map (fun q => (q.1, a :: q.2))

def duo {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: l => (picks l).map (fun q => (a, q.1, q.2)) ++
      (duo l).map (fun q => (q.1, q.2.1, a :: q.2.2))

def keepN (Q PA LIM GD k n : ℕ) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  cond (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      chk LIM GD (ks + (cvr z + cr)))) [(z :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + cr))))) [(z :: a :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr b + cr))))) [(z :: b :: r, ks)] [] ++
  cond (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))))) [(z :: a :: b :: r, ks)] []))

def optsN (Q M PA LIM GD k : ℕ) (l : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  (ops3 M a b).flatMap (fun z => cond (frN M z l) (keepN Q PA LIM GD k r.length a b z r c0 cr ks) [])

def kidsN (Q M PA LIM GD k : ℕ) (l : List Rec) (ks : ℕ) : List (List Rec × ℕ) :=
  (duo l).flatMap (fun q => optsN Q M PA LIM GD k l q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
    (ks + Nat.lor (cvr q.1) (cvr q.2.1)))

def goN (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || (kidsN Q M PA LIM GD k l ks).any (fun c => goN Q M PA Tg Tn LIM GD k c.1 c.2)

theorem picks_mem {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ r, (a, r) ∈ picks l ∧ l.Perm (a :: r)
  | [], h => by simp at h
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨l, by simp [picks], List.Perm.refl _⟩
    · obtain ⟨r, hm, hp⟩ := picks_mem h
      refine ⟨x :: r, ?_, ?_⟩
      · simp only [picks, List.mem_cons, List.mem_map]
        exact Or.inr ⟨(a, r), hm, rfl⟩
      · exact (hp.cons x).trans (List.Perm.swap a x r)

theorem duo_mem {α : Type} {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l →
    ∃ r, ((a, b, r) ∈ duo l ∨ (b, a, r) ∈ duo l) ∧ l.Perm (a :: b :: r)
  | [], h, _ => by simp at h
  | x :: l, ha, hb => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨r, hm, hp⟩ := picks_mem hb'
      refine ⟨r, Or.inl ?_, hp.cons a⟩
      simp only [duo, List.mem_append, List.mem_map]
      exact Or.inl ⟨(b, r), hm, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨r, hm, hp⟩ := picks_mem ha'
        refine ⟨r, Or.inr ?_, (hp.cons b).trans (List.Perm.swap a b r)⟩
        simp only [duo, List.mem_append, List.mem_map]
        exact Or.inl ⟨(a, r), hm, rfl⟩
      · obtain ⟨r, hm, hp⟩ := duo_mem hab ha' hb'
        refine ⟨x :: r, ?_, ?_⟩
        · simp only [duo, List.mem_append, List.mem_map]
          rcases hm with hm | hm
          · exact Or.inl (Or.inr ⟨(a, b, r), hm, rfl⟩)
          · exact Or.inr (Or.inr ⟨(b, a, r), hm, rfl⟩)
        · exact (hp.cons x).trans ((List.Perm.swap a x (b :: r)).trans
            ((List.Perm.swap b x r).cons a))

theorem keep_pick {p q : Rec} {r l : List Rec} {R : Finset Rec} (hp : l.Perm (p :: q :: r))
    (hn : l.Nodup) (hs : l.toFinset = insert p (insert q R)) :
    ∃ κ ∈ [r, p :: r, q :: r, p :: q :: r], κ.Nodup ∧ κ.toFinset = R := by
  have hnd : (p :: q :: r).Nodup := hp.nodup_iff.mp hn
  have hpq : p ≠ q := by
    intro e; subst e; simp at hnd
  have hpr : p ∉ r := by
    intro hm; simp [hm] at hnd
  have hqr : q ∉ r := by
    intro hm; simp [hm] at hnd
  have hr : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have key : ∀ v, v ∈ r ↔ (v ∈ R ∧ v ≠ p ∧ v ≠ q) := by
    intro v
    have e : v ∈ l.toFinset ↔ v ∈ insert p (insert q R) := by rw [hs]
    simp only [List.mem_toFinset, hp.mem_iff, List.mem_cons, Finset.mem_insert] at e
    constructor
    · intro hv
      refine ⟨?_, fun h => hpr (h ▸ hv), fun h => hqr (h ▸ hv)⟩
      have := e.mp (Or.inr (Or.inr hv))
      rcases this with rfl | rfl | h
      · exact absurd hv hpr
      · exact absurd hv hqr
      · exact h
    · rintro ⟨h1, h2, h3⟩
      rcases e.mpr (Or.inr (Or.inr h1)) with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact h
  by_cases hpR : p ∈ R <;> by_cases hqR : q ∈ R
  · refine ⟨p :: q :: r, by simp, hnd, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      by_cases e2 : v = q; · exact Or.inr (Or.inl e2)
      exact Or.inr (Or.inr ⟨h, e1, e2⟩)
  · refine ⟨p :: r, by simp, List.nodup_cons.mpr ⟨hpr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      have e2 : v ≠ q := fun e => hqR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨q :: r, by simp, List.nodup_cons.mpr ⟨hqr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e2 : v = q; · exact Or.inl e2
      have e1 : v ≠ p := fun e => hpR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨r, by simp, hr, ?_⟩
    ext v; simp only [List.mem_toFinset, key]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h
      exact ⟨h, fun e => hpR (e ▸ h), fun e => hqR (e ▸ h)⟩

theorem single_of {g : Rec} {l : List Rec} (hn : l.Nodup) (h : l.toFinset = {g}) : l = [g] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [h, Finset.card_singleton] at hc
  match l, hc with
  | [x], _ =>
    have : x ∈ ({g} : Finset Rec) := by rw [← h]; simp
    rw [Finset.mem_singleton.mp this]

theorem lv_first {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G (k + 1) S κ → (∃ g, S = {g} ∧ G g) ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b,
      fresh M z S ∧ (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i) := by
  induction k with
  | zero => intro S κ h; exact h
  | succ k ih =>
    intro S κ h
    rcases h with h | h
    · rcases ih S κ h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, Or.inl hl⟩
    · exact Or.inr h

theorem ops3_comm (M : ℕ) (a b z : Rec) (h : z ∈ ops3 M a b) : z ∈ ops3 M b a := by
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left; simp only [rAnd, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; left; simp only [rOr, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; right; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; left; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]

theorem kl_comm (a b : Rec) : kl b a = kl a b := by
  funext i; simp [kl, Bool.or_comm]

theorem sepN_le (Q PA v j : ℕ) (h : Nat.testBit (sepN Q PA v) j = true) : Nat.testBit PA j = true := by
  simp only [sepN, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

theorem coverN_bit (Q PA : ℕ) (l : List Rec) (j : ℕ) :
    Nat.testBit (coverN Q PA l) j = true ↔ ∃ w ∈ l, Nat.testBit (sepN Q PA w.1) j = true := by
  induction l with
  | nil => simp [coverN]
  | cons a l ih =>
    change Nat.testBit (Nat.lor (sepN Q PA a.1) (coverN Q PA l)) j = true ↔ _
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem sep_ops (Q M PA : ℕ) (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (a b z : Rec) (hz : z ∈ ops3 M a b) (p : ℕ) (hd : Nat.testBit (sepN Q PA z.1) p = true) :
    Nat.testBit (sepN Q PA a.1) p = true ∨ Nat.testBit (sepN Q PA b.1) p = true := by
  have hp := sepN_le _ _ _ _ hd
  obtain ⟨h1, h2⟩ := hPA p hp
  simp only [sepN, land_eq, xor_eq, shr_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hp,
    Bool.and_true] at hd ⊢
  rw [Nat.add_comm Q p] at hd ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_xor, h1, h2] at hd <;>
    revert hd <;> cases Nat.testBit a.1 p <;> cases Nat.testBit a.1 (p + Q) <;>
    cases Nat.testBit b.1 p <;> cases Nat.testBit b.1 (p + Q) <;> decide

theorem cover_full (Q M n PA : ℕ) {G : Rec → Prop}
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hG : ∀ g, G g → sepN Q PA g.1 = PA) (k : ℕ) (l : List Rec) (κ : ℕ → ℕ)
    (h : lv M n G k l.toFinset κ) : coverN Q PA l = PA := by
  apply Nat.eq_of_testBit_eq
  intro p
  cases hp : Nat.testBit PA p
  · cases hc : Nat.testBit (coverN Q PA l) p
    · rfl
    · obtain ⟨w, -, hw⟩ := (coverN_bit Q PA l p).mp hc
      rw [sepN_le _ _ _ _ hw] at hp; exact absurd hp (by decide)
  · obtain ⟨w, hw, hd⟩ := lv_cut (fun w => Nat.testBit (sepN Q PA w.1) p = true)
      (fun g hg => by rw [hG g hg]; exact hp)
      (fun a b z hz hd => sep_ops Q M PA hPA a b z hz p hd) k _ κ h
    exact (coverN_bit Q PA l p).mpr ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem cntN_pk (M n : ℕ) (es : ℕ → ℕ) (l : List Rec) (hl : ∀ w ∈ l, VR M n es w) :
    cntN l = pk n (fun i => l.countP (dt i)) := by
  induction l with
  | nil => simp [cntN, pk]
  | cons a l ih =>
    change cvr a + cntN l = _
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), cvr_pk M n es a (hl a (List.mem_cons_self ..)),
      pk_add]
    apply pk_congr
    intro i _
    rw [List.countP_cons]
    rcases Bool.eq_false_or_eq_true (dt i a) with h | h <;> simp [h, Nat.add_comm]

theorem countP_card (l : List Rec) (hn : l.Nodup) (p : Rec → Bool) :
    (l.toFinset.filter (fun w => p w = true)).card = l.countP p := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter _), List.countP_eq_length_filter]

theorem frN_ok (M : ℕ) (z : Rec) (l : List Rec) (h : fresh M z l.toFinset) : frN M z l = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have nb : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := by
    intro x y hxy
    cases e : Nat.beq x y
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) hxy
  have e3 : l.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))) = true := by
    rw [List.all_eq_true]
    intro w hw
    obtain ⟨h4, h5⟩ := h3 w (List.mem_toFinset.mpr hw)
    rw [nb _ _ h4, nb _ _ h5]
    rfl
  unfold frN
  rw [nb _ _ h1, nb _ _ h2, e3]
  rfl

section complete
variable (Q M PA Tg Tn n : ℕ) (es κ0 : ℕ → ℕ)

def GG (r : Rec) : Prop := (r.1 = Tg ∨ r.1 = Tn) ∧ ∀ i < n, dt i r = false

theorem ok_child (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (k : ℕ) (c : List Rec) (κ d : ℕ → ℕ) (hn : c.Nodup) (hv : ∀ w ∈ c, VR M n es w)
    (hl : lv M n (GG Tg Tn n) k c.toFinset κ) (hd : ∀ i < n, d i + κ i = κ0 i) :
    Nat.ble c.length (k + 1) = true ∧ Nat.beq (coverN Q PA c) PA = true ∧
      chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (pk n d + cntN c) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have := lv_card k _ κ hl
    rw [List.toFinset_card_of_nodup hn] at this
    exact Nat.ble_eq.mpr this
  · rw [cover_full Q M n PA hPA (fun g hg => by rcases hg.1 with h | h <;> rw [h] <;> assumption) k c κ hl]
    exact Nat.beq_refl _
  · rw [cntN_pk M n es c hv, pk_add]
    apply chk_ok n κ0 _ hκ0
    intro i hi
    have ht := lv_token (fun g hg => hg.2) k _ κ hl i hi
    rw [countP_card c hn] at ht
    have := hd i hi
    omega

theorem go_complete (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15) (k : ℕ) :
    ∀ (l : List Rec) (κ d : ℕ → ℕ), l.Nodup → (∀ w ∈ l, VR M n es w) →
      lv M n (GG Tg Tn n) k l.toFinset κ → (∀ i < n, d i + κ i = κ0 i) →
      goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) = true := by
  induction k with
  | zero =>
    intro l κ d hn hv hl hd
    obtain ⟨g, hg, hG⟩ := hl
    rw [single_of hn hg]
    rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
  | succ k ih =>
    intro l κ d hn hv hl hd
    rcases lv_first k _ κ hl with ⟨g, hg, hG⟩ | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl'⟩
    · rw [single_of hn hg]
      rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
    · obtain ⟨r, hm, hp⟩ := duo_mem hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      have main : ∀ p q : Rec, (p, q, r) ∈ duo l → l.Perm (p :: q :: r) →
          l.toFinset = insert p (insert q R) → z ∈ ops3 M p q → kl p q = kl a b →
          goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (k + 1) l (pk n d) = true := by
        intro p q hm hp hs hz hkl
        obtain ⟨κl, hκl, hκn, hκs⟩ := keep_pick hp hn hs
        have hzκ : z ∉ κl := by
          intro hm'
          apply fresh_not_mem hf
          rw [hS]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hκs ▸ List.mem_toFinset.mpr hm'))
        have hpl : p ∈ l := hp.mem_iff.mpr (by simp)
        have hql : q ∈ l := hp.mem_iff.mpr (by simp)
        have hrl : ∀ w ∈ r, w ∈ l := fun w hw => hp.mem_iff.mpr (by simp [hw])
        have hvz : VR M n es z := VR_ops M n es hes p q (hv p hpl) (hv q hql) z hz
        have hcn : (z :: κl).Nodup := List.nodup_cons.mpr ⟨hzκ, hκn⟩
        have hcv : ∀ w ∈ z :: κl, VR M n es w := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hvz
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
            rcases hκl with h | h | h | h <;> subst κl <;> (try simp only [List.mem_cons] at hw)
            · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hpl
              · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hql
              · exact hv w (hrl w hw)
            · rcases hw with rfl | rfl | hw
              · exact hv _ hpl
              · exact hv _ hql
              · exact hv w (hrl w hw)
        have hcl : lv M n (GG Tg Tn n) k (z :: κl).toFinset (fun i => κ i - kl a b i) := by
          rw [List.toFinset_cons, hκs]; exact hl'
        have hd' : ∀ i < n, (d i + kl a b i) + (κ i - kl a b i) = κ0 i := by
          intro i hi; have := hk i hi; have := hd i hi; omega
        have hks : pk n d + Nat.lor (cvr p) (cvr q) = pk n (fun i => d i + kl a b i) := by
          rw [kl_pk M n es p q (hv p hpl) (hv q hql), hkl, pk_add]
        have hgo := ih (z :: κl) _ _ hcn hcv hcl hd'
        obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 k (z :: κl) _ _ hcn hcv hcl hd'
        have hfr : frN M z l = true := frN_ok M z l (by rw [hS] at hf ⊢; exact hf)
        have hmem : (z :: κl, pk n (fun i => d i + kl a b i)) ∈
            kidsN Q M PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) := by
          refine List.mem_flatMap.mpr ⟨(p, q, r), hm, ?_⟩
          simp only
          rw [hks]
          refine List.mem_flatMap.mpr ⟨z, hz, ?_⟩
          rw [hfr]
          simp only [Bool.cond_true]
          unfold keepN
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
          rcases hκl with h | h | h | h <;> subst κl
          · have e : (Nat.ble (r.length + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (coverN Q PA r)) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + cntN r)))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA q.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr q + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (Nat.lor (sepN Q PA q.1) (coverN Q PA r)))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + (cvr q + cntN r)))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
        simp only [goN, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, hmem, hgo⟩
      rcases hm with hm | hm
      · exact main a b hm hp hS hz rfl
      · exact main b a hm (hp.trans (List.Perm.swap b a r))
          (by rw [hS, Finset.insert_comm]) (ops3_comm M a b z hz) (kl_comm a b)

end complete


def pkL : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 32 * pkL l

theorem pk_shift (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = f 0 + 32 * pk n (fun i => f (i + 1)) := by
  unfold pk
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pkL_eq (l : List ℕ) : pkL l = pk l.length (fun i => l.getD i 0) := by
  induction l with
  | nil => simp [pkL, pk]
  | cons d l ih => rw [List.length_cons, pk_shift]; simp [pkL, ih]

theorem getD_rep (n x i : ℕ) : (List.replicate n x).getD i 0 = if i < n then x else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem sprd_of (n c : ℕ) (h : Nat.land c (pkL (List.replicate n 1)) = c) : sprd n c := by
  intro j hj
  have e := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at e
  rw [pkL_eq, List.length_replicate, tb_pk n _ (fun i hi => by rw [getD_rep]; simp [hi])] at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨h1, h2⟩ := e
  rw [getD_rep, if_pos (by omega)] at h2
  refine ⟨?_, h1⟩
  by_contra hne
  have : Nat.testBit 1 (j % 5) = false := by
    rcases hr : j % 5 with _ | r
    · exact absurd hr hne
    · simp [Nat.testBit_succ]
  rw [this] at h2; exact absurd h2 (by decide)

def vrB (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) : Bool :=
  Nat.beq (Nat.land r.1 M) r.1 && (Nat.beq (Nat.land r.2.1 (pkL (List.replicate EL.length 1))) r.2.1 &&
  (Nat.beq (Nat.land r.2.2 (pkL (List.replicate EL.length 1))) r.2.2 &&
  (List.range EL.length).all (fun i => (!(Nat.testBit r.2.1 (5 * i)) ||
      Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) 0) &&
    (!(Nat.testBit r.2.2 (5 * i)) || Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) (EL.getD i (0, 0)).1))))

theorem vrB_sound (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) (h : vrB M EL r = true) :
    VR M EL.length (fun i => (EL.getD i (0, 0)).1) r := by
  simp only [vrB, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, sprd_of _ _ h2, sprd_of _ _ h3, ?_, ?_⟩
  · intro i hi hb
    rcases (h4 i hi).1 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h
  · intro i hi hb
    rcases (h4 i hi).2 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h

def okS (Q PA LIM GD K : ℕ) (l : List Rec) : Bool :=
  Nat.ble l.length (K + 1) && (Nat.beq (coverN Q PA l) PA && chk LIM GD (0 + cntN l))

def startsN (Q PA LIM GD K : ℕ) (A0 : List Rec) : List (List Rec) :=
  A0.sublists.filter (okS Q PA LIM GD K)

theorem no_fwd (Q M PA Tg Tn n K : ℕ) (es κ0 : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (A0 : List Rec) (hn : A0.Nodup) (hv : ∀ w ∈ A0, VR M n es w)
    (h : (startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0).all
      (fun l => !goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K l 0) = true) :
    ¬ fwd M n (GG Tg Tn n) K A0.toFinset κ0 := by
  classical
  intro hf
  obtain ⟨S, hS, hl⟩ := fwd_lv K _ _ hf
  let l := A0.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext w
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hS hw)
  have hnd : l.Nodup := hn.filter _
  have hvl : ∀ w ∈ l, VR M n es w := fun w hw => hv w (List.mem_filter.mp hw).1
  have hl' : lv M n (GG Tg Tn n) K l.toFinset κ0 := hlS ▸ hl
  have hd0 : ∀ i < n, (fun _ => 0) i + κ0 i = κ0 i := fun i _ => by simp
  obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at o3
  have hmem : l ∈ startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0 := by
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩
    simp only [okS, Bool.and_eq_true]
    exact ⟨o1, o2, o3⟩
  have hg := go_complete Q M PA Tg Tn n es κ0 hes hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at hg
  have := List.all_eq_true.mp h l hmem
  rw [hg] at this
  exact absurd this (by decide)

open PEqualNP.CircuitLowerBounds

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def rdN (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0

def actN (FU : ℕ) (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map (rdN w)).foldr Nat.land FU
  | .or => (g.inputs.map (rdN w)).foldr Nat.lor 0
  | .not => Nat.xor FU ((g.inputs.map (rdN w)).headD 0)
  | _ => 0

def stepN (FU : ℕ) (w : List ℕ) (g : Gate) : List ℕ := w ++ [actN FU w g]

def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | .and, [_, _] => true
  | .or, [_, _] => true
  | _, _ => false

def opv (w : List ℕ) (g : Gate) : ℕ × ℕ := (rdN w (g.inputs.getD 0 0), rdN w (g.inputs.getD 1 0))

def opl (FU : ℕ) : List Gate → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | g :: gs, w => (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)

def ncst (X u : ℕ) : Bool := !(Nat.beq (Nat.land u X) 0) && !(Nat.beq (Nat.land u X) X)

def nk (X : ℕ) (p : ℕ × ℕ) : Bool := ncst X p.1 && ncst X p.2

def LB (FU GOAL : ℕ) (cols : List ℕ) (X B : ℕ) : Prop :=
  ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) → rdN (gs.foldl (stepN FU) cols) o = GOAL →
    B ≤ (opl FU gs cols).countP (nk X)

def hm (M : ℕ) (A : Finset Rec) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ ∃ a ∈ A, x = a.1 ∨ x = Nat.xor M a.1

theorem hm_ins {M : ℕ} {A : Finset Rec} {x : ℕ} (y : Rec) (h : hm M A x) : hm M (insert y A) x := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, Finset.mem_insert_of_mem ha, h⟩)

theorem xx (M a : ℕ) : Nat.xor M (Nat.xor M a) = a := by
  rw [xor_eq, xor_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem hm_not {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) : hm M A (Nat.xor M x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · right; left; rw [xor_eq, Nat.xor_zero]
  · left; rw [xor_eq, Nat.xor_self]
  · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, Or.inl (xx M a.1)⟩)

theorem tbs {x M : ℕ} (h : Nat.land x M = x) (j : ℕ) : Nat.testBit x j = (Nat.testBit x j && Nat.testBit M j) := by
  conv => lhs; rw [← h]
  rw [land_eq, Nat.testBit_and]

theorem mask_land (u M : ℕ) : Nat.land (Nat.land u M) M = Nat.land u M := by
  rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]

theorem bits_eq {x y : ℕ} (h : ∀ j, Nat.testBit x j = Nat.testBit y j) : x = y := Nat.eq_of_testBit_eq h

theorem ncst_ff (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = false) : x = 0 ∨ x = M := by
  unfold ncst at h
  rw [hx] at h
  cases e1 : Nat.beq x 0
  · cases e2 : Nat.beq x M
    · rw [e1, e2] at h; exact absurd h (by decide)
    · exact Or.inr (Nat.eq_of_beq_eq_true e2)
  · exact Or.inl (Nat.eq_of_beq_eq_true e1)

theorem ncst_tt (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = true) : x ≠ 0 ∧ x ≠ M := by
  unfold ncst at h
  rw [hx] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  constructor
  · intro e; rw [e] at h; exact absurd h.1 (by decide)
  · intro e; rw [e, Nat.beq_refl] at h; exact absurd h.2 (by decide)

theorem ncst_mask (X M u : ℕ) (h : Nat.land X M = X) : ncst X (Nat.land u M) = ncst X u := by
  unfold ncst
  have : Nat.land (Nat.land u M) X = Nat.land u X := by
    apply bits_eq; intro j
    simp only [land_eq, Nat.testBit_and]
    rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit X j <;> cases Nat.testBit M j <;> rfl
  rw [this]

def pm (M x a : ℕ) : Prop := x = a ∨ x = Nat.xor M a

theorem hm_pm {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) (h0 : x ≠ 0) (h1 : x ≠ M) :
    ∃ a ∈ A, pm M x a.1 := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact absurd h h0
  · exact absurd h h1
  · exact ⟨a, ha, h⟩

theorem bin_val (M : ℕ) (isA : Bool) (x y a b : ℕ) (ha : Nat.land a M = a) (hb : Nat.land b M = b)
    (hx : pm M x a) (hy : pm M y b) :
    ∃ z ∈ [Nat.land a b, Nat.lor a b, Nat.land a (Nat.xor M b), Nat.land (Nat.xor M a) b],
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) z := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have keyb : ∀ j, Nat.testBit b j = (Nat.testBit b j && Nat.testBit M j) := tbs hb
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact ⟨_, by simp, Or.inl rfl⟩
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land (Nat.xor M a) b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a (Nat.xor M b), by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · refine ⟨Nat.lor a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl

theorem bin_same (M : ℕ) (isA : Bool) (x y a : ℕ) (ha : Nat.land a M = a) (hx : pm M x a) (hy : pm M y a) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) a := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have e1 : Nat.lor a (Nat.xor M a) = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e2 : Nat.lor (Nat.xor M a) a = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e3 : Nat.land a (Nat.xor M a) = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e4 : Nat.land (Nat.xor M a) a = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA
  · exact Or.inr (Or.inr (Or.inl (Nat.or_self a)))
  · exact Or.inr (Or.inr (Or.inl (Nat.and_self a)))
  · exact Or.inr (Or.inl e1)
  · exact Or.inl e3
  · exact Or.inr (Or.inl e2)
  · exact Or.inl e4
  · exact Or.inr (Or.inr (Or.inr (Nat.or_self _)))
  · exact Or.inr (Or.inr (Or.inr (Nat.and_self _)))

theorem bin_const (M : ℕ) (isA : Bool) (x y : ℕ) (hx : Nat.land x M = x) (hy : Nat.land y M = y)
    (h : x = 0 ∨ x = M ∨ y = 0 ∨ y = M) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      cond isA (Nat.land x y) (Nat.lor x y) = x ∨ cond isA (Nat.land x y) (Nat.lor x y) = y := by
  have kx := tbs hx
  have ky := tbs hy
  rcases h with h | h | h | h <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · right; right; right; rw [h]; exact Nat.zero_or y
  · left; rw [h]; exact Nat.zero_and y
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; right; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; exact Nat.or_zero x
  · left; rw [h]; exact Nat.and_zero x
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl


theorem fwd_mono_κ {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ κ' : ℕ → ℕ),
    fwd M n G k A κ → (∀ i < n, κ i ≤ κ' i) → fwd M n G k A κ' := by
  induction k with
  | zero => intro A κ κ' h _; exact h
  | succ k ih =>
    intro A κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · exact Or.inl (ih A κ κ' h hle)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi),
        ih _ _ _ h (fun i hi => Nat.sub_le_sub_right (hle i hi) _)⟩

theorem fwd_le {M n : ℕ} {G : Rec → Prop} {A : Finset Rec} {κ : ℕ → ℕ} {k : ℕ}
    (h : fwd M n G k A κ) {k' : ℕ} (hk : k ≤ k') : fwd M n G k' A κ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem ncst_of (E x : ℕ) (h : Nat.land x E = 0 ∨ Nat.land x E = E) : ncst E x = false := by
  unfold ncst
  rcases h with h | h <;> rw [h] <;> simp [Nat.beq_refl]

theorem beq_xor0 (E t : ℕ) : Nat.beq (Nat.xor E t) 0 = Nat.beq t E := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_zero] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_self]

theorem beq_xorE (E t : ℕ) : Nat.beq (Nat.xor E t) E = Nat.beq t 0 := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_self] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_zero]

theorem ncst_xor (E M a : ℕ) (h : Nat.land E M = E) : ncst E (Nat.xor M a) = ncst E a := by
  have e : Nat.land (Nat.xor M a) E = Nat.xor E (Nat.land a E) := by
    apply bits_eq; intro j
    simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
    rw [tbs h j]; cases Nat.testBit a j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
  unfold ncst
  rw [e, beq_xor0, beq_xorE, Bool.and_comm]

theorem hm_rd {M : ℕ} {A : Finset Rec} {w : List ℕ} (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (i : ℕ) :
    hm M A (Nat.land (rdN w i) M) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => left; simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)

theorem rd_sub {FU : ℕ} {w : List ℕ} (hw : ∀ u ∈ w, Nat.land u FU = u) (i : ℕ) :
    Nat.land (rdN w i) FU = rdN w i := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)

theorem mFU {M FU u : ℕ} (h : Nat.land M FU = M) : Nat.land (Nat.land u FU) M = Nat.land u M := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl

theorem land_distr (u v M : ℕ) : Nat.land (Nat.land u v) M = Nat.land (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl

theorem lor_distr (u v M : ℕ) : Nat.land (Nat.lor u v) M = Nat.lor (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl

theorem xor_distr (u FU M : ℕ) (h : Nat.land M FU = M) :
    Nat.land (Nat.xor FU u) M = Nat.xor M (Nat.land u M) := by
  apply bits_eq; intro j
  simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl

theorem gate_free (FU M : ℕ) (A : Finset Rec) (hFU : Nat.land M FU = M) (w : List ℕ)
    (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (g : Gate) (hg : legal g) (hb : isBin g = false) :
    hm M A (Nat.land (actN FU w g) M) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · right; left; show Nat.land FU M = M; rw [land_eq, Nat.and_comm]; exact hFU
    · left; show Nat.land 0 M = 0; simp [land_eq]
    · right; left; show Nat.land (Nat.xor FU 0) M = M
      rw [xor_eq, Nat.xor_zero, land_eq, Nat.and_comm]; exact hFU
  · rcases hop with rfl | rfl | rfl
    · show hm M A (Nat.land (Nat.land (rdN w i) FU) M)
      rw [mFU hFU]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.lor (rdN w i) 0) M)
      rw [lor_eq, Nat.or_zero]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · rcases hop with rfl | rfl | rfl
    · simp [isBin] at hb
    · simp [isBin] at hb
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · simp at hl

theorem gate_bin (FU M : ℕ) (hFU : Nat.land M FU = M) (w : List ℕ) (g : Gate) (hb : isBin g = true) :
    ∃ isA : Bool, Nat.land (actN FU w g) M =
      cond isA (Nat.land (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M))
        (Nat.lor (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M)) := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at hb
  · refine ⟨true, ?_⟩
    show Nat.land (Nat.land (rdN w i) (Nat.land (rdN w j) FU)) M = _
    rw [land_distr, mFU hFU]; rfl
  · refine ⟨false, ?_⟩
    show Nat.land (Nat.lor (rdN w i) (Nat.lor (rdN w j) 0)) M = _
    rw [lor_eq (rdN w j) 0, Nat.or_zero, lor_distr]; rfl

theorem ops3_val (M : ℕ) (a b : Rec) (z' : ℕ)
    (h : z' ∈ [Nat.land a.1 b.1, Nat.lor a.1 b.1, Nat.land a.1 (Nat.xor M b.1), Nat.land (Nat.xor M a.1) b.1]) :
    ∃ z ∈ ops3 M a b, z.1 = z' := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨rAnd a b, by simp [ops3], h.symm⟩
  · exact ⟨rOr a b, by simp [ops3], h.symm⟩
  · exact ⟨rAn M a b, by simp [ops3], h.symm⟩
  · exact ⟨rNa M a b, by simp [ops3], h.symm⟩

theorem hm_of_pm {M : ℕ} {A : Finset Rec} {x : ℕ} {a : Rec} (ha : a ∈ A) (h : pm M x a.1) : hm M A x :=
  Or.inr (Or.inr ⟨a, ha, h⟩)

theorem hm_stale {M : ℕ} {A : Finset Rec} {x : ℕ} {z : Rec} (hx : pm M x z.1) (hf : ¬ fresh M z A) : hm M A x := by
  unfold fresh at hf
  by_cases h0 : z.1 = 0
  · rcases hx with hx | hx
    · left; rw [hx, h0]
    · right; left; rw [hx, h0, xor_eq, Nat.xor_zero]
  by_cases h1 : z.1 = M
  · rcases hx with hx | hx
    · right; left; rw [hx, h1]
    · left; rw [hx, h1, xor_eq, Nat.xor_self]
  have : ∃ w ∈ A, ¬ (w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1) := by
    by_contra hn
    push_neg at hn
    exact hf ⟨h0, h1, hn⟩
  obtain ⟨w, hw, hn⟩ := this
  have hn' : w.1 = z.1 ∨ w.1 = Nat.xor M z.1 := by tauto
  right; right; refine ⟨w, hw, ?_⟩
  rcases hx with hx | hx <;> rcases hn' with hn' | hn'
  · left; rw [hx, hn']
  · right; rw [hx, hn', xx]
  · right; rw [hx, hn']
  · left; rw [hx, hn']

theorem kl_le (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i) (a b : Rec)
    (ha : VR M n es a) (hb : VR M n es b) (u v : ℕ) (hu : pm M (Nat.land u M) a.1) (hv : pm M (Nat.land v M) b.1)
    (i : ℕ) (hi : i < n) (hk : kl a b i = 1) : nk (es i) (u, v) = false := by
  unfold kl at hk
  have key : ∀ (x : ℕ) (r : Rec), VR M n es r → pm M (Nat.land x M) r.1 → dt i r = true → ncst (es i) x = false := by
    intro x r hr hx hd
    rw [← ncst_mask (es i) M x (hes i hi)]
    have hc := ncst_of _ _ (dt_sound M n es r hr i hi hd)
    rcases hx with hx | hx
    · rw [hx]; exact hc
    · rw [hx, ncst_xor _ _ _ (hes i hi)]; exact hc
  unfold nk
  cases hA : dt i a
  · cases hB : dt i b
    · rw [hA, hB] at hk; exact absurd hk (by decide)
    · simp [key v b hb hv hB]
  · simp [key u a ha hu hA]

theorem simM (FU M n : ℕ) (es : ℕ → ℕ) (Tg Tn GOAL : ℕ) (hFU : Nat.land M FU = M)
    (hes : ∀ i < n, Nat.land (es i) M = es i) (hT : Nat.land GOAL M = Tg) (hTn : Tn = Nat.xor M Tg)
    (hT0 : Tg ≠ 0) (hTM : Tg ≠ M) (hTe : ∀ i < n, ncst (es i) Tg = true ∧ ncst (es i) Tn = true) (o : ℕ) :
    ∀ (gs : List Gate), (∀ g ∈ gs, legal g) → ∀ (w : List ℕ) (A : Finset Rec), (∀ a ∈ A, VR M n es a) →
    (∀ u ∈ w, hm M A (Nat.land u M)) → rdN (gs.foldl (stepN FU) w) o = GOAL →
    fwd M n (GG Tg Tn n) ((opl FU gs w).countP (nk M)) A
      (fun i => (opl FU gs w).countP (fun p => nk M p && !nk (es i) p)) := by
  intro gs
  induction gs with
  | nil =>
    intro _ w A hA hw he
    change rdN w o = GOAL at he
    have h1 := hm_rd hw o
    rw [he, hT] at h1
    obtain ⟨a, ha, hpa⟩ := hm_pm h1 hT0 hTM
    have hv : a.1 = Tg ∨ a.1 = Tn := by
      rcases hpa with h | h
      · exact Or.inl h.symm
      · right; rw [hTn, h, xx]
    refine ⟨a, ha, hv, ?_⟩
    intro i hi
    cases hd : dt i a
    · rfl
    · have hc := ncst_of _ _ (dt_sound M n es a (hA a ha) i hi hd)
      rcases hv with hv | hv <;> rw [hv] at hc
      · rw [(hTe i hi).1] at hc; exact absurd hc (by decide)
      · rw [(hTe i hi).2] at hc; exact absurd hc (by decide)
  | cons g gs ih =>
    intro hgs w A hA hw he
    have hg := hgs g (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    have hfold : (g :: gs).foldl (stepN FU) w = gs.foldl (stepN FU) (stepN FU w g) := rfl
    rw [hfold] at he
    have hext : ∀ (B : Finset Rec), (∀ u ∈ w, hm M B (Nat.land u M)) → hm M B (Nat.land (actN FU w g) M) →
        ∀ u ∈ stepN FU w g, hm M B (Nat.land u M) := by
      intro B h1 h2 u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact h1 u hu
      · rw [List.mem_singleton.mp hu]; exact h2
    have hopl : opl FU (g :: gs) w = (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g) := rfl
    rw [hopl]
    cases hb : isBin g
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      exact ih' _ A hA (hext A hw (gate_free FU M A hFU w hw g hg hb)) he
    · simp only [if_true, List.singleton_append, List.countP_cons]
      obtain ⟨isA, hy⟩ := gate_bin FU M hFU w g hb
      set u := (opv w g).1
      set v := (opv w g).2
      have hu : hm M A (Nat.land u M) := hm_rd hw _
      have hv : hm M A (Nat.land v M) := hm_rd hw _
      have hsubA : ∀ a ∈ A, Nat.land a.1 M = a.1 := fun a ha => (hA a ha).1
      have hum : Nat.land (Nat.land u M) M = Nat.land u M := mask_land u M
      have hvm : Nat.land (Nat.land v M) M = Nat.land v M := mask_land v M
      have free : hm M A (Nat.land (actN FU w g) M) →
          fwd M n (GG Tg Tn n) ((opl FU gs (stepN FU w g)).countP (nk M) + if nk M (opv w g) = true then 1 else 0) A
            (fun i => (opl FU gs (stepN FU w g)).countP (fun p => nk M p && !nk (es i) p) +
              if (nk M (opv w g) && !nk (es i) (opv w g)) = true then 1 else 0) := by
        intro hy'
        have h := ih' _ A hA (hext A hw hy') he
        exact fwd_le (fwd_mono_κ _ _ _ _ h (fun i _ => Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      cases hnk : nk M (opv w g)
      · rw [hnk] at free
        apply free
        rw [hy]
        have hc : Nat.land u M = 0 ∨ Nat.land u M = M ∨ Nat.land v M = 0 ∨ Nat.land v M = M := by
          unfold nk at hnk
          cases h1 : ncst M u
          · rw [← ncst_mask M M u (by rw [land_eq, Nat.and_self])] at h1
            rcases ncst_ff M _ hum h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rw [h1, Bool.true_and] at hnk
            rw [← ncst_mask M M v (by rw [land_eq, Nat.and_self])] at hnk
            rcases ncst_ff M _ hvm hnk with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rcases bin_const M isA _ _ hum hvm hc with h | h | h | h <;> rw [h]
        · left; rfl
        · right; left; rfl
        · exact hu
        · exact hv
      · rw [hnk] at free
        have hnu : ncst M (Nat.land u M) = true := by
          unfold nk at hnk; rw [ncst_mask M M u (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.1
        have hnv : ncst M (Nat.land v M) = true := by
          unfold nk at hnk; rw [ncst_mask M M v (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.2
        obtain ⟨hu0, hu1⟩ := ncst_tt M _ hum hnu
        obtain ⟨hv0, hv1⟩ := ncst_tt M _ hvm hnv
        obtain ⟨a, ha, hpa⟩ := hm_pm hu hu0 hu1
        obtain ⟨b, hb', hpb⟩ := hm_pm hv hv0 hv1
        by_cases hab : a = b
        · subst hab
          apply free
          rw [hy]
          rcases bin_same M isA _ _ _ (hsubA a ha) hpa hpb with h | h | h
          · left; exact h
          · right; left; exact h
          · exact hm_of_pm ha h
        · obtain ⟨z', hz'm, hz'⟩ := bin_val M isA _ _ _ _ (hsubA a ha) (hsubA b hb') hpa hpb
          obtain ⟨z, hz, hzv⟩ := ops3_val M a b z' hz'm
          rw [← hzv] at hz'
          rw [← hy] at hz'
          by_cases hf : fresh M z A
          · have hVz := VR_ops M n es hes a b (hA a ha) (hA b hb') z hz
            have hA' : ∀ x ∈ insert z A, VR M n es x := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hVz
              · exact hA x hx
            have hw' : ∀ u ∈ stepN FU w g, hm M (insert z A) (Nat.land u M) :=
              hext _ (fun u hu => hm_ins z (hw u hu)) (hm_of_pm (Finset.mem_insert_self z A) hz')
            have h := ih' _ _ hA' hw' he
            simp only [if_true]
            have hkle : ∀ i < n, kl a b i ≤ (if (true && !nk (es i) (opv w g)) = true then 1 else 0) := by
              intro i hi
              have hk01 : kl a b i = 0 ∨ kl a b i = 1 := by unfold kl; cases (dt i a || dt i b) <;> simp
              rcases hk01 with hk | hk
              · rw [hk]; exact Nat.zero_le _
              · have := kl_le M n es hes a b (hA a ha) (hA b hb') u v hpa hpb i hi hk
                have hp : (u, v) = opv w g := rfl
                rw [hp] at this
                rw [hk]; simp [this]
            refine Or.inr ⟨a, ha, b, hb', hab, z, hz, hf, fun i hi => (hkle i hi).trans (Nat.le_add_left _ _), ?_⟩
            refine fwd_mono_κ _ _ _ _ h ?_
            intro i hi
            have := hkle i hi
            dsimp only
            omega
          · apply free
            exact hm_stale hz' hf


def LBall (FU GOAL : ℕ) (cols : List ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | e :: l => LB FU GOAL cols e.1 e.2 ∧ LBall FU GOAL cols l

theorem LBall_get (FU GOAL : ℕ) (cols : List ℕ) : ∀ (EL : List (ℕ × ℕ)), LBall FU GOAL cols EL →
    ∀ i < EL.length, LB FU GOAL cols (EL.getD i (0, 0)).1 (EL.getD i (0, 0)).2
  | [], _, i, hi => by simp at hi
  | e :: l, h, i, hi => by
    rcases i with _ | i
    · exact h.1
    · exact LBall_get FU GOAL cols l h.2 i (by simpa using hi)

theorem LB_zero (FU GOAL : ℕ) (cols : List ℕ) (X : ℕ) : LB FU GOAL cols X 0 :=
  fun _ _ _ _ => Nat.zero_le _

theorem ncst_sub (E M u : ℕ) (hE : Nat.land E M = E) (h : ncst E u = true) : ncst M u = true := by
  cases hm : ncst M u
  · have : Nat.land u M = 0 ∨ Nat.land u M = M := by
      unfold ncst at hm
      cases e1 : Nat.beq (Nat.land u M) 0
      · cases e2 : Nat.beq (Nat.land u M) M
        · rw [e1, e2] at hm; exact absurd hm (by decide)
        · exact Or.inr (Nat.eq_of_beq_eq_true e2)
      · exact Or.inl (Nat.eq_of_beq_eq_true e1)
    have e : Nat.land u E = Nat.land (Nat.land u M) E := by
      apply bits_eq; intro j
      simp only [land_eq, Nat.testBit_and]
      rw [tbs hE j]; cases Nat.testBit u j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
    have : ncst E u = false := by
      apply ncst_of
      rw [e]
      rcases this with h0 | h0 <;> rw [h0]
      · left; simp [land_eq]
      · right; rw [land_eq, Nat.and_comm]; exact hE
    rw [this] at h; exact absurd h (by decide)
  · rfl

theorem LB_inh (FU GOAL : ℕ) (cols : List ℕ) (E M B : ℕ) (hE : Nat.land E M = E)
    (h : LB FU GOAL cols E B) : LB FU GOAL cols M B := by
  intro gs o hg he
  refine (h gs o hg he).trans (List.countP_mono_left ?_)
  intro p _ hp
  unfold nk at hp ⊢
  simp only [Bool.and_eq_true] at hp ⊢
  exact ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩

theorem countP_split (E M : ℕ) (hE : Nat.land E M = E) (L : List (ℕ × ℕ)) :
    L.countP (fun p => nk M p && !nk E p) + L.countP (nk E) ≤ L.countP (nk M) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.countP_cons]
    have h : nk E p = true → nk M p = true := by
      unfold nk; simp only [Bool.and_eq_true]
      exact fun hp => ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩
    cases h1 : nk E p <;> cases h2 : nk M p <;> simp only [h1, h2, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and] at h ⊢ <;> simp at h ⊢ <;> omega

def hmB (M : ℕ) (A0 : List Rec) (x : ℕ) : Bool :=
  Nat.beq x 0 || (Nat.beq x M || A0.any (fun a => Nat.beq x a.1 || Nat.beq x (Nat.xor M a.1)))

theorem hmB_sound (M : ℕ) (A0 : List Rec) (x : ℕ) (h : hmB M A0 x = true) : hm M A0.toFinset x := by
  simp only [hmB, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at h
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, List.mem_toFinset.mpr ha, h⟩)

def datOK (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ)) (A0 : List Rec) : Bool :=
  Nat.beq (Nat.land M FU) M &&
  (EL.all (fun e => Nat.beq (Nat.land e.1 M) e.1 && (Nat.ble (K - e.2) 15 && (ncst e.1 Tg && ncst e.1 Tn))) &&
  (Nat.beq (Nat.land PA M) PA && (Nat.beq (Nat.land (Nat.shiftLeft PA Q) M) (Nat.shiftLeft PA Q) &&
  (Nat.beq (sepN Q PA Tg) PA && (Nat.beq (sepN Q PA Tn) PA &&
  (Nat.beq (Nat.land GOAL M) Tg && (Nat.beq Tn (Nat.xor M Tg) && (!(Nat.beq Tg 0) && (!(Nat.beq Tg M) &&
  (Nat.beq LIM (pkL (EL.map (fun e => K - e.2 + 16))) && (Nat.beq GD (pkL (EL.map (fun _ => 16))) &&
  (A0.all (vrB M EL) && cols.all (fun u => hmB M A0 (Nat.land u M))))))))))))))

theorem nbeq {x y : ℕ} (h : (!(Nat.beq x y)) = true) : x ≠ y := by
  intro e; rw [e, Nat.beq_refl] at h; exact absurd h (by decide)

theorem getD_mem {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem entry (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ))
    (A0 : List Rec) (hsub : LBall FU GOAL cols EL)
    (hd : datOK FU GOAL cols Q M PA Tg Tn LIM GD K EL A0 = true) (hnd : A0.Nodup)
    (hs : (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true) :
    LB FU GOAL cols M (K + 1) := by
  intro gs o hg he
  by_contra hlt
  have hle : (opl FU gs cols).countP (nk M) ≤ K := by omega
  simp only [datOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hd
  obtain ⟨hFU, hEL, hPA1, hPA2, hTg, hTn, hT, hTn', hT0, hTM, hLIM, hGD, hA0, hcols⟩ := hd
  set n := EL.length
  set es : ℕ → ℕ := fun i => (EL.getD i (0, 0)).1
  set B : ℕ → ℕ := fun i => (EL.getD i (0, 0)).2
  have hEi : ∀ i < n, Nat.land (es i) M = es i ∧ K - B i ≤ 15 ∧ ncst (es i) Tg = true ∧ ncst (es i) Tn = true := by
    intro i hi
    have := hEL _ (getD_mem EL (0, 0) i hi)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hes : ∀ i < n, Nat.land (es i) M = es i := fun i hi => (hEi i hi).1
  have hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true := by
    intro p hp
    constructor
    · have := congrArg (fun t => Nat.testBit t p) hPA1
      simp only [land_eq, Nat.testBit_and, hp, Bool.true_and] at this; exact this
    · have := congrArg (fun t => Nat.testBit t (p + Q)) hPA2
      simp only [land_eq, Nat.shiftLeft_eq', Nat.testBit_and] at this
      have e : Nat.testBit (Nat.shiftLeft PA Q) (p + Q) = true := by
        rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft]; simp [hp]
      rw [Nat.shiftLeft_eq'] at e
      rw [e, Bool.true_and] at this; exact this
  have hv : ∀ w ∈ A0, VR M n es w := fun w hw => vrB_sound M EL w (hA0 w hw)
  have hw : ∀ u ∈ cols, hm M A0.toFinset (Nat.land u M) := fun u hu => hmB_sound M A0 _ (hcols u hu)
  have hsim := simM FU M n es Tg Tn GOAL hFU hes hT hTn' (nbeq hT0) (nbeq hTM)
    (fun i hi => ⟨(hEi i hi).2.2.1, (hEi i hi).2.2.2⟩) o gs hg cols A0.toFinset
    (fun a ha => hv a (List.mem_toFinset.mp ha)) hw he
  have hf : fwd M n (GG Tg Tn n) K A0.toFinset (fun i => K - B i) := by
    refine fwd_le (fwd_mono_κ _ _ _ _ hsim ?_) hle
    intro i hi
    have h1 := countP_split (es i) M (hes i hi) (opl FU gs cols)
    have h2 := LBall_get FU GOAL cols EL hsub i hi gs o hg he
    show _ ≤ K - B i
    have h3 : B i ≤ (opl FU gs cols).countP (nk (es i)) := h2
    omega
  have hLIM' : LIM = pk n (fun i => (K - B i) + 16) := by
    rw [hLIM, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp only [B]
    rw [List.getD_eq_getElem _ _ hi]
  have hGD' : GD = pk n (fun _ => 16) := by
    rw [hGD, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rw [hLIM', hGD'] at hs
  exact no_fwd Q M PA Tg Tn n K es (fun i => K - B i) hes hPA hTg hTn (fun i hi => (hEi i hi).2.1)
    A0 hnd hv hs hf


open PEqualNP.MetaComplexity

def bin (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

theorem isBin_bin (g : Gate) (h : isBin g = true) : bin g = true := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at h <;> rfl

theorem opl_le (FU : ℕ) (p : ℕ × ℕ → Bool) : ∀ (gs : List Gate) (w : List ℕ),
    (opl FU gs w).countP p ≤ (gs.filter bin).length
  | [], _ => by simp [opl]
  | g :: gs, w => by
    have ih := opl_le FU p gs (stepN FU w g)
    show ((if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)).countP p ≤ _
    rw [List.countP_append, List.filter_cons]
    cases hb : isBin g
    · rw [if_neg (by decide), List.countP_nil, Nat.zero_add]
      split
      · simp only [List.length_cons]; omega
      · exact ih
    · rw [if_pos rfl, if_pos (isBin_bin g hb), List.length_cons]
      have : ([opv w g]).countP p ≤ 1 := by
        rw [List.countP_cons, List.countP_nil]; split <;> simp
      omega

def bk (k : ℕ) (z : ℕ) : Bool := Nat.testBit z k

theorem rd_bit (w : List ℕ) (i k : ℕ) : (w.map (bk k)).getD i false = bk k (rdN w i) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [bk]

theorem foldr_and_bit (FU : ℕ) (l : List ℕ) (k : ℕ) (hk : Nat.testBit FU k = true) :
    bk k (l.foldr Nat.land FU) = (l.map (bk k)).all id := by
  induction l with
  | nil => exact hk
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.all_cons, ← ih]
    simp [bk, land_eq]

theorem foldr_or_bit (l : List ℕ) (k : ℕ) : bk k (l.foldr Nat.lor 0) = (l.map (bk k)).any id := by
  induction l with
  | nil => simp [bk]
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.any_cons, ← ih]
    simp [bk, lor_eq]

theorem act_bit (FU : ℕ) (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    g.op.eval (g.inputs.map fun i => (w.map (bk k)).getD i false) = bk k (actN FU w g) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only at hop
  simp only [rd_bit]
  rcases hop with rfl | rfl | rfl
  · simp only [GateOp.eval, actN, foldr_and_bit FU _ k hk, List.map_map]; rfl
  · simp only [GateOp.eval, actN, foldr_or_bit, List.map_map]; rfl
  · simp only [GateOp.eval, actN]
    cases ins with
    | nil => simp [bk, xor_eq, Nat.testBit_xor, hk]
    | cons i t => simp [bk, xor_eq, Nat.testBit_xor, hk]

theorem fold_bit (FU : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    ∀ w : List ℕ, gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)])
      (w.map (bk k)) = (gs.foldl (stepN FU) w).map (bk k) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons]
    rw [← ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (stepN FU w g)]
    congr 1
    simp only [stepN, List.map_append, List.map_cons, List.map_nil]
    rw [act_bit FU w g (hg g (List.mem_cons_self ..)) k hk]

theorem act_sub (FU : ℕ) (w : List ℕ) (hw : ∀ u ∈ w, Nat.land u FU = u) (g : Gate) :
    Nat.land (actN FU w g) FU = actN FU w g := by
  have hs : ∀ x, Nat.land x FU = x ↔ ∀ j, Nat.testBit x j = true → Nat.testBit FU j = true := by
    intro x; constructor
    · intro h j hj; rw [tbs h j] at hj; simp only [Bool.and_eq_true] at hj; exact hj.2
    · intro h; apply bits_eq; intro j; rw [land_eq, Nat.testBit_and]
      cases e : Nat.testBit x j
      · rfl
      · rw [h j e]; rfl
  have hrd : ∀ i, ∀ j, Nat.testBit (rdN w i) j = true → Nat.testBit FU j = true :=
    fun i => (hs _).mp (rd_sub hw i)
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.land FU) FU = (ins.map (rdN w)).foldr Nat.land FU
    rw [hs]
    intro j hj
    induction ins with
    | nil => exact hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ih hj.2
  | or =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.lor 0) FU = (ins.map (rdN w)).foldr Nat.lor 0
    rw [hs]
    intro j hj
    induction ins with
    | nil => simp at hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hrd i j h
      · exact ih h
  | not =>
    show Nat.land (Nat.xor FU ((ins.map (rdN w)).headD 0)) FU = Nat.xor FU ((ins.map (rdN w)).headD 0)
    rw [hs]
    intro j hj
    simp only [xor_eq, Nat.testBit_xor] at hj
    cases e : Nat.testBit FU j
    · rw [e] at hj
      simp only [Bool.false_bne] at hj
      exfalso
      cases ins with
      | nil => simp at hj
      | cons i t => simp only [List.map_cons, List.headD_cons] at hj; rw [hrd i j hj] at e; exact absurd e (by decide)
    · rfl
  | mod m => show Nat.land 0 FU = 0; simp [land_eq]
  | maj => show Nat.land 0 FU = 0; simp [land_eq]

theorem fold_sub (FU : ℕ) (gs : List Gate) : ∀ w : List ℕ, (∀ u ∈ w, Nat.land u FU = u) →
    ∀ u ∈ gs.foldl (stepN FU) w, Nat.land u FU = u := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact act_sub FU w hw g

def pt (cols : List ℕ) (k : ℕ) : Fin 6 → Bool := fun i => Nat.testBit (cols.getD i.val 0) k

theorem lowerN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 6 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h6 : cols.length = 6)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    m ≤ (gs.filter bin).length := by
  have hcs' : ∀ u ∈ cols, Nat.land u FU = u := by
    intro u hu
    have := List.all_eq_true.mp hcs u hu
    exact Nat.eq_of_beq_eq_true this
  have hout : rdN (gs.foldl (stepN FU) cols) o = GOAL := by
    apply bits_eq
    intro k
    by_cases hk : k < Q2
    · have hk' : Nat.testBit FU k = true := by rw [hFU]; simp [hk]
      have e1 : List.ofFn (pt cols k) = cols.map (bk k) := by
        apply List.ext_getElem
        · simp [h6]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_map, pt, bk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
          rfl
      have e2 := he (pt cols k)
      rw [e1] at e2
      unfold Circuit.eval Circuit.wires at e2
      simp only at e2
      rw [fold_bit FU gs hg k hk' cols, rd_bit] at e2
      rw [← hs k hk]
      exact e2
    · have hk' : Nat.testBit FU k = false := by rw [hFU]; simp [hk]
      have h1 := rd_sub (fold_sub FU gs cols hcs') o
      rw [← h1, ← hG, land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, hk']
      simp
  have := hroot gs o hg hout
  exact this.trans (opl_le FU _ gs cols)

theorem reduceN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 6 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h6 : cols.length = 6)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU (m - 1))
    (wit : Circuit) (hw1 : Monotone2 wit) (hw2 : wit.size = m)
    (hw3 : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x)
    (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  by_cases hnot : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, hmem, hop⟩ := hnot
    have hlt : (gs.filter bin).length < gs.length :=
      (List.length_filter_lt_length_iff_exists (p := bin)).mpr ⟨g, hmem, by simp [bin, hop]⟩
    have hb := lowerN FU GOAL Q2 (m - 1) cols target hFU h6 hs hcs hG hroot gs o hg computes
    refine ⟨wit, hw1, ?_, hw3⟩
    change gs.length ≤ s at size
    omega
  · refine ⟨⟨gs, o⟩, ?_, size, computes⟩
    intro g hmem
    obtain ⟨hop, hl⟩ := hg g hmem
    refine ⟨?_, hl⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨g, hmem, h⟩ hnot


theorem LB_weak (FU GOAL : ℕ) (cols : List ℕ) (X B B' : ℕ) (hb : B ≤ B') (h : LB FU GOAL cols X B') :
    LB FU GOAL cols X B := fun gs o hg he => hb.trans (h gs o hg he)

theorem fu_bits (Q2 : ℕ) : ∀ k, Nat.testBit (2 ^ Q2 - 1) k = decide (k < Q2) :=
  fun k => Nat.testBit_two_pow_sub_one Q2 k

theorem goN_succ_false (Q M PA Tg Tn LIM GD k : ℕ) (l : List Rec) (ks : ℕ) (h1 : finN Tg Tn l = false)
    (h2 : (kidsN Q M PA LIM GD k l ks).all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    goN Q M PA Tg Tn LIM GD (k + 1) l ks = false := by
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
  simp only [goN, h1, Bool.false_or]
  rw [List.any_eq_false]
  intro c hc
  simp [h2 c hc]

theorem downN (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ))
    (h1 : X.all (fun c => !finN Tg Tn c.1) = true)
    (h2 : (X.flatMap (fun c => kidsN Q M PA LIM GD k c.1 c.2)).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  rw [List.all_eq_true] at h1 ⊢
  intro c hc
  rw [List.all_flatMap, List.all_eq_true] at h2
  have := goN_succ_false Q M PA Tg Tn LIM GD k c.1 c.2 (by simpa using h1 c hc) (h2 c hc)
  simp [this]

theorem all_step {α : Type} (X : List α) (p : α → Bool) (a c : ℕ)
    (h1 : ((X.drop a).take c).all p = true) (h2 : (X.drop (a + c)).all p = true) :
    (X.drop a).all p = true := by
  rw [← List.take_append_drop c (X.drop a), List.all_append, h1, List.drop_drop, h2]
  rfl

theorem starts_of (Q M PA Tg Tn LIM GD K : ℕ) (A0 : List Rec)
    (h : ((startsN Q PA LIM GD K A0).map (fun l => (l, 0))).all
      (fun c => !goN Q M PA Tg Tn LIM GD K c.1 c.2) = true) :
    (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true := by
  rw [List.all_map] at h
  exact h

theorem seg1 {α : Type} (X : List α) (p : α → Bool) (j : ℕ) (d : α) (h : p (X.getD j d) = true) :
    ((X.drop j).take 1).all p = true := by
  induction X generalizing j with
  | nil => simp
  | cons x X ih =>
    rcases j with _ | j
    · simpa using h
    · exact ih j (by simpa using h)

theorem split1 (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ)) (j : ℕ)
    (h1 : finN Tg Tn (X.getD j ([], 0)).1 = false)
    (h2 : (kidsN Q M PA LIM GD k (X.getD j ([], 0)).1 (X.getD j ([], 0)).2).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    ((X.drop j).take 1).all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  apply seg1 X _ j ([], 0)
  rw [goN_succ_false Q M PA Tg Tn LIM GD k _ _ h1 h2]
  rfl

def keepF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      (chk LIM GD (ks + (cvr z + cr)) && (frN M z S && g (z :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + cr))) && (frN M z S && g (z :: a :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr b + cr))) && (frN M z S && g (z :: b :: r) ks)))) ||
  (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))) && (frN M z S && g (z :: a :: b :: r) ks))))))

def pairF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  keepF g Q M PA LIM GD k r.length S a b (rAnd a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rOr a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rAn M a b) r c0 cr ks ||
   keepF g Q M PA LIM GD k r.length S a b (rNa M a b) r c0 cr ks))

def pairsF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    List (Rec × Rec × List Rec) → Bool
  | [] => false
  | q :: qs => pairF g Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
      (ks + Nat.lor (cvr q.1) (cvr q.2.1)) || pairsF g Q M PA LIM GD k S ks qs

def goF (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || pairsF (goF Q M PA Tg Tn LIM GD k) Q M PA LIM GD k l ks (duo l)

theorem cond_any {α : Type} (c : Bool) (x : α) (f : α → Bool) : (cond c [x] ([] : List α)).any f = (c && f x) := by
  cases c <;> simp

theorem keepF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec)
    (c0 cr ks : ℕ) :
    keepF g Q M PA LIM GD k n S a b z r c0 cr ks =
      (cond (frN M z S) (keepN Q PA LIM GD k n a b z r c0 cr ks) []).any (fun c => g c.1 c.2) := by
  cases hf : frN M z S
  · simp [keepF, hf]
  · simp only [Bool.cond_true, keepN, List.any_append, cond_any, keepF, hf, Bool.true_and, Bool.and_assoc]

theorem pairsF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    ∀ D : List (Rec × Rec × List Rec), pairsF g Q M PA LIM GD k S ks D =
      (D.flatMap (fun q => optsN Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
        (ks + Nat.lor (cvr q.1) (cvr q.2.1)))).any (fun c => g c.1 c.2) := by
  intro D
  induction D with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.any_append, ← ih]
    simp only [pairsF, pairF, optsN, ops3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.any_append, keepF_eq]

theorem goF_eq (Q M PA Tg Tn LIM GD : ℕ) (k : ℕ) :
    ∀ l ks, goF Q M PA Tg Tn LIM GD k l ks = goN Q M PA Tg Tn LIM GD k l ks := by
  induction k with
  | zero => intro l ks; rfl
  | succ k ih =>
    intro l ks
    have e : goF Q M PA Tg Tn LIM GD k = goN Q M PA Tg Tn LIM GD k := by funext l ks; exact ih l ks
    simp only [goF, goN, e]
    rw [pairsF_eq]
    rfl

theorem allF {X : List (List Rec × ℕ)} (Q M PA Tg Tn LIM GD k : ℕ)
    (h : X.all (fun c => !goF Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true := by
  simpa [goF_eq] using h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Q : ℕ := 50

def Q2 : ℕ := 100

def FU : ℕ := 2 ^ Q2 - 1

def GOAL : ℕ := 0x3ffffffffffff

def M_6 : ℕ := 0xc6000b0007003de000f000

def M_13 : ℕ := 0x300051002880cf001e000f00

def M_21 : ℕ := 0x300015000a803f0001e000f0

def M_27 : ℕ := 0xc20049002400fc001e000f

def M_131 : ℕ := 0x200000001998000000010fff

def M_133 : ℕ := 0x10003330000000021ffe0000

def M_139 : ℕ := 0x800001815400000001f0ff

def M_141 : ℕ := 0x4302a800000003e1fe0000

def M_147 : ℕ := 0x800001540c00000001ff0f

def M_149 : ℕ := 0x42a81800000003fe1e0000

def M_155 : ℕ := 0x20000000ccc000000001fff0

def M_157 : ℕ := 0x1001998000000003ffe00000

def M_161 : ℕ := 0x2390071103888cf001e000f00

def M_165 : ℕ := 0xba0017200b903f0001e000f0

def M_166 : ℕ := 0x500d6880b4407003de000f000

def M_171 : ℕ := 0xce004f002700ffe01ff00f

def M_175 : ℕ := 0x300855042a80ff021fe10ff0

def M_178 : ℕ := 0x53400d9006c80cf001e000f00

def M_181 : ℕ := 0x201d22059102c00fc001e000f

def M_182 : ℕ := 0x8740115808ac03f0001e000f0

def M_185 : ℕ := 0x10087774222000021ffe0000

def M_187 : ℕ := 0x2ab0000001998ffc000010fff

def M_193 : ℕ := 0x4ee85e20200003fe1e0000

def M_195 : ℕ := 0x701900001540fc0fc0001ff0f

def M_197 : ℕ := 0x100ddd8622000003ffe00000

def M_199 : ℕ := 0xd64000000ccc3ff000001fff0

def M_201 : ℕ := 0x200844443bb8000000010fff

def M_203 : ℕ := 0x29b0033300000ffc21ffe0000

def M_209 : ℕ := 0x8c4047742c00000001ff0f

def M_211 : ℕ := 0x70152a8180003c0fffe1e0000

def M_213 : ℕ := 0x200c4406eec000000001fff0

def M_215 : ℕ := 0xd540199800003ff03ffe00000

def M_217 : ℕ := 0x20800001dddc00000001ffff

def M_218 : ℕ := 0x1043bbb800000003fffe0000

def M_221 : ℕ := 0x2bb0877743bb8ffc21fff0fff

def M_225 : ℕ := 0x701dee85f742fc0fffe1fff0f

def M_227 : ℕ := 0xd740ddd86eec3ff03ffe1fff0

def M_229 : ℕ := 0xfefb00001dddffffc0001ffff

def M_231 : ℕ := 0xfdf73bbb80003fffffffe0000

def cols : List ℕ := [0x2bb0877743bb8ffc21fff0fff, 0x8c2ef06ef837730ffe1fff0ff, 0x701dee85f742fc0fffe1fff0f, 0xd740ddd86eec3ff03ffe1fff0, 0xfefb00001dddffffc0001ffff, 0xfdf73bbb80003fffffffe0000]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3938510976 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def PA_6 : ℕ := 0x318000c000

def Tg_6 : ℕ := 0x3003de000f000

def Tn_6 : ℕ := 0xc6000b0004000000000000

def LIM_6 : ℕ := 0

def GD_6 : ℕ := 0

def EL_6 : List (ℕ × ℕ) := []

def A_6 : List Rec := [(0x4000200030001e000f000, 0, 0), (0x8000010007003c0000f000, 0, 0), (0x4200080003003de0000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_6 : datOK FU GOAL cols Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 EL_6 A_6 = true := by
  decide +kernel

theorem n_6 : A_6.Nodup := by
  decide +kernel

def X_6 : List (List Rec × ℕ) := (startsN Q PA_6 LIM_6 GD_6 3 A_6).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_6_1 : (X_6.drop 1).all (fun c => !goN Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_6_0 : ((X_6.drop 0).take 1).all (fun c => !goN Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 c.1 c.2) = true :=
  allF Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 (by decide +kernel)

theorem R_6_0 : (X_6.drop 0).all (fun c => !goN Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 c.1 c.2) = true :=
  all_step X_6 _ 0 1 C_6_0 R_6_1

theorem s_6 : (startsN Q PA_6 LIM_6 GD_6 3 A_6).all (fun l => !goN Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 l 0) = true :=
  starts_of Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 A_6 R_6_0

theorem e6 : LB FU GOAL cols M_6 4 :=
  entry FU GOAL cols Q M_6 PA_6 Tg_6 Tn_6 LIM_6 GD_6 3 EL_6 A_6 trivial d_6 n_6 s_6

def PA_13 : ℕ := 0xc0014000a00

def Tg_13 : ℕ := 0xcf001e000f00

def Tn_13 : ℕ := 0x300051002880000000000000

def LIM_13 : ℕ := 0

def GD_13 : ℕ := 0

def EL_13 : List (ℕ × ℕ) := []

def A_13 : List Rec := [(0x40002000c0001e000f00, 0, 0), (0x200000000880cf0000000f00, 0, 0), (0x100011000000cf001e000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_13 : datOK FU GOAL cols Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 EL_13 A_13 = true := by
  decide +kernel

theorem n_13 : A_13.Nodup := by
  decide +kernel

def X_13 : List (List Rec × ℕ) := (startsN Q PA_13 LIM_13 GD_13 3 A_13).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_13_1 : (X_13.drop 1).all (fun c => !goN Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_13_0 : ((X_13.drop 0).take 1).all (fun c => !goN Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 c.1 c.2) = true :=
  allF Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 (by decide +kernel)

theorem R_13_0 : (X_13.drop 0).all (fun c => !goN Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 c.1 c.2) = true :=
  all_step X_13 _ 0 1 C_13_0 R_13_1

theorem s_13 : (startsN Q PA_13 LIM_13 GD_13 3 A_13).all (fun l => !goN Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 l 0) = true :=
  starts_of Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 A_13 R_13_0

theorem e13 : LB FU GOAL cols M_13 4 :=
  entry FU GOAL cols Q M_13 PA_13 Tg_13 Tn_13 LIM_13 GD_13 3 EL_13 A_13 trivial d_13 n_13 s_13

def PA_21 : ℕ := 0xc00014000a0

def Tg_21 : ℕ := 0x3f0001e000f0

def Tn_21 : ℕ := 0x300015000a80000000000000

def LIM_21 : ℕ := 0

def GD_21 : ℕ := 0

def EL_21 : List (ℕ × ℕ) := []

def A_21 : List Rec := [(0x4000200300001e000f0, 0, 0), (0x2000000008803f00000000f0, 0, 0), (0x1000110000003f0001e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_21 : datOK FU GOAL cols Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 EL_21 A_21 = true := by
  decide +kernel

theorem n_21 : A_21.Nodup := by
  decide +kernel

def X_21 : List (List Rec × ℕ) := (startsN Q PA_21 LIM_21 GD_21 3 A_21).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_21_1 : (X_21.drop 1).all (fun c => !goN Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_21_0 : ((X_21.drop 0).take 1).all (fun c => !goN Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 c.1 c.2) = true :=
  allF Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 (by decide +kernel)

theorem R_21_0 : (X_21.drop 0).all (fun c => !goN Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 c.1 c.2) = true :=
  all_step X_21 _ 0 1 C_21_0 R_21_1

theorem s_21 : (startsN Q PA_21 LIM_21 GD_21 3 A_21).all (fun l => !goN Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 l 0) = true :=
  starts_of Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 A_21 R_21_0

theorem e21 : LB FU GOAL cols M_21 4 :=
  entry FU GOAL cols Q M_21 PA_21 Tg_21 Tn_21 LIM_21 GD_21 3 EL_21 A_21 trivial d_21 n_21 s_21

def PA_27 : ℕ := 0x3000120009

def Tg_27 : ℕ := 0xfc001e000f

def Tn_27 : ℕ := 0xc200490024000000000000

def LIM_27 : ℕ := 0

def GD_27 : ℕ := 0

def EL_27 : List (ℕ × ℕ) := []

def A_27 : List Rec := [(0x40002000c0001e000f, 0, 0), (0x800001000400fc0000000f, 0, 0), (0x420008000000fc001e0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_27 : datOK FU GOAL cols Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 EL_27 A_27 = true := by
  decide +kernel

theorem n_27 : A_27.Nodup := by
  decide +kernel

def X_27 : List (List Rec × ℕ) := (startsN Q PA_27 LIM_27 GD_27 3 A_27).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_27_1 : (X_27.drop 1).all (fun c => !goN Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_27_0 : ((X_27.drop 0).take 1).all (fun c => !goN Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 c.1 c.2) = true :=
  allF Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 (by decide +kernel)

theorem R_27_0 : (X_27.drop 0).all (fun c => !goN Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 c.1 c.2) = true :=
  all_step X_27 _ 0 1 C_27_0 R_27_1

theorem s_27 : (startsN Q PA_27 LIM_27 GD_27 3 A_27).all (fun l => !goN Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 l 0) = true :=
  starts_of Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 A_27 R_27_0

theorem e27 : LB FU GOAL cols M_27 4 :=
  entry FU GOAL cols Q M_27 PA_27 Tg_27 Tn_27 LIM_27 GD_27 3 EL_27 A_27 trivial d_27 n_27 s_27

def PA_131 : ℕ := 0x666

def Tg_131 : ℕ := 0x10fff

def Tn_131 : ℕ := 0x200000001998000000000000

def LIM_131 : ℕ := 0

def GD_131 : ℕ := 0

def EL_131 : List (ℕ × ℕ) := []

def A_131 : List Rec := [(0x1100000000100ff, 0, 0), (0x1008000000010f0f, 0, 0), (0x200000000880000000010ff0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_131 : datOK FU GOAL cols Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 EL_131 A_131 = true := by
  decide +kernel

theorem n_131 : A_131.Nodup := by
  decide +kernel

def X_131 : List (List Rec × ℕ) := (startsN Q PA_131 LIM_131 GD_131 3 A_131).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_131_1 : (X_131.drop 1).all (fun c => !goN Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_131_0 : ((X_131.drop 0).take 1).all (fun c => !goN Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 c.1 c.2) = true :=
  allF Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 (by decide +kernel)

theorem R_131_0 : (X_131.drop 0).all (fun c => !goN Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 c.1 c.2) = true :=
  all_step X_131 _ 0 1 C_131_0 R_131_1

theorem s_131 : (startsN Q PA_131 LIM_131 GD_131 3 A_131).all (fun l => !goN Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 l 0) = true :=
  starts_of Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 A_131 R_131_0

theorem e131 : LB FU GOAL cols M_131 4 :=
  entry FU GOAL cols Q M_131 PA_131 Tg_131 Tn_131 LIM_131 GD_131 3 EL_131 A_131 trivial d_131 n_131 s_131

def PA_133 : ℕ := 0xccc0000

def Tg_133 : ℕ := 0x21ffe0000

def Tn_133 : ℕ := 0x100033300000000000000000

def LIM_133 : ℕ := 0

def GD_133 : ℕ := 0

def EL_133 : List (ℕ × ℕ) := []

def A_133 : List Rec := [(0x2200000000201fe0000, 0, 0), (0x2010000000021e1e0000, 0, 0), (0x10001100000000021fe00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_133 : datOK FU GOAL cols Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 EL_133 A_133 = true := by
  decide +kernel

theorem n_133 : A_133.Nodup := by
  decide +kernel

def X_133 : List (List Rec × ℕ) := (startsN Q PA_133 LIM_133 GD_133 3 A_133).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_133_1 : (X_133.drop 1).all (fun c => !goN Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_133_0 : ((X_133.drop 0).take 1).all (fun c => !goN Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 c.1 c.2) = true :=
  allF Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 (by decide +kernel)

theorem R_133_0 : (X_133.drop 0).all (fun c => !goN Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 c.1 c.2) = true :=
  all_step X_133 _ 0 1 C_133_0 R_133_1

theorem s_133 : (startsN Q PA_133 LIM_133 GD_133 3 A_133).all (fun l => !goN Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 l 0) = true :=
  starts_of Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 A_133 R_133_0

theorem e133 : LB FU GOAL cols M_133 4 :=
  entry FU GOAL cols Q M_133 PA_133 Tg_133 Tn_133 LIM_133 GD_133 3 EL_133 A_133 trivial d_133 n_133 s_133

def PA_139 : ℕ := 0x6055

def Tg_139 : ℕ := 0x1f0ff

def Tn_139 : ℕ := 0x8000018154000000000000

def LIM_139 : ℕ := 0

def GD_139 : ℕ := 0

def EL_139 : List (ℕ × ℕ) := []

def A_139 : List Rec := [(0x1100000000100ff, 0, 0), (0x800001000400000001f00f, 0, 0), (0x804000000001f0f0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_139 : datOK FU GOAL cols Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 EL_139 A_139 = true := by
  decide +kernel

theorem n_139 : A_139.Nodup := by
  decide +kernel

def X_139 : List (List Rec × ℕ) := (startsN Q PA_139 LIM_139 GD_139 3 A_139).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_139_1 : (X_139.drop 1).all (fun c => !goN Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_139_0 : ((X_139.drop 0).take 1).all (fun c => !goN Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 c.1 c.2) = true :=
  allF Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 (by decide +kernel)

theorem R_139_0 : (X_139.drop 0).all (fun c => !goN Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 c.1 c.2) = true :=
  all_step X_139 _ 0 1 C_139_0 R_139_1

theorem s_139 : (startsN Q PA_139 LIM_139 GD_139 3 A_139).all (fun l => !goN Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 l 0) = true :=
  starts_of Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 A_139 R_139_0

theorem e139 : LB FU GOAL cols M_139 4 :=
  entry FU GOAL cols Q M_139 PA_139 Tg_139 Tn_139 LIM_139 GD_139 3 EL_139 A_139 trivial d_139 n_139 s_139

def PA_141 : ℕ := 0xc0aa0000

def Tg_141 : ℕ := 0x3e1fe0000

def Tn_141 : ℕ := 0x4302a80000000000000000

def LIM_141 : ℕ := 0

def GD_141 : ℕ := 0

def EL_141 : List (ℕ × ℕ) := []

def A_141 : List Rec := [(0x2200000000201fe0000, 0, 0), (0x42000800000003e01e0000, 0, 0), (0x1008000000003e1e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_141 : datOK FU GOAL cols Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 EL_141 A_141 = true := by
  decide +kernel

theorem n_141 : A_141.Nodup := by
  decide +kernel

def X_141 : List (List Rec × ℕ) := (startsN Q PA_141 LIM_141 GD_141 3 A_141).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_141_1 : (X_141.drop 1).all (fun c => !goN Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_141_0 : ((X_141.drop 0).take 1).all (fun c => !goN Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 c.1 c.2) = true :=
  allF Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 (by decide +kernel)

theorem R_141_0 : (X_141.drop 0).all (fun c => !goN Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 c.1 c.2) = true :=
  all_step X_141 _ 0 1 C_141_0 R_141_1

theorem s_141 : (startsN Q PA_141 LIM_141 GD_141 3 A_141).all (fun l => !goN Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 l 0) = true :=
  starts_of Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 A_141 R_141_0

theorem e141 : LB FU GOAL cols M_141 4 :=
  entry FU GOAL cols Q M_141 PA_141 Tg_141 Tn_141 LIM_141 GD_141 3 EL_141 A_141 trivial d_141 n_141 s_141

def PA_147 : ℕ := 0x5503

def Tg_147 : ℕ := 0x1ff0f

def Tn_147 : ℕ := 0x800001540c000000000000

def LIM_147 : ℕ := 0

def GD_147 : ℕ := 0

def EL_147 : List (ℕ × ℕ) := []

def A_147 : List Rec := [(0x1008000000010f0f, 0, 0), (0x800001000400000001f00f, 0, 0), (0x440000000001ff00, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_147 : datOK FU GOAL cols Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 EL_147 A_147 = true := by
  decide +kernel

theorem n_147 : A_147.Nodup := by
  decide +kernel

def X_147 : List (List Rec × ℕ) := (startsN Q PA_147 LIM_147 GD_147 3 A_147).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_147_1 : (X_147.drop 1).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_147_0 : ((X_147.drop 0).take 1).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true :=
  allF Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 (by decide +kernel)

theorem R_147_0 : (X_147.drop 0).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true :=
  all_step X_147 _ 0 1 C_147_0 R_147_1

theorem s_147 : (startsN Q PA_147 LIM_147 GD_147 3 A_147).all (fun l => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 l 0) = true :=
  starts_of Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 A_147 R_147_0

theorem e147 : LB FU GOAL cols M_147 4 :=
  entry FU GOAL cols Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 EL_147 A_147 trivial d_147 n_147 s_147

def PA_149 : ℕ := 0xaa060000

def Tg_149 : ℕ := 0x3fe1e0000

def Tn_149 : ℕ := 0x42a8180000000000000000

def LIM_149 : ℕ := 0

def GD_149 : ℕ := 0

def EL_149 : List (ℕ × ℕ) := []

def A_149 : List Rec := [(0x2010000000021e1e0000, 0, 0), (0x42000800000003e01e0000, 0, 0), (0x880000000003fe000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_149 : datOK FU GOAL cols Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 EL_149 A_149 = true := by
  decide +kernel

theorem n_149 : A_149.Nodup := by
  decide +kernel

def X_149 : List (List Rec × ℕ) := (startsN Q PA_149 LIM_149 GD_149 3 A_149).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_149_1 : (X_149.drop 1).all (fun c => !goN Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_149_0 : ((X_149.drop 0).take 1).all (fun c => !goN Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 c.1 c.2) = true :=
  allF Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 (by decide +kernel)

theorem R_149_0 : (X_149.drop 0).all (fun c => !goN Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 c.1 c.2) = true :=
  all_step X_149 _ 0 1 C_149_0 R_149_1

theorem s_149 : (startsN Q PA_149 LIM_149 GD_149 3 A_149).all (fun l => !goN Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 l 0) = true :=
  starts_of Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 A_149 R_149_0

theorem e149 : LB FU GOAL cols M_149 4 :=
  entry FU GOAL cols Q M_149 PA_149 Tg_149 Tn_149 LIM_149 GD_149 3 EL_149 A_149 trivial d_149 n_149 s_149

def PA_155 : ℕ := 0x3330

def Tg_155 : ℕ := 0x1fff0

def Tn_155 : ℕ := 0x20000000ccc0000000000000

def LIM_155 : ℕ := 0

def GD_155 : ℕ := 0

def EL_155 : List (ℕ × ℕ) := []

def A_155 : List Rec := [(0x200000000880000000010ff0, 0, 0), (0x804000000001f0f0, 0, 0), (0x440000000001ff00, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_155 : datOK FU GOAL cols Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 EL_155 A_155 = true := by
  decide +kernel

theorem n_155 : A_155.Nodup := by
  decide +kernel

def X_155 : List (List Rec × ℕ) := (startsN Q PA_155 LIM_155 GD_155 3 A_155).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_155_1 : (X_155.drop 1).all (fun c => !goN Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_155_0 : ((X_155.drop 0).take 1).all (fun c => !goN Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 c.1 c.2) = true :=
  allF Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 (by decide +kernel)

theorem R_155_0 : (X_155.drop 0).all (fun c => !goN Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 c.1 c.2) = true :=
  all_step X_155 _ 0 1 C_155_0 R_155_1

theorem s_155 : (startsN Q PA_155 LIM_155 GD_155 3 A_155).all (fun l => !goN Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 l 0) = true :=
  starts_of Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 A_155 R_155_0

theorem e155 : LB FU GOAL cols M_155 4 :=
  entry FU GOAL cols Q M_155 PA_155 Tg_155 Tn_155 LIM_155 GD_155 3 EL_155 A_155 trivial d_155 n_155 s_155

def PA_157 : ℕ := 0x66600000

def Tg_157 : ℕ := 0x3ffe00000

def Tn_157 : ℕ := 0x100199800000000000000000

def LIM_157 : ℕ := 0

def GD_157 : ℕ := 0

def EL_157 : List (ℕ × ℕ) := []

def A_157 : List Rec := [(0x10001100000000021fe00000, 0, 0), (0x1008000000003e1e00000, 0, 0), (0x880000000003fe000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_157 : datOK FU GOAL cols Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 EL_157 A_157 = true := by
  decide +kernel

theorem n_157 : A_157.Nodup := by
  decide +kernel

def X_157 : List (List Rec × ℕ) := (startsN Q PA_157 LIM_157 GD_157 3 A_157).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_157_1 : (X_157.drop 1).all (fun c => !goN Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_157_0 : ((X_157.drop 0).take 1).all (fun c => !goN Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 c.1 c.2) = true :=
  allF Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 (by decide +kernel)

theorem R_157_0 : (X_157.drop 0).all (fun c => !goN Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 c.1 c.2) = true :=
  all_step X_157 _ 0 1 C_157_0 R_157_1

theorem s_157 : (startsN Q PA_157 LIM_157 GD_157 3 A_157).all (fun l => !goN Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 l 0) = true :=
  starts_of Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 A_157 R_157_0

theorem e157 : LB FU GOAL cols M_157 4 :=
  entry FU GOAL cols Q M_157 PA_157 Tg_157 Tn_157 LIM_157 GD_157 3 EL_157 A_157 trivial d_157 n_157 s_157

def PA_161 : ℕ := 0x8e001c000e00

def Tg_161 : ℕ := 0xcf001e000f00

def Tn_161 : ℕ := 0x2390071103888000000000000

def LIM_161 : ℕ := 0x10

def GD_161 : ℕ := 0x10

def EL_161 : List (ℕ × ℕ) := [(M_13, 4)]

def A_161 : List Rec := [(0x2010060103008c0001e000f00, 0, 0), (0x300051002880cf001e000f00, 0, 1), (0x2290000001888cf0000000f00, 0, 0), (0x2190031100000cf001e000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_161 : datOK FU GOAL cols Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 EL_161 A_161 = true := by
  decide +kernel

theorem n_161 : A_161.Nodup := by
  decide +kernel

def X_161 : List (List Rec × ℕ) := (startsN Q PA_161 LIM_161 GD_161 4 A_161).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_161_0 : (X_161.drop 0).all (fun c => !goN Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 c.1 c.2) = true := by
  decide +kernel

theorem s_161 : (startsN Q PA_161 LIM_161 GD_161 4 A_161).all (fun l => !goN Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 l 0) = true :=
  starts_of Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 A_161 R_161_0

theorem e161 : LB FU GOAL cols M_161 5 :=
  entry FU GOAL cols Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 EL_161 A_161 ⟨e13, trivial⟩ d_161 n_161 s_161

def PA_165 : ℕ := 0x2e0001c000e0

def Tg_165 : ℕ := 0x3f0001e000f0

def Tn_165 : ℕ := 0xba0017200b90000000000000

def LIM_165 : ℕ := 0x10

def GD_165 : ℕ := 0x10

def EL_165 : List (ℕ × ℕ) := [(M_21, 4)]

def A_165 : List Rec := [(0x820006200310300001e000f0, 0, 0), (0x300015000a803f0001e000f0, 0, 1), (0xaa00000009903f00000000f0, 0, 0), (0x9a00132000003f0001e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_165 : datOK FU GOAL cols Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 EL_165 A_165 = true := by
  decide +kernel

theorem n_165 : A_165.Nodup := by
  decide +kernel

def X_165 : List (List Rec × ℕ) := (startsN Q PA_165 LIM_165 GD_165 4 A_165).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_165_0 : (X_165.drop 0).all (fun c => !goN Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 c.1 c.2) = true := by
  decide +kernel

theorem s_165 : (startsN Q PA_165 LIM_165 GD_165 4 A_165).all (fun l => !goN Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 l 0) = true :=
  starts_of Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 A_165 R_165_0

theorem e165 : LB FU GOAL cols M_165 5 :=
  entry FU GOAL cols Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 EL_165 A_165 ⟨e21, trivial⟩ d_165 n_165 s_165

def PA_166 : ℕ := 0x10035a000d000

def Tg_166 : ℕ := 0x3003de000f000

def Tn_166 : ℕ := 0x500d6880b4404000000000000

def LIM_166 : ℕ := 0x10

def GD_166 : ℕ := 0x10

def EL_166 : List (ℕ × ℕ) := [(M_6, 4)]

def A_166 : List Rec := [(0xc6000b0007003de000f000, 0, 1), (0x50004880244030001e000f000, 0, 0), (0x5009000014407003c0000f000, 0, 0), (0x5005288080003003de0000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_166 : datOK FU GOAL cols Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 EL_166 A_166 = true := by
  decide +kernel

theorem n_166 : A_166.Nodup := by
  decide +kernel

def X_166 : List (List Rec × ℕ) := (startsN Q PA_166 LIM_166 GD_166 4 A_166).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_166_0 : (X_166.drop 0).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true := by
  decide +kernel

theorem s_166 : (startsN Q PA_166 LIM_166 GD_166 4 A_166).all (fun l => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 l 0) = true :=
  starts_of Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 A_166 R_166_0

theorem e166 : LB FU GOAL cols M_166 5 :=
  entry FU GOAL cols Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 EL_166 A_166 ⟨e6, trivial⟩ d_166 n_166 s_166

def PA_171 : ℕ := 0x338013c009

def Tg_171 : ℕ := 0x300ffe01ff00f

def Tn_171 : ℕ := 0xce004f0024000000000000

def LIM_171 : ℕ := 0x10

def GD_171 : ℕ := 0x10

def EL_171 : List (ℕ × ℕ) := [(M_6, 4)]

def A_171 : List Rec := [(0x80044002000c2001f000f, 1, 0), (0xc000600030003e001f000, 0, 0), (0x800001000700fc0001f00f, 0, 0), (0x420008000300ffe01e0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_171 : datOK FU GOAL cols Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 EL_171 A_171 = true := by
  decide +kernel

theorem n_171 : A_171.Nodup := by
  decide +kernel

def X_171 : List (List Rec × ℕ) := (startsN Q PA_171 LIM_171 GD_171 4 A_171).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_171_0 : (X_171.drop 0).all (fun c => !goN Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 c.1 c.2) = true := by
  decide +kernel

theorem s_171 : (startsN Q PA_171 LIM_171 GD_171 4 A_171).all (fun l => !goN Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 l 0) = true :=
  starts_of Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 A_171 R_171_0

theorem e171 : LB FU GOAL cols M_171 5 :=
  entry FU GOAL cols Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 EL_171 A_171 ⟨e6, trivial⟩ d_171 n_171 s_171

def PA_175 : ℕ := 0xc0215410aa0

def Tg_175 : ℕ := 0xff021fe10ff0

def Tn_175 : ℕ := 0x300855042a80000000000000

def LIM_175 : ℕ := 0x10

def GD_175 : ℕ := 0x10

def EL_175 : List (ℕ × ℕ) := [(M_13, 4)]

def A_175 : List Rec := [(0x804040200300201e100f0, 1, 0), (0x840042000c0021e010f00, 0, 0), (0x200000000880ff0000010ff0, 0, 0), (0x100011000000ff021fe00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_175 : datOK FU GOAL cols Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 4 EL_175 A_175 = true := by
  decide +kernel

theorem n_175 : A_175.Nodup := by
  decide +kernel

def X_175 : List (List Rec × ℕ) := (startsN Q PA_175 LIM_175 GD_175 4 A_175).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_175_0 : (X_175.drop 0).all (fun c => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 4 c.1 c.2) = true := by
  decide +kernel

theorem s_175 : (startsN Q PA_175 LIM_175 GD_175 4 A_175).all (fun l => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 4 l 0) = true :=
  starts_of Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 4 A_175 R_175_0

theorem e175 : LB FU GOAL cols M_175 5 :=
  entry FU GOAL cols Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 4 EL_175 A_175 ⟨e13, trivial⟩ d_175 n_175 s_175

def PA_178 : ℕ := 0x4d0016000b00

def Tg_178 : ℕ := 0xcf001e000f00

def Tn_178 : ℕ := 0x53400d9006c80000000000000

def LIM_178 : ℕ := 0x10

def GD_178 : ℕ := 0x10

def EL_178 : List (ℕ × ℕ) := [(M_13, 4)]

def A_178 : List Rec := [(0x300051002880cf001e000f00, 0, 1), (0x50000c8006400c0001e000f00, 0, 0), (0x5240000004c80cf0000000f00, 0, 0), (0x5140099000000cf001e000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_178 : datOK FU GOAL cols Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 EL_178 A_178 = true := by
  decide +kernel

theorem n_178 : A_178.Nodup := by
  decide +kernel

def X_178 : List (List Rec × ℕ) := (startsN Q PA_178 LIM_178 GD_178 4 A_178).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_178_0 : (X_178.drop 0).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true := by
  decide +kernel

theorem s_178 : (startsN Q PA_178 LIM_178 GD_178 4 A_178).all (fun l => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 l 0) = true :=
  starts_of Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 A_178 R_178_0

theorem e178 : LB FU GOAL cols M_178 5 :=
  entry FU GOAL cols Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 EL_178 A_178 ⟨e13, trivial⟩ d_178 n_178 s_178

def PA_181 : ℕ := 0x740016000b

def Tg_181 : ℕ := 0xfc001e000f

def Tn_181 : ℕ := 0x201d22059102c000000000000

def LIM_181 : ℕ := 0x10

def GD_181 : ℕ := 0x10

def EL_181 : List (ℕ × ℕ) := [(M_27, 4)]

def A_181 : List Rec := [(0x201002050102800c0001e000f, 0, 0), (0xc20049002400fc001e000f, 0, 1), (0x201900001100c00fc0000000f, 0, 0), (0x201522018000000fc001e0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_181 : datOK FU GOAL cols Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 4 EL_181 A_181 = true := by
  decide +kernel

theorem n_181 : A_181.Nodup := by
  decide +kernel

def X_181 : List (List Rec × ℕ) := (startsN Q PA_181 LIM_181 GD_181 4 A_181).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_181_0 : (X_181.drop 0).all (fun c => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 4 c.1 c.2) = true := by
  decide +kernel

theorem s_181 : (startsN Q PA_181 LIM_181 GD_181 4 A_181).all (fun l => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 4 l 0) = true :=
  starts_of Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 4 A_181 R_181_0

theorem e181 : LB FU GOAL cols M_181 5 :=
  entry FU GOAL cols Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 4 EL_181 A_181 ⟨e27, trivial⟩ d_181 n_181 s_181

def PA_182 : ℕ := 0x1d00016000b0

def Tg_182 : ℕ := 0x3f0001e000f0

def Tn_182 : ℕ := 0x8740115808ac0000000000000

def LIM_182 : ℕ := 0x10

def GD_182 : ℕ := 0x10

def EL_182 : List (ℕ × ℕ) := [(M_21, 4)]

def A_182 : List Rec := [(0x300015000a803f0001e000f0, 0, 1), (0x8400104808240300001e000f0, 0, 0), (0x86400000088c03f00000000f0, 0, 0), (0x85401118000003f0001e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_182 : datOK FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 EL_182 A_182 = true := by
  decide +kernel

theorem n_182 : A_182.Nodup := by
  decide +kernel

def X_182 : List (List Rec × ℕ) := (startsN Q PA_182 LIM_182 GD_182 4 A_182).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_182_0 : (X_182.drop 0).all (fun c => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 c.1 c.2) = true := by
  decide +kernel

theorem s_182 : (startsN Q PA_182 LIM_182 GD_182 4 A_182).all (fun l => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 l 0) = true :=
  starts_of Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 A_182 R_182_0

theorem e182 : LB FU GOAL cols M_182 5 :=
  entry FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 EL_182 A_182 ⟨e21, trivial⟩ d_182 n_182 s_182

def PA_185 : ℕ := 0x21ddc0000

def Tg_185 : ℕ := 0x21ffe0000

def Tn_185 : ℕ := 0x100877742220000000000000

def LIM_185 : ℕ := 0x10

def GD_185 : ℕ := 0x10

def EL_185 : List (ℕ × ℕ) := [(M_133, 4)]

def A_185 : List Rec := [(0x806640220000201fe0000, 0, 0), (0x86054202000021e1e0000, 0, 0), (0x10085504220000021fe00000, 0, 0), (0x10003330000000021ffe0000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_185 : datOK FU GOAL cols Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 EL_185 A_185 = true := by
  decide +kernel

theorem n_185 : A_185.Nodup := by
  decide +kernel

def X_185 : List (List Rec × ℕ) := (startsN Q PA_185 LIM_185 GD_185 4 A_185).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_185_0 : (X_185.drop 0).all (fun c => !goN Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 c.1 c.2) = true := by
  decide +kernel

theorem s_185 : (startsN Q PA_185 LIM_185 GD_185 4 A_185).all (fun l => !goN Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 l 0) = true :=
  starts_of Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 A_185 R_185_0

theorem e185 : LB FU GOAL cols M_185 5 :=
  entry FU GOAL cols Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 EL_185 A_185 ⟨e133, trivial⟩ d_185 n_185 s_185

def PA_187 : ℕ := 0xaac000000666

def Tg_187 : ℕ := 0xffc000010fff

def Tn_187 : ℕ := 0x2ab0000001998000000000000

def LIM_187 : ℕ := 0x10

def GD_187 : ℕ := 0x10

def EL_187 : List (ℕ × ℕ) := [(M_131, 4)]

def A_187 : List Rec := [(0x82000000011030c0000100ff, 0, 0), (0x2010000001008c0c000010f0f, 0, 0), (0x200000000880ff0000010ff0, 0, 0), (0x28b0000000000ffc000000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_187 : datOK FU GOAL cols Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 4 EL_187 A_187 = true := by
  decide +kernel

theorem n_187 : A_187.Nodup := by
  decide +kernel

def X_187 : List (List Rec × ℕ) := (startsN Q PA_187 LIM_187 GD_187 4 A_187).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_187_0 : (X_187.drop 0).all (fun c => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 4 c.1 c.2) = true := by
  decide +kernel

theorem s_187 : (startsN Q PA_187 LIM_187 GD_187 4 A_187).all (fun l => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 4 l 0) = true :=
  starts_of Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 4 A_187 R_187_0

theorem e187 : LB FU GOAL cols M_187 5 :=
  entry FU GOAL cols Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 4 EL_187 A_187 ⟨e131, trivial⟩ d_187 n_187 s_187

def PA_193 : ℕ := 0x3ba160000

def Tg_193 : ℕ := 0x3fe1e0000

def Tn_193 : ℕ := 0x4ee85e2020000000000000

def LIM_193 : ℕ := 0x10

def GD_193 : ℕ := 0x10

def EL_193 : List (ℕ × ℕ) := [(M_149, 4)]

def A_193 : List Rec := [(0x86054202000021e1e0000, 0, 0), (0x4e004e00200003e01e0000, 0, 0), (0xcc80620000003fe000000, 0, 0), (0x42a81800000003fe1e0000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_193 : datOK FU GOAL cols Q M_193 PA_193 Tg_193 Tn_193 LIM_193 GD_193 4 EL_193 A_193 = true := by
  decide +kernel

theorem n_193 : A_193.Nodup := by
  decide +kernel

def X_193 : List (List Rec × ℕ) := (startsN Q PA_193 LIM_193 GD_193 4 A_193).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_193_0 : (X_193.drop 0).all (fun c => !goN Q M_193 PA_193 Tg_193 Tn_193 LIM_193 GD_193 4 c.1 c.2) = true := by
  decide +kernel

theorem s_193 : (startsN Q PA_193 LIM_193 GD_193 4 A_193).all (fun l => !goN Q M_193 PA_193 Tg_193 Tn_193 LIM_193 GD_193 4 l 0) = true :=
  starts_of Q M_193 PA_193 Tg_193 Tn_193 LIM_193 GD_193 4 A_193 R_193_0

theorem e193 : LB FU GOAL cols M_193 5 :=
  entry FU GOAL cols Q M_193 PA_193 Tg_193 Tn_193 LIM_193 GD_193 4 EL_193 A_193 ⟨e149, trivial⟩ d_193 n_193 s_193

def PA_195 : ℕ := 0x1c06400005503

def Tg_195 : ℕ := 0x3c0fc0001ff0f

def Tn_195 : ℕ := 0x701900001540c000000000000

def LIM_195 : ℕ := 0x10

def GD_195 : ℕ := 0x10

def EL_195 : List (ℕ × ℕ) := [(M_147, 4)]

def A_195 : List Rec := [(0x2010000001008c0c000010f0f, 0, 0), (0x800001000700fc0001f00f, 0, 0), (0x5000000004403c0000001ff00, 0, 0), (0x7011000000003c0fc00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_195 : datOK FU GOAL cols Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 EL_195 A_195 = true := by
  decide +kernel

theorem n_195 : A_195.Nodup := by
  decide +kernel

def X_195 : List (List Rec × ℕ) := (startsN Q PA_195 LIM_195 GD_195 4 A_195).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_195_0 : (X_195.drop 0).all (fun c => !goN Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 c.1 c.2) = true := by
  decide +kernel

theorem s_195 : (startsN Q PA_195 LIM_195 GD_195 4 A_195).all (fun l => !goN Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 l 0) = true :=
  starts_of Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 A_195 R_195_0

theorem e195 : LB FU GOAL cols M_195 5 :=
  entry FU GOAL cols Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 EL_195 A_195 ⟨e147, trivial⟩ d_195 n_195 s_195

def PA_197 : ℕ := 0x377600000

def Tg_197 : ℕ := 0x3ffe00000

def Tn_197 : ℕ := 0x100ddd862200000000000000

def LIM_197 : ℕ := 0x10

def GD_197 : ℕ := 0x10

def EL_197 : List (ℕ × ℕ) := [(M_157, 4)]

def A_197 : List Rec := [(0x10085504220000021fe00000, 0, 0), (0xd048602000003e1e00000, 0, 0), (0xcc80620000003fe000000, 0, 0), (0x1001998000000003ffe00000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_197 : datOK FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 EL_197 A_197 = true := by
  decide +kernel

theorem n_197 : A_197.Nodup := by
  decide +kernel

def X_197 : List (List Rec × ℕ) := (startsN Q PA_197 LIM_197 GD_197 4 A_197).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_197_0 : (X_197.drop 0).all (fun c => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 c.1 c.2) = true := by
  decide +kernel

theorem s_197 : (startsN Q PA_197 LIM_197 GD_197 4 A_197).all (fun l => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 l 0) = true :=
  starts_of Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 A_197 R_197_0

theorem e197 : LB FU GOAL cols M_197 5 :=
  entry FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 EL_197 A_197 ⟨e157, trivial⟩ d_197 n_197 s_197

def PA_199 : ℕ := 0x3590000003330

def Tg_199 : ℕ := 0x3ff000001fff0

def Tn_199 : ℕ := 0xd64000000ccc0000000000000

def LIM_199 : ℕ := 0x10

def GD_199 : ℕ := 0x10

def EL_199 : List (ℕ × ℕ) := [(M_155, 4)]

def A_199 : List Rec := [(0x200000000880ff0000010ff0, 0, 0), (0x840000000804330000001f0f0, 0, 0), (0x5000000004403c0000001ff00, 0, 0), (0xd440000000003ff0000000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_199 : datOK FU GOAL cols Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 EL_199 A_199 = true := by
  decide +kernel

theorem n_199 : A_199.Nodup := by
  decide +kernel

def X_199 : List (List Rec × ℕ) := (startsN Q PA_199 LIM_199 GD_199 4 A_199).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_199_0 : (X_199.drop 0).all (fun c => !goN Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 c.1 c.2) = true := by
  decide +kernel

theorem s_199 : (startsN Q PA_199 LIM_199 GD_199 4 A_199).all (fun l => !goN Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 l 0) = true :=
  starts_of Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 A_199 R_199_0

theorem e199 : LB FU GOAL cols M_199 5 :=
  entry FU GOAL cols Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 EL_199 A_199 ⟨e155, trivial⟩ d_199 n_199 s_199

def PA_201 : ℕ := 0x10eee

def Tg_201 : ℕ := 0x10fff

def Tn_201 : ℕ := 0x200844443bb8000000000000

def LIM_201 : ℕ := 0x10

def GD_201 : ℕ := 0x10

def EL_201 : List (ℕ × ℕ) := [(M_131, 4)]

def A_201 : List Rec := [(0x8044403300000000100ff, 0, 0), (0x840443028000000010f0f, 0, 0), (0x200844042a80000000010ff0, 0, 0), (0x200000001998000000010fff, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_201 : datOK FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 EL_201 A_201 = true := by
  decide +kernel

theorem n_201 : A_201.Nodup := by
  decide +kernel

def X_201 : List (List Rec × ℕ) := (startsN Q PA_201 LIM_201 GD_201 4 A_201).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_201_0 : (X_201.drop 0).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 c.1 c.2) = true := by
  decide +kernel

theorem s_201 : (startsN Q PA_201 LIM_201 GD_201 4 A_201).all (fun l => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 l 0) = true :=
  starts_of Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 A_201 R_201_0

theorem e201 : LB FU GOAL cols M_201 5 :=
  entry FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 EL_201 A_201 ⟨e131, trivial⟩ d_201 n_201 s_201

def PA_203 : ℕ := 0xa6c00ccc0000

def Tg_203 : ℕ := 0xffc21ffe0000

def Tn_203 : ℕ := 0x29b0033300000000000000000

def LIM_203 : ℕ := 0x10

def GD_203 : ℕ := 0x10

def EL_203 : List (ℕ × ℕ) := [(M_133, 4)]

def A_203 : List Rec := [(0x82000220000030c201fe0000, 0, 0), (0x2010020100000c0c21e1e0000, 0, 0), (0x100011000000ff021fe00000, 0, 0), (0x28b0000000000ffc000000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_203 : datOK FU GOAL cols Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 EL_203 A_203 = true := by
  decide +kernel

theorem n_203 : A_203.Nodup := by
  decide +kernel

def X_203 : List (List Rec × ℕ) := (startsN Q PA_203 LIM_203 GD_203 4 A_203).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_203_0 : (X_203.drop 0).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true := by
  decide +kernel

theorem s_203 : (startsN Q PA_203 LIM_203 GD_203 4 A_203).all (fun l => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 l 0) = true :=
  starts_of Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 A_203 R_203_0

theorem e203 : LB FU GOAL cols M_203 5 :=
  entry FU GOAL cols Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 EL_203 A_203 ⟨e133, trivial⟩ d_203 n_203 s_203

def PA_209 : ℕ := 0x1dd0b

def Tg_209 : ℕ := 0x1ff0f

def Tn_209 : ℕ := 0x8c4047742c000000000000

def LIM_209 : ℕ := 0x10

def GD_209 : ℕ := 0x10

def EL_209 : List (ℕ × ℕ) := [(M_147, 4)]

def A_209 : List Rec := [(0x840443028000000010f0f, 0, 0), (0x8c0047002400000001f00f, 0, 0), (0xc4006640000000001ff00, 0, 0), (0x800001540c00000001ff0f, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_209 : datOK FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 EL_209 A_209 = true := by
  decide +kernel

theorem n_209 : A_209.Nodup := by
  decide +kernel

def X_209 : List (List Rec × ℕ) := (startsN Q PA_209 LIM_209 GD_209 4 A_209).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_209_0 : (X_209.drop 0).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 c.1 c.2) = true := by
  decide +kernel

theorem s_209 : (startsN Q PA_209 LIM_209 GD_209 4 A_209).all (fun l => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 l 0) = true :=
  starts_of Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 A_209 R_209_0

theorem e209 : LB FU GOAL cols M_209 5 :=
  entry FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 EL_209 A_209 ⟨e147, trivial⟩ d_209 n_209 s_209

def PA_211 : ℕ := 0x1c054aa060000

def Tg_211 : ℕ := 0x3c0fffe1e0000

def Tn_211 : ℕ := 0x70152a8180000000000000000

def LIM_211 : ℕ := 0x10

def GD_211 : ℕ := 0x10

def EL_211 : List (ℕ × ℕ) := [(M_149, 4)]

def A_211 : List Rec := [(0x2010020100000c0c21e1e0000, 0, 0), (0x420008000300ffe01e0000, 0, 0), (0x5000088000003c003fe000000, 0, 0), (0x7011000000003c0fc00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_211 : datOK FU GOAL cols Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 EL_211 A_211 = true := by
  decide +kernel

theorem n_211 : A_211.Nodup := by
  decide +kernel

def X_211 : List (List Rec × ℕ) := (startsN Q PA_211 LIM_211 GD_211 4 A_211).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_211_0 : (X_211.drop 0).all (fun c => !goN Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 c.1 c.2) = true := by
  decide +kernel

theorem s_211 : (startsN Q PA_211 LIM_211 GD_211 4 A_211).all (fun l => !goN Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 l 0) = true :=
  starts_of Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 A_211 R_211_0

theorem e211 : LB FU GOAL cols M_211 5 :=
  entry FU GOAL cols Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 EL_211 A_211 ⟨e149, trivial⟩ d_211 n_211 s_211

def PA_213 : ℕ := 0x1bbb0

def Tg_213 : ℕ := 0x1fff0

def Tn_213 : ℕ := 0x200c4406eec0000000000000

def LIM_213 : ℕ := 0x10

def GD_213 : ℕ := 0x10

def EL_213 : List (ℕ × ℕ) := [(M_155, 4)]

def A_213 : List Rec := [(0x200844042a80000000010ff0, 0, 0), (0xc0406824000000001f0f0, 0, 0), (0xc4006640000000001ff00, 0, 0), (0x20000000ccc000000001fff0, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_213 : datOK FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 EL_213 A_213 = true := by
  decide +kernel

theorem n_213 : A_213.Nodup := by
  decide +kernel

def X_213 : List (List Rec × ℕ) := (startsN Q PA_213 LIM_213 GD_213 4 A_213).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_213_0 : (X_213.drop 0).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 c.1 c.2) = true := by
  decide +kernel

theorem s_213 : (startsN Q PA_213 LIM_213 GD_213 4 A_213).all (fun l => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 l 0) = true :=
  starts_of Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 A_213 R_213_0

theorem e213 : LB FU GOAL cols M_213 5 :=
  entry FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 EL_213 A_213 ⟨e155, trivial⟩ d_213 n_213 s_213

def PA_215 : ℕ := 0x3550066600000

def Tg_215 : ℕ := 0x3ff03ffe00000

def Tn_215 : ℕ := 0xd540199800000000000000000

def LIM_215 : ℕ := 0x10

def GD_215 : ℕ := 0x10

def EL_215 : List (ℕ × ℕ) := [(M_157, 4)]

def A_215 : List Rec := [(0x100011000000ff021fe00000, 0, 0), (0x84001008000033003e1e00000, 0, 0), (0x5000088000003c003fe000000, 0, 0), (0xd440000000003ff0000000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_215 : datOK FU GOAL cols Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 EL_215 A_215 = true := by
  decide +kernel

theorem n_215 : A_215.Nodup := by
  decide +kernel

def X_215 : List (List Rec × ℕ) := (startsN Q PA_215 LIM_215 GD_215 4 A_215).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_215_0 : (X_215.drop 0).all (fun c => !goN Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 c.1 c.2) = true := by
  decide +kernel

theorem s_215 : (startsN Q PA_215 LIM_215 GD_215 4 A_215).all (fun l => !goN Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 l 0) = true :=
  starts_of Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 A_215 R_215_0

theorem e215 : LB FU GOAL cols M_215 5 :=
  entry FU GOAL cols Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 EL_215 A_215 ⟨e157, trivial⟩ d_215 n_215 s_215

def PA_217 : ℕ := 0x7777

def Tg_217 : ℕ := 0x1ffff

def Tn_217 : ℕ := 0x20800001dddc000000000000

def LIM_217 : ℕ := 0x94a52

def GD_217 : ℕ := 0x84210

def EL_217 : List (ℕ × ℕ) := [(M_131, 4), (M_139, 4), (M_147, 4), (M_155, 4)]

def A_217 : List Rec := [(0x200000001998000000010fff, 0, 1), (0x800001815400000001f0ff, 0, 0x20), (0x800001540c00000001ff0f, 0, 0x400), (0x20000000ccc000000001fff0, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_217 : datOK FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 EL_217 A_217 = true := by
  decide +kernel

theorem n_217 : A_217.Nodup := by
  decide +kernel

def X_217 : List (List Rec × ℕ) := (startsN Q PA_217 LIM_217 GD_217 6 A_217).map (fun l => (l, 0))

def X_217_0 : List (List Rec × ℕ) := kidsN Q M_217 PA_217 LIM_217 GD_217 5 (X_217.getD 0 ([], 0)).1 (X_217.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_217_0_3 : (X_217_0.drop 6).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_217_0_2 : ((X_217_0.drop 4).take 2).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  allF Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 (by decide +kernel)

theorem R_217_0_2 : (X_217_0.drop 4).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  all_step X_217_0 _ 4 2 C_217_0_2 R_217_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_217_0_1 : ((X_217_0.drop 2).take 2).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  allF Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 (by decide +kernel)

theorem R_217_0_1 : (X_217_0.drop 2).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  all_step X_217_0 _ 2 2 C_217_0_1 R_217_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_217_0_0 : ((X_217_0.drop 0).take 2).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  allF Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 (by decide +kernel)

theorem R_217_0_0 : (X_217_0.drop 0).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 c.1 c.2) = true :=
  all_step X_217_0 _ 0 2 C_217_0_0 R_217_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_217_1 : (X_217.drop 1).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_217_0 : finN Tg_217 Tn_217 (X_217.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_217_0 : ((X_217.drop 0).take 1).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 c.1 c.2) = true :=
  split1 Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 5 X_217 0 F_217_0 R_217_0_0

theorem R_217_0 : (X_217.drop 0).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 c.1 c.2) = true :=
  all_step X_217 _ 0 1 C_217_0 R_217_1

theorem s_217 : (startsN Q PA_217 LIM_217 GD_217 6 A_217).all (fun l => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 l 0) = true :=
  starts_of Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 A_217 R_217_0

theorem e217 : LB FU GOAL cols M_217 7 :=
  entry FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 6 EL_217 A_217 ⟨e131, e139, e147, e155, trivial⟩ d_217 n_217 s_217

def PA_218 : ℕ := 0xeeee0000

def Tg_218 : ℕ := 0x3fffe0000

def Tn_218 : ℕ := 0x1043bbb80000000000000000

def LIM_218 : ℕ := 0x94a52

def GD_218 : ℕ := 0x84210

def EL_218 : List (ℕ × ℕ) := [(M_133, 4), (M_141, 4), (M_149, 4), (M_157, 4)]

def A_218 : List Rec := [(0x10003330000000021ffe0000, 0, 1), (0x4302a800000003e1fe0000, 0, 0x20), (0x42a81800000003fe1e0000, 0, 0x400), (0x1001998000000003ffe00000, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_218 : datOK FU GOAL cols Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 EL_218 A_218 = true := by
  decide +kernel

theorem n_218 : A_218.Nodup := by
  decide +kernel

def X_218 : List (List Rec × ℕ) := (startsN Q PA_218 LIM_218 GD_218 6 A_218).map (fun l => (l, 0))

def X_218_0 : List (List Rec × ℕ) := kidsN Q M_218 PA_218 LIM_218 GD_218 5 (X_218.getD 0 ([], 0)).1 (X_218.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_218_0_3 : (X_218_0.drop 6).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_218_0_2 : ((X_218_0.drop 4).take 2).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  allF Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 (by decide +kernel)

theorem R_218_0_2 : (X_218_0.drop 4).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  all_step X_218_0 _ 4 2 C_218_0_2 R_218_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_218_0_1 : ((X_218_0.drop 2).take 2).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  allF Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 (by decide +kernel)

theorem R_218_0_1 : (X_218_0.drop 2).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  all_step X_218_0 _ 2 2 C_218_0_1 R_218_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_218_0_0 : ((X_218_0.drop 0).take 2).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  allF Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 (by decide +kernel)

theorem R_218_0_0 : (X_218_0.drop 0).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 c.1 c.2) = true :=
  all_step X_218_0 _ 0 2 C_218_0_0 R_218_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_218_1 : (X_218.drop 1).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_218_0 : finN Tg_218 Tn_218 (X_218.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_218_0 : ((X_218.drop 0).take 1).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 c.1 c.2) = true :=
  split1 Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 5 X_218 0 F_218_0 R_218_0_0

theorem R_218_0 : (X_218.drop 0).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 c.1 c.2) = true :=
  all_step X_218 _ 0 1 C_218_0 R_218_1

theorem s_218 : (startsN Q PA_218 LIM_218 GD_218 6 A_218).all (fun l => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 l 0) = true :=
  starts_of Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 A_218 R_218_0

theorem e218 : LB FU GOAL cols M_218 7 :=
  entry FU GOAL cols Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 6 EL_218 A_218 ⟨e133, e141, e149, e157, trivial⟩ d_218 n_218 s_218

def PA_221 : ℕ := 0xaec21ddd0eee

def Tg_221 : ℕ := 0xffc21fff0fff

def Tn_221 : ℕ := 0x2bb0877743bb8000000000000

def LIM_221 : ℕ := 0x139ca5294a52

def GD_221 : ℕ := 0x108421084210

def EL_221 : List (ℕ × ℕ) := [(M_203, 5), (M_201, 5), (M_187, 5), (M_185, 5), (M_175, 5), (M_165, 5), (M_161, 5), (M_13, 4), (M_21, 4)]

def A_221 : List Rec := [(0x82080664033030c201ff00ff, 0x840000000, 0), (0x2010860543028c0c21e1f0f0f, 0x10002000000, 0), (0x300855042a80ff021fe10ff0, 0, 0x10800100000), (0x2ab0000001998ffc000010fff, 0x8000, 0x400), (0x29b0033300000ffc21ffe0000, 0x20, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_221 : datOK FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 EL_221 A_221 = true := by
  decide +kernel

theorem n_221 : A_221.Nodup := by
  decide +kernel

def X_221 : List (List Rec × ℕ) := (startsN Q PA_221 LIM_221 GD_221 7 A_221).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_1 : (X_221.drop 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0 : ((X_221.drop 0).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0 : (X_221.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221 _ 0 1 C_221_0 R_221_1

theorem s_221 : (startsN Q PA_221 LIM_221 GD_221 7 A_221).all (fun l => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 l 0) = true :=
  starts_of Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 A_221 R_221_0

theorem e221 : LB FU GOAL cols M_221 8 :=
  entry FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 EL_221 A_221 ⟨e203, e201, e187, e185, e175, e165, e161, e13, e21, trivial⟩ d_221 n_221 s_221

def PA_225 : ℕ := 0x1c077ba17dd0b

def Tg_225 : ℕ := 0x3c0fffe1fff0f

def Tn_225 : ℕ := 0x701dee85f742c000000000000

def LIM_225 : ℕ := 0x139ca5294a52

def GD_225 : ℕ := 0x108421084210

def EL_225 : List (ℕ × ℕ) := [(M_211, 5), (M_209, 5), (M_195, 5), (M_193, 5), (M_181, 5), (M_171, 5), (M_166, 5), (M_6, 4), (M_27, 4)]

def A_225 : List Rec := [(0x2010860543028c0c21e1f0f0f, 0x840000000, 0), (0xce004f002700ffe01ff00f, 0, 0x10802000000), (0x5000cc8066403c003fe01ff00, 0x10000100000, 0), (0x701900001540fc0fc0001ff0f, 0x8000, 0x400), (0x70152a8180003c0fffe1e0000, 0x20, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_225 : datOK FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 EL_225 A_225 = true := by
  decide +kernel

theorem n_225 : A_225.Nodup := by
  decide +kernel

def X_225 : List (List Rec × ℕ) := (startsN Q PA_225 LIM_225 GD_225 7 A_225).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_225_1 : (X_225.drop 1).all (fun c => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_225_0 : ((X_225.drop 0).take 1).all (fun c => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 c.1 c.2) = true :=
  allF Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 (by decide +kernel)

theorem R_225_0 : (X_225.drop 0).all (fun c => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 c.1 c.2) = true :=
  all_step X_225 _ 0 1 C_225_0 R_225_1

theorem s_225 : (startsN Q PA_225 LIM_225 GD_225 7 A_225).all (fun l => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 l 0) = true :=
  starts_of Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 A_225 R_225_0

theorem e225 : LB FU GOAL cols M_225 8 :=
  entry FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 EL_225 A_225 ⟨e211, e209, e195, e193, e181, e171, e166, e6, e27, trivial⟩ d_225 n_225 s_225

def PA_227 : ℕ := 0x35d037761bbb0

def Tg_227 : ℕ := 0x3ff03ffe1fff0

def Tn_227 : ℕ := 0xd740ddd86eec0000000000000

def LIM_227 : ℕ := 0x139ca5294a52

def GD_227 : ℕ := 0x108421084210

def EL_227 : List (ℕ × ℕ) := [(M_215, 5), (M_213, 5), (M_199, 5), (M_197, 5), (M_182, 5), (M_175, 5), (M_178, 5), (M_13, 4), (M_21, 4)]

def A_227 : List Rec := [(0x300855042a80ff021fe10ff0, 0, 0x10802000000), (0x8400d048682433003e1e1f0f0, 0x840000000, 0), (0x5000cc8066403c003fe01ff00, 0x10000100000, 0), (0xd64000000ccc3ff000001fff0, 0x8000, 0x400), (0xd540199800003ff03ffe00000, 0x20, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_227 : datOK FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 EL_227 A_227 = true := by
  decide +kernel

theorem n_227 : A_227.Nodup := by
  decide +kernel

def X_227 : List (List Rec × ℕ) := (startsN Q PA_227 LIM_227 GD_227 7 A_227).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_227_1 : (X_227.drop 1).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_227_0 : ((X_227.drop 0).take 1).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 c.1 c.2) = true :=
  allF Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 (by decide +kernel)

theorem R_227_0 : (X_227.drop 0).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 c.1 c.2) = true :=
  all_step X_227 _ 0 1 C_227_0 R_227_1

theorem s_227 : (startsN Q PA_227 LIM_227 GD_227 7 A_227).all (fun l => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 l 0) = true :=
  starts_of Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 A_227 R_227_0

theorem e227 : LB FU GOAL cols M_227 8 :=
  entry FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 7 EL_227 A_227 ⟨e215, e213, e199, e197, e182, e175, e178, e13, e21, trivial⟩ d_227 n_227 s_227

def PA_229 : ℕ := 0x3fbec00007777

def Tg_229 : ℕ := 0x3fffc0001ffff

def Tn_229 : ℕ := 0xfefb00001dddc000000000000

def LIM_229 : ℕ := 0x10

def GD_229 : ℕ := 0x10

def EL_229 : List (ℕ × ℕ) := [(M_217, 7)]

def A_229 : List Rec := [(0x2ab0000001998ffc000010fff, 0, 0), (0x8c2a00001815730fc0001f0ff, 0, 0), (0x701900001540fc0fc0001ff0f, 0, 0), (0xd64000000ccc3ff000001fff0, 0, 0), (0xfcf3000000003fffc00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_229 : datOK FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 EL_229 A_229 = true := by
  decide +kernel

theorem n_229 : A_229.Nodup := by
  decide +kernel

def X_229 : List (List Rec × ℕ) := (startsN Q PA_229 LIM_229 GD_229 7 A_229).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_229_0 : (X_229.drop 0).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 c.1 c.2) = true := by
  decide +kernel

theorem s_229 : (startsN Q PA_229 LIM_229 GD_229 7 A_229).all (fun l => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 l 0) = true :=
  starts_of Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 A_229 R_229_0

theorem e229 : LB FU GOAL cols M_229 8 :=
  entry FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 EL_229 A_229 ⟨e217, trivial⟩ d_229 n_229 s_229

def PA_231 : ℕ := 0x3f7dceeee0000

def Tg_231 : ℕ := 0x3fffffffe0000

def Tn_231 : ℕ := 0xfdf73bbb80000000000000000

def LIM_231 : ℕ := 0x10

def GD_231 : ℕ := 0x10

def EL_231 : List (ℕ × ℕ) := [(M_218, 7)]

def A_231 : List Rec := [(0x29b0033300000ffc21ffe0000, 0, 0), (0x8c26302a8000330ffe1fe0000, 0, 0), (0x70152a8180003c0fffe1e0000, 0, 0), (0xd540199800003ff03ffe00000, 0, 0), (0xfcf3000000003fffc00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_231 : datOK FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 EL_231 A_231 = true := by
  decide +kernel

theorem n_231 : A_231.Nodup := by
  decide +kernel

def X_231 : List (List Rec × ℕ) := (startsN Q PA_231 LIM_231 GD_231 7 A_231).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0 : (X_231.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true := by
  decide +kernel

theorem s_231 : (startsN Q PA_231 LIM_231 GD_231 7 A_231).all (fun l => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 l 0) = true :=
  starts_of Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 A_231 R_231_0

theorem e231 : LB FU GOAL cols M_231 8 :=
  entry FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 EL_231 A_231 ⟨e218, trivial⟩ d_231 n_231 s_231

def PA_top : ℕ := 0x3ffffffffffff

def Tg_top : ℕ := 0x3ffffffffffff

def Tn_top : ℕ := 0xffffffffffffc000000000000

def LIM_top : ℕ := 0x118c631

def GD_top : ℕ := 0x1084210

def EL_top : List (ℕ × ℕ) := [(M_231, 8), (M_229, 8), (M_227, 8), (M_221, 8), (M_225, 8)]

def A_top : List Rec := [(0x2bb0877743bb8ffc21fff0fff, 0, 0x8000), (0x8c2ef06ef837730ffe1fff0ff, 0, 0), (0x701dee85f742fc0fffe1fff0f, 0, 0x100000), (0xd740ddd86eec3ff03ffe1fff0, 0, 0x400), (0xfefb00001dddffffc0001ffff, 0, 0x20), (0xfdf73bbb80003fffffffe0000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 EL_top A_top = true := by
  decide +kernel

theorem n_top : A_top.Nodup := by
  decide +kernel

def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 9 A_top).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_1 : (X_top.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0 : ((X_top.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top _ 0 1 C_top_0 R_top_1

theorem s_top : (startsN Q PA_top LIM_top GD_top 9 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 A_top R_top_0

theorem etop : LB FU GOAL cols FU 10 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 EL_top A_top ⟨e231, e229, e227, e221, e225, trivial⟩ d_top n_top s_top

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem wit_mono : Monotone2 wit := by
  simp [Monotone2, wit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem samp : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x :=
  reduceN FU GOAL Q2 11 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop wit wit_mono rfl wit_ok s h

end PEqualNP.Outside.L_meta_93250

theorem PEqualNP.Outside.L_meta_93250 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3938510976 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3938510976 * 2 ^ 32 + 3900702720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93250.solve
