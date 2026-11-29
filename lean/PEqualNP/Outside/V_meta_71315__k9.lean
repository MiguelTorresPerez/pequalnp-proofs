import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_71315__k9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bop (d : Bool) (a b : ℕ) : ℕ := if d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.lor_comm, Nat.land_comm]

theorem bop_self (d : Bool) (a : ℕ) : bop d a a = a := by
  cases d <;> simp [bop]

theorem bop_bit (d : Bool) (a b i : ℕ) :
    (bop d a b).testBit i = if d then (a.testBit i || b.testBit i) else (a.testBit i && b.testBit i) := by
  cases d <;> simp [bop]

def Rch (m T : ℕ) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨ (∃ a ∈ S, Rch m T q (insert (a ^^^ m) S)) ∨
      (∃ d a b, a ∈ S ∧ b ∈ S ∧ Rch m T q (insert (bop d a b) S))

theorem Rch.fin {m T q : ℕ} {S : Set ℕ} (h : T ∈ S) : Rch m T q S := by
  cases q with
  | zero => unfold Rch; exact h
  | succ q => unfold Rch; exact Or.inl h

theorem Rch.neg {m T q : ℕ} {S : Set ℕ} (a : ℕ) (ha : a ∈ S) (h : Rch m T q (insert (a ^^^ m) S)) :
    Rch m T (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inl ⟨a, ha, h⟩)

theorem Rch.two {m T q : ℕ} {S : Set ℕ} (d : Bool) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
    (h : Rch m T q (insert (bop d a b) S)) : Rch m T (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inr ⟨d, a, b, ha, hb, h⟩)

theorem Rch.rec' {m T : ℕ} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h1 : ∀ q S a, a ∈ S → Rch m T q (insert (a ^^^ m) S) → M q (insert (a ^^^ m) S) → M (q + 1) S)
    (h2 : ∀ q S d a b, a ∈ S → b ∈ S → Rch m T q (insert (bop d a b) S) →
      M q (insert (bop d a b) S) → M (q + 1) S) :
    ∀ q S, Rch m T q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; unfold Rch at h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold Rch at h
    rcases h with h | ⟨a, ha, h⟩ | ⟨d, a, b, ha, hb, h⟩
    · exact h0 _ S h
    · exact h1 q S a ha h (ih _ h)
    · exact h2 q S d a b ha hb h (ih _ h)

theorem Rch.mono {m T q : ℕ} {S : Set ℕ} (h : Rch m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T q' S' := by
  refine Rch.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T q' S')
    ?_ ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S a ha _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .neg a (hS ha) (ih (by omega) (Set.insert_subset_insert hS))
  · intro q S d a b ha hb _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .two d a b (hS ha) (hS hb) (ih (by omega) (Set.insert_subset_insert hS))

def Fr (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, t, S => t = 0 ∧ S = {T}
  | k + 1, t, S => (∃ s a U, t = s + 1 ∧ S = insert a U ∧ Fr m T k s (insert (a ^^^ m) U)) ∨
      (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧ Fr m T k t (insert (bop d a b) U))

theorem Fr.last {m T : ℕ} : Fr m T 0 0 {T} := by
  unfold Fr; exact ⟨rfl, rfl⟩

theorem Fr.neg {m T k t : ℕ} {U : Finset ℕ} (a : ℕ) (h : Fr m T k t (insert (a ^^^ m) U)) :
    Fr m T (k + 1) (t + 1) (insert a U) := by
  unfold Fr; exact Or.inl ⟨t, a, U, rfl, rfl, h⟩

theorem Fr.two {m T k t : ℕ} {U : Finset ℕ} (d : Bool) (a b : ℕ) (hab : a ≠ b)
    (h : Fr m T k t (insert (bop d a b) U)) : Fr m T (k + 1) t (insert a (insert b U)) := by
  unfold Fr; exact Or.inr ⟨d, a, b, U, hab, rfl, h⟩

theorem Fr.rec' {m T : ℕ} {M : ℕ → ℕ → Finset ℕ → Prop}
    (h0 : M 0 0 {T})
    (h1 : ∀ k t U a, Fr m T k t (insert (a ^^^ m) U) → M k t (insert (a ^^^ m) U) →
      M (k + 1) (t + 1) (insert a U))
    (h2 : ∀ k t U d a b, a ≠ b → Fr m T k t (insert (bop d a b) U) → M k t (insert (bop d a b) U) →
      M (k + 1) t (insert a (insert b U))) :
    ∀ k t S, Fr m T k t S → M k t S := by
  intro k
  induction k with
  | zero => intro t S h; unfold Fr at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | succ k ih =>
    intro t S h
    unfold Fr at h
    rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
    · exact h1 k s U a h (ih _ _ h)
    · exact h2 k t U d a b hab h (ih _ _ h)

theorem Fr.rch {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : Rch m T k (S : Set ℕ) := by
  refine Fr.rec' (M := fun k _ S => Rch m T k (S : Set ℕ)) ?_ ?_ ?_ k t S h
  · exact .fin (by simp)
  · intro k t U a _ ih
    refine .neg a (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  · intro k t U d a b _ _ ih
    refine .two d a b (by simp) (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Rch.fr {m T q : ℕ} {S : Set ℕ} (h : Rch m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 := by
  refine Rch.rec' (M := fun q S => ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0)
    ?_ ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, 0, {T}, by simpa using h, .last⟩
  · intro q S a ha _ ih
    obtain ⟨k, hk, t, S1, hS1, hF⟩ := ih
    by_cases hv : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_,
        .neg a (by rwa [Finset.insert_erase hv])⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, t, S1, ?_, hF⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3
  · intro q S d a b ha hb _ ih
    obtain ⟨k, hk, t, S1, hS1, hF⟩ := ih
    by_cases hv : bop d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        refine ⟨k, by omega, t, S1, ?_, hF⟩
        intro x hx
        have h3 := hS1 hx
        rw [bop_self] at h3
        simp only [Set.mem_insert_iff] at h3
        rcases h3 with rfl | h3
        · exact ha
        · exact h3
      · refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (bop d a b))), ?_,
          .two d a b hab (by rwa [Finset.insert_erase hv])⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · have h3 := hS1 h1
          simp only [Set.mem_insert_iff] at h3
          tauto
    · refine ⟨k, by omega, t, S1, ?_, hF⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl (m : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = m}

theorem mem_Cl {m x : ℕ} {S : Finset ℕ} : x ∈ Cl m S ↔ x ∈ S ∨ x = 0 ∨ x = m := Iff.rfl

theorem fresh_neg {m T k t a : ℕ} {U : Finset ℕ}
    (hm : ∀ q < k + 1, ¬ Rch m T q (Cl m (insert a U))) (hF : Fr m T k t (insert (a ^^^ m) U)) :
    a ^^^ m ∉ Cl m (insert a U) ∧ ∀ q < k, ¬ Rch m T q (Cl m (insert (a ^^^ m) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) (hF.rch.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (Finset.mem_insert_of_mem hx)
  · intro q hq hr
    refine hm (q + 1) (by omega) (.neg a (Or.inl (Finset.mem_insert_self a U)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fresh_two {m T k t a b : ℕ} {d : Bool} {U : Finset ℕ}
    (hm : ∀ q < k + 1, ¬ Rch m T q (Cl m (insert a (insert b U))))
    (hF : Fr m T k t (insert (bop d a b) U)) :
    bop d a b ∉ Cl m (insert a (insert b U)) ∧ ∀ q < k, ¬ Rch m T q (Cl m (insert (bop d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) (hF.rch.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (by simp [hx])
  · intro q hq hr
    refine hm (q + 1) (by omega) (.two d a b (Or.inl (by simp)) (Or.inl (by simp)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fr_size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S →
    (∀ q < k, ¬ Rch m T q (Cl m S)) → S.card + t ≤ k + 1 := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => (∀ q < k, ¬ Rch m T q (Cl m S)) → S.card + t ≤ k + 1)
    ?_ ?_ ?_ k t S h
  · intro _; simp
  · intro k t U a hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_neg hm hF
    have h1 := ih hm'
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a U
    omega
  · intro k t U d a b _ hF ih hm
    obtain ⟨hv, hm'⟩ := fresh_two hm hF
    have h1 := ih hm'
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

theorem fr_t {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : t ≤ k := by
  refine Fr.rec' (M := fun k t _ => t ≤ k) (le_refl 0) ?_ ?_ k t S h
  · intro k t U a _ ih; omega
  · intro k t U d a b _ _ ih; omega

def spb (P t w i : ℕ) : Bool :=
  if t = 0 then (w.testBit i && !w.testBit (P + i)) else (w.testBit i != w.testBit (P + i))

theorem fr_cov {m T P : ℕ} (hm : ∀ i < P, m.testBit i = true ∧ m.testBit (P + i) = true)
    (hT : ∀ i < P, T.testBit i = true ∧ T.testBit (P + i) = false) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → ∀ i < P, ∃ w ∈ S, spb P t w i = true := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => ∀ i < P, ∃ w ∈ S, spb P t w i = true) ?_ ?_ ?_ k t S h
  · intro i hi
    refine ⟨T, Finset.mem_singleton_self T, ?_⟩
    simp [spb, (hT i hi).1, (hT i hi).2]
  · intro k t U a hF ih i hi
    obtain ⟨w, hw, hs⟩ := ih i hi
    have hs' : (w.testBit i != w.testBit (P + i)) = true := by
      revert hs
      unfold spb
      by_cases ht : t = 0 <;> simp only [ht, ite_true, ite_false] <;>
        cases w.testBit i <;> cases w.testBit (P + i) <;> simp
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨a, Finset.mem_insert_self a U, ?_⟩
      revert hs'
      simp only [spb, Nat.testBit_xor, (hm i hi).1, (hm i hi).2, Nat.add_one_ne_zero, ite_false]
      cases a.testBit i <;> cases a.testBit (P + i) <;> simp
    · refine ⟨w, Finset.mem_insert_of_mem hw, ?_⟩
      simp only [spb, Nat.add_one_ne_zero, ite_false]
      exact hs'
  · intro k t U d a b _ hF ih i hi
    obtain ⟨w, hw, hs⟩ := ih i hi
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases ha : spb P t a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold spb
        simp only [bop_bit]
        by_cases ht : t = 0 <;> simp only [ht, ite_true, ite_false] <;> cases d <;>
          simp only [ite_true, ite_false, Bool.false_eq_true] <;>
          cases a.testBit i <;> cases a.testBit (P + i) <;> cases b.testBit i <;>
          cases b.testBit (P + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩

def sd (P t w : ℕ) : ℕ :=
  if t = 0 then w &&& ((w >>> P) ^^^ (2 ^ P - 1)) &&& (2 ^ P - 1) else (w ^^^ (w >>> P)) &&& (2 ^ P - 1)

theorem sd_bit (P t w i : ℕ) : (sd P t w).testBit i = (decide (i < P) && spb P t w i) := by
  unfold sd spb
  by_cases ht : t = 0 <;> simp only [ht, ite_true, ite_false] <;>
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] <;>
    by_cases hi : i < P <;> simp only [hi, decide_true, decide_false] <;>
    cases w.testBit i <;> cases w.testBit (P + i) <;> simp

def orf (P t : ℕ) (l : List ℕ) : ℕ := l.foldr (fun w acc => sd P t w ||| acc) 0

def cov (P t : ℕ) (l : List ℕ) : Bool := decide (orf P t l = 2 ^ P - 1)

theorem orf_bit (P t i : ℕ) (l : List ℕ) :
    (orf P t l).testBit i = l.any (fun w => (sd P t w).testBit i) := by
  induction l with
  | nil => simp [orf]
  | cons w l ih =>
    simp only [orf, List.foldr_cons, Nat.testBit_or, List.any_cons] at ih ⊢
    rw [ih]

theorem cov_ok {P t : ℕ} {l : List ℕ} (h : ∀ i < P, ∃ w ∈ l, spb P t w i = true) :
    cov P t l = true := by
  unfold cov
  rw [decide_eq_true_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [orf_bit, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < P
  · obtain ⟨w, hw, hs⟩ := h i hi
    rw [decide_eq_true hi, List.any_eq_true]
    exact ⟨w, hw, by rw [sd_bit, hs, decide_eq_true hi]; rfl⟩
  · simp [sd_bit, hi]

section S
variable (m T P : ℕ)

def nw (v : ℕ) (l : List ℕ) : Bool :=
  !(decide (v = 0)) && !(decide (v = m)) && !(l.any fun x => decide (x = v))

def rmv (a b : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => !(decide (x = a)) && !(decide (x = b))

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => decide (x = T)
  | _ => false

def kd (R : ℕ → List ℕ → Bool) (t v a b : ℕ) (r : List ℕ) : Bool :=
  R t (v :: r) && R t (v :: a :: r) && R t (v :: b :: r) && R t (v :: a :: b :: r)

def kn (R : ℕ → List ℕ → Bool) (t v a : ℕ) (r : List ℕ) : Bool :=
  R t (v :: r) && R t (v :: a :: r)

def m2 (R : ℕ → List ℕ → Bool) (t a b : ℕ) (l : List ℕ) (d : Bool) : Bool :=
  !(nw m (bop d a b) l) || kd R t (bop d a b) a b (rmv a b l)

def m1 (R : ℕ → List ℕ → Bool) (t a : ℕ) (l : List ℕ) : Bool :=
  match t with
  | 0 => true
  | s + 1 => !(nw m (a ^^^ m) l) || kn R s (a ^^^ m) a (rmv a a l)

def stp (k : ℕ) (R : ℕ → List ℕ → Bool) (t : ℕ) (l : List ℕ) : Bool :=
  decide (k + 2 < l.length + t) || !(cov P t l) ||
    l.all fun a => m1 m R t a l &&
      l.all fun b => !(decide (a < b)) || (m2 m R t a b l false && m2 m R t a b l true)

def srch (k : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun t l => !(decide (t = 0) && isT T l))
    (fun k R => stp m P k R) k

end S

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, List.mem_filter]

theorem nw_ok {m v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl m S) :
    nw m v l = true := by
  simp only [mem_Cl, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (l.any fun x => decide (x = v)) = false := by
    rw [List.any_eq_false]
    intro x hx e
    simp only [decide_eq_true_eq] at e
    subst e
    exact h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp [nw, h2, h3, h4]

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem pick1 {l : List ℕ} {U : Finset ℕ} {a v : ℕ} {R : List ℕ → Prop} (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a a l)) (h2 : R (v :: a :: rmv a a l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvr : v ∉ rmv a a l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a a l := fun h => (mem_rmv.1 h).2.1 rfl
  have hr : (rmv a a l).Nodup := hl.filter _
  by_cases haU : a ∈ U
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]

theorem pick2 {l : List ℕ} {U : Finset ℕ} {a b v : ℕ} {R : List ℕ → Prop} (hab : a ≠ b) (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a b l)) (h2 : R (v :: a :: rmv a b l)) (h3 : R (v :: b :: rmv a b l))
    (h4 : R (v :: a :: b :: rmv a b l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hb : b ∈ l := (hS b).2 (Or.inr (Or.inl rfl))
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvb : v ≠ b := fun e => hv (e ▸ hb)
  have hvr : v ∉ rmv a b l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a b l := fun h => (mem_rmv.1 h).2.1 rfl
  have hbr : b ∉ rmv a b l := fun h => (mem_rmv.1 h).2.2 rfl
  have hr : (rmv a b l).Nodup := hl.filter _
  by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
  · refine ⟨_, ?_, ?_, h4⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hva, hvb, hvr⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hab, har⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h3⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hvb, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]

theorem srch_sound {m T P : ℕ} (hm : ∀ i < P, m.testBit i = true ∧ m.testBit (P + i) = true)
    (hT : ∀ i < P, T.testBit i = true ∧ T.testBit (P + i) = false) :
    ∀ (k t : ℕ) (l : List ℕ), l.Nodup → srch m T P k t l = true →
      ¬ (Fr m T k t l.toFinset ∧ ∀ q < k, ¬ Rch m T q (Cl m l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro t l hl hs ⟨hF, _⟩
    have e : srch m T P 0 t l = !(decide (t = 0) && isT T l) := rfl
    rw [e] at hs
    unfold Fr at hF
    obtain ⟨rfl, hS⟩ := hF
    have hl1 : l = [T] := nodup_single hl hS
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro t l hl hs ⟨hF, hmin⟩
    have e : srch m T P (k + 1) t l = stp m P k (srch m T P k) t l := rfl
    rw [e] at hs
    have hsz := fr_size hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : cov P t l = true := by
      apply cov_ok
      intro i hi
      obtain ⟨w, hw, hs'⟩ := fr_cov hm hT hF i hi
      exact ⟨w, List.mem_toFinset.1 hw, hs'⟩
    unfold stp at hs
    have hall : (l.all fun a => m1 m (srch m T P k) t a l &&
        l.all fun b => !(decide (a < b)) ||
          (m2 m (srch m T P k) t a b l false && m2 m (srch m T P k) t a b l true)) = true := by
      rw [hcv] at hs
      have hd : decide (k + 2 < l.length + t) = false := decide_eq_false (by omega)
      rw [hd] at hs
      simpa using hs
    rw [List.all_eq_true] at hall
    have hF2 := hF
    unfold Fr at hF2
    rcases hF2 with ⟨t, a, U, rfl, hS, hF'⟩ | ⟨d, a, b, U, hab, hS, hF'⟩
    · rw [hS] at hmin
      have hmem : ∀ x, x ∈ l ↔ x = a ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert]
      have ha : a ∈ l := (hmem a).2 (Or.inl rfl)
      obtain ⟨hv, hm'⟩ := fresh_neg hmin hF'
      have hnw : nw m (a ^^^ m) l = true := nw_ok hS hv
      have hvl : a ^^^ m ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have h1 := hall a ha
      rw [Bool.and_eq_true] at h1
      have h2 := h1.1
      simp only [m1, hnw, Bool.not_true, Bool.false_or, kn, Bool.and_eq_true] at h2
      obtain ⟨c, hc1, hc2, hc3⟩ := pick1 (R := fun c => srch m T P k t c = true) hl hmem hvl h2.1 h2.2
      exact ih t c hc1 hc3 ⟨by rw [hc2]; exact hF', by rw [hc2]; exact hm'⟩
    · rw [hS] at hmin
      have hmem : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
      have ha : a ∈ l := (hmem a).2 (Or.inl rfl)
      have hb : b ∈ l := (hmem b).2 (Or.inr (Or.inl rfl))
      obtain ⟨hv, hm'⟩ := fresh_two hmin hF'
      have hnw : nw m (bop d a b) l = true := nw_ok hS hv
      have hvl : bop d a b ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have h0 := hall a ha
        rw [Bool.and_eq_true] at h0
        have h1 := h0.2
        rw [List.all_eq_true] at h1
        have h2 := h1 b hb
        simp only [decide_eq_true hlt, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
        have h3 : m2 m (srch m T P k) t a b l d = true := by
          cases d
          · exact h2.1
          · exact h2.2
        simp only [m2, hnw, Bool.not_true, Bool.false_or, kd, Bool.and_eq_true] at h3
        obtain ⟨c, hc1, hc2, hc3⟩ := pick2 (R := fun c => srch m T P k t c = true) hab hl hmem hvl
          h3.1.1.1 h3.1.1.2 h3.1.2 h3.2
        exact ih t c hc1 hc3 ⟨by rw [hc2]; exact hF', by rw [hc2]; exact hm'⟩
      · have h0 := hall b hb
        rw [Bool.and_eq_true] at h0
        have h1 := h0.2
        rw [List.all_eq_true] at h1
        have h2 := h1 a ha
        simp only [decide_eq_true hlt, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
        have h3 : m2 m (srch m T P k) t b a l d = true := by
          cases d
          · exact h2.1
          · exact h2.2
        have hmem' : ∀ x, x ∈ l ↔ x = b ∨ x = a ∨ x ∈ U := fun x => by rw [hmem x]; tauto
        rw [m2, bop_comm d b a, hnw] at h3
        simp only [Bool.not_true, Bool.false_or, kd, Bool.and_eq_true] at h3
        obtain ⟨c, hc1, hc2, hc3⟩ := pick2 (R := fun c => srch m T P k t c = true) (Ne.symm hab) hl
          hmem' hvl h3.1.1.1 h3.1.1.2 h3.1.2 h3.2
        exact ih t c hc1 hc3 ⟨by rw [hc2]; exact hF', by rw [hc2]; exact hm'⟩

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem nv_bit {m j : ℕ} (hm : m.testBit j = true) (o : GateOp)
    (ho : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (l : List ℕ) :
    (nv m o l).testBit j = o.eval (l.map fun x => x.testBit j) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · induction l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_and, List.map_cons, List.all_cons,
        id] at ih ⊢
      rw [ih]
  · induction l with
    | nil => simp [nv, GateOp.eval]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_or, List.map_cons, List.any_cons,
        id] at ih ⊢
      rw [ih]
  · cases l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l => simp [nv, GateOp.eval, hm]

theorem getD_bit (w : List ℕ) (i j : ℕ) :
    (w.map fun x => x.testBit j).getD i false = (w.getD i 0).testBit j := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_P {p : ℕ → Prop} {w : List ℕ} (hw : ∀ x ∈ w, p x) (h0 : p 0) (i : ℕ) : p (w.getD i 0) := by
  induction w generalizing i with
  | nil => simpa using h0
  | cons x w ih =>
    cases i with
    | zero => simpa using hw x List.mem_cons_self
    | succ i => simpa using ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) i

theorem sim_bit {m j : ℕ} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ), (∀ g ∈ gs, Ok g) →
    (sim m gs w).map (fun x => x.testBit j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun x => x.testBit j) := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    simp only [sim, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [nv_bit hm g.op (hg g List.mem_cons_self).1]
    simp only [List.map_map, Function.comp_def, getD_bit]

theorem nv_lt {m L : ℕ} (hm : m < 2 ^ L) (o : GateOp) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ L) :
    nv m o l < 2 ^ L := by
  cases o with
  | and =>
    induction l with
    | nil => simpa [nv] using hm
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.and_lt_two_pow x (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | or =>
    induction l with
    | nil => simp [nv]
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.or_lt_two_pow (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | not =>
    simp only [nv]
    refine Nat.xor_lt_two_pow ?_ hm
    cases l with
    | nil => simp
    | cons x l => exact hl x List.mem_cons_self
  | mod _ => simp [nv]
  | maj => simp [nv]

theorem sim_lt {m L : ℕ} (hm : m < 2 ^ L) : ∀ (gs : List Gate) (w : List ℕ), (∀ x ∈ w, x < 2 ^ L) →
    ∀ x ∈ sim m gs w, x < 2 ^ L := by
  intro gs
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih _ ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · refine nv_lt hm _ _ ?_
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact getD_P hw (Nat.two_pow_pos L) i

theorem sim_rch {m T L : ℕ} (hm : m = 2 ^ L - 1) : ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, Ok g) → (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → Rch m T gs.length S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro w S _ hw _ h0 _ hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw h0 i
  | cons g gs ih =>
    intro w S hg hw hwl h0 hmS hT
    have hg' : ∀ g' ∈ gs, Ok g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have key : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → Rch m T (g :: gs).length S) ∧ Rch m T gs.length (insert v S) := by
      intro v hv
      have hvl : v < 2 ^ L := by
        rw [hv]; refine nv_lt hmL _ _ ?_
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hrl i
      have hwl' : ∀ x ∈ w ++ [v], x < 2 ^ L := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hwl x hx
        · exact hvl
      have hT' : ∃ i, (sim m gs (w ++ [v])).getD i 0 = T := by rw [hv]; exact hT
      constructor
      · intro hvS
        refine (ih (w ++ [v]) S hg' ?_ hwl' h0 hmS hT').mono (by simp) le_rfl
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · refine ih (w ++ [v]) (insert v S) hg' ?_ hwl' (Or.inr h0) (Or.inr hmS) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    simp only at hlen
    have hlen' : (List.length gs) + 1 = (⟨o, ins⟩ :: gs : List Gate).length := rfl
    rcases hop with rfl | rfl | rfl
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = bop false (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, bop]
          rw [hand _ (hrl j)]; simp
        rw [← hlen']
        exact .two false _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key 0 (by simp [nv])).1 h0
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp [nv]
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = bop true (w.getD i 0) (w.getD j 0) := by
          simp [nv, bop]
        rw [← hlen']
        exact .two true _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | i :: r, _ =>
        have e : nv m .not ((i :: r).map fun i => w.getD i 0) = w.getD i 0 ^^^ m := by simp [nv]
        rw [← hlen']
        exact .neg _ (hrd i) (key _ e.symm).2

def enc (g : ℕ → Bool) (ps : List ℕ) : ℕ := ps.foldr (fun p acc => 2 * acc + (if g p then 1 else 0)) 0

theorem enc_bit (g : ℕ → Bool) : ∀ (ps : List ℕ) (j : ℕ),
    (enc g ps).testBit j = (decide (j < ps.length) && g (ps.getD j 0))
  | [], j => by simp [enc]
  | p :: ps, 0 => by
    simp only [enc, List.foldr_cons, Nat.testBit_zero, List.length_cons, List.getD_cons_zero]
    cases g p <;> simp
  | p :: ps, j + 1 => by
    have ih := enc_bit g ps j
    simp only [enc, List.foldr_cons] at ih ⊢
    rw [← Nat.testBit_div_two]
    have e : (2 * List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps +
        if g p = true then 1 else 0) / 2 = List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps := by
      split <;> omega
    rw [e, ih]
    simp

theorem enc_lt (g : ℕ → Bool) : ∀ ps : List ℕ, enc g ps < 2 ^ ps.length
  | [] => by simp [enc]
  | p :: ps => by
    have ih := enc_lt g ps
    simp only [enc, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    split <;> omega

def TAB : ℕ := 4394011529215

def fT (x : Fin 6 → Bool) : Bool := TAB.testBit (tableIndex x)

def ones : List ℕ := (List.range 64).filter fun p => TAB.testBit p

def zers : List ℕ := (List.range 64).filter fun p => !TAB.testBit p

def prs : List (ℕ × ℕ) := ones.flatMap fun p => zers.map fun q => (p, q)

def pts : List ℕ := prs.map Prod.fst ++ prs.map Prod.snd

def PQ : ℕ := prs.length

def mm : ℕ := 2 ^ (2 * PQ) - 1

def TT : ℕ := 2 ^ PQ - 1

def xs : List ℕ := List.ofFn fun i : Fin 6 => enc (fun p => p.testBit i) pts

def base : List ℕ := xs ++ [0, mm]

theorem pts_len : pts.length = 2 * PQ := by
  simp only [pts, PQ, List.length_append, List.length_map]; omega

set_option maxHeartbeats 0 in
theorem tt_enc : enc (fun p => TAB.testBit p) pts = TT := by decide +kernel

set_option maxHeartbeats 0 in
theorem pts_lt : ∀ p ∈ pts, p < 64 := by decide +kernel

set_option maxHeartbeats 0 in
theorem ti_ok : ∀ p : Fin 64, tableIndex (fun i : Fin 6 => (p : ℕ).testBit i) = p := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_nd : base.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk : (base.sublists.all fun l => (List.range 9).all fun k =>
    (List.range (k + 1)).all fun t => srch mm TT PQ k t l) = true := by decide +kernel

theorem bits_xs (j : ℕ) (hj : j < 2 * PQ) :
    xs.map (fun x => x.testBit j) = List.ofFn (fun i : Fin 6 => (pts.getD j 0).testBit i) := by
  simp only [xs, List.map_ofFn, Function.comp_def, enc_bit, pts_len, hj, decide_true, Bool.true_and]

theorem bridge (C : Circuit) (hC : FanInTwo C) (hf : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fT x) :
    Rch mm TT C.size (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ (2 * PQ) := by
    intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have := enc_lt (fun p => p.testBit i) pts
    rwa [pts_len] at this
  refine sim_rch (m := mm) (L := 2 * PQ) rfl C.gates xs _ hC ?_ hwl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 2 * PQ
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hC, bits_xs j hj]
      have h1 := hf (fun i : Fin 6 => (pts.getD j 0).testBit i)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      have hp : pts.getD j 0 < 64 := by
        rw [List.getD_eq_getElem _ _ (by rw [pts_len]; exact hj)]
        exact pts_lt _ (List.getElem_mem _)
      have h2 := ti_ok ⟨pts.getD j 0, hp⟩
      simp only at h2
      simp only [fT, h2]
      have h3 := enc_bit (fun p => TAB.testBit p) pts j
      rw [tt_enc, pts_len] at h3
      rw [h3]
      simp [hj]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ (2 * PQ) :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hjp : ¬ j < PQ := by omega
      simp only [TT, Nat.testBit_two_pow_sub_one, hjp, decide_false]

theorem lowR : ∀ q < 9, ¬ Rch mm TT q (Cl mm xs.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch mm TT q (Cl mm xs.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch mm TT q0 (Cl mm xs.toFinset) ∧
      ∀ q' < q0, ¬ Rch mm TT q' (Cl mm xs.toFinset) :=
    have hex : ∃ q, Rch mm TT q (Cl mm xs.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF⟩ := hr0.fr
  have hsub : Cl mm S0 ⊆ Cl mm xs.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact hS0 hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch mm TT q' (Cl mm S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have hl : base.filter (fun x => decide (x ∈ S0)) ∈ base.sublists :=
    List.mem_sublists.2 List.filter_sublist
  have hnd : (base.filter (fun x => decide (x ∈ S0))).Nodup := base_nd.filter _
  have hlS : (base.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      refine ⟨?_, hx⟩
      have h1 := hS0 hx
      rcases h1 with h1 | h1 | h1
      · simp only [base, List.mem_append]; exact Or.inl (List.mem_toFinset.1 h1)
      · simp [base, h1]
      · simp [base, h1]
  have hc := chk
  rw [List.all_eq_true] at hc
  have h1 := hc _ hl
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 t (List.mem_range.2 (by have := fr_t hF; omega))
  have hmb : ∀ i < PQ, mm.testBit i = true ∧ mm.testBit (PQ + i) = true := by
    intro i hi
    simp only [mm, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hTb : ∀ i < PQ, TT.testBit i = true ∧ TT.testBit (PQ + i) = false := by
    intro i hi
    simp only [TT, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  exact srch_sound hmb hTb k t _ hnd h3 ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

def wit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩], 14⟩

set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fT x := by decide +kernel

theorem upper : HasCircuitSize 6 fT 9 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_ok⟩

theorem lower (t : ℕ) (h : HasCircuitSize 6 fT t) : 9 ≤ t := by
  obtain ⟨C, hC, hs, hf⟩ := h
  by_contra hlt
  exact lowR C.size (by omega) (bridge C hC hf)

end PEqualNP.Outside.V_meta_71315__k9

theorem PEqualNP.Outside.V_meta_71315__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394011529215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4394011529215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71315__k9.upper, PEqualNP.Outside.V_meta_71315__k9.lower⟩
