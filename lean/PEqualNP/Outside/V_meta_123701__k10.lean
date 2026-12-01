import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123701__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

def fullM : ℕ := 2 ^ 25 - 1

def evalOpN (m : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (· &&& ·) m
  | GateOp.or, l => l.foldr (· ||| ·) 0
  | GateOp.not, l => m ^^^ l.headD 0
  | _, _ => 0

def evW (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [evalOpN m g.op (g.inputs.map fun i => ws.getD i 0)]) w

def initW : List ℕ :=
  (List.range 5).map (fun r => (List.range 5).foldl (fun acc c => acc ||| (1 <<< (5 * r + c))) 0) ++
  (List.range 5).map (fun c => (List.range 5).foldl (fun acc r => acc ||| (1 <<< (5 * r + c))) 0)

def outM : ℕ := (evW fullM C0.gates initW).getD C0.output 0

theorem testBit_evalOpN {m p : ℕ} (hm : m.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ) :
    (evalOpN m op l).testBit p = op.eval (l.map fun x => x.testBit p) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_and, GateOp.eval, List.map_cons, List.all_cons, id_eq] at ih ⊢; rw [ih]
  · induction l with
    | nil => simp [evalOpN, GateOp.eval]
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_or, GateOp.eval, List.map_cons, List.any_cons, id_eq] at ih ⊢; rw [ih]
  · cases l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs => simp [evalOpN, GateOp.eval, Nat.testBit_xor, hm]

theorem getD_map_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map fun x => x.testBit p).getD i false = (w.getD i 0).testBit p := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem evW_map {m p : ℕ} (hm : m.testBit p = true) (gs : List Gate) (w : List ℕ)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    (evW m gs w).map (fun x => x.testBit p) =
      gs.foldl (fun bs g => bs ++ [g.op.eval (g.inputs.map fun i => bs.getD i false)]) (w.map fun x => x.testBit p) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evW, List.foldl_cons] at ih ⊢
    have h1 := ih (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]) (fun g' hg' => hgs g' (List.mem_cons.2 (Or.inr hg')))
    have hg0 := hgs g (List.mem_cons.2 (Or.inl rfl))
    have hstep : (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]).map (fun x => x.testBit p) =
        w.map (fun x => x.testBit p) ++ [g.op.eval (g.inputs.map fun i => (w.map fun x => x.testBit p).getD i false)] := by
      rw [List.map_append, List.map_cons, List.map_nil, testBit_evalOpN hm g.op hg0]
      congr 3; rw [List.map_map]; apply List.map_congr_left; intro i _; exact (getD_map_tb p w i).symm
    rw [← hstep]
    exact h1

theorem h_ops : ∀ g ∈ C0.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
  simp [C0]

set_option maxHeartbeats 0 in
theorem h_init : ∀ (u : Fin 5) (v : Fin 5), initW.map (fun x => x.testBit (5 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by
  decide +kernel

theorem eval_eq_outM (u : Fin 5) (v : Fin 5) : C0.eval (PEqualNP.Represents.oneEach u v) = outM.testBit (5 * u.val + v.val) := by
  have hp : 5 * u.val + v.val < 25 := by have := u.isLt; have := v.isLt; omega
  have hm : fullM.testBit (5 * u.val + v.val) = true := by simp only [fullM, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  have h1 := evW_map hm C0.gates initW h_ops
  have h2 := congrArg (fun l => l.getD C0.output false) h1
  rw [h_init u v, getD_map_tb] at h2
  simpa [Circuit.eval, Circuit.wires, outM] using h2.symm

end Sup

set_option maxHeartbeats 0 in
theorem sup_main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123701__k10.Sup.C0, PEqualNP.Outside.V_meta_123701__k10.Sup.m0, PEqualNP.Outside.V_meta_123701__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123701__k10.Sup.eval_eq_outM u v]
  refine congrArg (fun x : ℕ => Nat.testBit x _) (by decide +kernel)

namespace Inf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bop (d : Bool) (a b : ℕ) : ℕ := if d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.lor_comm, Nat.land_comm]

theorem bop_self (d : Bool) (a : ℕ) : bop d a a = a := by
  cases d <;> simp [bop]

theorem bop_bit (d : Bool) (a b i : ℕ) :
    (bop d a b).testBit i = if d then (a.testBit i || b.testBit i) else (a.testBit i && b.testBit i) := by
  cases d <;> simp [bop]

theorem disjoint_add_eq_xor (x y : ℕ) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_xor, Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simpa [Nat.testBit_zero] using hb
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : ℕ) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem ex_testBit_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  cases hbi : n.testBit i
  · rfl
  · exact absurd ⟨i, hbi⟩ h

theorem nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem nat_blt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

theorem nat_ble_false {a b : ℕ} : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  rw [← Bool.not_eq_true, Nat.ble_eq]

def Rch (m T : ℕ) (u : Bool) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨ (u = true ∧ ∃ a ∈ S, Rch m T u q (insert (a ^^^ m) S)) ∨
      (∃ d a b, a ∈ S ∧ b ∈ S ∧ Rch m T u q (insert (bop d a b) S))

theorem Rch.fin {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : T ∈ S) : Rch m T u q S := by
  cases q with
  | zero => unfold Rch; exact h
  | succ q => unfold Rch; exact Or.inl h

theorem Rch.neg {m T q : ℕ} {u : Bool} {S : Set ℕ} (hu : u = true) (a : ℕ) (ha : a ∈ S)
    (h : Rch m T u q (insert (a ^^^ m) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inl ⟨hu, a, ha, h⟩)

theorem Rch.two {m T q : ℕ} {u : Bool} {S : Set ℕ} (d : Bool) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
    (h : Rch m T u q (insert (bop d a b) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inr ⟨d, a, b, ha, hb, h⟩)

theorem Rch.rec' {m T : ℕ} {u : Bool} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h1 : ∀ q S a, u = true → a ∈ S → Rch m T u q (insert (a ^^^ m) S) → M q (insert (a ^^^ m) S) →
      M (q + 1) S)
    (h2 : ∀ q S d a b, a ∈ S → b ∈ S → Rch m T u q (insert (bop d a b) S) →
      M q (insert (bop d a b) S) → M (q + 1) S) :
    ∀ q S, Rch m T u q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; unfold Rch at h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold Rch at h
    rcases h with h | ⟨hu, a, ha, h⟩ | ⟨d, a, b, ha, hb, h⟩
    · exact h0 _ S h
    · exact h1 q S a hu ha h (ih _ h)
    · exact h2 q S d a b ha hb h (ih _ h)

theorem Rch.mono {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S' := by
  refine Rch.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S')
    ?_ ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S a hu ha _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .neg hu a (hS ha) (ih (by omega) (Set.insert_subset_insert hS))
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

theorem Fr.rch {m T k t : ℕ} {u : Bool} {S : Finset ℕ} (h : Fr m T k t S) (hu : t = 0 ∨ u = true) :
    Rch m T u k (S : Set ℕ) := by
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → Rch m T u k (S : Set ℕ)) ?_ ?_ ?_ k t S h hu
  · intro _; exact .fin (by simp)
  · intro k t U a _ ih hu
    have hu' : u = true := hu.resolve_left (Nat.succ_ne_zero t)
    refine .neg hu' a (by simp) ((ih (Or.inr hu')).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  · intro k t U d a b _ _ ih hu
    refine .two d a b (by simp) (by simp) ((ih hu).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Rch.fr {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧ (t = 0 ∨ u = true) := by
  refine Rch.rec' (M := fun q S => ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧
    (t = 0 ∨ u = true)) ?_ ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, 0, {T}, by simpa using h, .last, Or.inl rfl⟩
  · intro q S a hu ha _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, _⟩ := ih
    by_cases hv : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_,
        .neg a (by rwa [Finset.insert_erase hv]), Or.inr hu⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, Or.inr hu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3
  · intro q S d a b ha hb _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, htu⟩ := ih
    by_cases hv : bop d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
        intro x hx
        have h3 := hS1 hx
        rw [bop_self] at h3
        simp only [Set.mem_insert_iff] at h3
        rcases h3 with rfl | h3
        · exact ha
        · exact h3
      · refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (bop d a b))), ?_,
          .two d a b hab (by rwa [Finset.insert_erase hv]), htu⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · have h3 := hS1 h1
          simp only [Set.mem_insert_iff] at h3
          tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl (m : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = m}

theorem mem_Cl {m x : ℕ} {S : Finset ℕ} : x ∈ Cl m S ↔ x ∈ S ∨ x = 0 ∨ x = m := Iff.rfl

theorem fresh_neg {m T k t a : ℕ} {u : Bool} {U : Finset ℕ} (hu : u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a U))) (hF : Fr m T k t (insert (a ^^^ m) U)) :
    a ^^^ m ∉ Cl m (insert a U) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (a ^^^ m) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch (Or.inr hu)).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (Finset.mem_insert_of_mem hx)
  · intro q hq hr
    refine hm (q + 1) (by omega) (.neg hu a (Or.inl (Finset.mem_insert_self a U)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fresh_two {m T k t a b : ℕ} {u : Bool} {d : Bool} {U : Finset ℕ} (htu : t = 0 ∨ u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a (insert b U))))
    (hF : Fr m T k t (insert (bop d a b) U)) :
    bop d a b ∉ Cl m (insert a (insert b U)) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (bop d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch htu).mono le_rfl ?_)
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

theorem fr_size {m T : ℕ} {u : Bool} : ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S →
    (∀ q < k, ¬ Rch m T u q (Cl m S)) → S.card + t ≤ k + 1 := by
  intro k t S htu h
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    S.card + t ≤ k + 1) ?_ ?_ ?_ k t S h htu
  · intro _ _; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have h1 := ih (Or.inr hu) hm'
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a U
    omega
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have h1 := ih htu hm'
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

theorem fr_t {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : t ≤ k := by
  refine Fr.rec' (M := fun k t _ => t ≤ k) (le_refl 0) ?_ ?_ k t S h
  · intro k t U a _ ih; omega
  · intro k t U d a b _ _ ih; omega

def accZ (p : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc => if Nat.beq acc 0 then 0 else accZ p l (if w.testBit p then acc &&& w else acc)

def covS (ones : List ℕ) (zers _m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accZ p l zers) 0

theorem accZ_zero {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ), acc.testBit q = false →
    (accZ p l acc).testBit q = false
  | [], acc, h => h
  | w :: l, acc, h => by
    simp only [accZ, Nat.beq_eq]
    split_ifs with h0 hp
    · simp
    · exact accZ_zero l _ (by simp [Nat.testBit_and, h])
    · exact accZ_zero l _ h

theorem accZ_false {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) → (accZ p l acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hp, hq⟩ => by
    by_cases h0 : acc = 0
    · simp [accZ, h0]
    · simp only [accZ, Nat.beq_eq, h0, ite_false]
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [hp, ite_true]
        exact accZ_zero l _ (by simp [Nat.testBit_and, hq])
      · exact accZ_false l _ ⟨u, hu, hp, hq⟩

theorem covS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) :
    covS ones zers m l = true := by
  rw [covS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accZ_false l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accZ_zero l zers hq

def covM : List ℕ → ℕ → ℕ → Bool
  | [], o, t0 => Nat.beq o 0 || Nat.beq t0 0
  | w :: l, o, t0 =>
    if Nat.beq o 0 || Nat.beq t0 0 then true
    else
      let ow := o &&& w
      covM l ow (t0 &&& w) && covM l (o - ow) t0

theorem covM_ok : ∀ (l : List ℕ) (o t0 : ℕ),
    (∀ p q, o.testBit p = true → t0.testBit q = true →
      ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) →
    covM l o t0 = true
  | [], o, t0, h => by
    unfold covM
    by_cases ho : o = 0
    · simp [Nat.beq_eq, ho]
    · by_cases ht : t0 = 0
      · simp [Nat.beq_eq, ht]
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, h => by
    unfold covM
    by_cases h0 : (Nat.beq o 0 || Nat.beq t0 0) = true
    · simp [h0]
    · have h0f : (Nat.beq o 0 || Nat.beq t0 0) = false := Bool.eq_false_iff.2 h0
      simp only [h0f, Bool.false_eq_true, ite_false, Bool.and_eq_true]
      constructor
      · refine covM_ok l (o &&& w) (t0 &&& w) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hwp, hwq⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hq.2] at hwq; exact Bool.noConfusion hwq
        · exact ⟨w', hw', hwp, hwq⟩
      · rw [Nat.and_comm o w, and_sub_eq_xor w o]
        refine covM_ok l ((w &&& o) ^^^ o) t0 ?_
        intro p q hp hq
        simp only [Nat.testBit_xor, Nat.testBit_and] at hp
        have hop : o.testBit p = true := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        have hwp : w.testBit p = false := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        obtain ⟨w', hw', hwp', hwq⟩ := h p q hop hq
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hwp] at hwp'; exact Bool.noConfusion hwp'
        · exact ⟨w', hw', hwp', hwq⟩

theorem fr_covM {m T zers : ℕ}
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p q hp hq
    exact ⟨T, Finset.mem_singleton_self T, hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p q hp hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p q hp hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases hap : a.testBit p = true
      · by_cases haq : a.testBit q = false
        · exact ⟨a, by simp, hap, haq⟩
        · refine ⟨b, by simp, ?_, ?_⟩
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
      · refine ⟨b, by simp, ?_, ?_⟩
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hwp, hwq⟩

theorem fr_covS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, hT1 p hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p hp q hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases hap : a.testBit p = true
      · by_cases haq : a.testBit q = false
        · exact ⟨a, by simp, hap, haq⟩
        · refine ⟨b, by simp, ?_, ?_⟩
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
      · refine ⟨b, by simp, ?_, ?_⟩
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hwp, hwq⟩

def accSep (p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (w, wn) :: l, acc => if acc = 0 then 0 else accSep p l (acc &&& (if w.testBit p then w else wn))

def accSepF (bp m : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc =>
    if Nat.beq acc 0 then 0
    else accSepF bp m l (acc &&& (if Nat.beq (w &&& bp) 0 then w ^^^ m else w))

theorem and_one_shl_beq_zero (x p : ℕ) : Nat.beq (x &&& (2 ^ p)) 0 = !(x.testBit p) := by
  by_cases hxp : x.testBit p = true
  · rw [hxp]; simp only [Bool.not_true]
    rw [nat_beq_false]
    intro h
    have hb := congrArg (fun t => t.testBit p) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow, beq_self_eq_true, hxp, Bool.and_true,
      Nat.zero_testBit] at hb
    exact Bool.false_ne_true hb.symm
  · have hxpf : x.testBit p = false := Bool.eq_false_iff.2 hxp
    rw [hxpf]; simp only [Bool.not_false]
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : p = i
    · subst hi; simp [hxpf]
    · simp [hi]

theorem accSepF_eq (p m : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    accSepF (2 ^ p) m l acc = accSep p (l.map fun w => (w, w ^^^ m)) acc
  | [], acc => by simp [accSepF, accSep]
  | w :: l, acc => by
    simp only [List.map_cons, accSepF, accSep]
    by_cases h0 : acc = 0
    · simp [Nat.beq_eq, h0]
    · have h0b : Nat.beq acc 0 = false := nat_beq_false.2 h0
      simp only [h0b, Bool.false_eq_true, ite_false, h0]
      rw [and_one_shl_beq_zero w p]
      cases hw : w.testBit p <;> simp [accSepF_eq p m l]

def sepS (ones : List ℕ) (zers m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accSepF (2 ^ p) m l zers) 0

theorem accSep_zero {p q : ℕ} : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc.testBit q = false →
    (accSep p l acc).testBit q = false
  | [], acc, h => h
  | (w, wn) :: l, acc, h => by
    simp only [accSep]
    split_ifs with h0 hp
    · simp
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])

theorem accSep_false {p q m : ℕ} (hmq : m.testBit q = true) : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p ≠ w.testBit q) →
    (accSep p (l.map fun w => (w, w ^^^ m)) acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hne⟩ => by
    by_cases h0 : acc = 0
    · simp [accSep, h0]
    · simp only [List.map_cons, accSep, h0, ite_false]
      rcases List.mem_cons.1 hu with h | hu
      · rw [h] at hne
        by_cases hp : w.testBit p = true
        · have hq : w.testBit q = false := by cases hq' : w.testBit q <;> simp_all
          simp only [hp, ite_true]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, hq])
        · have hnp : w.testBit p = false := Bool.eq_false_iff.2 hp
          have hq : w.testBit q = true := by cases hq' : w.testBit q <;> simp_all
          simp only [hnp, Bool.false_eq_true, ite_false]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, Nat.testBit_xor, hq, hmq])
      · exact accSep_false hmq l _ ⟨u, hu, hne⟩

theorem sepS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p ≠ w.testBit q) :
    sepS ones zers m l = true := by
  rw [sepS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq, accSepF_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accSep_false (hm0 q hq) l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accSep_zero (l.map fun w => (w, w ^^^ m)) zers hq

theorem fr_sepS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q) ?_ ?_ ?_ k t S h
  · intro p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, by simp [hT1 p hp, hT0 q hq]⟩
  · intro k t U a _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      simp only [Nat.testBit_xor, hm1 p hp, hm0 q hq] at hne
      cases ha : a.testBit p <;> cases hq' : a.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩
  · intro k t U d a b _ _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases ha : a.testBit p ≠ a.testBit q
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hne <;>
          cases ha1 : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb1 : b.testBit p <;>
          cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩

def cstz (z w : ℕ) : Bool := let wz := w &&& z; Nat.beq wz 0 || Nat.beq wz z

def Im (z : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun w => w &&& z

theorem mem_ClIm {z x : ℕ} {S : Finset ℕ} : x ∈ Cl z (Im z S) ↔ (∃ w ∈ S, w &&& z = x) ∨ x = 0 ∨ x = z := by
  simp [mem_Cl, Im]

theorem land_assoc (a b c : ℕ) : a &&& b &&& c = a &&& (b &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_assoc]

theorem and_bop (d : Bool) (a b z : ℕ) : bop d a b &&& z = bop d (a &&& z) (b &&& z) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases z.testBit i <;> rfl

theorem and_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : (a ^^^ m) &&& z = (a &&& z) ^^^ z := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hz
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases z.testBit i <;> cases m.testBit i <;> simp

theorem cstz_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : cstz z (a ^^^ m) = cstz z a := by
  unfold cstz; dsimp only
  rw [and_xm hz]
  by_cases h0 : a &&& z = 0
  · rw [h0]; simp
  · by_cases h1 : a &&& z = z
    · rw [h1]; simp
    · have e0 : (a &&& z) ^^^ z ≠ 0 := by
        intro e; apply h1; have := congrArg (· ^^^ z) e; simpa using this
      have e1 : (a &&& z) ^^^ z ≠ z := by
        intro e; apply h0; have := congrArg (· ^^^ z) e; simpa using this
      rw [nat_beq_false.2 e0, nat_beq_false.2 e1, nat_beq_false.2 h0, nat_beq_false.2 h1]

theorem bop_cstz {z a b : ℕ} (d : Bool) (ha : cstz z a = true) :
    bop d a b &&& z = 0 ∨ bop d a b &&& z = z ∨ bop d a b &&& z = b &&& z := by
  rw [and_bop]
  simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at ha
  have hz : z &&& z = z := Nat.and_self z
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [bop]
  · right; right; simp [bop]
  · right; right; simp only [bop, Bool.false_eq_true, ite_false]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl
  · right; left; simp only [bop, ite_true]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl

theorem bop_cstz2 {z a b : ℕ} (d : Bool) (ha : cstz z a = true) (hb : cstz z b = true) :
    cstz z (bop d a b) = true := by
  rcases bop_cstz (b := b) d ha with h | h | h
  · simp [cstz, Nat.beq_eq, h]
  · simp [cstz, Nat.beq_eq, h]
  · unfold cstz; rw [h]; exact hb

theorem card_ins_le (z x : ℕ) (U : Finset ℕ) :
    ((insert x U).filter fun w => cstz z w = true).card ≤
      (U.filter fun w => cstz z w = true).card + (if cstz z x = true then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · omega

theorem card_ins_nc (z x : ℕ) (U : Finset ℕ) (h : cstz z x = false) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card := by
  rw [Finset.filter_insert]; simp [h]

theorem card_ins_c (z x : ℕ) (U : Finset ℕ) (h : cstz z x = true) (hx : x ∉ U) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card + 1 := by
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hx])]

theorem card_mono_ins (z x : ℕ) (U : Finset ℕ) :
    (U.filter fun w => cstz z w = true).card ≤ ((insert x U).filter fun w => cstz z w = true).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))

theorem proj {m T z : ℕ} {u : Bool} (hz : z &&& m = z) (hT0 : T &&& z ≠ 0) (hT1 : T &&& z ≠ z) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
      ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)) := by
  intro k t S htu h hmin
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)))
    ?_ ?_ ?_ k t S h htu hmin
  · intro _ _
    refine ⟨0, ?_, .fin (mem_ClIm.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z T = false := by simp [cstz, nat_beq_false, hT0, hT1]
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hr⟩ := ih (Or.inr hu) hm'
    by_cases hca : cstz z a = true
    · have hcv : cstz z (a ^^^ m) = true := by rw [cstz_xm hz]; exact hca
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z a U
        rw [if_pos hca] at h1
        rw [card_ins_c z _ U hcv hvU] at hq
        omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at hcv
            rcases hcv with e | e <;> rw [e]
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · simp only [Bool.not_eq_true] at hca
      refine ⟨q + 1, ?_, ?_⟩
      · rw [card_ins_nc z a U hca]
        have := card_mono_ins z (a ^^^ m) U
        omega
      · refine .neg hu (a &&& z) (mem_ClIm.2 (Or.inl ⟨a, Finset.mem_insert_self a U, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · exact Set.mem_insert_iff.2 (Or.inl (and_xm hz a))
          · exact Set.mem_insert_iff.2 (Or.inr (mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih htu hm'
    have hS : ∀ w ∈ insert (bop d a b) U, w &&& z ∈ Cl z (Im z (insert a (insert b U))) ∨
        (w = bop d a b) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_ClIm.2 (Or.inl ⟨w, by simp [hw], rfl⟩))
    by_cases hc : cstz z a = true ∨ cstz z b = true
    · have hvin : bop d a b &&& z ∈ Cl z (Im z (insert a (insert b U))) := by
        rcases hc with hca | hcb
        · rcases bop_cstz d hca with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)
        · rw [bop_comm]
          rcases bop_cstz d hcb with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩)
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z a (insert b U)
        have h2 := card_ins_le z b U
        by_cases hcv : cstz z (bop d a b) = true
        · rw [card_ins_c z _ U hcv hvU] at hq
          split_ifs at h1 h2 <;> omega
        · simp only [Bool.not_eq_true] at hcv
          rw [card_ins_nc z _ U hcv] at hq
          rcases hc with hca | hcb
          · by_cases hcb : cstz z b = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_pos hca] at h1; rw [if_neg hcb] at h2; omega
          · by_cases hca : cstz z a = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_neg hca] at h1; rw [if_pos hcb] at h2; omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact h
          · exact hvin
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · push Not at hc
      simp only [Bool.not_eq_true] at hc
      refine ⟨q + 1, ?_, ?_⟩
      · have e1 : ((insert a (insert b U)).filter fun w => cstz z w = true).card =
            (U.filter fun w => cstz z w = true).card := by
          rw [card_ins_nc z a _ hc.1, card_ins_nc z b _ hc.2]
        rw [e1]
        have := card_mono_ins z (bop d a b) U
        omega
      · refine .two d (a &&& z) (b &&& z) (mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩))
          (mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact Set.mem_insert_iff.2 (Or.inr h)
          · exact Set.mem_insert_iff.2 (Or.inl (and_bop d a b z))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))

section S
variable (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))

def nw (v : ℕ) (l : List ℕ) : Bool :=
  !(Nat.beq v 0) && !(Nat.beq v m) && !(l.any fun x => Nat.beq x v)

def rmv (a b : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => !(Nat.beq x a) && !(Nat.beq x b)

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => Nat.beq x T
  | _ => false

def klt (d a b d' a' b' : ℕ) : Bool :=
  Nat.blt a a' || (Nat.beq a a' && (Nat.blt b b' || (Nat.beq b b' && Nat.blt d d')))

def alw (pr : ℕ × ℕ × ℕ × ℕ) (d a b : ℕ) : Bool :=
  Nat.beq pr.1 0 || Nat.beq a pr.1 || Nat.beq b pr.1 || klt pr.2.1 pr.2.2.1 pr.2.2.2 d a b

def trivz (z v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& z; Nat.beq vz 0 || Nat.beq vz z || l.any fun w => Nat.beq (w &&& z) vz

def upd (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  (R.zip nz).map fun e => if trivz e.1.1 v l = true then e.2 else e.2 + 1

def czc (z : ℕ) (l : List ℕ) : ℕ := l.countP fun w => cstz z w

def bok (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  (R.zip nz).all fun e => Nat.ble (e.1.2 + czc e.1.1 l) (e.2 + k)

def kN (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match t with
  | 0 => []
  | s + 1 => if (alw pr 2 a a && nw m (a ^^^ m) l) = true then
      ([(s, (a ^^^ m) :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz),
        (s, (a ^^^ m) :: a :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz)].filter
        fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
      else []

def kB (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    ([(t, v :: rem, pr2, nz2),
      (t, v :: a :: rem, pr2, nz2),
      (t, v :: b :: rem, pr2, nz2),
      (t, v :: a :: b :: rem, pr2, nz2)].filter
      fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
  else []

def kids (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => kN m R k t a l pr nz ++
    l.flatMap fun b => if Nat.blt a b then kB m R k t a b l pr nz false ++ kB m R k t a b l pr nz true else []

def chkKB (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) : Bool :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    let s := rem.length + t
    (if Nat.ble s k then Rec t (v :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 && Rec t (v :: b :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 else true)
  else true

def chkKN (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  match t with
  | 0 => true
  | s + 1 =>
    let v := a ^^^ m
    if (alw pr 2 a a && nw m v l) = true then
      let pr2 := (v, 2, a, a)
      let nz2 := upd R v l nz
      let rem := rmv a a l
      let sz := rem.length + 1 + s
      (if Nat.ble sz (k + 1) then Rec s (v :: rem) pr2 nz2 else true) &&
      (if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 else true)
    else true

def chkKids (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  l.all fun a =>
    (match t with
     | 0 => true
     | _ => chkKN m R Rec k t a l pr nz) &&
    l.all fun b => if Nat.blt a b then
      chkKB m R Rec k t a b l pr nz false && chkKB m R Rec k t a b l pr nz true
    else true

def prn (k t : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  Nat.blt (k + 2) (l.length + t) || !(bok R (k + 1) l nz) ||
    (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l))

def srch1 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | _ => true

def srch1N (m T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a] => !Nat.beq (a ^^^ m) T
  | _ => true

def chk2p (T a b c : ℕ) : Bool :=
  let u := a &&& b
  let v := a ||| b
  Nat.beq u T || Nat.beq v T || Nat.beq (u &&& c) T || Nat.beq (u ||| c) T ||
    Nat.beq (v &&& c) T || Nat.beq (v ||| c) T

def srch2 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b, c] => !(chk2p T a b c || chk2p T a c b || chk2p T b c a)
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | [a] => !Nat.beq a T
  | _ => true

def srch (k : ℕ) : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun t l _ _ => !(Nat.beq t 0 && isT T l))
    (fun k Rec t l pr nz =>
      if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
      else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
      else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
      else prn m T ones zers R k t l nz || chkKids m R Rec k t l pr nz) k

def sJ (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  srch m T ones zers R j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

def ex1 (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match j with
  | (0, t, l, pr, nz) => [(0, t, l, pr, nz)]
  | (k + 1, t, l, pr, nz) =>
    if k = 0 ∧ t = 0 then [(1, 0, l, pr, nz)]
    else if k = 0 ∧ t = 1 then [(1, 1, l, pr, nz)]
    else if k = 1 ∧ t = 0 then [(2, 0, l, pr, nz)]
    else if prn m T ones zers R k t l nz = true then []
    else (kids m R k t l pr nz).map fun e => (k, e.1, e.2.1, e.2.2.1, e.2.2.2)

def exN : ℕ → List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, J => J
  | d + 1, J => exN d (J.flatMap (ex1 m T ones zers R))

end S

def getNth : List (ℕ × ℕ) → List ℕ → ℕ → (ℕ × ℕ × ℕ)
  | (z, lb) :: _, n :: _, 0 => (z, lb, n)
  | _ :: rs, _ :: ns, i + 1 => getNth rs ns i
  | _, _, _ => (0, 0, 0)

def chkBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, l => Nat.blt (n + k) (lb + czc z l)
  | _ :: rs, _ :: ns, i + 1, k, l => chkBok1 rs ns i k l
  | _, _, _, _, _ => false

def chkMvBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, v, l, vrem =>
    Nat.blt ((if trivz z v l then n else n + 1) + k) (lb + czc z vrem)
  | _ :: rs, _ :: ns, i + 1, k, v, l, vrem => chkMvBok1 rs ns i k v l vrem
  | _, _, _, _, _, _, _ => false

def chkCov1 (T zers code : ℕ) (l : List ℕ) : Bool :=
  let mp := 2 ^ (code / 64)
  let mq := 2 ^ (code % 64)
  !(Nat.beq (T &&& mp) 0) && !(Nat.beq (zers &&& mq) 0) &&
    l.all fun w => Nat.beq (w &&& mp) 0 || !(Nat.beq (w &&& mq) 0)

def chkList (f : ℕ → List ℕ → Option (List ℕ)) : List ℕ → List ℕ → Option (List ℕ)
  | [], tr => some tr
  | x :: xs, tr =>
    match f x tr with
    | none => none
    | some tr1 => chkList f xs tr1

theorem ite_true_eq (p : Prop) [Decidable p] (y : Bool) :
    (if p then y else true) = (!decide p || y) := by
  by_cases hp : p <;> simp [hp]

theorem or_and_eq (b x y : Bool) : (b || (x && y)) = ((b || x) && (b || y)) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem nat_ble_eq_decide (u v : ℕ) : Nat.ble u v = decide (u ≤ v) :=
  Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

theorem chkKB_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    chkKB m R Rec k t a b l pr nz d = (kB m R k t a b l pr nz d).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  by_cases h : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [chkKB, kB, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
      List.length_cons, Bool.and_true]
    have h1 : Nat.ble ((rmv a b l).length + 1 + t) (k + 1) = decide ((rmv a b l).length + t ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h2 : Nat.ble ((rmv a b l).length + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 1 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h3 : Nat.ble ((rmv a b l).length + 1 + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 2 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have b1 : Nat.ble ((rmv a b l).length + t) k = decide ((rmv a b l).length + t ≤ k) :=
      nat_ble_eq_decide _ _
    have b2 : Nat.ble ((rmv a b l).length + t + 1) k = decide ((rmv a b l).length + t + 1 ≤ k) :=
      nat_ble_eq_decide _ _
    have b3 : Nat.ble ((rmv a b l).length + t + 2) k = decide ((rmv a b l).length + t + 2 ≤ k) :=
      nat_ble_eq_decide _ _
    simp only [h1, h2, h3, b1, b2, b3, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
  · simp [chkKB, kB, h]

theorem chkKN_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKN m R Rec k t a l pr nz = (kN m R k t a l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  cases t with
  | zero => simp [chkKN, kN]
  | succ s =>
    by_cases h : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [chkKN, kN, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
        List.length_cons, Bool.and_true]
      have h1 : Nat.ble ((rmv a a l).length + 1 + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) := by
        rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
      have b0 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s ≤ k + 1) :=
        nat_ble_eq_decide _ _
      have b1 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) :=
        nat_ble_eq_decide _ _
      simp only [h1, b0, b1, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
    · simp [chkKN, kN, h]

theorem chkKids_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKids m R Rec k t l pr nz = (kids m R k t l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [chkKids, kids, List.all_flatMap, List.all_append]
  congr 1; funext a
  congr 1
  · cases t <;> simp [kN, chkKN_eq]
  · congr 1; funext b
    by_cases h : Nat.blt a b = true <;> simp [h, List.all_append, chkKB_eq]

def pcs {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | s :: ss, l => l.take s :: pcs ss (l.drop s)

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (subs l).flatMap fun x => [x, a :: x]

def jobs0 (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) (u : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs b).flatMap fun l => (List.range L).flatMap fun k =>
    (if u then List.range (k + 1) else [0]).map fun t => (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def reqOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !(covS ones zers m (b.filter fun x => !decide (x = w)))

def optOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m) && covS ones zers m (b.filter fun x => !decide (x = w))

def jobs0R (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs (optOf ones zers m b)).flatMap fun o => (List.range L).map fun k =>
    (k, 0, reqOf ones zers m b ++ o, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def bnc (m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m)

def subsSep (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List (List ℕ) :=
  (subs (bnc m b)).filter fun l => sepS ones zers m l

def jobs0N (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  ((subs (bnc m b)).filter fun l => Nat.ble l.length L && sepS ones zers m l).flatMap fun l =>
    (List.range L).flatMap fun k =>
      ((List.range (k + 1)).filter fun t => Nat.ble (l.length + t) (k + 1)).map fun t =>
        (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

theorem filter_subs (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := filter_subs p l
    simp only [subs, List.mem_flatMap]
    refine ⟨l.filter p, ih, ?_⟩
    by_cases h : p a = true
    · simp [List.filter_cons, h]
    · simp [List.filter_cons, h]

theorem all_pcs {α : Type} (f : α → Bool) : ∀ (ss : List ℕ) (l : List α), l.length ≤ ss.sum →
    (∀ i < ss.length, ((pcs ss l).getD i []).all f = true) → l.all f = true
  | [], l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | s :: ss, l, h, hp => by
    rw [← List.take_append_drop s l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa [pcs] using hp 0 (by simp), all_pcs f ss (l.drop s) ?_ ?_⟩
    · simp only [List.sum_cons, List.length_drop] at h ⊢; omega
    · intro i hi
      simpa [pcs] using hp (i + 1) (by simp; omega)

def skipJ (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))
    (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  match j.1 with
  | 0 => true
  | k + 1 =>
    if Nat.beq k 0 && Nat.beq j.2.1 0 then srch1 T j.2.2.1
    else if Nat.beq k 0 && Nat.beq j.2.1 1 then srch1N m T j.2.2.1
    else if Nat.beq k 1 && Nat.beq j.2.1 0 then srch2 T j.2.2.1
    else prn m T ones zers R k j.2.1 j.2.2.1 j.2.2.2.2

theorem mem_of_mem_subs {a : ℕ} : ∀ {b l : List ℕ}, l ∈ subs b → a ∈ l → a ∈ b
  | [], l, hl, ha => by simp [subs] at hl; subst hl; simp at ha
  | x :: b, l, hl, ha => by
    simp only [subs, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with ⟨y, hy, rfl | rfl⟩
    · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha')

theorem sJ_of_skip {m T : ℕ} {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ)}
    {j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ}
    (hT : T ∉ j.2.2.1) (hs : skipJ m T ones zers R j = true) : sJ m T ones zers R j = true := by
  rcases j with ⟨k, t, l, pr, nz⟩
  cases k with
  | zero =>
    change !(Nat.beq t 0 && isT T l) = true
    cases l with
    | nil => simp [isT]
    | cons x xs =>
      cases xs with
      | nil =>
        have hnx : x ≠ T := fun h => hT (h ▸ List.mem_cons_self ..)
        simp [isT, Nat.beq_eq, hnx]
      | cons y ys => simp [isT]
  | succ k =>
    simp only [skipJ] at hs
    simp only [sJ, srch]
    split_ifs at hs ⊢
    · exact hs
    · exact hs
    · exact hs
    · simp [hs]

theorem chk_of_live {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0 R b L u).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0 R b L u).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · have hsub : j.2.2.1 ∈ subs b := by
      simp only [jobs0, List.mem_flatMap, List.mem_map] at hj
      rcases hj with ⟨l, hl, _, _, _, _, rfl⟩
      exact hl
    exact sJ_of_skip (fun h => hTb (mem_of_mem_subs hsub h)) hs
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0R ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0R, List.mem_flatMap, List.mem_map] at hj
    rcases hj with ⟨o, ho, k, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    rcases List.mem_append.1 h with hreq | hop
    · exact (List.mem_filter.1 hreq).1
    · exact (List.mem_filter.1 (mem_of_mem_subs ho hop)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0N ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
    rcases hj with ⟨l, ⟨hl', _⟩, k, _, t, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    exact (List.mem_filter.1 (mem_of_mem_subs hl' h)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem and_beq_false (a b c d : ℕ) (h : ¬(a = b ∧ c = d)) :
    (Nat.beq a b && Nat.beq c d) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases hab : a = b
  · exact Or.inr (nat_beq_false.2 fun hcd => h ⟨hab, hcd⟩)
  · exact Or.inl (nat_beq_false.2 hab)

theorem exN_ok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
    (exN m T ones zers R d J).all (sJ m T ones zers R) = true → J.all (sJ m T ones zers R) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro j hj
    have h2 : (ex1 m T ones zers R j).all (sJ m T ones zers R) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact h1 x (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    obtain ⟨k, t, l, pr, nz⟩ := j
    cases k with
    | zero => simpa [ex1] using h2
    | succ k =>
      show srch m T ones zers R (k + 1) t l pr nz = true
      have e : srch m T ones zers R (k + 1) t l pr nz =
          (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
        show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             chkKids m R (srch m T ones zers R k) k t l pr nz) = _
        rw [chkKids_eq]
      rw [e]
      by_cases hk0 : k = 0 ∧ t = 0
      · obtain ⟨rfl, rfl⟩ := hk0
        simp only [ex1, sJ, and_self, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h2
        exact h2
      · have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
        simp only [hkb0, Bool.false_eq_true, ite_false]
        by_cases hk1 : k = 0 ∧ t = 1
        · obtain ⟨rfl, rfl⟩ := hk1
          simp only [ex1, sJ, Nat.one_ne_zero, true_and, and_self, ite_false, ite_true,
            List.all_cons, List.all_nil, Bool.and_true] at h2
          exact h2
        · have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
          simp only [hkb1, Bool.false_eq_true, ite_false]
          by_cases hk2 : k = 1 ∧ t = 0
          · obtain ⟨rfl, rfl⟩ := hk2
            simp only [ex1, sJ, Nat.one_ne_zero, false_and, and_self, ite_false, ite_true,
              List.all_cons, List.all_nil, Bool.and_true] at h2
            exact h2
          · have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
            simp only [hkb2, Bool.false_eq_true, ite_false]
            by_cases hp : prn m T ones zers R k t l nz = true
            · simp [hp]
            · simp only [ex1, hk0, hk1, hk2, ite_false, hp, Bool.false_eq_true, List.all_map] at h2
              have h3 : (kids m R k t l pr nz).all (fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
                simpa [Function.comp_def, sJ] using h2
              simp [h3]

theorem getNth_mem : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ), nz.length = R.length → i < R.length →
    (((getNth R nz i).1, (getNth R nz i).2.1), (getNth R nz i).2.2) ∈ R.zip nz
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => by simp [getNth]
  | _ :: rs, _ :: ns, i + 1, hlen, hi => by
    simp only [getNth, List.zip_cons_cons, List.mem_cons]
    right
    exact getNth_mem rs ns i (by simpa using hlen) (by simp at hi; omega)

theorem getNth_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ),
    nz.length = R.length → i < R.length →
    getNth R (upd R v l nz) i =
      ((getNth R nz i).1, (getNth R nz i).2.1,
        if trivz (getNth R nz i).1 v l = true then (getNth R nz i).2.2 else (getNth R nz i).2.2 + 1)
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => rfl
  | (z, lb) :: rs, n :: ns, i + 1, hlen, hi => by
    have ih := getNth_upd v l rs ns i (by simpa using hlen) (by simp at hi; omega)
    simp only [upd, List.zip_cons_cons, List.map_cons, getNth] at ih ⊢
    exact ih

theorem bok_false_of_mem {R : List (ℕ × ℕ)} {k : ℕ} {l nz : List ℕ} {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ R.zip nz) (hlt : e.2 + k < e.1.2 + czc e.1.1 l) : bok R k l nz = false := by
  rw [bok, List.all_eq_false]
  refine ⟨e, he, ?_⟩
  simp only [Bool.not_eq_true, nat_ble_false]
  omega

theorem chkBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l : List ℕ) (i k : ℕ),
    chkBok1 R nz i k l = true → ∃ e ∈ R.zip nz, e.2 + k < e.1.2 + czc e.1.1 l
  | (z, lb) :: _, n :: _, l, 0, k, hc =>
    ⟨((z, lb), n), List.mem_cons_self, by simpa [chkBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, i + 1, k, hc =>
    let ⟨e, hm, hlt⟩ := chkBok1_mem rs ns l i k hc
    ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
  | [], _, _, _, _, hc => by simp [chkBok1] at hc
  | _ :: _, [], _, _, _, hc => by simp [chkBok1] at hc

theorem bok_false_of_chkBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k : ℕ}
    (_ : nz.length = R.length) (hc : chkBok1 R nz i k l = true) : bok R k l nz = false :=
  let ⟨_, hm, hlt⟩ := chkBok1_mem R nz l i k hc
  bok_false_of_mem hm hlt

theorem len_upd (v : ℕ) (l : List ℕ) (R : List (ℕ × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (upd R v l nz).length = R.length := by
  simp [upd, List.length_zip, h]

theorem chkMvBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l vrem : List ℕ) (i k v : ℕ),
    chkMvBok1 R nz i k v l vrem = true →
    ∃ e ∈ R.zip (upd R v l nz), e.2 + k < e.1.2 + czc e.1.1 vrem
  | (z, lb) :: _, n :: _, l, vrem, 0, k, v, hc => by
    simp only [upd, List.zip_cons_cons, List.map_cons]
    exact ⟨((z, lb), if trivz z v l then n else n + 1), List.mem_cons_self, by
      simpa [chkMvBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, vrem, i + 1, k, v, hc => by
    obtain ⟨e, hm, hlt⟩ := chkMvBok1_mem rs ns l vrem i k v hc
    simp only [upd, List.zip_cons_cons, List.map_cons, List.mem_cons]
    exact ⟨e, Or.inr hm, hlt⟩
  | [], _, _, _, _, _, _, hc => by simp [chkMvBok1] at hc
  | _ :: _, [], _, _, _, _, _, hc => by simp [chkMvBok1] at hc

theorem bok_false_of_chkMvBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a b : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a b l) = true) :
    bok R k (v :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: b :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: b :: rmv a b l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a b l) i k v hc
  have hcz1 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz2 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz3 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz2 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz3 _))⟩

theorem covM_false_of_wit : ∀ (l : List ℕ) (P Q p q : ℕ),
    P.testBit p = true → Q.testBit q = true →
    (∀ w ∈ l, w.testBit p = false ∨ w.testBit q = true) → covM l P Q = false
  | [], P, Q, p, q, hP, hQ, _ => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0]
  | w :: l, P, Q, p, q, hP, hQ, hw => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp only [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0, Bool.or_self,
      Bool.false_eq_true, ite_false, Bool.and_eq_false_iff]
    have hw' : ∀ u ∈ l, u.testBit p = false ∨ u.testBit q = true :=
      fun u hu => hw u (List.mem_cons_of_mem w hu)
    by_cases hwp : w.testBit p = true
    · left
      have hwq : w.testBit q = true := (hw w List.mem_cons_self).resolve_left (by simp [hwp])
      exact covM_false_of_wit l (P &&& w) (Q &&& w) p q
        (by simp [Nat.testBit_and, hP, hwp]) (by simp [Nat.testBit_and, hQ, hwq]) hw'
    · right
      have hwpf : w.testBit p = false := Bool.eq_false_iff.2 hwp
      rw [Nat.and_comm P w, and_sub_eq_xor w P]
      exact covM_false_of_wit l ((w &&& P) ^^^ P) Q p q
        (by simp [Nat.testBit_xor, Nat.testBit_and, hP, hwpf]) hQ hw'

theorem covM_false_of_chkCov1 {T zers code : ℕ} {l : List ℕ}
    (hc : chkCov1 T zers code l = true) : covM l T zers = false := by
  simp only [chkCov1, Bool.and_eq_true, Bool.not_eq_true', and_one_shl_beq_zero,
    Bool.not_eq_false', Bool.or_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hTp, hzq⟩, hl⟩ := hc
  refine covM_false_of_wit l T zers (code / 64) (code % 64) hTp hzq ?_
  intro w hw
  rcases hl w hw with h1 | h2
  · left; simpa using h1
  · right; exact h2

theorem chkList_ok {f : ℕ → List ℕ → Option (List ℕ)} : ∀ (xs tr tr1 : List ℕ),
    chkList f xs tr = some tr1 → ∀ x ∈ xs, ∃ t0 t1, f x t0 = some t1
  | [], _, _, _, _, hx => by simp at hx
  | a :: xs, tr, tr1, h, x, hx => by
    simp only [chkList] at h
    cases hf : f a tr with
    | none => simp [hf] at h
    | some tm =>
      simp only [hf] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨tr, tm, hf⟩
      · exact chkList_ok xs tm tr1 h x hx'

theorem srch_mvBok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
    srch m T ones zers R k 0 l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq 0 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq 0 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq 0 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq 0 0 then srch2 T l
    else prn m T ones zers R r 0 l nz || chkKids m R (srch m T ones zers R r) r 0 l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

def chkSep1 (ones : List ℕ) (m zers idx : ℕ) (l : List ℕ) : Bool :=
  Nat.blt idx ones.length && !(Nat.beq (accSepF (2 ^ (ones.getD idx 0)) m l zers) 0)

def chkKNT (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  match t with
  | 0 => some tr
  | s + 1 =>
    let v := a ^^^ m
    if alw pr 2 a a && nw m v l then
      let rem := rmv a a l
      let vrem := v :: rem
      let pr2 := (v, 2, a, a)
      let sz := rem.length + 1 + s
      if mv && Nat.ble 3 k then
        match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then
            let nz2 := upd R v l nz
            match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr1 else some tr1) with
            | none => none
            | some tr2 =>
              if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
          else
            if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
      else
        let nz2 := upd R v l nz
        match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr else some tr) with
        | none => none
        | some tr2 =>
          if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
    else some tr

def chkKBT_N (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) (tr : List ℕ) : Option (List ℕ) :=
  let d' := if d then 1 else 0
  if alw pr d' a b && nw m (bop d a b) l then
    let v := bop d a b
    let rem := rmv a b l
    let vrem := v :: rem
    let pr2 := (v, d', a, b)
    let s := rem.length + t
    if mv && Nat.ble 3 k then
      match tr with
      | [] => none
      | tag :: tr1 =>
        if Nat.beq tag 0 then
          let nz2 := upd R v l nz
          match (if Nat.ble s k then Rec t vrem pr2 nz2 tr1 else some tr1) with
          | none => none
          | some tr2 =>
            match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
            | none => none
            | some tr3 =>
              match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
              | none => none
              | some tr4 =>
                if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
        else
          if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
    else
      let nz2 := upd R v l nz
      match (if Nat.ble s k then Rec t vrem pr2 nz2 tr else some tr) with
      | none => none
      | some tr2 =>
        match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
        | none => none
        | some tr3 =>
          match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
          | none => none
          | some tr4 =>
            if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
  else some tr

def chkKidsTN (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  chkList (fun a trA =>
    let rN := match t with
      | 0 => some trA
      | _ => chkKNT m R Rec mv k t a l pr nz trA
    match rN with
    | none => none
    | some trN =>
      chkList (fun b trB =>
        if Nat.blt a b then
          match chkKBT_N m R Rec mv k t a b l pr nz false trB with
          | none => none
          | some tr1 => chkKBT_N m R Rec mv k t a b l pr nz true tr1
        else some trB) l trN) l tr

def chkTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) (k : ℕ) :
    ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (fun t l _ _ tr => if !(Nat.beq t 0 && isT T l) then some tr else none)
    (fun k Rec t l pr nz tr =>
      if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
      else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
      else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
      else if Nat.blt (k + 2) (l.length + t) then some tr
      else match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then chkKidsTN m R Rec mv k t l pr nz tr1
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
          else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) k

def unp9 : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w % 96) :: ((w / 96) % 96) :: ((w / 9216) % 96) :: ((w / 884736) % 96) ::
    ((w / 84934656) % 96) :: ((w / 8153726976) % 96) :: ((w / 782757789696) % 96) ::
    ((w / 75144747810816) % 96) :: (w / 7213895789838336) :: unp9 ws

def rep0 : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc => 0 :: rep0 n acc

def decRGo : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, _, s :: rest =>
    if Nat.blt s 48 then s :: decRGo 0 0 rest
    else if Nat.blt s 73 then (64 + (s - 48)) :: decRGo 0 0 rest
    else if Nat.blt s 94 then rep0 (s - 71) (decRGo 0 0 rest)
    else if Nat.beq s 94 then decRGo 1 0 rest
    else decRGo 3 0 rest
  | 1, _, p :: rest => decRGo 2 p rest
  | 2, p, q :: rest => (64 + p * 64 + q) :: decRGo 0 0 rest
  | _, _, x :: rest => x :: decRGo 0 0 rest

def decR (l : List ℕ) : List ℕ := decRGo 0 0 l

def chkJobsTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, t, l, pr, nz) :: js, tr =>
    match chkTN m T ones zers R mv k t l pr nz tr with
    | none => false
    | some tr1 => chkJobsTN m T ones zers R mv js tr1

theorem getD_mem_of_lt : ∀ (xs : List ℕ) (i : ℕ), i < xs.length → xs.getD i 0 ∈ xs
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (getD_mem_of_lt xs i (by simp at hi; omega))

theorem sepS_false_of_chkSep1 {ones : List ℕ} {m zers idx : ℕ} {l : List ℕ}
    (hc : chkSep1 ones m zers idx l = true) : sepS ones zers m l = false := by
  simp only [chkSep1, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hc
  obtain ⟨hlt, hnz⟩ := hc
  rw [sepS, List.all_eq_false]
  refine ⟨ones.getD idx 0, getD_mem_of_lt ones idx hlt, ?_⟩
  simp only [Nat.beq_eq]
  exact hnz

theorem bok_false_of_chkMvBok1N {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a a l) = true) :
    bok R k (v :: rmv a a l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a a l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a a l) i k v hc
  have hcz1 : czc e.1.1 (v :: rmv a a l) ≤ czc e.1.1 (v :: a :: rmv a a l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _))⟩

theorem srch_mvBokN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k t : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
    srch m T ones zers R k t l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq t 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq t 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq t 0 then srch2 T l
    else prn m T ones zers R r t l nz || chkKids m R (srch m T ones zers R r) r t l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

theorem chkKN_of_chkKNT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKNT m R Rec mv k t a l pr nz tr = some tr') :
    chkKN m R (srch m T ones zers R k) k t a l pr nz = true := by
  cases t with
  | zero => simp [chkKN]
  | succ s =>
    unfold chkKNT at ht
    unfold chkKN
    dsimp only at ht ⊢
    by_cases hg : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [hg, ite_true] at ht ⊢
      have hlen2 : (upd R (a ^^^ m) l nz).length = R.length := len_upd _ _ _ _ hlen
      by_cases hmvk : (mv && Nat.ble 3 k) = true
      · simp only [hmvk, ite_true] at ht
        cases tr with
        | nil => simp at ht
        | cons tag tr1 =>
          dsimp only at ht
          by_cases htag : tag = 0
          · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
            simp only [hb, ite_true] at ht
            cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
                Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr1
                else some tr1) with
            | none => rw [h1] at ht; simp at ht
            | some tr2 =>
              rw [h1] at ht; dsimp only at ht
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                · simp [hs2]
          · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
            simp only [hbf, Bool.false_eq_true, ite_false] at ht
            by_cases hm : chkMvBok1 R nz (tag - 1) k (a ^^^ m) l ((a ^^^ m) :: rmv a a l) = true
            · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
              obtain ⟨hb1, hb2⟩ := bok_false_of_chkMvBok1N hlen hm
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true]; exact srch_mvBokN hk3 hb2
                · simp [hs2]
            · simp [hm] at ht
      · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
        simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
        cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
            Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr
            else some tr) with
        | none => rw [h1] at ht; simp at ht
        | some tr2 =>
          rw [h1] at ht; dsimp only at ht
          simp only [Bool.and_eq_true]
          constructor
          · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
            · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
            · simp [hs1]
          · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
            · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
            · simp [hs2]
    · simp [hg]

theorem chkKB_of_chkKBT_N {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a b : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {d : Bool} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKBT_N m R Rec mv k t a b l pr nz d tr = some tr') :
    chkKB m R (srch m T ones zers R k) k t a b l pr nz d = true := by
  unfold chkKBT_N at ht
  unfold chkKB
  dsimp only at ht ⊢
  by_cases hg : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [hg, ite_true] at ht ⊢
    have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
    by_cases hmvk : (mv && Nat.ble 3 k) = true
    · simp only [hmvk, ite_true] at ht
      cases tr with
      | nil => simp at ht
      | cons tag tr1 =>
        dsimp only at ht
        by_cases htag : tag = 0
        · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
          simp only [hb, ite_true] at ht
          cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
              Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr1
              else some tr1) with
          | none => rw [h1] at ht; simp at ht
          | some tr2 =>
            rw [h1] at ht; dsimp only at ht
            cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
                else some tr2) with
            | none => rw [h2] at ht; simp at ht
            | some tr3 =>
              rw [h2] at ht; dsimp only at ht
              cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                  Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
                  else some tr3) with
              | none => rw [h3] at ht; simp at ht
              | some tr4 =>
                rw [h3] at ht; dsimp only at ht
                simp only [Bool.and_eq_true]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
                  · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                  · simp [hs1]
                · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
                  · simp only [hs2, ite_true] at h2 h3 ⊢
                    exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
                  · simp [hs2]
                · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
                  · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                  · simp [hs3]
        · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
          simp only [hbf, Bool.false_eq_true, ite_false] at ht
          by_cases hm : chkMvBok1 R nz (tag - 1) k (bop d a b) l (bop d a b :: rmv a b l) = true
          · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
            obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hm
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true]
                exact Bool.and_eq_true_iff.2 ⟨srch_mvBokN hk3 hb2, srch_mvBokN hk3 hb3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true]; exact srch_mvBokN hk3 hb4
              · simp [hs3]
          · simp [hm] at ht
    · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
      simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
      cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
          Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr
          else some tr) with
      | none => rw [h1] at ht; simp at ht
      | some tr2 =>
        rw [h1] at ht; dsimp only at ht
        cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
            Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
            else some tr2) with
        | none => rw [h2] at ht; simp at ht
        | some tr3 =>
          rw [h2] at ht; dsimp only at ht
          cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
              Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
              else some tr3) with
          | none => rw [h3] at ht; simp at ht
          | some tr4 =>
            rw [h3] at ht; dsimp only at ht
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true] at h2 h3 ⊢
                exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
              · simp [hs3]
  · simp [hg]

theorem srch_of_chkTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkTN m T ones zers R mv k t l pr nz tr = some tr' →
      srch m T ones zers R k t l pr nz = true
  | 0, t, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(Nat.beq t 0 && isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq t 0 && isT T l) = true
    cases h : Nat.beq t 0 && isT T l with
    | true => simp [h] at ht'
    | false => rfl
  | k + 1, t, l, pr, nz, tr, tr', hlen, ht => by
    have hchk : chkTN m T ones zers R mv (k + 1) t l pr nz tr =
        (if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
         else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
         else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
         else if Nat.blt (k + 2) (l.length + t) then some tr
         else match tr with
           | [] => none
           | tag :: tr1 =>
             if Nat.beq tag 0 then chkKidsTN m R (chkTN m T ones zers R mv k) mv k t l pr nz tr1
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
             else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) := by
      cases tr <;> simp only [chkTN]
    have hsrch : srch m T ones zers R (k + 1) t l pr nz =
        (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
         else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
         else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
         else prn m T ones zers R k t l nz || chkKids m R (srch m T ones zers R k) k t l pr nz) := by
      simp only [srch]
    rw [hchk] at ht
    rw [hsrch]
    by_cases hk0 : (Nat.beq k 0 && Nat.beq t 0) = true
    · simp only [hk0, ite_true] at ht ⊢
      by_cases h : srch1 T l = true
      · exact h
      · simp [h] at ht
    · have hk0f : (Nat.beq k 0 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk0
      simp only [hk0f, Bool.false_eq_true, ite_false] at ht ⊢
      by_cases hk1 : (Nat.beq k 0 && Nat.beq t 1) = true
      · simp only [hk1, ite_true] at ht ⊢
        by_cases h : srch1N m T l = true
        · exact h
        · simp [h] at ht
      · have hk1f : (Nat.beq k 0 && Nat.beq t 1) = false := Bool.eq_false_iff.2 hk1
        simp only [hk1f, Bool.false_eq_true, ite_false] at ht ⊢
        by_cases hk2 : (Nat.beq k 1 && Nat.beq t 0) = true
        · simp only [hk2, ite_true] at ht ⊢
          by_cases h : srch2 T l = true
          · exact h
          · simp [h] at ht
        · have hk2f : (Nat.beq k 1 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk2
          simp only [hk2f, Bool.false_eq_true, ite_false] at ht ⊢
          by_cases hlenl : Nat.blt (k + 2) (l.length + t) = true
          · simp only [prn, hlenl, Bool.true_or]
          · have hlenlf : Nat.blt (k + 2) (l.length + t) = false := Bool.eq_false_iff.2 hlenl
            simp only [hlenlf, Bool.false_eq_true, ite_false] at ht
            cases tr with
            | nil => simp at ht
            | cons tag tr1 =>
              dsimp only at ht
              by_cases htag : tag = 0
              · have htb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
                simp only [htb, ite_true] at ht
                unfold chkKidsTN at ht
                have ih := fun t1 l1 pr1 nz1 t0 t2 hl1 h => @srch_of_chkTN m T zers ones R mv k t1 l1 pr1 nz1 t0 t2 hl1 h
                apply Bool.or_eq_true_iff.2; right
                simp only [chkKids, List.all_eq_true, Bool.and_eq_true]
                intro a ha
                obtain ⟨tA, tA', htA⟩ := chkList_ok l tr1 tr' ht a ha
                dsimp only at htA
                cases hrN : (match t with | 0 => some tA | _ => chkKNT m R (chkTN m T ones zers R mv k) mv k t a l pr nz tA) with
                | none => rw [hrN] at htA; simp at htA
                | some trN =>
                  rw [hrN] at htA; dsimp only at htA
                  constructor
                  · cases t with
                    | zero => simp at hrN ⊢
                    | succ s => exact chkKN_of_chkKNT ih hlen hrN
                  · intro b hb
                    by_cases hab : Nat.blt a b = true
                    · simp only [hab, ite_true, Bool.and_eq_true]
                      obtain ⟨tB, tB', htB⟩ := chkList_ok l trN tA' htA b hb
                      simp only [hab, ite_true] at htB
                      cases hf : chkKBT_N m R (chkTN m T ones zers R mv k) mv k t a b l pr nz false tB with
                      | none => rw [hf] at htB; simp at htB
                      | some t1 =>
                        rw [hf] at htB; dsimp only at htB
                        exact ⟨chkKB_of_chkKBT_N ih hlen hf, chkKB_of_chkKBT_N ih hlen htB⟩
                    · simp [hab]
              · have htbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
                simp only [htbf, Bool.false_eq_true, ite_false] at ht
                apply Bool.or_eq_true_iff.2; left
                by_cases hlt64 : Nat.blt tag 64 = true
                · simp only [hlt64, ite_true] at ht
                  by_cases hb1 : chkBok1 R nz (tag - 1) (k + 1) l = true
                  · simp only [prn, bok_false_of_chkBok1 hlen hb1, Bool.not_false, Bool.true_or, Bool.or_true]
                  · simp [hb1] at ht
                · have hlt64f : Nat.blt tag 64 = false := Bool.eq_false_iff.2 hlt64
                  simp only [hlt64f, Bool.false_eq_true, ite_false] at ht
                  by_cases ht0 : Nat.beq t 0 = true
                  · simp only [ht0, ite_true] at ht
                    by_cases hc1 : chkCov1 T zers (tag - 64) l = true
                    · simp only [prn, ht0, ite_true, covM_false_of_chkCov1 hc1, Bool.not_false, Bool.or_true]
                    · simp [hc1] at ht
                  · have ht0f : Nat.beq t 0 = false := Bool.eq_false_iff.2 ht0
                    simp only [ht0f, Bool.false_eq_true, ite_false] at ht
                    by_cases hs1 : chkSep1 ones m zers (tag - 64) l = true
                    · simp only [prn, ht0f, Bool.false_eq_true, ite_false, sepS_false_of_chkSep1 hs1, Bool.not_false, Bool.or_true]
                    · simp [hs1] at ht

theorem all_sJ_of_chkJobsTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
    ∀ (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) (tr : List ℕ),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      chkJobsTN m T ones zers R mv J tr = true →
      J.all (sJ m T ones zers R) = true
  | [], _, _, _ => rfl
  | (k, t, l, pr, nz) :: js, tr, hinv, hchk => by
    simp only [chkJobsTN] at hchk
    cases h0 : chkTN m T ones zers R mv k t l pr nz tr with
    | none => simp [h0] at hchk
    | some tr1 =>
      simp only [h0] at hchk
      have hhead := hinv (k, t, l, pr, nz) List.mem_cons_self
      have hs := @srch_of_chkTN m T zers ones R mv k t l pr nz tr tr1 hhead h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsTN js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0N_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0N ones zers m R b L, j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
  rcases hj with ⟨_, _, _, _, _, _, rfl⟩
  simp

theorem all_len_of_decide {R : List (ℕ × ℕ)} {J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (h : J.all (fun j => Nat.beq j.2.2.2.2.length R.length) = true) :
    ∀ j ∈ J, j.2.2.2.2.length = R.length :=
  fun j hj => by simpa [Nat.beq_eq] using List.all_eq_true.1 h j hj

theorem exN_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      ∀ j ∈ exN m T ones zers R d J, j.2.2.2.2.length = R.length
  | 0, _, hJ, j, hj => hJ j hj
  | d + 1, J, hJ, j, hj => by
    refine exN_len d _ ?_ j hj
    intro x hx
    simp only [List.mem_flatMap] at hx
    rcases hx with ⟨⟨k, t, l, pr, nz⟩, hy, hxy⟩
    have hlen := hJ _ hy
    cases k with
    | zero =>
      simp only [ex1, List.mem_singleton] at hxy
      subst hxy; exact hlen
    | succ k =>
      simp only [ex1] at hxy
      split_ifs at hxy with hk0 hk1 hk2 hp
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp at hxy
      · simp only [List.mem_map] at hxy
        rcases hxy with ⟨e, he, rfl⟩
        simp only [kids, List.mem_flatMap, List.mem_append] at he
        rcases he with ⟨a, _, he | he⟩
        · cases t with
          | zero => simp [kN] at he
          | succ s =>
            simp only [kN] at he
            by_cases hal : (alw pr 2 a a && nw m (a ^^^ m) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he.1 with rfl | rfl <;> exact len_upd _ _ _ _ hlen
            · simp only [hal, ite_false] at he; simp at he
        · rcases he with ⟨b, _, he⟩
          by_cases hab : Nat.blt a b = true
          · simp only [hab, ite_true] at he
            rcases List.mem_append.1 he with h | h
            · simp only [kB, Bool.false_eq_true, ite_false] at h
              by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
            · simp only [kB, ite_true] at h
              by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
          · simp only [hab, ite_false] at he; simp at he

theorem exN_filter_jobs0N_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0N ones zers m R b L).filter p),
      j.2.2.2.2.length = R.length :=
  fun j hj => exN_len d _ (fun x hx => jobs0N_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, List.mem_filter, Nat.beq_eq, nat_beq_false]

theorem nw_ok {m v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl m S) :
    nw m v l = true := by
  simp only [mem_Cl, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (l.any fun x => Nat.beq x v) = false := by
    rw [List.any_eq_false]
    intro x hx e
    rw [Nat.beq_eq] at e
    subst e
    exact h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp [nw, nat_beq_false, h2, h3, h4]

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem mem_kN {m k t a : ℕ} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ l)
    (hnw : nw m (a ^^^ m) l = true) (hal : alw pr 2 a a = true) :
    ∀ c ∈ [(a ^^^ m) :: rmv a a l, (a ^^^ m) :: a :: rmv a a l], c.length + t ≤ k + 1 →
      (t, c, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz) ∈ kids m R k (t + 1) l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_left _ ?_⟩
  simp only [kN, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
    or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
  exact ⟨by simpa using hc, hlen⟩

theorem mem_kB {m k t a b : ℕ} {d : Bool} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a < b) (hnw : nw m (bop d a b) l = true)
    (hal : alw pr (if d then 1 else 0) a b = true) :
    ∀ c ∈ [bop d a b :: rmv a b l, bop d a b :: a :: rmv a b l, bop d a b :: b :: rmv a b l,
      bop d a b :: a :: b :: rmv a b l], c.length + t ≤ k + 1 →
      (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kids m R k t l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, ?_⟩)⟩
  have hltb : Nat.blt a b = true := by simp [Nat.blt_eq, hlt]
  rw [if_pos hltb]
  have hc' : (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kB m R k t a b l pr nz d := by
    simp only [kB, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
      or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
    exact ⟨by simpa using hc, hlen⟩
  cases d
  · exact List.mem_append_left _ hc'
  · exact List.mem_append_right _ hc'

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

def mvv (m d a b : ℕ) : ℕ := if d = 2 then a ^^^ m else bop (decide (d = 1)) a b

def dt (d : ℕ) : ℕ := if d = 2 then 1 else 0

def St (m : ℕ) (S S' : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ U, S = insert a (insert b U) ∧ S' = insert (mvv m d a b) U ∧ ((d = 2 ∧ b = a) ∨ (d < 2 ∧ a < b))

def FMv (m T k t : ℕ) (S : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ S', St m S S' d a b ∧ dt d ≤ t ∧ Fr m T k (t - dt d) S'

theorem mvv_bool (m a b : ℕ) (d : Bool) : mvv m (if d then 1 else 0) a b = bop d a b := by
  cases d <;> simp [mvv]

theorem fr_fm {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T (k + 1) t S) : ∃ d a b, FMv m T k t S d a b := by
  unfold Fr at h
  rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
  · refine ⟨2, a, a, insert (a ^^^ m) U, ⟨U, by simp, by simp [mvv], Or.inl ⟨rfl, rfl⟩⟩, by simp [dt], ?_⟩
    simpa [dt] using h
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨if d then 1 else 0, a, b, insert (bop d a b) U, ⟨U, rfl, by rw [mvv_bool], Or.inr ⟨?_, hlt⟩⟩,
        by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h
    · refine ⟨if d then 1 else 0, b, a, insert (bop d a b) U, ⟨U, Finset.insert_comm _ _ _,
        by rw [mvv_bool, bop_comm], Or.inr ⟨?_, hlt⟩⟩, by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h

theorem fm_fr {m T k t : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMv m T k t S d a b) : Fr m T (k + 1) t S := by
  obtain ⟨S', ⟨U, rfl, rfl, hc⟩, hdt, hF⟩ := h
  rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
  · subst b
    simp only [dt, ite_true] at hdt hF
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have e : insert a (insert a U) = insert a U := Finset.insert_eq_of_mem (Finset.mem_insert_self a U)
    rw [e]
    exact Fr.neg a (by simpa [mvv] using hF)
  · have hd2 : d ≠ 2 := by omega
    simp only [dt, hd2, ite_false, Nat.sub_zero] at hF
    exact Fr.two (decide (d = 1)) a b (by omega) (by simpa [mvv, hd2] using hF)

theorem st_swap {m : ℕ} {S S1 S2 : Finset ℕ} {d1 a1 b1 d2 a2 b2 : ℕ}
    (h1 : St m S S1 d1 a1 b1) (h2 : St m S1 S2 d2 a2 b2)
    (ha : a2 ≠ mvv m d1 a1 b1) (hb : b2 ≠ mvv m d1 a1 b1) :
    ∃ S1', St m S S1' d2 a2 b2 ∧ St m S1' S2 d1 a1 b1 := by
  classical
  obtain ⟨U1, hS, hS1, hc1⟩ := h1
  obtain ⟨U2, hS1', hS2, hc2⟩ := h2
  generalize hv1 : mvv m d1 a1 b1 = v1 at hS1 ha hb
  generalize hv2 : mvv m d2 a2 b2 = v2 at hS2
  have mS : ∀ x, x ∈ S ↔ x = a1 ∨ x = b1 ∨ x ∈ U1 := fun x => by rw [hS]; simp
  have mS1 : ∀ x, x ∈ S1 ↔ x = v1 ∨ x ∈ U1 := fun x => by rw [hS1]; simp
  have mS1' : ∀ x, x ∈ S1 ↔ x = a2 ∨ x = b2 ∨ x ∈ U2 := fun x => by rw [hS1']; simp
  have mS2 : ∀ x, x ∈ S2 ↔ x = v2 ∨ x ∈ U2 := fun x => by rw [hS2]; simp
  have ha2S : a2 ∈ S := by
    have h := (mS1' a2).2 (Or.inl rfl)
    rcases (mS1 a2).1 h with h | h
    · exact absurd h ha
    · exact (mS a2).2 (Or.inr (Or.inr h))
  have hb2S : b2 ∈ S := by
    have h := (mS1' b2).2 (Or.inr (Or.inl rfl))
    rcases (mS1 b2).1 h with h | h
    · exact absurd h hb
    · exact (mS b2).2 (Or.inr (Or.inr h))
  have hv1U2 : v1 ∈ U2 := by
    rcases (mS1' v1).1 ((mS1 v1).2 (Or.inl rfl)) with h | h | h
    · exact absurd h.symm ha
    · exact absurd h.symm hb
    · exact h
  let U2' : Finset ℕ := S.filter (fun x => x ≠ a2 ∧ x ≠ b2) ∪
    ({a2, b2} : Finset ℕ).filter (fun x => x = a1 ∨ x = b1 ∨ x ∈ S2)
  let U1' : Finset ℕ := (insert v2 U2').filter (fun x => x ≠ a1 ∧ x ≠ b1) ∪
    ({a1, b1} : Finset ℕ).filter (fun x => x ∈ S2)
  have mU2' : ∀ x, x ∈ U2' ↔ (x ∈ S ∧ x ≠ a2 ∧ x ≠ b2) ∨ ((x = a2 ∨ x = b2) ∧ (x = a1 ∨ x = b1 ∨ x ∈ S2)) := by
    intro x; simp [U2']
  have mU1' : ∀ x, x ∈ U1' ↔ ((x = v2 ∨ x ∈ U2') ∧ x ≠ a1 ∧ x ≠ b1) ∨ ((x = a1 ∨ x = b1) ∧ x ∈ S2) := by
    intro x; simp [U1']
  have ha1 : a1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : a1 = a2 ∨ a1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS a1).2 (Or.inl rfl), h.1, h.2⟩)
  have hb1 : b1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : b1 = a2 ∨ b1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inl rfl)⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS b1).2 (Or.inr (Or.inl rfl)), h.1, h.2⟩)
  refine ⟨insert v2 U2', ⟨U2', ?_, by rw [hv2], hc2⟩, ⟨U1', ?_, ?_, hc1⟩⟩
  · ext x
    rw [Finset.mem_insert, Finset.mem_insert, mU2']
    constructor
    · intro hx
      by_cases h1 : x = a2
      · exact Or.inl h1
      · by_cases h2 : x = b2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha2S
      · exact hb2S
      · exact hx
      · exact ha2S
      · exact hb2S
  · ext x
    rw [show x ∈ insert a1 (insert b1 U1') ↔ x = a1 ∨ x = b1 ∨ x ∈ U1' by simp, mU1']
    constructor
    · intro hx
      by_cases h1 : x = a1
      · exact Or.inl h1
      · by_cases h2 : x = b1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨(Finset.mem_insert.1 hx), h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha1
      · exact hb1
      · exact Finset.mem_insert.2 hx
      · exact ha1
      · exact hb1
  · ext x
    rw [hv1, Finset.mem_insert, mU1']
    constructor
    · intro hx
      by_cases hx1 : x = v1
      · exact Or.inl hx1
      · right
        by_cases hab : x = a1 ∨ x = b1
        · exact Or.inr ⟨hab, hx⟩
        · push Not at hab
          refine Or.inl ⟨?_, hab.1, hab.2⟩
          rcases (mS2 x).1 hx with hx' | hx'
          · exact Or.inl hx'
          · right
            rw [mU2']
            have hxS1 : x ∈ S1 := (mS1' x).2 (Or.inr (Or.inr hx'))
            have hxU1 : x ∈ U1 := ((mS1 x).1 hxS1).resolve_left hx1
            have hxS : x ∈ S := (mS x).2 (Or.inr (Or.inr hxU1))
            by_cases h2 : x = a2 ∨ x = b2
            · exact Or.inr ⟨h2, Or.inr (Or.inr hx)⟩
            · push Not at h2
              exact Or.inl ⟨hxS, h2.1, h2.2⟩
    · rintro (rfl | ⟨⟨rfl | hx, h1, h2⟩ | ⟨_, hx⟩⟩)
      · exact (mS2 _).2 (Or.inr hv1U2)
      · exact (mS2 _).2 (Or.inl rfl)
      · rw [mU2'] at hx
        rcases hx with ⟨hxS, h3, h4⟩ | ⟨_, hx⟩
        · rcases (mS x).1 hxS with rfl | rfl | hxU1
          · exact absurd rfl h1
          · exact absurd rfl h2
          · have hxS1 : x ∈ S1 := (mS1 x).2 (Or.inr hxU1)
            rcases (mS1' x).1 hxS1 with rfl | rfl | hx2
            · exact absurd rfl h3
            · exact absurd rfl h4
            · exact (mS2 x).2 (Or.inr hx2)
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hx
      · exact hx

theorem klt_total {d a b d' a' b' : ℕ} (h : klt d a b d' a' b' = false) (hne : ¬ (d = d' ∧ a = a' ∧ b = b')) :
    klt d' a' b' d a b = true := by
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false] at h
  simp only [klt, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  omega

theorem fm_min {m T k t : ℕ} {S : Finset ℕ} (h : ∃ d a b, FMv m T k t S d a b) :
    ∃ d a b, FMv m T k t S d a b ∧ ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d a b = false := by
  classical
  have hA : ∃ a, ∃ d b, FMv m T k t S d a b := by
    obtain ⟨d, a, b, h⟩ := h; exact ⟨a, d, b, h⟩
  have hB : ∃ b, ∃ d, FMv m T k t S d (Nat.find hA) b := by
    obtain ⟨d, b, h⟩ := Nat.find_spec hA; exact ⟨b, d, h⟩
  have hD : ∃ d, FMv m T k t S d (Nat.find hA) (Nat.find hB) := Nat.find_spec hB
  refine ⟨Nat.find hD, Nat.find hA, Nat.find hB, Nat.find_spec hD, ?_⟩
  intro d' a' b' h'
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false]
  have e1 : Nat.find hA ≤ a' := Nat.find_min' hA ⟨d', b', h'⟩
  refine ⟨by omega, ?_⟩
  by_cases ea : a' = Nat.find hA
  · right
    have h'' : FMv m T k t S d' (Nat.find hA) b' := ea ▸ h'
    have e2 : Nat.find hB ≤ b' := Nat.find_min' hB ⟨d', h''⟩
    refine ⟨by omega, ?_⟩
    by_cases eb : b' = Nat.find hB
    · right
      have h3 : FMv m T k t S d' (Nat.find hA) (Nat.find hB) := eb ▸ h''
      have e3 : Nat.find hD ≤ d' := Nat.find_min' hD h3
      omega
    · left; exact eb
  · left; exact ea

def Inv (m T k t : ℕ) (S : Finset ℕ) (pr : ℕ × ℕ × ℕ × ℕ) : Prop :=
  pr.1 ≠ 0 → pr.1 ∈ S ∧ pr.1 = mvv m pr.2.1 pr.2.2.1 pr.2.2.2 ∧
    ∀ k' d a b, k = k' + 1 → FMv m T k' t S d a b → a ≠ pr.1 → b ≠ pr.1 →
      klt d a b pr.2.1 pr.2.2.1 pr.2.2.2 = false

theorem inv_child {m T k t : ℕ} {S S1 : Finset ℕ} {d1 a1 b1 : ℕ} (hst : St m S S1 d1 a1 b1)
    (hdt : dt d1 ≤ t)
    (hmin : ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d1 a1 b1 = false) :
    Inv m T k (t - dt d1) S1 (mvv m d1 a1 b1, d1, a1, b1) := by
  intro _
  obtain ⟨U, hS, hS1, hc⟩ := hst
  refine ⟨by rw [hS1]; exact Finset.mem_insert_self _ _, rfl, ?_⟩
  intro k' d a b hk hfm ha hb
  obtain ⟨S2, hst2, hdt2, hF2⟩ := hfm
  by_contra hlt
  simp only [Bool.not_eq_false] at hlt
  obtain ⟨S1', hs1, hs2⟩ := st_swap ⟨U, hS, hS1, hc⟩ hst2 ha hb
  have hfm' : FMv m T k t S d a b := by
    refine ⟨S1', hs1, ?_, ?_⟩
    · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
    · subst hk
      refine fm_fr ⟨S2, hs2, ?_, ?_⟩
      · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
      · have e : t - dt d - dt d1 = t - dt d1 - dt d := by omega
        rw [e]; exact hF2
  have := hmin d a b hfm'
  rw [this] at hlt
  exact Bool.false_ne_true hlt

def RF (m T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2 ∧ e.1 &&& m = e.1 ∧ ∀ q < e.2, ¬ Rch e.1 (T &&& e.1) u q (Cl e.1 (Im e.1 B))

def BInv (T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧ ∀ e ∈ R.zip nz, ∀ q, Rch e.1.1 (T &&& e.1.1) u q (Cl e.1.1 (Im e.1.1 S)) →
    Rch e.1.1 (T &&& e.1.1) u (q + e.2) (Cl e.1.1 (Im e.1.1 B))

theorem zip_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (upd R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1 v l = true then e.2 else e.2 + 1))
  | [], _, _ => by simp [upd]
  | r :: R, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem zip_zero : ∀ (R : List (ℕ × ℕ)) (e : (ℕ × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], e, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zero R e h

theorem binv_root {T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInv T u R (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he q hr
  rw [zip_zero R e he, Nat.add_zero]
  refine hr.mono le_rfl ?_
  intro x hx
  rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
  · exact mem_ClIm.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)

theorem binv_child {T v : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T u R nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q, Rch e.1 (T &&& e.1) u q (insert (v &&& e.1) (Cl e.1 (Im e.1 S))) →
      Rch e.1 (T &&& e.1) u (q + 1) (Cl e.1 (Im e.1 S))) :
    BInv T u R (upd R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_upd v l R nz hlen, ?_⟩
  intro e he q hr
  rw [zip_upd v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  have hsub' : Cl r.1 (Im r.1 S') ⊆ insert (v &&& r.1) (Cl r.1 (Im r.1 S)) := by
    intro x hx
    rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClIm.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h1))
  simp only
  split_ifs with htr
  · have hvin : v &&& r.1 ∈ Cl r.1 (Im r.1 S) := by
      simp only [trivz, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at htr
      rcases htr with (h0 | h1) | ⟨w, hw, hwe⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact mem_ClIm.2 (Or.inl ⟨w, by rw [← hl]; exact List.mem_toFinset.2 hw, hwe⟩)
    refine hB _ hrn q (hr.mono le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have h2 := hB _ hrn (q + 1) (hstep r hrR q (hr.mono le_rfl hsub'))
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc, List.countP_eq_length_filter]

theorem bok_ok {m T k t : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF m T u R B) (hB : BInv T u R nz l.toFinset B) (hl : l.Nodup) (htu : t = 0 ∨ u = true)
    (hF : Fr m T (k + 1) t l.toFinset) (hmin : ∀ q < k + 1, ¬ Rch m T u q (Cl m l.toFinset)) :
    bok R (k + 1) l nz = true := by
  rw [bok, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL, hz, himp⟩ := hRF e.1 hrR
  have hT0 : T &&& e.1.1 ≠ 0 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inl rfl)))
  have hT1 : T &&& e.1.1 ≠ e.1.1 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inr rfl)))
  obtain ⟨q, hq, hr⟩ := proj hz hT0 hT1 htu hF hmin
  have h2 := hB.2 e he q hr
  have h3 : e.1.2 ≤ q + e.2 := by
    by_contra hlt; exact himp _ (by omega) h2
  rw [czc_card hl rfl]
  simp only [Nat.ble_eq]
  omega

theorem bop_two_mem (d1 d2 : Bool) (x y a b : ℕ)
    (ha : a = bop d1 x y ∨ a = x ∨ a = y)
    (hb : b = bop d1 x y ∨ b = x ∨ b = y) :
    bop d2 a b = x ∨ bop d2 a b = y ∨ bop d2 a b = x &&& y ∨ bop d2 a b = x ||| y := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> cases d1 <;> cases d2 <;>
    (first
      | (left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; right; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl)))

theorem chk2p_ne {T a b c : ℕ} (h : chk2p T a b c = false) (d1 d2 : Bool) :
    bop d1 a b ≠ T ∧ bop d2 (bop d1 a b) c ≠ T := by
  simp only [chk2p, Bool.or_eq_false_iff, nat_beq_false] at h
  cases d1 <;> cases d2 <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨h.1.1.1.1.1, h.1.1.1.2⟩
  · exact ⟨h.1.1.1.1.1, h.1.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.2⟩

theorem srch2_pair {T p q s a1 b1 r : ℕ} {d1 d2 : Bool}
    (hp : p ≠ T) (hq : q ≠ T) (hcp : chk2p T p q s = false)
    (hab : (a1 = p ∧ b1 = q) ∨ (a1 = q ∧ b1 = p))
    (hr : r = p ∨ r = q ∨ r = s)
    (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  have hbop1 : bop d1 a1 b1 = bop d1 p q := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact bop_comm d1 q p
  rw [hbop1] at hT
  rcases hr with hr | hr | hr
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inl hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inr hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · rw [hr] at hT
    exact (chk2p_ne hcp d1 d2).2 hT

theorem srch2_three {T x y z a1 b1 r : ℕ} {d1 d2 : Bool}
    (hs : srch2 T [x, y, z] = true)
    (hnot : ∀ w ∈ ([x, y, z] : List ℕ), w ≠ T)
    (ha1 : a1 ∈ ([x, y, z] : List ℕ)) (hb1 : b1 ∈ ([x, y, z] : List ℕ)) (hab1 : a1 ≠ b1)
    (hr : r ∈ ([x, y, z] : List ℕ)) (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff] at hs
  have hx : x ≠ T := hnot x (by simp)
  have hy : y ≠ T := hnot y (by simp)
  have hz : z ≠ T := hnot z (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 hb1 hr
  rcases ha1 with ha | ha | ha <;> rcases hb1 with hb | hb | hb
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hx hy hs.1.1 (Or.inl ⟨ha, hb⟩) hr hT
  · exact srch2_pair hx hz hs.1.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hy hs.1.1 (Or.inr ⟨ha, hb⟩) hr hT
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hy hz hs.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hz hs.1.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hy hz hs.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact hab1 (ha.trans hb.symm)

theorem srch_sound {m T zers : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hRF : RF m T u R B) :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), (t = 0 ∨ u = true) → l.Nodup →
      srch m T ones zers R k t l pr nz = true → Inv m T k t l.toFinset pr → BInv T u R nz l.toFinset B →
      ¬ (Fr m T k t l.toFinset ∧ ∀ q < k, ¬ Rch m T u q (Cl m l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro t l pr nz _ hl hs _ _ ⟨hF, _⟩
    have e : srch m T ones zers R 0 t l pr nz = !(Nat.beq t 0 && isT T l) := rfl
    rw [e] at hs
    unfold Fr at hF
    obtain ⟨rfl, hS⟩ := hF
    have hl1 : l = [T] := nodup_single hl hS
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro t l pr nz htu hl hs hinv hB ⟨hF, hmin⟩
    by_cases hk0 : k = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk0
      have e1 : srch m T ones zers R 1 0 l pr nz = srch1 T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · omega
      · unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (bop d a b) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hbop : bop d a b = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (bop d a b) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        subst hU0
        have hl2 : l.length = 2 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simp [hab] at hc
          exact hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
        · simp at hl2
        · simp at hl2
        · have hxS : x ∈ ([x, y] : List ℕ).toFinset := by simp
          have hyS : y ∈ ([x, y] : List ℕ).toFinset := by simp
          rw [hS] at hxS hyS
          have hxy : x ≠ y := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl
            exact hl.1
          have heq : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS hyS
            rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hxy
          have hbx : bop d x y = T := by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbop
            · rw [bop_comm]; exact hbop
          cases d <;> simp only [srch1, bop, Bool.false_eq_true, ite_true, ite_false,
            Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs hbx <;> simp_all
        · simp at hl2
    by_cases hk1 : k = 0 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hk1
      have e1 : srch m T ones zers R 1 1 l pr nz = srch1N m T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, hS, hF0⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · have hs0 : s = 0 := by omega
        subst hs0
        unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (a ^^^ m) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hneg : a ^^^ m = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem h
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (a ^^^ m) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem hx
        subst hU0
        have hl1 : l.length = 1 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simpa using hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _⟩⟩
        · simp at hl1
        · have hxS : x ∈ ([x] : List ℕ).toFinset := by simp
          rw [hS] at hxS
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS
          subst hxS
          simp [srch1N, nat_beq_false] at hs
          exact hs hneg
        · simp at hl1
      · unfold Fr at hF0; exact absurd hF0.1 (by omega)
    by_cases hk2 : k = 1 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk2
      have hsz := fr_size htu hF hmin
      rw [List.toFinset_card_of_nodup hl] at hsz
      have e2 : srch m T ones zers R 2 0 l pr nz = srch2 T l := rfl
      rw [e2] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d1, a1, b1, U1, hab1, hlS, hF1⟩
      · omega
      · have hmin1 : ¬Rch m T u 0 (Cl m (insert (bop d1 a1 b1) U1)) :=
          (fresh_two htu (by simpa [← hlS] using hmin) hF1).2 0 Nat.zero_lt_one
        unfold Fr at hF1
        rcases hF1 with ⟨s, a, U, ht, _, _⟩ | ⟨d2, a2, b2, U2, hab2, hU1, hF0⟩
        · omega
        · unfold Fr at hF0
          obtain ⟨_, hU2eq⟩ := hF0
          have hTU2 : T ∈ insert (bop d2 a2 b2) U2 := by rw [hU2eq]; exact Finset.mem_singleton_self T
          have hbop2 : bop d2 a2 b2 = T := by
            rcases Finset.mem_insert.1 hTU2 with h | h
            · exact h.symm
            · exact absurd (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))) hmin1
          have hU2e : U2 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            have hxm : x ∈ insert (bop d2 a2 b2) U2 := Finset.mem_insert_of_mem hx
            rw [hU2eq, Finset.mem_singleton] at hxm
            subst hxm
            exact hmin1 (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))
          subst hU2e
          have hU1_eq : insert (bop d1 a1 b1) U1 = {a2, b2} := by simpa using hU1
          have ha1l : a1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_self _ _)
          have hb1l : b1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hnot_in_l : ∀ w ∈ l, w ≠ T := fun w hw e =>
            hmin 0 (by omega) (.fin (Or.inl (e ▸ List.mem_toFinset.2 hw)))
          rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l'⟩⟩⟩⟩
          · simp at ha1l
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
            exact hab1 (ha1l.trans hb1l.symm)
          · have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl; exact hl.1
            have ha2m : a2 = bop d1 x y ∨ a2 = x ∨ a2 = y := by
              have hmem : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : a2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hb2m : b2 = bop d1 x y ∨ b2 = x ∨ b2 = y := by
              have hmem : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : b2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hTmem := bop_two_mem d1 d2 x y a2 b2 ha2m hb2m
            rw [hbop2] at hTmem
            simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs
            rcases hTmem with h | h | h | h
            · exact hnot_in_l x (by simp) h.symm
            · exact hnot_in_l y (by simp) h.symm
            · exact hs.1 h.symm
            · exact hs.2 h.symm
          · have hv_mem : bop d1 a1 b1 ∈ ({a2, b2} : Finset ℕ) := by rw [← hU1_eq]; exact Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
            have hex2 : ∃ r ∈ U1, (bop d1 a1 b1 = a2 ∧ r = b2) ∨ (bop d1 a1 b1 = b2 ∧ r = a2) := by
              rcases hv_mem with h | h
              · have hb2U : b2 ∈ U1 := by
                  have hm : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h).symm hab2
                  · exact h'
                exact ⟨b2, hb2U, Or.inl ⟨h, rfl⟩⟩
              · have ha2U : a2 ∈ U1 := by
                  have hm : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h) hab2
                  · exact h'
                exact ⟨a2, ha2U, Or.inr ⟨h, rfl⟩⟩
            obtain ⟨r, hrU, hr_eq⟩ := hex2
            have hT_form : bop d2 (bop d1 a1 b1) r = T := by
              rcases hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hbop2
              · rw [h1, h2, bop_comm]; exact hbop2
            have hrl : r ∈ ([x, y, z] : List ℕ) := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrU))
            exact srch2_three hs hnot_in_l ha1l hb1l hab1 hrl hT_form
          · simp only [List.length_cons] at hsz; omega
    have e0 : srch m T ones zers R (k + 1) t l pr nz =
        if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
        else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
        else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
        else
          (prn m T ones zers R k t l nz ||
            (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
      show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
          else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
          else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
          else prn m T ones zers R k t l nz ||
            chkKids m R (srch m T ones zers R k) k t l pr nz) = _
      rw [chkKids_eq]
    have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
    have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
    have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
    simp only [hkb0, hkb1, hkb2, Bool.false_eq_true, ite_false] at e0
    rw [e0] at hs
    have hsz := fr_size htu hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l)) = false := by
      by_cases ht : t = 0
      · subst ht
        have hc1 : covM l T zers = true := by
          apply covM_ok
          intro p q hp hq
          obtain ⟨w, hw, hp', hq'⟩ := fr_covM hT0 hF p q hp hq
          exact ⟨w, List.mem_toFinset.1 hw, hp', hq'⟩
        simp [hc1]
      · have hu : u = true := htu.resolve_left ht
        have hc2 : sepS ones zers m l = true := by
          apply sepS_ok (hm0 hu)
          intro p hp q hq
          obtain ⟨w, hw, hne⟩ := fr_sepS hT1 hT0 (hm1 hu) (hm0 hu) hF p hp q hq
          exact ⟨w, List.mem_toFinset.1 hw, hne⟩
        simp [Nat.beq_eq, ht, hc2]
    have hbk : bok R (k + 1) l nz = true := bok_ok hRF hB hl htu hF hmin
    have hp : prn m T ones zers R k t l nz = false := by
      have hd : Nat.blt (k + 2) (l.length + t) = false := nat_blt_false.2 (by omega)
      unfold prn
      rw [hd, hcv, hbk]
      rfl
    rw [hp, Bool.false_or, List.all_eq_true] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fm_min (fr_fm hF)
    obtain ⟨S1, hst1, hdt1, hF1⟩ := hfm1
    have hinv1 := inv_child hst1 hdt1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, Nat.beq_eq]
      by_cases h0 : pr.1 = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      obtain ⟨hpv, hpe, hno⟩ := hinv h0
      by_cases hra : a1 = pr.1
      · exact Or.inl (Or.inl (Or.inr hra))
      by_cases hrb : b1 = pr.1
      · exact Or.inl (Or.inr hrb)
      right
      have hf := hno k d1 a1 b1 rfl ⟨S1, hst1, hdt1, hF1⟩ hra hrb
      refine klt_total hf ?_
      rintro ⟨rfl, rfl, rfl⟩
      obtain ⟨U, hS, hS1, _⟩ := hst1
      have hFr : Fr m T k (t - dt pr.2.1) (insert (mvv m pr.2.1 pr.2.2.1 pr.2.2.2) U) := hS1 ▸ hF1
      rw [← hpe] at hFr
      have hcl : pr.1 ∈ Cl m l.toFinset := Or.inl hpv
      apply hmin k (by omega)
      refine (hFr.rch ?_).mono le_rfl ?_
      · rcases htu with h | h
        · left; simp only [dt] at hdt1 ⊢; split_ifs at hdt1 ⊢ <;> omega
        · right; exact h
      · intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact hcl
        · exact Or.inl (by rw [hS]; simp [hx])
    obtain ⟨U, hS, hS1, hc⟩ := hst1
    subst hS1
    rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
    · subst b1
      simp only [dt, ite_true] at hdt1 hF1 hinv1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hu : u = true := htu.resolve_left (Nat.succ_ne_zero s)
      have e2 : insert a1 (insert a1 U) = insert a1 U := Finset.insert_eq_of_mem (Finset.mem_insert_self a1 U)
      rw [e2] at hS
      simp only [Nat.add_sub_cancel] at hF1 hinv1
      have hmv : mvv m 2 a1 a1 = a1 ^^^ m := by simp [mvv]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF1
      have hnw : nw m (a1 ^^^ m) l = true := nw_ok hS hv
      have hvl : a1 ^^^ m ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have K := mem_kN (k := k) (t := s) (R := R) (nz := nz) ha hnw hal
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick1
        (R := fun c => c ∈ [(a1 ^^^ m) :: rmv a1 a1 l, (a1 ^^^ m) :: a1 :: rmv a1 a1 l])
        hl hmem hvl (by simp) (by simp)
      have hszc : c.length + s ≤ k + 1 := by
        have h1 := fr_size (Or.inr hu) hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (a1 ^^^ m) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        · intro e he q hr
          obtain ⟨_, hz, _⟩ := hRF e he
          refine .neg hu (a1 &&& e.1) (mem_ClIm.2 (Or.inl ⟨a1, Finset.mem_insert_self a1 U, rfl⟩)) ?_
          rw [← and_xm hz]; exact hr
      refine ih s c (a1 ^^^ m, 2, a1, a1) _ (Or.inr hu) hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1
    · have hd2 : d1 ≠ 2 := by omega
      simp only [dt, hd2, ite_false, Nat.sub_zero] at hdt1 hF1 hinv1
      have hab' : a1 ≠ b1 := by omega
      have hmv : mvv m d1 a1 b1 = bop (decide (d1 = 1)) a1 b1 := by simp [mvv, hd2]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x = b1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      have hb : b1 ∈ l := (hmem b1).2 (Or.inr (Or.inl rfl))
      obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF1
      have hnw : nw m (bop (decide (d1 = 1)) a1 b1) l = true := nw_ok hS hv
      have hvl : bop (decide (d1 = 1)) a1 b1 ∉ l :=
        fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have hdc : (if decide (d1 = 1) then 1 else 0) = d1 := by
        by_cases h1 : d1 = 1 <;> simp [h1] <;> omega
      have hal' : alw pr (if decide (d1 = 1) then 1 else 0) a1 b1 = true := by rw [hdc]; exact hal
      have K := mem_kB (k := k) (t := t) (R := R) (nz := nz) ha hb hab hnw hal'
      rw [hdc] at K
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
        (R := fun c => c ∈ [bop (decide (d1 = 1)) a1 b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
        hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
      have hszc : c.length + t ≤ k + 1 := by
        have h1 := fr_size htu hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (bop (decide (d1 = 1)) a1 b1) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by simp [hx])
        · intro e he q hr
          refine .two (decide (d1 = 1)) (a1 &&& e.1) (b1 &&& e.1)
            (mem_ClIm.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClIm.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← and_bop]; exact hr
      refine ih t c (bop (decide (d1 = 1)) a1 b1, d1, a1, b1) _ htu hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1

theorem imp_of_chk {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T u R b.toFinset)
    (hc : (jobs0 R b L u).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T u q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T u q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T u q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T u q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T u q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T u q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have hl : b.filter (fun x => decide (x ∈ S0)) ∈ subs b := filter_subs _ b
  have hnd : (b.filter (fun x => decide (x ∈ S0))).Nodup := hb.filter _
  have hlS : (b.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSb x h, h⟩⟩
  rw [List.all_eq_true] at hc
  have ht' : t ∈ (if u then List.range (k + 1) else [0]) := by
    cases u with
    | true => exact List.mem_range.2 (by have := fr_t hF; omega)
    | false =>
      have : t = 0 := htu.resolve_right (by simp)
      simp [this]
  have hJ : (k, t, b.filter (fun x => decide (x ∈ S0)), ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)),
      R.map fun _ => 0) ∈ jobs0 R b L u :=
    List.mem_flatMap.2 ⟨_, hl, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T u R (R.map fun _ => 0) (b.filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 hm1 hm0 hRF k t _ _ _ htu hnd h3 (fun h => absurd rfl h) hB
    ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem bop_m {d : Bool} {b m : ℕ} (hb : b &&& m = b) : bop d m b = b ∨ bop d m b = m := by
  cases d
  · left
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, Bool.false_eq_true, ite_false, Nat.testBit_and] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · right
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, ite_true, Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem and_xm_self {a m : ℕ} (ha : a &&& m = a) : (a ^^^ m) &&& m = a ^^^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) ha
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases m.testBit i <;> simp

theorem fr_no_const {m T : ℕ} {u : Bool} (hT0 : T ≠ 0) (hTm : T ≠ m) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S := by
  intro k t S htu hF
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S) ?_ ?_ ?_ k t S hF htu
  · intro _ _ _
    simp [hT0.symm, hTm.symm]
  · intro k t U a hF' ih htu hwm hmin
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF'
    have hwm' : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact and_xm_self (hwm a (by simp))
      · exact hwm w (Finset.mem_insert_of_mem hw)
    obtain ⟨h0U, hmU⟩ := ih (Or.inr hu) hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, h0u], by simp [ham.symm, hmu]⟩
  · intro k t U d a b _ hF' ih htu hwm hmin
    obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF'
    have hwm' : ∀ w ∈ insert (bop d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [and_bop, hwm a (by simp), hwm b (by simp)]
      · exact hwm w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    obtain ⟨h0U, hmU⟩ := ih htu hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; cases d <;> simp [bop, mem_Cl]
    have hb0 : b ≠ 0 := by
      intro hb; apply hv; rw [hb, bop_comm]; cases d <;> simp [bop, mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]
      rcases bop_m (d := d) (hwm b (by simp)) with h | h <;> simp [h, mem_Cl]
    have hbm' : b ≠ m := by
      intro hb; apply hv; rw [hb, bop_comm]
      rcases bop_m (d := d) (hwm a (by simp)) with h | h <;> simp [h, mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, hb0.symm, h0u], by simp [ham.symm, hbm'.symm, hmu]⟩

theorem imp_of_chkR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T false R b.toFinset)
    (hc : (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T false q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T false q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T false q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T false q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T false q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have ht0 : t = 0 := htu.resolve_right (by simp)
  subst ht0
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T false q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem (Or.inl rfl) hF (fun w hw => hbm w (hSb w hw)) hmn
  have hreq : ∀ w ∈ reqOf ones zers m b, w ∈ S0 := by
    intro w hw
    by_contra hwS
    have hcov : covS ones zers m (b.filter fun x => !decide (x = w)) = true := by
      apply covS_ok
      intro p hp q' hq'
      obtain ⟨u, huS, hup, huq⟩ := fr_covS hT1 hT0 hF p hp q' hq'
      refine ⟨u, List.mem_filter.2 ⟨hSb u huS, ?_⟩, hup, huq⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro e; subst e; exact hwS huS
    simp only [reqOf, List.mem_filter, Bool.not_eq_true'] at hw
    rw [hcov] at hw
    exact absurd hw.2 (by decide)
  have ho : (optOf ones zers m b).filter (fun x => decide (x ∈ S0)) ∈ subs (optOf ones zers m b) :=
    filter_subs _ _
  have hnd_req : (reqOf ones zers m b).Nodup := hb.filter _
  have hnd_o : ((optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := (hb.filter _).filter _
  have hnd : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := by
    refine List.nodup_append.2 ⟨hnd_req, hnd_o, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    simp only [reqOf, optOf, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx1 hy2
    rw [hy2.1.2.2] at hx1
    exact absurd hx1.2 (by decide)
  have hlS : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_filter, reqOf, optOf,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (⟨hx, hcv⟩ | ⟨⟨_, _⟩, hxS⟩)
      · exact hreq x (List.mem_filter.2 ⟨hx, by simp [hcv]⟩)
      · exact hxS
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      by_cases hcv : covS ones zers m (b.filter fun y => !decide (y = x)) = true
      · exact Or.inr ⟨⟨hSb x hxS, ⟨⟨hx0, hxm⟩, hcv⟩⟩, hxS⟩
      · exact Or.inl ⟨hSb x hxS, Bool.eq_false_iff.2 hcv⟩
  rw [List.all_eq_true] at hc
  have hJ : (k, 0, reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0)),
      ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0R ones zers m R b L :=
    List.mem_flatMap.2 ⟨_, ho, List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T false R (R.map fun _ => 0)
      (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun h => by simp at h) (fun h => by simp at h) hRF k 0 _ _ _
    (Or.inl rfl) hnd h3 (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem imp_of_chkN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T true R b.toFinset)
    (hc : (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T true q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T true q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T true q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T true q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T true q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T true q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem htu hF (fun w hw => hbm w (hSb w hw)) hmn
  let l := (bnc m b).filter fun x => decide (x ∈ S0)
  have hnd : l.Nodup := (hb.filter _).filter _
  have hlS : l.toFinset = S0 := by
    ext x
    simp only [l, bnc, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro h; exact h.2
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      exact ⟨⟨hSb x hxS, ⟨hx0, hxm⟩⟩, hxS⟩
  have hsep : sepS ones zers m l = true := by
    apply sepS_ok hm0
    intro p hp q' hq'
    obtain ⟨w, hwS, hne⟩ := fr_sepS hT1 hT0 hm1 hm0 hF p hp q' hq'
    exact ⟨w, List.mem_toFinset.1 (hlS ▸ hwS), hne⟩
  have hsz : S0.card + t ≤ k + 1 := fr_size htu hF hmn
  have hlen_l : l.length = S0.card := by rw [← List.toFinset_card_of_nodup hnd, hlS]
  have hl_mem : l ∈ (subs (bnc m b)).filter (fun l => Nat.ble l.length L && sepS ones zers m l) := by
    refine List.mem_filter.2 ⟨filter_subs _ _, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by omega, hsep⟩
  have ht' : t ∈ (List.range (k + 1)).filter (fun t => Nat.ble (l.length + t) (k + 1)) := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (by have := fr_t hF; omega), ?_⟩
    simp only [Nat.ble_eq]
    omega
  rw [List.all_eq_true] at hc
  have hJ : (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0N ones zers m R b L :=
    List.mem_flatMap.2 ⟨l, hl_mem, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T true R (R.map fun _ => 0) l.toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun _ => hm1) (fun _ => hm0) hRF k t l _ _ htu hnd h3
    (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem rf_filter {m T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (p : ℕ × ℕ → Bool) (hRF : RF m T u R B) : RF m T u (R.filter p) B :=
  fun e he => hRF e (List.mem_filter.1 he).1

theorem rf_append {m T : ℕ} {u : Bool} {A C : List (ℕ × ℕ)} {B : Finset ℕ}
    (hA : RF m T u A B) (hC : RF m T u C B) : RF m T u (A ++ C) B :=
  fun e he => (List.mem_append.1 he).elim (hA e) (hC e)

theorem rf_sub {m T z : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hRF : RF m T u R B) (hb : Finset ℕ) (heq : hb = Im z B) :
    RF z (T &&& z) u (R.filter fun r => decide (r.1 &&& z = r.1)) hb := by
  intro r hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨hL, _, himp⟩ := hRF r hr.1
  have hrz : z &&& r.1 = r.1 := by rw [Nat.land_comm]; exact hr.2
  refine ⟨hL, hr.2, ?_⟩
  have hT : (T &&& z) &&& r.1 = T &&& r.1 := by
    rw [land_assoc, hrz]
  have hIm : Im r.1 hb = Im r.1 B := by
    rw [heq]
    ext x
    simp only [Im, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by rw [land_assoc, hrz]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w &&& z, ⟨w, hw, rfl⟩, by rw [land_assoc, hrz]⟩
  rw [hT, hIm]
  exact himp

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def Ok (u : Bool) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
    (g.op = GateOp.not → u = true)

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

theorem sim_bit {m j : ℕ} {u : Bool} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, Ok u g) →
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

theorem sim_rch {m T L : ℕ} {u : Bool} (hm : m = 2 ^ L - 1) : ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, Ok u g) → (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → Rch m T u gs.length S := by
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
    have hg' : ∀ g' ∈ gs, Ok u g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have key : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → Rch m T u (g :: gs).length S) ∧ Rch m T u gs.length (insert v S) := by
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
    obtain ⟨hop, hlen, hnot⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    simp only at hlen hnot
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
        exact .neg (hnot rfl) _ (hrd i) (key _ e.symm).2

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

def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

theorem eq_of_natListEq : ∀ {xs ys : List ℕ}, natListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [natListEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_natListEq h.2]
  | [], _ :: _, h => by simp [natListEq] at h
  | _ :: _, [], h => by simp [natListEq] at h

def jobEq (x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && natListEq x.2.2.1 y.2.2.1 &&
  Nat.beq x.2.2.2.1.1 y.2.2.2.1.1 && Nat.beq x.2.2.2.1.2.1 y.2.2.2.1.2.1 &&
  Nat.beq x.2.2.2.1.2.2.1 y.2.2.2.1.2.2.1 && Nat.beq x.2.2.2.1.2.2.2 y.2.2.2.1.2.2.2 &&
  natListEq x.2.2.2.2 y.2.2.2.2

theorem eq_of_jobEq {x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : jobEq x y = true) : x = y := by
  rcases x with ⟨k1, t1, l1, ⟨p1, p2, p3, p4⟩, nz1⟩
  rcases y with ⟨k2, t2, l2, ⟨q1, q2, q3, q4⟩, nz2⟩
  simp only [jobEq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk, ht⟩, hl⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hnz⟩
  rw [hk, ht, eq_of_natListEq hl, hp1, hp2, hp3, hp4, eq_of_natListEq hnz]

def jobsEq : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => jobEq x y && jobsEq xs ys
  | _, _ => false

theorem eq_of_jobsEq : ∀ {xs ys : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)},
    jobsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [jobsEq, Bool.and_eq_true] at h
    rw [eq_of_jobEq h.1, eq_of_jobsEq h.2]
  | [], _ :: _, h => by simp [jobsEq] at h
  | _ :: _, [], h => by simp [jobsEq] at h

def TAB : ℕ := 10790117
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(328000, 3), (393600, 3), (393228, 3), (3145731, 3), (9437193, 3), (12672, 3), (10560, 3), (3148800, 3), (12583296, 3), (12300, 3), (9437472, 3), (27289626, 4), (22042272, 4), (23790272, 4), (27263834, 4), (473102, 4)]
def RL1 : List (ℕ × ℕ) := [(28115776, 5), (19923571, 5), (26240800, 5), (26240025, 5), (11545611, 6), (13645216, 6), (15139264, 6), (14798, 6), (11534699, 6), (459214, 6), (426413, 5), (13741, 5), (473536, 4)]
def RL2 : List (ℕ × ℕ) := [(32441280, 7), (28339227, 7), (28312443, 7), (30439328, 7), (15855, 7), (492015, 7), (473550, 7)]
def RL3 : List (ℕ × ℕ) := [(28340091, 8), (31389600, 7), (29223963, 7), (507375, 8)]
def RR : List (ℕ × ℕ) := RL0 ++ RL1 ++ RL2 ++ RL3

def onesZ (z : ℕ) : List ℕ := ones.filter fun p => z.testBit p
def bz (z : ℕ) : List ℕ := (base.map fun w => w &&& z).dedup
def rok (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm = e.1) && !decide (TT &&& e.1 ∈ bz e.1) &&
    !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

def subJ (Rp Rc : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)
    ((jobs0N (onesZ e.1) (zers &&& e.1) e.1 Rf (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1) Rf j)).map fun j => (e, Rf, j)

def sR (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1 (TT &&& x.1.1) (onesZ x.1.1) (zers &&& x.1.1) x.2.1 x.2.2

def J0all : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  jobs0N ones zers mm RR base (10)

def J0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  J0all.filter fun j => !(skipJ mm TT ones zers RR j)

def ones_lit_0_0 : List ℕ := [6, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [320, 327680, 65600, 262400, 0, 328000]
def EJ_0_0 := exN 328000 262208 ones_lit_0_0 65792 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 65792 328000 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 328000 262208 ones_lit_0_0 65792 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [7, 18]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [384, 393216, 131200, 262400, 0, 393600]
def EJ_0_1 := exN 393600 262272 ones_lit_0_1 131328 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 131328 393600 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 393600 262272 ones_lit_0_1 131328 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [2, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [12, 393216, 131076, 262152, 0, 393228]
def EJ_0_2 := exN 393228 262148 ones_lit_0_2 131080 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 131080 393228 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 393228 262148 ones_lit_0_2 131080 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [0, 21]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [3, 3145728, 1048577, 2097154, 0, 3145731]
def EJ_0_3 := exN 3145731 2097153 ones_lit_0_3 1048578 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 1048578 3145731 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 3145731 2097153 ones_lit_0_3 1048578 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [0, 23]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [9, 9437184, 1048577, 8388616, 0, 9437193]
def EJ_0_4 := exN 9437193 8388609 ones_lit_0_4 1048584 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 1048584 9437193 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 9437193 8388609 ones_lit_0_4 1048584 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [7, 13]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [384, 12288, 4224, 8448, 0, 12672]
def EJ_0_5 := exN 12672 8320 ones_lit_0_5 4352 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4352 12672 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 12672 8320 ones_lit_0_5 4352 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [6, 13]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [320, 10240, 2112, 8448, 0, 10560]
def EJ_0_6 := exN 10560 8256 ones_lit_0_6 2304 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 2304 10560 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 10560 8256 ones_lit_0_6 2304 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [10, 21]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [3072, 3145728, 1049600, 2099200, 0, 3148800]
def EJ_0_7 := exN 3148800 2098176 ones_lit_0_7 1050624 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 1050624 3148800 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 3148800 2098176 ones_lit_0_7 1050624 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [7, 23]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [384, 12582912, 4194432, 8388864, 0, 12583296]
def EJ_0_8 := exN 12583296 8388736 ones_lit_0_8 4194560 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 4194560 12583296 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 12583296 8388736 ones_lit_0_8 4194560 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [2, 13]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [12, 12288, 4100, 8200, 0, 12300]
def EJ_0_9 := exN 12300 8196 ones_lit_0_9 4104 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 4104 12300 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 12300 8196 ones_lit_0_9 4104 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [5, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [288, 9437184, 1048608, 8388864, 0, 9437472]
def EJ_0_10 := exN 9437472 8388640 ones_lit_0_10 1048832 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 1048832 9437472 RL_lit_0_10 bz_lit_0_10 3).filter
    fun j => !(skipJ 9437472 8388640 ones_lit_0_10 1048832 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [13, 21, 23]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [26, 26624, 27262976, 2099202, 8396808, 16793616, 0, 27289626]
def EJ_0_11 := exN 27289626 10493952 ones_lit_0_11 16795674 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 16795674 27289626 RL_lit_0_11 bz_lit_0_11 4).filter
    fun j => !(skipJ 27289626 10493952 ones_lit_0_11 16795674 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [5, 7, 10]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [672, 21504, 22020096, 1049632, 4198528, 16794112, 0, 22042272]
def EJ_0_12 := exN 22042272 1184 ones_lit_0_12 22041088 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 22041088 22042272 RL_lit_0_12 bz_lit_0_12 4).filter
    fun j => !(skipJ 22042272 1184 ones_lit_0_12 22041088 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [6, 7, 21]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [704, 720896, 23068672, 2162752, 4325504, 17302016, 0, 23790272]
def EJ_0_13 := exN 23790272 2097344 ones_lit_0_13 21692928 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 21692928 23790272 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 23790272 2097344 ones_lit_0_13 21692928 RL_lit_0_13 j))
def ones_lit_0_14 : List ℕ := [6, 21, 23]
def RL_lit_0_14 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_14 : List ℕ := [26, 832, 27262976, 2097218, 8388872, 16777744, 0, 27263834]
def EJ_0_14 := exN 27263834 10485824 ones_lit_0_14 16778010 RL_lit_0_14 0
  ((jobs0N ones_lit_0_14 16778010 27263834 RL_lit_0_14 bz_lit_0_14 4).filter
    fun j => !(skipJ 27263834 10485824 ones_lit_0_14 16778010 RL_lit_0_14 j))
def ones_lit_0_15 : List ℕ := [2, 13, 18]
def RL_lit_0_15 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_15 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_0_15 := exN 473102 270340 ones_lit_0_15 202762 RL_lit_0_15 0
  ((jobs0N ones_lit_0_15 202762 473102 RL_lit_0_15 bz_lit_0_15 4).filter
    fun j => !(skipJ 473102 270340 ones_lit_0_15 202762 RL_lit_0_15 j))
def ones_lit_1_0 : List ℕ := [6, 18, 21, 23]
def RL_lit_1_0 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_0 : List ℕ := [832, 851968, 27262976, 2162752, 8651008, 17302016, 0, 28115776]
def EJ_1_0 := exN 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 17367808 28115776 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [0, 5, 6, 21]
def RL_lit_1_1 : List (ℕ × ℕ) := [(3145731, 3)]
def bz_lit_1_1 : List ℕ := [19, 608, 19922944, 1048609, 2097218, 16777744, 0, 19923571]
def EJ_1_1 := exN 19923571 2097249 ones_lit_1_1 17826322 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 17826322 19923571 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 19923571 2097249 ones_lit_1_1 17826322 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [5, 10, 13, 23]
def RL_lit_1_2 : List (ℕ × ℕ) := [(9437472, 3)]
def bz_lit_1_2 : List ℕ := [800, 25600, 26214400, 1049632, 8397056, 16794112, 0, 26240800]
def EJ_1_2 := exN 26240800 8397856 ones_lit_1_2 17842944 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 17842944 26240800 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 26240800 8397856 ones_lit_1_2 17842944 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [0, 10, 13, 23]
def RL_lit_1_3 : List (ℕ × ℕ) := [(9437193, 3)]
def bz_lit_1_3 : List ℕ := [25, 25600, 26214400, 1049601, 8396808, 16793616, 0, 26240025]
def EJ_1_3 := exN 26240025 8397825 ones_lit_1_3 17842200 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 17842200 26240025 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 26240025 8397825 ones_lit_1_3 17842200 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [0, 10, 13, 21, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(3145731, 3), (9437193, 3), (3148800, 3)]
def bz_lit_1_4 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_4 := exN 11545611 10494977 ones_lit_1_4 1050634 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 1050634 11545611 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 11545611 10494977 ones_lit_1_4 1050634 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [5, 7, 10, 13, 23]
def RL_lit_1_5 : List (ℕ × ℕ) := [(12672, 3), (12583296, 3), (9437472, 3)]
def bz_lit_1_5 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_5 := exN 13645216 8397984 ones_lit_1_5 5247232 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 5247232 13645216 RL_lit_1_5 bz_lit_1_5 6).filter
    fun j => !(skipJ 13645216 8397984 ones_lit_1_5 5247232 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [6, 7, 18, 21, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(328000, 3), (393600, 3), (12583296, 3)]
def bz_lit_1_6 : List ℕ := [448, 458752, 14680064, 2162752, 4325504, 8651008, 0, 15139264]
def EJ_1_6 := exN 15139264 10748096 ones_lit_1_6 4391168 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 4391168 15139264 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 15139264 10748096 ones_lit_1_6 4391168 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [2, 6, 7, 13]
def RL_lit_1_7 : List (ℕ × ℕ) := [(12672, 3), (10560, 3), (12300, 3)]
def bz_lit_1_7 : List ℕ := [14, 448, 14336, 2114, 4228, 8456, 0, 14798]
def EJ_1_7 := exN 14798 8388 ones_lit_1_7 6410 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 6410 14798 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 14798 8388 ones_lit_1_7 6410 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [0, 5, 6, 21, 23]
def RL_lit_1_8 : List (ℕ × ℕ) := [(3145731, 3), (9437193, 3), (9437472, 3)]
def bz_lit_1_8 : List ℕ := [11, 352, 11534336, 1048609, 2097218, 8388872, 0, 11534699]
def EJ_1_8 := exN 11534699 10485857 ones_lit_1_8 1048842 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 1048842 11534699 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 11534699 10485857 ones_lit_1_8 1048842 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [2, 6, 7, 18]
def RL_lit_1_9 : List (ℕ × ℕ) := [(328000, 3), (393600, 3), (393228, 3)]
def bz_lit_1_9 : List ℕ := [14, 448, 458752, 65602, 131204, 262408, 0, 459214]
def EJ_1_9 := exN 459214 262340 ones_lit_1_9 196874 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 196874 459214 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 459214 262340 ones_lit_1_9 196874 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [0, 2, 5, 7, 15, 18]
def RL_lit_1_10 : List (ℕ × ℕ) := [(393600, 3), (393228, 3)]
def bz_lit_1_10 : List ℕ := [13, 416, 425984, 32801, 131204, 262408, 0, 426413]
def EJ_1_10 := exN 426413 295077 ones_lit_1_10 131336 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 131336 426413 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 426413 295077 ones_lit_1_10 131336 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [0, 2, 5, 7, 10, 13]
def RL_lit_1_11 : List (ℕ × ℕ) := [(12672, 3), (12300, 3)]
def bz_lit_1_11 : List ℕ := [13, 416, 13312, 1057, 4228, 8456, 0, 13741]
def EJ_1_11 := exN 13741 9381 ones_lit_1_11 4360 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 4360 13741 RL_lit_1_11 bz_lit_1_11 5).filter
    fun j => !(skipJ 13741 9381 ones_lit_1_11 4360 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [6, 7, 13, 18]
def RL_lit_1_12 : List (ℕ × ℕ) := [(328000, 3)]
def bz_lit_1_12 : List ℕ := [448, 14336, 458752, 67648, 135296, 270592, 0, 473536]
def EJ_1_12 := exN 473536 270528 ones_lit_1_12 203008 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 203008 473536 RL_lit_1_12 bz_lit_1_12 4).filter
    fun j => !(skipJ 473536 270528 ones_lit_1_12 203008 RL_lit_1_12 j))
def ones_lit_2_0 : List ℕ := [6, 7, 18, 21, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(23790272, 4), (28115776, 5), (15139264, 6)]
def bz_lit_2_0 : List ℕ := [960, 983040, 31457280, 2162752, 4325504, 8651008, 17302016, 0, 32441280]
def EJ_2_0 := exN 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21693184 32441280 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 10, 13, 21, 23]
def RL_lit_2_1 : List (ℕ × ℕ) := [(27289626, 4), (26240025, 5), (11545611, 6)]
def bz_lit_2_1 : List ℕ := [27, 27648, 28311552, 1049601, 2099202, 8396808, 16793616, 0, 28339227]
def EJ_2_1 := exN 28339227 10494977 ones_lit_2_1 17844250 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 17844250 28339227 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 28339227 10494977 ones_lit_2_1 17844250 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [0, 5, 6, 21, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(27263834, 4), (19923571, 5), (11534699, 6)]
def bz_lit_2_2 : List ℕ := [27, 864, 28311552, 1048609, 2097218, 8388872, 16777744, 0, 28312443]
def EJ_2_2 := exN 28312443 10485857 ones_lit_2_2 17826586 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 17826586 28312443 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 28312443 10485857 ones_lit_2_2 17826586 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [5, 7, 10, 13, 23]
def RL_lit_2_3 : List (ℕ × ℕ) := [(22042272, 4), (26240800, 5), (13645216, 6)]
def bz_lit_2_3 : List ℕ := [928, 29696, 30408704, 1049632, 4198528, 8397056, 16794112, 0, 30439328]
def EJ_2_3 := exN 30439328 8397984 ones_lit_2_3 22041344 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 22041344 30439328 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 30439328 8397984 ones_lit_2_3 22041344 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 2, 5, 6, 7, 10, 13]
def RL_lit_2_4 : List (ℕ × ℕ) := [(14798, 6), (13741, 5)]
def bz_lit_2_4 : List ℕ := [15, 480, 15360, 1057, 2114, 4228, 8456, 0, 15855]
def EJ_2_4 := exN 15855 9445 ones_lit_2_4 6410 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 6410 15855 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 15855 9445 ones_lit_2_4 6410 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 2, 5, 6, 7, 15, 18]
def RL_lit_2_5 : List (ℕ × ℕ) := [(459214, 6), (426413, 5)]
def bz_lit_2_5 : List ℕ := [15, 480, 491520, 32801, 65602, 131204, 262408, 0, 492015]
def EJ_2_5 := exN 492015 295141 ones_lit_2_5 196874 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 196874 492015 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 492015 295141 ones_lit_2_5 196874 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [2, 6, 7, 13, 18]
def RL_lit_2_6 : List (ℕ × ℕ) := [(473102, 4), (14798, 6), (459214, 6), (473536, 4)]
def bz_lit_2_6 : List ℕ := [14, 448, 14336, 458752, 67650, 135300, 270600, 0, 473550]
def EJ_2_6 := exN 473550 270532 ones_lit_2_6 203018 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 203018 473550 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 473550 270532 ones_lit_2_6 203018 RL_lit_2_6 j))
def ones_lit_3_0 : List ℕ := [0, 5, 6, 10, 13, 21, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(28339227, 7), (28312443, 7)]
def bz_lit_3_0 : List ℕ := [27, 864, 27648, 28311552, 1049633, 2099266, 8397064, 16794128, 0, 28340091]
def EJ_3_0 := exN 28340091 10495073 ones_lit_3_0 17845018 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 17845018 28340091 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 28340091 10495073 ones_lit_3_0 17845018 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [5, 7, 10, 13, 15, 18, 23]
def RL_lit_3_1 : List (ℕ × ℕ) := [(30439328, 7)]
def bz_lit_3_1 : List ℕ := [928, 29696, 950272, 30408704, 1082400, 4329600, 8659200, 17318400, 0, 31389600]
def EJ_3_1 := exN 31389600 8692896 ones_lit_3_1 22696704 RL_lit_3_1 0
  ((jobs0N ones_lit_3_1 22696704 31389600 RL_lit_3_1 bz_lit_3_1 7).filter
    fun j => !(skipJ 31389600 8692896 ones_lit_3_1 22696704 RL_lit_3_1 j))
def ones_lit_3_2 : List ℕ := [0, 10, 13, 15, 18, 21, 23]
def RL_lit_3_2 : List (ℕ × ℕ) := [(28339227, 7)]
def bz_lit_3_2 : List ℕ := [27, 27648, 884736, 28311552, 1082369, 2164738, 8658952, 17317904, 0, 29223963]
def EJ_3_2 := exN 29223963 10789889 ones_lit_3_2 18434074 RL_lit_3_2 0
  ((jobs0N ones_lit_3_2 18434074 29223963 RL_lit_3_2 bz_lit_3_2 7).filter
    fun j => !(skipJ 29223963 10789889 ones_lit_3_2 18434074 RL_lit_3_2 j))
def ones_lit_3_3 : List ℕ := [0, 2, 5, 6, 7, 10, 13, 15, 18]
def RL_lit_3_3 : List (ℕ × ℕ) := [(15855, 7), (492015, 7), (473550, 7)]
def bz_lit_3_3 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def JL_3_3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_3 203018 507375 RL_lit_3_3 bz_lit_3_3 8).filter
    fun j => !(skipJ 507375 304357 ones_lit_3_3 203018 RL_lit_3_3 j)
def JL_3_3_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15, 480, 67650, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_3.map fun _ => 0))]
def JL_3_3_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15, 480, 67650, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_3.map fun _ => 0)), (7, 3, [15, 480, 67650, 135300, 270600], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_3.map fun _ => 0))]
def JL_3_3_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_3_g0 ++ JL_3_3_g1)
set_option maxHeartbeats 0 in
theorem JL_3_3_eq : JL_3_3 = JL_3_3_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 22764314
def ones_lit_r : List ℕ := [0, 2, 5, 6, 7, 10, 13, 15, 18, 21, 23]
def RR_lit_r : List (ℕ × ℕ) := [(328000, 3), (393600, 3), (393228, 3), (3145731, 3), (9437193, 3), (12672, 3), (10560, 3), (3148800, 3), (12583296, 3), (12300, 3), (9437472, 3), (27289626, 4), (22042272, 4), (23790272, 4), (27263834, 4), (473102, 4), (28115776, 5), (19923571, 5), (26240800, 5), (26240025, 5), (11545611, 6), (13645216, 6), (15139264, 6), (14798, 6), (11534699, 6), (459214, 6), (426413, 5), (13741, 5), (473536, 4), (32441280, 7), (28339227, 7), (28312443, 7), (30439328, 7), (15855, 7), (492015, 7), (473550, 7), (28340091, 8), (31389600, 7), (29223963, 7), (507375, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def EJ0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 0 J0L

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 5 => enc (fun p => decide (p / 5 = i.val)) (List.range 25)) ++
    List.ofFn (fun i : Fin 5 => enc (fun p => decide (p % 5 = i.val)) (List.range 25)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_lt : TT < 2 ^ 25 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_ne0 : TT ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_nem : TT ≠ mm := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_and_mm : base.all (fun w => decide (w &&& mm = w)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_nd : base.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem tb0 : TT ∉ base := by decide +kernel

theorem hT1_root : ∀ p ∈ ones, TT.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter] at hp
  exact hp.2

theorem hT0_root : ∀ q, zers.testBit q = true → TT.testBit q = false := by
  intro q hq
  by_cases hqn : q < 25
  · have hmm : mm.testBit q = true := by
      simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
    simp only [zers, Nat.testBit_xor, hmm] at hq
    cases hb : TT.testBit q <;> simp_all
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_eq_false_of_lt hlt

theorem hm1_root : ∀ p ∈ ones, mm.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter, List.mem_range] at hp
  simp only [mm, Nat.testBit_two_pow_sub_one, hp.1, decide_true]

theorem hm0_root : ∀ q, zers.testBit q = true → mm.testBit q = true := by
  intro q hq
  by_cases hqn : q < 25
  · simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hmm : mm < 2 ^ q := by
      have : mm < 2 ^ 25 := by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have hz : zers.testBit q = false := by
      simp only [zers, Nat.testBit_xor, Nat.testBit_eq_false_of_lt hmm, Nat.testBit_eq_false_of_lt hlt, Bool.xor_false]
    simp [hz] at hq

theorem bz_eq (z : ℕ) : (bz z).toFinset = Im z base.toFinset := by
  ext x
  simp [bz, Im]

theorem rf_step (Rp Rc : List (ℕ × ℕ))
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : Rc.all rok = true)
    (hchk : (subJ Rp Rc).all sR = true) :
    RF mm TT true Rc base.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [rok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases h1 with ⟨⟨⟨⟨hL, hz⟩, hTb⟩, hne0⟩, hnem⟩
  refine ⟨hL, hz, ?_⟩
  have hsub : ((jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) j)).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    exact List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1 &&& e.1 = r.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
  have hbm : ∀ w ∈ bz e.1, w &&& e.1 = w := by
    intro w hw
    simp only [bz, List.mem_dedup, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    rw [land_assoc, Nat.and_self]
  have h0e : 0 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2 ⟨0, by simp only [base, List.mem_append, List.mem_cons, true_or, or_true], by simp⟩)
  have hme : e.1 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2
    ⟨mm, by simp only [base, List.mem_append, List.mem_cons, or_true, true_or], by rw [Nat.land_comm]; exact hz⟩)
  have hnd : (bz e.1).Nodup := List.nodup_dedup _
  have hrf_sub : RF e.1 (TT &&& e.1) true (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1).toFinset :=
    rf_sub hRF (bz e.1).toFinset (bz_eq e.1)
  have hchk_e : (jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true :=
    chk_of_liveN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
      (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
      hTb rfl hsub
  rw [← bz_eq e.1]
  exact imp_of_chkN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
    (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
    (fun p hp => by
      simp only [onesZ, List.mem_filter] at hp
      simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
    (fun q hq => by
      simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢
      simp [hT0_root q hq.1])
    (fun p hp => (List.mem_filter.1 hp).2)
    (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2)
    hne0 hnem hbm hnd h0e hme hrf_sub hchk_e

theorem rf_entry (Rp : List (ℕ × ℕ)) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_step Rp [(z, L)] hRF (by simp [hok]) ?_
  have h1 := exN_ok d _ hchk
  simpa [subJ, sR] using h1

theorem rf_entry_sel (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z)
      ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z)
          ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z)
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry (Rp.filter fun r => decide (r.1 ∈ keep)) z L d ?_ hok hchk
  exact rf_filter (fun r => decide (r.1 ∈ keep)) hRF

theorem rf_entry_lit (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0N ones_lit zers_lit z R_lit bz_lit L).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry_sel Rp keep z L d hRF hok ?_
  rw [hT, hz, ho, hR, hbz]
  exact hchk

theorem chk_rlit (d_r m_lit z_lit : ℕ) (o_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (b_lit : List ℕ)
    (hm : mm = m_lit) (hz : zers = z_lit) (ho : ones = o_lit) (hR : RR = R_lit) (hb : base = b_lit)
    (h : (exN m_lit TT o_lit z_lit R_lit d_r
      ((jobs0N o_lit z_lit m_lit R_lit b_lit (10)).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    J0.all (sJ mm TT ones zers RR) = true := by
  have h1 := exN_ok d_r _ h
  unfold J0 J0all
  rw [hm, hz, ho, hR, hb]
  exact h1

set_option maxHeartbeats 0 in
theorem item_e_0_0 : EJ_0_0.all (sJ 328000 262208 ones_lit_0_0 65792 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 393600 262272 ones_lit_0_1 131328 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 393228 262148 ones_lit_0_2 131080 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 3145731 2097153 ones_lit_0_3 1048578 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 9437193 8388609 ones_lit_0_4 1048584 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 12672 8320 ones_lit_0_5 4352 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 10560 8256 ones_lit_0_6 2304 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 3148800 2098176 ones_lit_0_7 1050624 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 12583296 8388736 ones_lit_0_8 4194560 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 12300 8196 ones_lit_0_9 4104 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 9437472 8388640 ones_lit_0_10 1048832 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 27289626 10493952 ones_lit_0_11 16795674 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 22042272 1184 ones_lit_0_12 22041088 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 23790272 2097344 ones_lit_0_13 21692928 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_14 : EJ_0_14.all (sJ 27263834 10485824 ones_lit_0_14 16778010 RL_lit_0_14) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_15 : EJ_0_15.all (sJ 473102 270340 ones_lit_0_15 202762 RL_lit_0_15) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 28115776 10747968 ones_lit_1_0 17367808 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 19923571 2097249 ones_lit_1_1 17826322 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 26240800 8397856 ones_lit_1_2 17842944 RL_lit_1_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 26240025 8397825 ones_lit_1_3 17842200 RL_lit_1_3) = true := by decide +kernel

def TR_item_e_1_4 : List ℕ := [172983617411512128,187890579657428,14505293052315842,14616048950116130,353670337567167266,14504510168442147,14617235400975601,7289914173854014,364415253746992322,371668287423905283,3795992226966768,7404118166081854,14429748729858050,357090210382095649,23163352250370241,3644928253348034,100846624510873918,351377737506574849,679627869082320627,678258075735117719,678192291391518829,346494805147708525,14580433809077811,357090214587365186,678296430866811072,100882998330190957,100845148303226689,21908228755373569,371667887908282179,14513878896261171,22479222216457730,14654807774871888,21794141892437235,3646102261745859,346494796909051632,360883060767701041,681715912194100032,357128162044065901,353632773388584963,678331658958391347,14541683135377453,353482467586394402,7330139441413691,14580132672808033,151463634545858,368746219895542532,364528754399950992,678943738944424129,347104533386411053,14503731698520627,158555438521731266,113124987795284,14504139066825314,18074660208136755,172983621438720240,371568864955323188,350100962820278881,10972703029414032,14578880310434356,22479222109391186,349949107119481345,151875438879843,3722021444634768,8264369102045473,378738253286742672,21792776100268225,21719588334502032,375198520810881315,10896779429913699,172984004619642193,7289839775637315,7329756176419104,346494975949080913,7441678393357921,490547653618756705,349876408107101330,10971157899147120,678334394536008240,678342581057009965,350138138837336365,14580832960383168,100844276110894371,7289831536883521,264975785335297,346342951066523710,3796766914636848,678145354410186814,22692540002551690,357088636797714723,7290218985680208,21719188629803521,25452152417166433,23443616228723905,364301745625967713,350136952554115632,11084245803417651,678198557478965952,349911938158619541,23443604084302995,371568951330068542,7289839818330672,145929534863090785,7215852940031038,530259516388196451,350136956547159600,10860929273369328,79240931852783666,7291001554117739,112741712077875,353558794495435873,7440532709801569,7404501474773329,18037095987520513,14579655043673376,7476910646741328,14579263451538529,346342933657387105,18110675220645987,7291013911225441,10822018035575809,7401765898050145,7291413273544945,14578109615140129,364302153398993185,378882191367457059,18298928640245859,678145762351595760,18037503802591114,375387177753290019,353518894149313824,21829565588977154,25439241035640002,7440137338065603,353556837686338657,15262978777823329,18224970258401474,375238437464024161,678144579846663264,368060931799272490,14542082416714898,188653037174928,353557616196971617,7328594438862626,11048235121732660,7215877273789588,360770725322012353,7439342434633825,14654033171278851,367911062308602193,21718422097205761,357088649073555314,3647659498859810,7299986961250082,100883809369437747,371593142634065187,7290002507590994,77501219595504,11649009665834689,7215086320261922,7290002551809314,360885790633480801,7365363754708030,100844675642202914,7290606266477667,7441792289935678,3682900128872699,7289048965625954,80177888808105793,7252267484804929,21735602176554818,7440895643618113,7291502795106622,23443604125001758,7291392975599426,7365058921571523,8051430421739714,29950]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 11545611 10494977 ones_lit_1_4 1050634 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 11545611 10494977 ones_lit_1_4 1050634 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

def TR_item_e_1_5 : List ℕ := [7298547624179520,21869082585188545,7366550039262819,21831913991522546,683594143826577506,7328981740014733,25250213098225392,25400906329844977,14593931768586048,371742245634548833,346342933700310627,678107394775222369,7289048990426893,23163352333093059,7366558066025569,7289988407313554,375236105711782132,364302532505714786,7291788599356466,7289843851413556,18035530472835073,7291409197123777,14505684219307299,7291409282058433,360771108462250081,25324571011378465,346343708304820225,10897953568372226,7252259374743745,10972315768071361,7290231195903072,375273665812648035,679613779486319954,346343724568913671,18072340563547968,346426794528786529,7215482073282099,11009101054722049,349911938098478592,100845430073395251,14617227295586120,58761627487488194,21868703563457854,679018883776736354,360771565663504151,144727247306995490,189040084858704,373432221867891553,172983234136693488,145102946756055848,7289831620989982,7295351359592256,349911938098907329,144727382350439571,77101687415905,368096955008459326,353595968959297680,7289835824641683,112725404624018,357314222605298787,8725386482694243,18041115519691873,7295367724512961,354992382985591297,346418665474894995,113108671835283,10934759532215809,7825996116859585,14578497001650002,7401765898921202,7290239350524098,7440125022545089,7304744463685443,346381296858358657,678108944067835682,375198908322163589,14503719171990624,10973106468136274,360808709629170238,7215469589224129,21732682836944065,79202988282083139,7440116963576652,7290218878626962,58160473369537827,264596891812082,346501914813186290,18186623406494260,678108569083117251,349913475764730634,14579663070887664,87391842605531426,14655590575603344,527524724689090754,346269758121419326,10898365331580146,349876698072331294,18074472885651792,152654249415170,21680845689399550,75939779985698,3833173135697091,21869568663663646,23153176396463856,58160864748418755,357427179626804254,43133933739327024,58160469378042152,21869494605029950,7289922072785950,79204937181963361,7441686545310828,79203355235066977,3833576670071628,530522710753260574,353708774996189758,11008713795628035,346532748471153694,10971940484731536,79203375576032544,21867918769400948,7327020683723043,350063382037837825,264588695649793,113524426580542,346343337181947171,21905501421284498,87392192327544003,263797786340641,375198516859235425,87391874965644385,360920652191774256,346344499131416211,87391776316714273,21682782281783809,10972723411971265,378917391135089955,378738970815154465,7364201637183028,371525115793494867,357275868577726802,21907849565924641,79241726715816963,378739011582010476,353743916729554752,14578101632162736,14580837206664481,18187393722237120,151088859924578,87166342031856670,7289851961327809,7291005586744465,75153032050323,360770729273671969,7366541713450322,7214686787183762,360845087228863728,21829569624262657,18260964757840993,25436513527704817,7254607434900577,58310783931562082,678182930900694334,7215560082664330,7291487588253891,15338122684369728,7440130806921312,23303466030172993,15039892053227329,678190831608121440,22552018627176586,8725384945953793,172984000457946142,8]
set_option maxHeartbeats 0 in
theorem item_e_1_5_chk : chkJobsTN 13645216 8397984 ones_lit_1_5 5247232 RL_lit_1_5 false EJ_1_5 (decR (unp9 TR_item_e_1_5)) = true := by decide +kernel
theorem item_e_1_5 : EJ_1_5.all (sJ 13645216 8397984 ones_lit_1_5 5247232 RL_lit_1_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_5_chk

def TR_item_e_1_6 : List ℕ := [7301719427558208,364454770613382433,14690822956807777,264580544130386,21680849975878753,678108968531219139,136952896983082775,360847559333201008,353557241296280257,25436525801619745,7440512409087314,21884537823584064,7291001510774977,7365759041042017,7291021980478561,683592566164006081,371742241728441431,10822438080341089,375274073497651345,14579655044558112,7477693404531024,14428582577916001,7290634593061058,367985411980010593,10896779514848354,10897162784271361,346343316968374370,14654016777996435,360809092769670288,360847443738240193,678146924087848033,21793560066571797,58235679860392131,14656002210058992,360922596641556674,115947192121933827,350030554271466142,158594580403158578,25587973126481200,21869498680966947,158561834694115011,14692779810150928,10908691770212688,527833914365491299,18187793256260350,18223516428350978,25286619403346787,346530412260191426,346531598883159697,3759989450563392,14655640004149918,15034412601723074,172985170434504387,357200970484156630,75927677248754,346268192476156656,3795205264883762,678722218445707826,7290626693253906,14584497908244289,7476969248985793,14579712499074241,364314318419045712,14616831664553666,530259512269096032,7829909864234546,21867529470497523,14690814676126035,14504909828484387,7290626438449442,14590662120373057,346457232518570881,678107378638084803,375274045002066438,21793542553248960,18187793170385042,368097741929005726,7364996837885954,18187801421589314,375285549444148514,7327016521933920,14542098763991328,8433417497131011,158555809390215265,7820520888762064,364415369593231873,368140438540177969,58235679860392035,7289848014105891,117074083900105825,21718022818950432,678182156299201632,678145754155402773,136914906026393685,21723151088545064,527833914365491491,7214859796488862,7328574095247649,346381673306831089,14654016989876880,21867918769848003,350026608038225187,678183709582398192,350030692884705813,160357507561493187,360921813797956657,50347372497970275,10858807652133992,349875919010177086,7328573925825025,14504135011642465,8884286493604033,59137417853337697,7290235101565680,357094258410276962,7295359570781377,347937386943463009,10897566391074962,190626069238320,7327024930531102,14540904201406633,50347397147793216,11008730228696168,25324587274576993,25436513697113090,346530017015884946,11122213673802482,158556991720896097,378955754226063190,357390777101191009,353596375025271074,678108173710505712,367985004464417877,21717614962713696,11009121480189170,364303710589806238,367984612917425714,8884284691424451,350175307642477106,18272877056133408,354698065758691390,117073951744891395,357125553261969697,353483641763776801,375349605464756737,7364201596052113,265371370246896,11048650748578083,7441690539884835,14654424677576019,10822435026647043,11086206815476273,11047085232980161,25249418108061889,346457232518095969,7214686830558817,7289843680654850,375198529048224915,678187667962948704,21867905746483975,14428574521694017,8884285983996001,7215593631842498,7456729917802558,678183054988363874,22861207783352087,678198748877890658,678349013911448085,160357458639136530,117073959983087809,678182930914940737,791]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 15139264 10748096 ones_lit_1_6 4391168 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 15139264 10748096 ones_lit_1_6 4391168 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [7290630642705504,14540516940948576,14505684219307299,7290622533667010,7441694741505121,360846660898612321,14579658822362307,25249426178172000,7476910775032417,7289060923312369,7327403909803107,7738359943799905,353556829447235230,14579663069532961,353633539669940930,18110757858513409,3758823333799056,353558802649163043,14430531404492067,353708696604985442,368134918848336384,21719271269017918,678108948231859489,353743916839659650,349875902881363778,346531203215037264,25250600407430976,14655182887899939,153037386994178,10896783421860961,10822017993094850,367984625190036577,10896779389225200,7289835526923555,7289848056559105,368173282133321041,678183681129302113,346379743657820258,678107782163948643,7289440367551789,349873954045848675,350136952555028304,11086618535313459,678183685333138944,346344474713536610,10821638973537840,50346993264731233,681976167163854347,681789096123540578,7289831536736354,50349353597941345,346454868528295009,21492204924773619,7254236651779585,371573194477741059,350137347880702537,357088632761553409,7437764730922128,371516440268256912,7476910646750496,264596851584337,346344474753377566,25362159862652787,678713612186433024,678108560927616775,7289832135703303,346344474713536609,57560905661511216,7437772763504456,346417316076409488,14580849266518850,349911526587835678,25361360795156307,349911527021328434,7327004376941859,3720843233284608,21528998828385022,346495180047072769,7289823381272065,346347605784536259,7289048777656659,14615661855974499,353557608339612958,357125430964008962,349875527717781699,346418486261439075,681940567909583042,21680058980330797,353633923063213155,7290626736158307,14430253836367681,14580433682551633,357201358082141283,25249443670720610,678331658873456689,21754421055277158,18036317351264593,679014186975175874,681978902614918279,7290622451791974,18186610964014177,57560897249883744,681977040037728780,681865015390488678,14579662989441126,50347820697279170,353593701192941761,57570334977402003,14468132442502764,7327801404412560,7401778171974192,346426745561745601,57560889225337489,353561505610102380,21718397803677747,346418873395822081,22545756354724129,21491414478637250,14579663075306305,21493770865929506,21500815265786696,21682028231447052,50385360798674114,21793558733734184,86790634810656963,678144963074029392,371525050563675266,21869494940298910,678712825910020656,3644911860075270,678258125078667934,21869889806353442,357125512068772126,14508399644426067,346530811875969314,346494796971393267,346418853180918003,357350872973230128,357125430964009009,21492979953942720,50347009614233089,346353089126552168,7214678845802547,353557216709005827,18075060601141393,357164580408293184,151080579219649,14429365419755665,50348938098502754,151875526049388,347104532526492866,7254216916383841,21793151087640817,7290223127124577,360883442572899841,75935871678243,21792759751231777,10821634683844705,346342155187922161,353557612205079363,7738751366046864,10972707062473825,353556046858894945,100883026612076736,357350856495906915,21492205179595779,346494397501173032,22692160556532051,349875119946516771,681752298440835171,7820516772080941,346454884370792737,3869979101310242,7440112963593886,7738351833425182,22166160236329153,22692148417981250,86790618291759937,50347772035873059,678182923344033985,151080494708845,58310775184177249,50347772035872771,14505268294305889,7291396965630145,15034412645083970,14654008752547102,7291372591134817,678718304626194433,236377576618093]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 14798 8388 ones_lit_1_7 6410 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 14798 8388 ones_lit_1_7 6410 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [21869486492839200,14693162949919056,25325745231218786,678198553528633537,21643269278377077,25325366169157970,353593635389356082,14579671306881122,18238256797216035,681751115983637187,349875919011769446,7738368269175122,7738352255444638,7251896363144112,21867912823062674,678186811992361250,346418869402552422,158555446632534578,3644536747096916,172983621436075203,144727223017001876,21867961319456688,25287381862193664,346418869443699555,7366550121990192,7291802272946690,14579043046543928,349913475076432947,3870374429210352,360695992209560400,145929544753992528,11084245803424177,172984171432204994,349914263616018260,14579662984165296,158571252248763170,14654791466118337,349931482647045168,364339729678127977,3759198634598208,15033633964604996,3833964089234210,14578101462283970,353669554935908545,25325370205323363,151867624449266,678107378638070978,362214888856317702,7289052771354768,367984629351415346,375198520850699043,21905489145996576,10896779429913698,50347776192394897,7289839779904328,346531973740471657,10861172274078915,50347392924755092,76722835046696,21717615002545249,7402932052194818,7291553752355617,50347376533274209,346347605914597064,364565298548717904,145929699674357859,7738351748490337,7738352255444638,350212121890975011,678182140159409809,7252642557914214,7738356080157793,678186816193981731,346347605748234342,678334015598261812,3947855348083605,346342934164350622,25251049360426851,11047085233003152,7441686610352689,364302133013357569,3719689733514531,678145354409302078,7738735187314565,264185129051806,3870745511376577,58235638500320353,21717635386867203,350513459007174433,14503731613585971,7289831584161890,365804640709116051,18074725944477840,7328594353103518,58235679860401298,350137018247160478,7289831621279280,679626303566294113,353556058878453510,350100179246340961,10822022153128080,369428784646593313,353596356252076176,18072727774470814,350100570580135009,25399715757401089,346419701503833601,7477301940710547,18034747714589282,21717235982499937,357088681262347824,7404497997281426,18037095987520513,14579655043673376,7476910646741328,7365750886868065,346418869318050913,7290622446511299,7291013911225489,10822018035575809,14540529171548161,7291413273544945,21869498426162977,7289831534132737,25436501213506708,14691984736822371,264988272061635,25474864708768318,379067692563588240,3609691879762996,364454403695198449,378730320134160480,7289847844217952,7327403909793937,14579712328606270,7291018073484482,7254611766125665,58160473454011491,11011070347458050,10822421601686401,7440911857216656,353671112084963569,3908322089552065,11122621486235331,360884225115698785,7329760336880737,226241463748706,25325370076608195,346531981809733635,18260960597821492,18075459278228020,7291389110533634,10933577371395742,21722299534117155,172983234178266772,364490406602745027,7214703094227555,14546787156993362,189439956334322,14503745583148129,681940559670916657,14504514118788213,7738347926435571,678182148060079393,678183706012493574,353558411777231621,7214704875611328,11422808977324129,14503336032642718,7440308312482462,151129160589886,678257285244724513,14508399410381093,21717639379659838,14504510682445922,678187667962238786,311]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 11534699 10485857 ones_lit_1_8 1048842 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 11534699 10485857 ones_lit_1_8 1048842 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

def TR_item_e_1_9 : List ℕ := [7289847884915808,7401765898930368,7366933263108387,14503727327053921,14655582377616482,360770725324219586,7289843681544291,25249434331014240,14690814633653858,7289052770470033,14541299698756707,7738351790072930,353632765192382110,7289831536317218,353558394922120897,10897686019772930,3758032422291696,353633947396973859,7216635529719075,353708688450364513,368134910694609408,21794457210137374,678108948231859490,353743908600998498,349875120043109185,346531203215037264,25249817739045696,7440504255337251,77892639183361,10897566179650754,10822800665065153,368060552694752449,18110683332781200,7365771187135779,14579671352007170,368173282133330257,678183681044358338,346454888406515810,678107007559886019,7364585115362610,349873954045848771,350136952555028304,11086618535313459,678183685333138944,346344474713536610,18036317521165872,50347001419343042,681976167163854352,681789870642677858,14579662985902178,50349353597950562,346379723780484289,21492204923888787,14468132441617921,371573194477741059,350137347880702537,357089415519343106,7437764645996784,371516440268256912,14690814676135200,264596851584337,346344474838312222,25362159862652787,678713612186442240,678108569082228487,14579663584869127,346344474713536706,57560905661511216,7437781002166088,346342171328598672,7291808728869697,349911526587835678,25361368948883283,349911535175055410,14616045000410403,3720843233284608,21528998828385022,346495180132007425,7365750971816450,346347605869480035,14578097554852179,7326621318325443,353556825581823262,357125422810281985,349874736891199587,346343341514503779,681939785066849377,21680050740784434,353558778230467779,7364980572452451,7216398815210306,7291393144017745,357201349928414403,25249444095393985,678331650719720497,21829557648467046,10821638803636561,679389910713345121,681978902614918759,7289831540275302,10971924178609345,57560889096165984,681977080806363665,681864240871351398,7289831540275302,50347820697269953,353668886709387361,57574248767235315,7254236652664433,14541697193366160,7326625270436400,346355514602883170,57560897378170513,353561505610102385,21717614960944179,346342937736494594,22921480093778210,21491406324900961,7289831541205825,21493770865929505,21504729054735176,21682028231447057,50385360713739361,21717623074406696,122860105606112355,678144963074029392,371528964351739490,21869494940298910,678712825910020656,3644911775131398,678182197573067422,21869889806353922,357125552837453086,7294503854587731,346530811960894753,346494788732731539,346342925675308179,357350872973230128,357125422810282033,21492189041541216,50347009614233089,346357002915500648,7214678845793331,353557216709005827,10861165240400017,357163797654973248,76718503379041,7214686787183857,50348155256663137,75939866721905,347484170053610593,7254217345480898,21718006339829905,7365367874926178,360808305978816002,76718544533283,21717615088346401,18035530473683137,346342155187922065,353631974195100483,7738751281996944,18185820009587905,353631191606705761,136952505562153056,357350864734568643,21492987936500739,346493614743383336,23067884295586131,349875119946507555,681752306594562243,15034412561919282,346379739707916577,3869979186244897,7440895636448926,7738359902217502,22166160236329057,23067872246393665,122860097240951618,50348554793662755,678257285334055009,76718504687730,58310767030450369,50347772035872771,7291372505343169,7366541714325602,7820516940180289,7440112876889374,14505268380973249,678722218419566594,240291794663538]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 459214 262340 ones_lit_1_9 196874 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 459214 262340 ones_lit_1_9 196874 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 426413 295077 ones_lit_1_10 131336 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 13741 9381 ones_lit_1_11 4360 RL_lit_1_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 473536 270528 ones_lit_1_12 203008 RL_lit_1_12) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3619651246036800,364565547191478046,59137762818120241,678118907624938035,681902196512451078,681901413754651415,115947180101939815,115946784476297041,21648144997873250,350212113663851331,349912368205775184,681825936527917296,59513502949117447,18222732481909296,357164568351931249,117073955991624290,190605769484542,15647316115564798,681752709953445745,378806259911953175,3644587535378686,681794713700869918,158593010640833298,346883012681545744,59137750756505424,369128209774662195,18072727865745216,59513478452305728,117074343165345986,117074351319086835,678726132108577011,678145741798303511,14580824846903058,172989667086202370,172983629675165192,371705910586080776,117073955664893808,678147307480721662,7476969673664279,678107119329464978,681790274549868311,15647316030997271,59137355302516659,364564810846421089,346348559473330419,172989667086663216,117073951831135016,364568274739669246,21679276351256212,7439354709042097,158555442557440561,349913100104248144,77493234419954,346342542363574942,7821299656373808,357202190142263858,136951694356294464,8433416417803784,371532918922352521,357164568854378498,350137091715713086,364566710418393648,14616073408767742,357127380397509265,117073956034077936,350105796863928574,371522050033310257,361314721559070960,15647318111043122,357276560286012002,172995912797700337,50384948991653384,360809080325881353,349886649144384289,353669147646769200,368590451265783454,10972323709904112,679765634465725248,58310775778721877,160131900308136190,58235746109628478,117074017396465726,167705688547390,679776593746212866,679776594438961926,678712825394253330,678713608668692565,14578099268107797,158561736856510274,678119665892530000,136914515158875767,172995888343329622,136926433867751254,59513207077016182,18073490324106048,14616073373395825,678145750521334417,355140324605050374,18111470167872048,378844204858329745,14580042089559889,678145354577238673,678722222778690647,14618421682440978,124438203700936945,136953288361106066,136920147331820360,136913797353116168,18036321993902696,679325724580948849,350026974997955346,354688672707500737,616018362688752,59137750756938435,371781380142549602,136913759347534899,228190291181576,678146149652746802,14584497933258837,350030652158965584,3608925346309918,136951706792434371,678722218319637704,3684078078356087,59137351097826819,25248655650083331,21798393721321008,346530008613694272,350061824088760176,59137351188654960,346267789121186878,14579667062346243,15043806348982274,371554383892866242,360808298990259027,25287382471292977,59137417853337844,357180402581328482,678144583839905714,360770745579356946,160507640965778064,59137355302516417,59137351226970721,136971296121484801,349887317763750728,188661147582288,346883012157063838,357276107176058739,357202536209990302,59137355301184752,136914142572698163,15043809772518920,346883012681545730,25362275624543473,350139696367814302,357126263571170498,7254211979593970,357164177485215890,136914921084625969,57578162554870472,123235953220588342,681826668539493936,678722218362530325,371553598380424710,50347001504291379,681976225598884048,50385747971959399,349987058599205392,350101341041467200,353637510319987536,349875529505819280,354689456787933744,353632879766149684,14616081619024753,357164617767916130,15035196695427121,349911657472587362,364416420935158323,350137091715711742,346458391711566384,679313987498281108,347550705830837766,349962462497788465,378817254788981954,349876697777607507,58236009508675392,115947175856062658,18373699423849009,57561272661961776,353633144211957041,14654922391540323,350100175081466929,50347005671439216,346418209457174032,18111515645965872,50347001504286914,681976558474665808,189072826722919,681826293341517411,10896902242791175,679313989453570994,349911919589309202,681826672490273331,349914294654715975,354688672708809314,115946784647046384,14591453061468816,349915050195794257,360770337935940147,3946013070276289,115946847198462622,159305367110032126,123236002143150142,115946846179173022,58310824693156034,87823637719874,59513254810297441,115946788596261118,117074018415626014,160131900308080702,58235795286663838,116848698579175486,678256510049853502,678712825910018135,160507797057110802,115946919647780926,59513140573250206,117074083900170910,160357342791999550,679765634537333952,678258077453237015,14579712498421350,679776599262719038,15647312594222610,158567998912766014,678273779472629968,172983349940670066,158561834708302678,115946912428130512,678181481319115006,14429497320624199,160507797226979522,57573466027351872,158568121219369160,679765634537333776,678712827114142487,1670389501410055,116022056241864766,115946911494053950,59513140573250206,117074083900170910,136931146702463038,116021934636447952,50364266765600830,136926409406551880,678269197084326736,679776594436308498,678712826589494802,678712825925057286,679776594438962709,57563357168076885,50364380931102536,678194052336672592,14579647277416519,15035195502111554,117074083645292738,58310899011110686,117073968052922110,57567195791771710,158568121224723272,116848517515351888,167575228031230,678181530241475230,59137359865953047,158555483703560254,158561736856501078,59513084792322256,136915361849550622,172983227231287505,8433416295751510,50353308157484830,136926409406551880,136926433855208272,158561736856501072,15035195506562896,678262820877019968,58235746364246791,7833823736907838,678187765806835966,616015451437842,50347830633046078,678269197084437320,172984059484777557,15035196767090888,679313983208778814,158557049303934738,59513084779935856,116022106353182494,59513140573324030,58235795286739006,117074018840224414,57567203947323454,59513205802991816,679325724750716737,679325725952097047,160357392135292437,160357458639200926,58235630347175710,160507681716052030,14429538089388094,678712825910900930,1292318181735957,678181530411429118,679323376996597842,679325726463475799,678712825910018130,59513140573176594,117074083900170910,160357342791999550,57573580166995776,679325725274388776,115946781732257877,50348613815453470,678712825328983880,679776593756831250,679389912163401813,678258076928588550,158561736849378933,679323377750390998,679778160039477335,116848583237783154,172989667056724801,678712825244049224,58235795286609429,14429489421829918,116848583237912638,679325725259348162,115946798039710470,160507683074950942,123236002143094558,136927192159917890,678722218325139280,158561745003105813,678722218579795792,679774246165593606,678726132803059799,117074017481197077,117074018415495363,50347047875256382,136920188107560784]
def tc_e_2_0_1 : List ℕ := [162870541590352,58310891112112894,158561875464636478,158568879529405264,14429373579878224,1219521707292866,57578276713724738,136926433867751240,678198765190717270,15043807028460295,678713609347283138,678713608667807239,58310760673622790,172985623641540670,136926409401243464,136926433862286152,172989528448702294,158568121224723272,136926409406551888,678194027875334992,678726133992144402,57573580161615959,172995912811588424,679313983391050582,678712827112372998,679323377676074517,160507797226998551,136926409394137921,50353438622284616,158568121231939400,678713608001820502,117074018840179221,115946796833982238,59513140658313982,160357458384472126,136931146716616512,50353438629500744,678713607989305168,59513099898306069,59137483083302974,160132024395842206,50348613815453758,14584400058166088,678726132278446082,678258077014407943,50348547927227925,158561736864601928,679402434851416912,678712826685046293,679325725259348743,7821300990524949,59513140658259742,58310775094996222,160357392135309314,116848649656738462,117074132992402174,160357392135495454,116848698748969726,57562508246393086,679323376399592264,1671955032029975,353669175616094878,136952095172474930,58235618160230504,115947196412023345,18036322676034145,18072377756025075,59513474382372723,371553609457410718,349913149519309054,57560897294130003,350101349360639816,50347376751061875,349987058641681928,136952501654865982,15035195319280336,679325728652785299,136951722847716102,679325728866900688,152250767328006,371555574295044862,116848921068170494,5042]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 32441280 10748096 ones_lit_2_0 21693184 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3766026948286272,364416823211545630,364452988852394545,364414870520452126,8865910225218622,360883043007515378,368096968766925886,188253352807152,368061099038274814,349911528202050096,346359351316720702,10934353585244400,678146141371617840,81004476915910773,353574808501038142,353574812534114546,350100955587138192,349912310959839889,3945511025060926,350062600624968766,349912311129713905,158556379897202882,14616839902745089,371705869817418530,349911528202054898,364490810171534398,364302699357837120,158557770358485310,368061343478862337,7306249193441520,678198553359215664,371628745840862519,360920615287224144,158557766411220816,678108573030339169,349875527734573367,678331659044215632,158558186201628789,490637269022054209,81004884517771920,681903378802856496,368096950975317045,8865524746621872,681903378802856497,357315245010183285,21793151129232434,678145362561084478,79202968014883127,8865518820756308,14616048948325438,490584451235498739,349912326587380030,364529153158009392,346380901783902980,365804652728881200,364354990565064432,100882219392677618,18223160089430211,145103106514157762,371705480776009922,368098513907890226,22692556307802430,10896796838883646,7478863608549937,350062362397297200,22692152528879760,18073258613371198,357125577978419952,10935290329109044,681714746381011825,681825894909935917,25339524733847434,79205026490767923,3796778992241492,3946277516112190,364566721539724318,145103354373049152,100845148347353282,100883002193367649,349987058472351555,3796395877749790,349875124064064452,3834355555736132,681901572796139780,349915040858290477,22692173972249156,364529145044980276,100885366833122112,349987058470582081,22692560343533762,10821652091072830,100846713818248848,364529128696823907,3648054952121374,349874728832120835,25339614422648976,22692551976129121,22692543907774657,7291800619094066,681901568729860656,21679280340987181,22692560299734674,681825893767760162,22692543908661130,681901178016301346,681753476398270573,14579663113341229,371593126412430579,21727774462465054,681903765935014082,145103106514185517,346503374501976721,79260133838943792,349882645673908052,368098911944888976,681901568480480114,357127383310553205,678258223263728880,364542916350099573,79202976168172273,7253437333948628,346418462743345296,357276886024112882,360931166079874608,364490391355670257,368096964699764786,678218933597999857,364415266060978477,3797174558053008,365805044235465022,349892927514703728,364377778919885040,678198553400519040,368060935791625269,79202975965747058,349882645673908052,368098911944888976,681901568480480114,349913487520714869,187875799266817,490637263121109764,3644528552207280,18035918073451011,173021177332662048,14520145024871619,14580074722171682,371779439031527808,8865926703890355,172984081739434176,346343014939981652,25512055344124417,349876714039939585,10859626947292222,490545785988370992,349927585398250032,346380128496309168,244208286531428,371854343114598430,495695076953702736,19538062887688752,8865926874635091,494189829476159518,678159436237134768,349911922003513645,264963556952304,494189446250918206,364301753970313968,14580201089452368,349950052571339187,23444023932670512,346492452582904369,364491964093077363,682541087778183026,100845213534269482,79205107995408203,100860085931802827,79218398578415435,23293397184556043,80177971277060350,79202959690839553,80403869097206795,494342092132932097,350176877195088432,349882645664415843,173021177332648083,7479646366339779,349876714039939585,8865942856936510,350026587655266819,21794520702804481,378783151954629410,371568860963421744,357125805521539390,368060556772519155,494414892684679970,490772891790098256,496071612159349316,349912326587380030,364529153158009392,18072715840658180,349951552812442057,364565547528952580,3795205476802944,371592355715790337,378730401246415730,350077466952258096,364643411259345650,3795225817335168,15262977961244161,350212187795848994,490584467610653232,378738253329209906,12701924638488384,158557400180478395,172991933788354369,158556983576103747,79218398570379092,80403730491902795,80403479753225278,196497853813822,100860085931120450,172984081739434177,681790759144224596,172984106245718122,79205026466193219,80177901718053899,79242575463485758,80403324662537003,158608671908467006,8049082987991425,14578097555022481,679626303669326210,679626304511589421,173036437936847917,158557945376175939,14661925682706260,158556983663573186,172991999018170196,79218398563301204,80403730491902795,81004498273006654,10934507571418174,172998954147253115,100859996256952148,79205026458138435,491380100907153515,678941390542321297,495693202315346986,100852975940458750,80178361554281483,368746224014611486,172983374571730174,79203437829335427,678108731731384148,158608663436114986,173022045756880724,681954437068388180,8865524747088791,23443622129471806,678350408537790718,678198554303183917,8865524746617901,146079834419054786,158556314622699838,354316080900229739,100845821282947102,678941394670688067,354316080223403927,145929935209642033,81004484940992830,23293316326768465,5118567178991426,80403324662616382,172999060136976260,100859996256952148,79203460942559041,357178731031664468,79211264059247425,678107100986689748,9015821475823509,81004481965709566,79240929344917822,79218414877805387,79203437573916683,353594798907678539,100852951428762432,7290381911758667,145103033130718270,15947891113052354,100901410134866114,172984938983144843,80177881345210561,80177894388193534,15947891087578946,14593915486671166,173040368033249474,158556379860596545,14661925680936788,145929551146629314,172984171440273216,79203460950613825,8264373995063924,80177884603813918,353639972746847377,80403335121106754,23444150255935298,100897505589668926,79205026466073411,158989355218772,145929560381708350,158571162559523134,172984106201683777,678189947185428291,79202573279308906,79202590690917995,158556620643360587,490546884959659211,23293397184115966,80177906047244350,100845833491305315,100860085931120459,145102952527644961,10934507571418174,145103033130717214,79204146185521346,158571252249827156,100860085947948884,14580543331989313,14430253838137154,158556992737630462,678107101002817345,8039322299971690,353725097922317088,8039086507685473,353481765981890590,678189947185428337,679627870788927370,678192291391520650,353564632563950893,100845123842018180,1521665111739169,145103106514186558,678192297070668094,678272328151695671,7299984557391754,146079833314895902,173023295218985278,678198553453841204,678350408643754093,158556379852507031]
def tc_e_2_1_1 : List ℕ := [172991999018170196,158556983576131412,100853041119786836,678342582509751843,835187198148501,681790824382887795,79240920268291114,678190073328506699,80177890419091498,14671996649261907,145103107618494718,22692239201628478,158556208877724817,81004480864658017,14579810598031390,15265327825336561,23293397184118368,353717271955519556,678350412709263217,145102956437276567,100852975881197378,678219712280911691,158557148337753130,679627873252177748,145929935985556525,14580064150866722,100860085931813950,678350408540046539,678350410085874741,1520099594386477,158564142201692036,79205026466174787,100853041112708948,173023155512954403,21878065632688131,80403324662616382,146079850726520062,678108165344010624,145103354482675605,158594983883896514,358629095804696161,347788666826168880,3797566670817840,375208672240439614,9016212121735826,350002717660205713,18073897750190689,349964835277036226,371592508381397233,8038932521158898,79203436471964208,173020794278662676,378880715245146644,353518865712990964,681901030529938945,368060935791626135,428250396530]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 28339227 10494977 ones_lit_2_1 17844250 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 28339227 10494977 ones_lit_2_1 17844250 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

def tc_e_2_2_0 : List ℕ := [3763694979735360,375312412112376382,9015804436290097,364414878674178622,23443991300517118,173021173304412914,364339731376396995,364565135487454082,368061094850770946,349911544679373360,346359351315854590,10934364121325424,678146520560620080,9015804435843863,14521706378701054,353574812534119058,350062600455443088,349912310959853809,172983633625963298,357200982883491649,173021177376202610,158556379852970691,371629536751931905,375275414360627953,7738755316413694,346511202292634256,14615673877352688,375273832537608386,23443991299650814,3607740673252083,23443605821915427,371555174718581953,244204380389617,346418879421295678,346456038039151152,14655978088639776,21680851756872958,526766264278120272,18223787771571262,681751119976685428,364603902492525335,158555842090062385,681751120055408449,350176110912857399,10821630861384337,349875536059938960,18149417738606400,144727382350430450,353573242918189104,364490408512442928,678186817765724354,494189829476508774,18336904581174002,12324134098073236,681752844484877040,7328570105696358,364354973663482416,373018940111997170,351414804644024928,19538058596710130,7738755273941427,351414808890320542,367989293117754098,678145766300176944,190618043804549,15935371108799038,7738352255900258,7738747161343537,18073490105411230,43133101722966914,378731110977165140,50347820698205044,365805027885081697,25452161036697744,3720839281169136,144727227514562206,349889649757936177,144727222889618257,681789471152965970,678107043951300485,144727622380643430,346432991360832051,144727382350440094,144727223059487666,50386919691963121,678145754025819745,357125807053781094,682054452547467315,357125813594634342,18223796052744048,7738352255444638,50347384770147841,144727610232830785,18036325589939760,353558790505271860,14543260585196352,364452866589390480,346492856321123998,678145735217166673,14578920783988613,349949930261921424,21679683908871838,7251484557081408,490584451259847216,7738738965591602,21722299403632388,43148789153929827,7738347800360564,364567891556454960,7738347717190944,364641067008018627,14579663070865054,679613785686563714,357125806034565911,364354966620523056,364603902535655282,350176514479889137,144727814204693041,364640280237029570,375274599665177090,43134259465493136,367989297105286665,349987058514261746,144727622548355904,364452866588957618,357128708584444657,10822017906856178,14580841241945758,7738347628721716,50384966869523090,14616048926398273,364417602017983348,3735874671888626,349911585447554110,14617630735294320,678726133810772020,681751128166023941,173022759173359493,364490794118896419,346380110831702210,189847303557169,25527323535856388,349876298158290768,346268954934591075,14520144810770256,371568870727340930,5110263068903666,364302149210220190,375274831581467235,349875124021656384,678369622625819204,375326102515304565,353725102199163140,21682005214155312,8865539291663184,364603902320890417,19590862132173554,244208585991362,145929559702044866,10821651411594910,681714330583306800,349989402881691959,230114525630977,349912076798513732,360960698878991187,349876714039935120,92353275929089,351414804813475390,495693511438155313,364339721738534835,682054456619515731,349911910244727095,158557403358053808,58160873580473185,58235624058397342,158561728698507074,172984775153089364,353487204534804308,58235679860578366,10821692180212990,7220206605095472,494152644538727300,18036325589930544,346344886561706548,14509247185212000,346532748259152432,8865926746988400,490808311960522946,58236034014909264,349912704591249602,350101732446849265,7327026373925377,681751119972510768,173023521787220279,351430088974691619,346492844219285232,21734040774458931,375313590451390658,353561501538079177,350063931765477936,349989814685883123,678258619911904080,3684070134309990,7253429180221700,43171456810411152,350137364445222723,494191553989759536,364529576853232370,18222997114852176,43134259507504180,14580849272739656,350077466952258100,350176107307092722,7738347927329523,681841981175473822,678198554042186501,58160495787854598,14429422918031422,58160535027833086,678712826942507616,678726132212939526,7738508450783334,151881509062658,22166300029972030,353483290773071518,22166143835297854,7289106275314750,15034416728168312,50353291891483198,678262812710049608,43186322794254647,683254801852323656,50347536172333830,683222366067351368,678258077281597557,58235624058996486,7738508620147774,679626303737537086,678186813693673365,679613779531414278,678220105360915223,15935367459945221,158556983657380034,50362815408463683,681790840687622984,679626304249707269,678187659809194757,10934899735837445,678712043151341617,14631708413639430,7289839610035010,144727284505782526,1521665050724546,7820516999504542,678108731732251198,678310277441698565,172984840713742086,146080241788631252,678259021227706562,23443661623986071,151251472677698,9015820700129090,158556257546611966,681794754470378324,58160869507382021,7738508450271889,678262804598772286,678144959593888038,353562357420648197,678296830404943681,151251525697845,50362831709706116,678350408629671745,678258069277197429,679627869184899846,43133924967607398,50362684942482260,43134650935990081,172984049142423380,50362831711493955,50347943005879105,353711008444893985,357169297159646782,158561728695643198,172983996423438529,14671995918068936,173036453469290690,50348563044065089,146079891495143425,681788362625262142,678712825910017941,678726132197898359,404092065347058455,145929698315477566,7738507091499070,58160478036566686,358597047375157057,43139396058670225,7342668284737544,354988469582351617,678198557525474161,50362815461955477,8865515411748872,678200120576096420,43133151066624119,357690336978493256,145929600555800638,158593838835292222,679627869766175348,158608646096173830,172984171437554497,678337949303995220,678200118978263814,678198553462684422,172984171432183701,354100821655173313,7738508450341438,58160473495216702,357169443928040593,50385401987717182,172984187745008456,678726133810772161,678712042595314565,679626305268923141,678186813693673365,151871409765126,23443759383791810,7738359988214014,23443612278728350,681939426049873728,50362815444517157,50347820715153219,681976953831462723,7444010532650885,7738747203382846,7304744448644979,22091548958742337,158593798066499134,43148789169592129,50347820715153236,678186811992406849,158557823120583557,353481733383837505,678197052902856958,679626303825033509,679626305283078438,158593937954301030,50362815419080532,50349386213784385,158557823063285571]
def tc_e_2_2_1 : List ℕ := [14443625948682049,14429424361764094,158599261063620862,43148935919729492,145929934272780104,9015870044381854,353487204524021617,678187659808383550,145929934950414647,50362815444591262,353632145174756168,8865522965647969,678726132192624049,50385737401547525,679626303669324392,678712825522520838,50362684942159989,172985190987811009,679613779585410068,15034412663618310,43134267618784510,678712826942507624,146079841221754773,355000997201928002,678712825412149107,678198554042186039,527221015355897973,678726132211169474,678712825328746391,158608647130429557,172984171437554497,50362684942482260,682315149793517377,678107166258097925,14579671143169943,1521665008459586,50347392840258308,367989297275589128,8865922626114194,350002717660205713,18072328369190594,346433138083257122,371553609331888702,3644923964350322,145929926239780273,361301414593024560,357126360311545586,353647033873095411,346497112670980802,144727243737076272,349889780217558576,364491972584133361,10896383974348659,364339474702525584,361301414591250626,4418394867]
def TR_item_e_2_2 : List ℕ := [tc_e_2_2_0,tc_e_2_2_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_2_chk : chkJobsTN 28312443 10485857 ones_lit_2_2 17826586 RL_lit_2_2 false EJ_2_2 (decR (unp9 TR_item_e_2_2)) = true := by decide +kernel
theorem item_e_2_2 : EJ_2_2.all (sJ 28312443 10485857 ones_lit_2_2 17826586 RL_lit_2_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_2_chk

def tc_e_2_3_0 : List ℕ := [679014186991146816,58310775777836170,87617218670605630,678107868537692734,678712044186483850,87617227768216714,15338123266406402,87617374438901952,79208875014561602,172992692082235212,679617694260836372,679016535931534477,678256511767788682,678713609011084037,59513075782171399,100860102248232769,145102946679650124,18073490239125312,371704298195515249,58762047317727793,678112580332804658,681976558502472581,681977341260251927,87166741690387591,14580042089559793,678146920177752721,364341666888531085,100883015080851458,364489666523292876,14617614597709680,346886926474922929,58761627964323888,353668772056135537,100859996239111486,10860010112733704,21867188030530803,354988468940078643,612104658674928,58762027017884451,18224575237900898,59513142017065154,58761631647512497,353632765318460929,346886926474922641,100844647232444977,3645331656892236,25255092847290622,681751902730272769,357169443926714509,364308195012107092,368024941301593968,681789088490895411,58536217534907149,346268588101793328,100844268084122115,173023158689611880,227786770833224,353632815979869214,14692767368551344,21831542868667440,21831510253741344,14512443410571072,18072340386992688,357200567127267938,100882998164846400,25287018934205960,678726138308015422,144727218982602629,57567334448784578,87166737443658252,349883404006169424,144727622464264754,378767904526333776,350030692891975488,145103346203318834,59513670187209554,371597887847457986,678726132150164113,681751128251843351,11047064807523466,346886925819807891,361375772718537264,11047476611441904,3622692589636416,364340942542874878,362206282681534704,678718306232875059,18074272862760007,354988473102752354,3644924092015155,371629153484034622,349876298199934270,349911534669059907,681753464427902835,368520785567632141,357200722471408176,353632769395053118,79202980163183857,100850627653217396,353633160689275592,362206279168210946,58762047402206449,58761693689685310,58761627964323888,346454876266297201,100850627606926366,349951047579062792,3796768367331938,18073161023497534,100850627606764226,354992386765179080,349889690527879729,360959761412725682,100883798166878258,100884576031230152,371668337363253032,357276115487199746,678107794398639987,364304486233258765,367985024553226754,678108569517476401,14520352564004746,156665583198960,7476968824382782,14579663110691617,14584457127130944,364490002909656578,350030611354613568,79243675581395998,100844655427740788,678108194051904008,364340109517830925,18151007672882206,349880321852237088,144727223100613968,10858807522944193,57567203990480019,22253791858316168,3872315187155998,189822841824574,375385983145649470,57570334994303881,14616065425199628,678258125163528433,357172444542912394,364565690769471313,3871137015461427,350030611347592222,18041115562596913,3622692572315377,100882219434321214,79208940237244616,354161880750749204,364342066490161489,354992388888549938,364339326240308880,11052653974170720,11047476611446417,144727223144031550,678726132151210558,353633144381817991,79202984127289201,349883403971272532,188661147572976,347778487068402430,357352034677235570,349914278515987486,349966376286755377,349883404006159970,355140328028138544,15335778472284720,353632847236162755,14580074679293809,357201359487940657,14593784990883648,364339702165916305,681977361442479984,349913476101815431,378806667311259504,57570335022104353,357097299761110860,57570334976954928,678108177618817548,353632766047009543,681826264844710654,21681253372577669,87166346064330289,349875528314964528,57599632513681968,353706719540724012,15335778683736624,7327004545705155,227065497113140,8121882722882110,15035199521739266,188661106428145,349950754593055486,357427179425046386,357389215704050690,8721471247294321,43190655018937488,349966376293496660,353669554849651248,364640308771608433,43133505288657456,678146520434987636,87166745598248837,378738987123041474,3720464294681136,347174980770903841,678718305555167284,678726133810773127,679016536275697541,678712043151342727,678713608153812869,87617309463890695,679613779526132737,678182141624040215,678718305560476807,79208875008296842,79218414878690124,79212071270154444,100850562384058196,79212046817921864,679627869082306772,679778160284549015,678258076249996423,7289987302492042,146079891495328510,58160535197590078,87391940195562526,87391874710942462,58160632872556798,87391843454989342,678123514437508126,678181366331654039,43150370975614087,172992692085820232,87391792506571604,146079923005994302,58160535027831358,79202629930330366,57570383909587788,43148789158827862,79208940244358984,14593825762937676,14579646771465026,678112531369040446,678718306232876173,1671954501226378,43134033112511518,678265976362162004,679778158746029194,57563324128494730,679613780469233672,57576580732257418,678258075751123784,14579712498420877,679018883530880832,15335774994807949,145102944215513282,58160535197590078,159772110337054,57561824692188478,678712044174981332,172989667043280010,679617693921097832,172983226796882693,8725384951308116,43139412367646014,43142567868730184,79219874395818824,678112515066746700,678726132791557258,15338123266407173,79219980385432606,100844268556105932,15035195494047564,87391841926239262,59513083605006432,678718304621033281,15338123273486218,678187725054990144,57561823587945223,678718305229584502,678712043492850826,679767983753804549,678712043151342730,59513173527823127,79208940244358977,159155027684112588,57562541115974398,144727218945072968,678262820863650046,679016535947460490,87391841926055818,14429522206569502,58310857562923582,678181448024765758,679627869781212301,679617694260837517,678718305213659909,15939281593056394,145102958986199234,910331686729920,58310922792777022,100850578685450494,100845833562224460,43142543403982664,79208875014561608,79212046824999756,79212046814502732,679617693915789334,679014188863176586,679770332029828997,679627869765288010,87617219617143557,146079891495329086,79208875009179840,57570383906021196,79204146026379080,79208875018155860,172992692082235212,679627870112102420,58160535197535373,43133184020755486,172999060146588488,79212046814336854,43142567877549900,172992716543416136,8735562345461960,58761726304593214,58160536556544574,57570359448406848,43139396077756236,100850562384058196,79212046817921864,526774164770212052,145103008414814782,172992692077830910,678713608171708244,58160568322041605,57561041934362878,79208940254975820,144727286034530516,58310922792739582,172992716555968323,679765635480434696,87391793524783877,15935366946834434]
def tc_e_2_3_1 : List ℕ := [146079890136355870,160507780919599678,87617375543108158,57560975600507134,679613780140996616,22249092815272711,678333220321987395,678718306232876170,678726133135719562,679014187145037719,910331688501125,87391842605717758,58761791279715358,144727286034642238,87617374438957822,172989520277154046,14429373579712340,678713609686137026,1511489156107399,172992692082235202,79212071275536212,43139412372805460,678726132117506888,679617693915791237,58310857562877703,172989536593508161,43134650939694920,678712044174981332,679627869767056522,15035197036936333,100845133352018686,172989667049693004,350062208913291284,346351649736310370,18223013193229630,681865411107299136,79209021816973447,173022742849559052,678144172251469640,364339710997347077,353633160478722242,347174981327370242,362206282766026992,360851406109825776,79209021817870993,87617606100392460,43139542870909779,349912366676513288,347788666954008818,58310758957699824,88369069717412354,3947546565932689]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 30439328 8397984 ones_lit_2_3 22041344 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 30439328 8397984 ones_lit_2_3 22041344 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [3838692960294720,350138929705160734,349880256622444034,349911538609721374,353669151157862594,15262977877636755,371667891841159728,349882645707772512,357351647492371970,354086736298892016,385945385729476849,349913149434303030,18223009245043344,349988632182701570,3758819427252336,349949502530975283,357125825735908177,357169297202109168,357126201021040322,357351647492362992,14620761974592052,681788696505975025,350062203303217453,353556059090360880,681788305170879024,357277664438766730,11009101180801681,353595588145505376,364453683022004113,681977373834484274,347102188372040453,3645698524863314,357352022522733118,364453988067473331,357163406348917298,22692152528912310,678941390543639090,14584391890561066,364415665635638928,346419253140830256,386177558902175714,349911608805029526,386170819972909301,368743872479901747,350138913863422803,349987079712946224,14580050286205590,368060560679485634,681976647982923746,11202886440566886,371778648160545843,349911921876433776,368096942735332469,349913512031947584,371743024486676018,357321975697737265,14616839946991152,347171071228697232,79202959693945397,14616880628921963,15259851176813616,367984621534312034,378995275323265824,80177884774037282,353558008127485491,14579663112009651,371516416148174067,50347409189796673,350136960793698817,7738739390315376,371516416149947905,50384990186284702,378955802873963617,3872694251336446,21865976015215155,79202984408151987,350108079907862603,371743024486676016,681940172538349105,385944264462846054,357504697279025182,357125842172952672,354388880892404737,357127852867785558,7364193611282544,21865972150255440,4099698298123873,530334473727693457,368098129151317873,378996866156874577,357501549483002737,43172618738646530,350061898300655816,80177884518339413,346419248421689906,350062203217854242,80177884518385201,368060936048220674,386132950663893841,3723216432330387,4020647662075441,353520904972963870,390156215248549058,353520423914457745,357315249214071358,357428777724545907,14619962906349598,350251333839033026,80177884689996337,14587498503885458,21497708733387458,678712046756267532,347102188372040453,80177884777590005,386057345107628062,80177884604186160,21534067349015187,57935100529419459,367910650501613762,357171686202954384,347171067534002832,18301680521791733,86791038133496640,371742242500791409,679010273870105235,353523598890910850,678146145403871518,364341278929656874,371893322135642686,80177884942676254,357545020943356563,7253050163779441,353632839336801936,385944273252260401,350287340018352098,354316080000932688,22091434813688691,43171872738085058,681828308158321443,7366557898369154,58160535028103284,357465563170818242,58160481647993858,681825959884952209,681901417619639045,346348453519540997,79244441819306837,7820521059101291,21530169789659137,57601217854448844,58160535028103240,43175444787565686,364341292060391432,371743040793748030,58160473834107454,681865072889048258,385952124660499498,357200566916286097,7214744285747761,346306580186978112,393241882722601203,21530169789659187,7365775515757164,79203412858383603,393571020278467403,368098504730528352,14616501945325200,368743875911415024,349882645707782261,21548959281594384,80178271991124488,3720068928262704,349986683355762718,21491818047857858,350287645572527624,349911535432513586,678146528928029233,58160889674515586,3720892619788318,349987058512110142,346456059064399925,350062248662710325,357276127675793233,3645723370438850,350064176547156721,357127000125627217,43133916796181232,3607779449037505,357125817792734782,371779818223002677,371743032640021054,357200958293914174,382488735694925040,3795254227957585,386057332534565715,364339713455608465,43799330]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 15855 9445 ones_lit_2_4 6410 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 15855 9445 ones_lit_2_4 6410 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [3838692960294720,350138929705207294,349880256622444034,349911538609767934,353669151157862594,15642615405639315,371667891841159728,349886600265355872,357351647492371970,354086736298892016,385945385729476849,349913149434303030,18223009245043344,349988632182701570,3758819427252336,349949502530975283,357125825735908177,357169297202109168,357126201021040322,357351647492362992,14620761974592052,681788696505975025,350062203303217458,353556059090360880,681788305170879024,357277664438767215,11009101180801681,353595588145505376,364453724215312273,681977373834484274,347481825900043013,3645698524863314,357352022522733118,364453988067473331,357163406348917298,23067876267966390,679321028071641650,14584391890561551,364415665635638928,346419253140830256,386181513459759074,349911649998337686,386170819972909301,369123510437001267,350138913863422803,349987080142043184,14580050286205590,368060560679485634,681976688751558626,11202886440566886,371778648160545843,349911921876433776,368096942735332469,349913512036417344,371743024486676018,357325930255320625,14616839946991152,347546794967751312,115272438643137077,14616880628921968,15635574915867696,367984621534312034,378995275323265824,116623087462283042,353558008127485491,14579663112009651,371516416148174067,50347409189796673,350136960793698817,7738739390315376,371516416149947905,50384990186284702,378955802873963617,3872694251382526,21865976015215155,115272463357343667,350112034465445968,371743024486676016,681940172538349105,385944264462846054,357504697279071742,357125842172952672,354764604631458817,357127894061093718,7364193611282544,21865972150255440,4099698298123873,530334473727693457,368098129151317873,378996866585971537,357501549487472497,43172618738646530,350061939493963976,116623087206585173,346419248421689906,350062203217854242,116623087206630961,368060936048220674,386132991432528721,3723216432330387,4020647662075441,353520946166318590,390156215248549058,353520424343554705,357315249214071358,357428777729015667,14619962906396158,350251375032341186,116623087378242097,14591412292833938,21497708733387458,678712046756267537,347481825900043013,116623087465835765,386057345107674622,116623087292431920,21534067773688467,57935100529419459,367910650501613762,357175640760537744,347546791273056912,18301680521791733,122860517087112000,371742242929888369,679385997609159315,353523598890911330,678146145403871518,364341278929657359,371893322135642686,116623087630968094,357545020943356563,7253050163779441,353632880530110096,385944273252260401,350287380786986978,354695717528935248,22091434818158451,43171872738085058,681828349351629603,7366557898369634,58160535028103284,357465563170818242,58160481647993858,681826001078260369,681901417619639045,346348453519540997,115313920768498517,7820521059101296,21530170218756097,57601217854448849,58160535028103240,43175485980873846,364341292489488392,371743040793748030,58160473834153534,681865072889048258,385956079218083343,357200566916286097,7214744285747761,346306580186978112,393245796511549683,21530170218756147,7365775515757169,115272891807575283,393571020282937168,368098504730528352,14616501945325200,369123513439417584,349886600265365621,21548959281594384,116623474679370248,3720068928262704,349986683355809278,21491818047857858,350287645572527624,349911535861610546,678146528928029233,58160889674516066,3720892619834878,349987058512110142,346456059064399925,350062248662710325,357276127675793233,3645723370438850,350064176547156721,357127000125627217,43133916796181232,3607779449037505,357125817792734782,371779818223002677,371743032640021054,357200958293960254,382488735694925040,3795254227957585,386057332534565715,364339713455608465,43799330]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 492015 295141 ones_lit_2_5 196874 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 492015 295141 ones_lit_2_5 196874 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_e_2_6_0 : List ℕ := [100844651441682240,357202544330962763,29195695539666577,32465695083471460,100845091233331008,100883002193367659,100846713860711811,32502477350048259,367989293293811760,7738352255886769,371524357504530240,350108887126832784,371741964202701118,7289831577014835,112725361714321,80403323983046974,22692551975714355,100882239861920353,22692152402933571,678342580832319027,8264756404104301,357322000158435646,346573952948150835,7327028837552446,10823984057419921,681715614439650913,100844288257867885,346570740896495432,8264423160746544,360807514864667283,368821364600895073,681716349588474000,364491177088794733,100845148303226688,678192295375065896,58761693689610349,58761631391846788,346570744756480318,678192291986061316,8264748504748813,8264760397779601,10859602555123393,100845148346915569,29467684135286785,678342584909611396,100846713818235181,22692152527999688,32502518118689086,10821635784046416,10860863364076178,353566984831137648,7450272378685586,7826000321995920,10859208157938049,100845148346915569,346605182584141825,357239027875213630,32613717334676114,58761631392252339,350062599775529278,678109360924915442,681751923208796941,357164176918127725,360809080550111281,100846713817821502,3644923964138595,10896783466181950,678192295373862768,364491177088794733,350100276791703360,22692152485998910,349987453926222142,678143802267234622,350102919035271469,3721634397835824,8264382392135998,678144192841886014,367994772428471053,357202919520400945,367994772598339633,8264366085109584,10972006816518601,364490394288551570,349880321858991986,58761631352918404,678144951099113904,32468907102908173,58761693690066724,530299649290314576,357172493421487774,357202536007366512,7738347589789104,681751902812152465,350025074967232813,100847391934993924,349882670168096268,346380506073349776,681789475356899136,349874842547700013,8264956046529121,364415636926440766,349986729346082110,681902188486138416,349877109837644557,100853758638793776,29156953148398188,100845148345127428,346342933657843297,364378060476937921,8264366084657906,360807910266032880,530336026800355057,58762031009376574,678181740753752452,8264748463581325,100844663369140369,683630521426022785,346879102485565549,100845148302655920,22692552060211592,28969964828697648,100881836254328688,364340504409159265,364414849965324096,678182135870182180,7328578226927917,10973595436499041,22692152444396689,353557220831410321,357163883085920112,357239321622586465,3796787129504401,338959771445566,681716678754493444,364340492318324845,678192291336712510,8264768550626413,100883793189385872,353717276450125635,28894333791053086,7253429262926208,22692540042367633,360780880746037632,364414463850060337,353558376658530622,530334453345145392,3720867733842238,349911543829571902,100844655469328016,349911554873849665,346305764936332851,32538458964653811,681716674678175038,349988265137563693,32575248867833906,346879102401515908,347171066894393860,537473628210217348,32462934707556868,75536509358736,28969095397294225,346380893248849968,350062199460370993,678106991124149808,100882223554913382,57561268330280547,360808684828079820,349876408127887921,357277664565707136,346503374501082673,530260091183049022,349913479196649790,353787799816042032,3758044440554304,681716678839889182,357352034624538726,353819078025887280,22692148705530244,357201349883274526,3610104575021808,21493770481502596,32501677690262115,360775397503973424,7437772924895664,3613275024334656,681751128209007358,58310762905387106,7438164736854576,7290243255292752,360770729314378849,678183681046099969,681751136320635175,678713612187313453,349874842547709703,7437790166192737,21492204966360624,21865556184938497,346344474712237441,76319266742835,28936195066948894,7294507615572580,346344478790445938,58310762904986116,371553238508839678,100844276276358430,100850627607754561,10859594315143688,678192291338033810,100844655214510861,349880321852697411,346342949752951396,349880272929879745,7438164736854721,21865560303416881,58311166600263361,349949897646575713,678183685334899297,32465727992954978,678192291296897904,681826260983649037,681901417662548066,371553242246332514,21492204923906880,21530148759092833,100845148302655875,21530148464923009,678144571778285665,353556829618845986,346344474893137969,21491410190312592,353558500706478913,349911554916635233,21865951560268608,678183685121226337,21491797494085730,354088301687507043,7327004976986160,21529818913573009,360808301602925377,7437772924457810,50346989873515344,21530148462259016,8264360908090179,371553597311691070,100844655385282704,21492204925777731,10861159830299137,7437830340285074,21493860130027056,678183685165039105,7291372847514722,346494764165400720,7437801295733860,371705460222256560,32500169335775998,347171066895274372,21491801486959108,29193742931304972,346344474713541264,683630158924911024,357200583432938594,349987074989368606,353561501489472004,678144568123441584,57618409903303981,28931119972596104,350136960831714960,3758419767218736,349911518266073854,353717274366892897,349875124278294336,28933066116223492,346607106259438320,29162489273772864,346624743871093296,349912692699960048,10977460303532688,360695980193499652,353558370544538113,678145737717904897,346605552929802541,21865564336504368,7289835739278622,10897179902982193,10905446586438145,681750732795651742,7327795289536610,683630533780448353,349950265096431366,353594401821159742,7289848943940144,364490394288542353,227766296918067,371553601303609732,29159692842221572,10821651157233072,100845148347790993,349911917717225859,353708660168870404,349911543830026801,527221013681562768,360931170157180420,100901418529288510,357125805447105027,357125805435175296,21865955887434244,357088738381779602,8264956130260850,357125809639445232,357125833890625417,353566984831137600,678144954875180880,350102919035271469,3721634397835824,353556077308853811,353819057385433924,357091364135347486,29193800432030448,32466054486182544,346571100005382193,3644915767976497,76327129331713,354388880508876292,360931166080317025,349986675287328865,349911917971133330,346567972423864369,349877081042597472,353717270290911793,530335235932628254,364416415522366750,353787791662315056,3682932317429568,681716686907778718,357352042778256486,338184323808913,50384952943387294,349987063483353601,303742728424080,87166351286020414,371629536963831454,349912704675778609,29157058891708274,678109730775077380,354388876521781549,29091963825077905,346347605748238896,353484428428606272,50347820697703056,678186816070537825]
def tc_e_2_6_1 : List ℕ := [58235679860392038,346342151499429939,367994776538534451,371629528809656880,22692148409115745,530258921166598462,3838668499086192,349911913934568961,678192295668798003,353558500705576237,350108797477921438,7289937321546289,100846713817806433,371628753910594371,681901609319036784,100844643626662662,22692152486417185,346268176125817150,678192295413996385,50347046855835949,8264365024776296,100844288257881936,10860772577835841,346568473686062689,681713960546009185,681716686868878086,681719471151621229,349911555131649133,8264357090491200,100853668946944657,681716292512366984,681901425901191277,350062616083415814,346605158618887826,8264366084657956,357201353792923966,8264360948774451,346568473686947379,29157058891708274,349987455027712516,678192291561388083,681826289308886317,7450276454240557,22692152486421648,3719673256210750,346567602552009022,10896779471938656,100846713820575552,32728281487008867,100845148345127475,10896796838859459,100882244029971313,3871136930969185,681976184405631646,100850570530662150,681901413669317475,100844643626662662,29156198930085697,8264752327222320,349987471335190846,8264366084657714,357127375070538046,22692152613828193,22692173971812670,368246869605126528,340895137218048,100845148345579056,357164160569109315,353518499030672209,22692173037949488,349913479280717086,58235618242967088,349950265096007998,236376812206130,349912305274503556,8264748389681713,357126600466493758,34343612006233970,357164160577071940,10821663141460800,357241654524524977,678712829599839841,346570740934853382,357091005253708608,100844655260115460,29193832622301704,347171067873741456,683630158924911024,350061816423195750,357200962626466558,304101550858756,357201733239816336,3610474555281456,50384590143170206,32577622097859073,58235647338369937,371778737892217392,10824570024261168,349874765257162849,367984616907133779,349880264776148112,100844643028585057,350102931084956451,100901812801688112,678181381991087617,10896885174003847,100844655215408644,349877109793978177,100845042519196081,7290226992641859,353594402328089089,353561501489882209,28856378243358529,57570335018989200,346342933657843308,349955409588549217,10821634682121072,7291502793773905,357164172924876385,58235679860396881,360807926573482416,21529362312345649,526691869459499617,349986688577382718,8264760568533649,28893547179332496,349987857662670384,349912326588028561,21529778654089872,346570712139354817,3720056800301641,678144954876051601,350102910881544493,357314172587734848,368024142153042576,530336801659221649,354087515064738820,10905405859865089,21491801612108208,7438168130757132,58761631353323952,371594304541495731,87166342030376496,353561505566303377,353717270289593953,357200571077157985,349914258518987665,22692152527999537,349989406743951216,349987865604618121,29467683487268401,364415645043800113,58761627655611217,349911917801261572,681825902133791280,50347877773381730,100882227675133537,346568473686500739,346347609861419326,3616365279717022,50385731665896094,371553621487962632,7450272336208993,367946653373328240,21529365704888880,76041531703400,349986761026643614,349949898961703761,346503378535051582,346353089041299313,58761693689614852,29159688680018308,100883014477461553,10821652091514241,349913932277027474,349911938098888849,8264748808161889,22692152613385777,350105707217106433,353594801365240420,346879098293631025,371516441583403441,678143802267234622,22692152528474221,8264768510390590,346573952948138302,8264357125857892,100881860716340542,100883785036985953,349988254093394305,100881849584991890,368246869953656833,346879098238824766,346503378663752113,100884576032552689,350102927019133443,681716674896721728,681976562411234402,346344478830268706,678192291339780528,681901417834177645,28941674329018669,360809080550116176,353593619244693553,100881832356919297,100882227631767651,368515306304234593,371516416020739632,346873623054930480,100881889758619966,100844663411603041,57598869285126243,357239027876511848,371516529917247073,22692543864893758,22692173972258305,346503374554583952,3722409044365872,100845058611245374,349986667009282659,346305756951166608,371516529917228787,22692157664334482,678342584995435152,353518499095658797,349987054712546448,364302634127947634,349877077105494674,236376589727281,357089019810988420,364304109952530288,364414854298618514,678463950203201854,681977353406811266,58762030885946125,353819143165428147,100883781097673616,371525050604376584,87166350142087684,22692548238151826,346380506538688657,22692152528902705,3607754987819568,350138155144376638,10973595436946256,681714334697310864,357276890005005414,353484025000409139,681942109175871024,58236017776026925,100883793062098800,100844655174383427,346344478832475651,3722409003349824]
def TR_item_e_2_6 : List ℕ := [tc_e_2_6_0,tc_e_2_6_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 473550 270532 ones_lit_2_6 203018 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 473550 270532 ones_lit_2_6 203018 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 28340091 10495073 ones_lit_3_0 17845018 RL_lit_3_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_1 : EJ_3_1.all (sJ 31389600 8692896 ones_lit_3_1 22696704 RL_lit_3_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_3_2 : EJ_3_2.all (sJ 29223963 10789889 ones_lit_3_2 18434074 RL_lit_3_2) = true := by decide +kernel

def tc_e_3_3_g0_0 : List ℕ := [3838692960294720,379144481218662430,678145762520612400,350289985862072362,349989410780471955,386432261371492176,357503889848085557,357125809436494707,678941390499867504,349876685504987437,349911913680277534,346494784804071742,349911608805043536,50385344911889040,678146561416843777,350138910003739397,385982963122452528,386102414118619971,349911954448399923,43173401389797939,372004469536163624,3870374476580883,346530070946821150,678186813018617904,360961714233014029,58160473495589424,364460726782204466,357351284736474674,681827047482120000,357126592228274218,364340512563365712,681796996744794675,364341271032475690,678332034371450738,368136863467141162,22692551977041888,385982963122452531,227786724195939,375385613337539614,265791329653296,7738343600044323,349911934318440766,375348431452866098,50349329564521008,678108581103555265,364454767563651174,357125809599673395,25286603351560849,79202984324097312,349911926811413099,382339257549507120,79202967890121219,349912737173080907,681751902737894208,357169297205192453,383171663158553616,371557185077629488,357352809271064209,349955401413206590,3682488142297200,80178324904558225,353519644417380912,80178284305346878,22692543821959729,349882645712205649,3795996259579440,349949502530975283,80178292205572945,364340488102138416,349987058427203614,371931697608303166,3720867734287968,80177908979520145,357351293059698718,87391780308187152,357094127993550384,349949494293189267,357200624202020689,57935100529912368,25288560287175696,678146528544486961,349951830304537738,346503378629790528,353519652486201123,349882645708657296,357094152454731312,58160881096561299,349988632573381489,3794875502547600,349913479280256291,3796795239888675,364417203258542737,364304199685427760,357163402452060819,678712046886277680,79202588909037317,349912329479681868,21867150453133874,346503378619146814,364339721567748099,353706744085074480,349951439086262832,79240919582218800,43173425850121740,353483246144378696,678712046842925712,349912696522015493,3870350055604562,357200951041608337,25476809427307056,385985001542718097,350289986083752768,357203318798652051,4020680276080464,383171667236758078,350139704350265904,364417198707939892,364340488229540496,79202976002805790,681901409935250123,7663594684483685,357126201231169393,350062219656761374,357352023035792211,349987849594781424,364491580657144469,350137800920406578,605842342433328,681941330156095779,357313284587381862,678144172117008958,371554383807038506,353558374791317329,360772270581155664,77481003391634,349912367356088350,349911918657681456,3870371296332336,349949930261889360,100844671481837424,364339400384282115,364491576536168306,357125809512609650,364489990892720976,364341287254095651,58160473409779345,678144221464044094,357277664440978181,371783731840326289,679016535249447985,349955466602692909,349880256666653232,353708676518386225,25401664679496288,357576723443796720,678333987061977649,349988628668922637,100844647320015696,361605124613242568,25513619543216786,58761651736341795,228194322928177,371628750522862179,681788321649087024,357277297523246218,87391780566529681,357126201103283760,21529373899863070,43172618719163912,371629198794309224,349987078814556720,371628749876599442,349880256666653328,43172618716509745,43171061269713512,3797594477655656,346872840423667249,3719730754736784,346530013870732318,357125809518802802,357205667244102196,3794834524695601,357202532178547299,58160473798661952,4020655900723538,382942319204377150,79202959693926960,58761655817729868,364490793820306992,350063002243257168,350030611350065811,79205320844163123,21906655001123532,364341287337279409,3682537488447121,43172618801453809,350062203175386920,21647998230405694,3722041870972419,349880256667547187,349990197614231088,681788700709821074,349914261953121037,346503378661568830,368145066116455058,349912329479681856,364417989193880304,21867541742688818,3645719166177840,386132917879185982,364490472637665840,678144172119146837,385984977336789034,364790622628509552,3644545917786674,681750815137248286,386131682339583757,678145762520594064,58160881096161322,364640284591308341,678145753940461344,364339746282867754,361300632002897470,364565139758535216,3648870752436338,87391776487514686,364339701438752062,87391780562990834,364339701438752062,382948581318036288,87391866811912995,357276098966980949,357127045224141457,350214873814955664,357352026898143794,364565530924218097,371597088783997680,349912701415471153,349987841188001330,22091393993200176,100844675816016531,349880321895611912,357125871523608625,349987841355207313,371703898783535952,357276490684734194,350138138834314558,364416427967924880,678146524682144496,357127374986045482,357200954303205939,357353608465470195,80177885027947441,364490043682733713,80177904902702930,368136879604729397,25633841627925312,80177884943906546,349987845521447665,43133150981067696,364341270946641512,357125858476499518,364341266922392160,357203298638154482,350063785043195760,43133529713596274,349987058427575912,357352809400244785,357169297203426966,3720101286620210,21529365915926067,375728419591105537,3796770778707504,22692543822509086,357163398577410384,349987449977215536,357129723515982339,678145753940415218,360957821758204042,678144221209612850,350289985692175402,349949494293198576,349913479282924081,375728423583015985,357277664650664499,357163398322573873,357127375154606398,357163394298333937,349990972556230992,349987055336699952,353520435413841459,349987055336704656,681901417831527987,43139396102022917,364489627837764200,353520060173411376,350061836217513841,386169279045456432,7438159976551200,386207609672646384,371705126299900466,605842511427120,364491560359996707,87391780395351600,3871915611452976,357125512748594737,349989414818835312,58160889298999154,386132469601061521,58160469974759475,350063784999304848,3720060564461426,350063784958261105,681751910883686258,43172618802343213,350137800919945832,350063776845550128,357352051017816626,353520435499278910,357163398240293425,364491560230801968,386135226063779424,678143802267708050,360957821758204042,393571020314202674,349911951272589360,681901409934807601,7663594259811370,681827071983533808,357129719823514373,21529365961462560,350062207507049473,100853734177193616,678144180440563201,382599509127719050,100882705471050291,349911913850961411,364341270817497745,58160873455166014,375728419591105584,357126221445133872,357316019614241520,678108666500955696,346503378664636717,681751128337694258,357090303853127430,364342836461793598,4096237421449777,357275728435991185,79202967929515582]
def tc_e_3_3_g0_1 : List ℕ := [349911913680649835,22091385924850225,349986687898351344,357201786153245426,354086736133497406,682202779453205234,349958573170017029,357354007790671728,349912700518441534,21867525522837840,79212046807231779,349876408065619788,349912712789683541,678146536871612982,349912325667208330,25626732766967858,350366696211248739,371553234265626432,25405300815399744,371555182958989872,3799942749255408,368514527792758323,228198444452400,353519648623881507,349876408065619825,100844663497878864,349987066793621000,100846991481555555,349987058597436195,100882611155114832,25324191818385699,354092993988853251,25361764234753590,350064181598580003,349916650997773970,25288560206664241,357125838649477872,678331663204248915,349912325657936173,25251097522770578,372005301386138307,349988628234539811,25513619543217264,357165359082040611,378767545761462288,681751125075179570,21869890146091781,679016539451916579,346494809014420618,346305745114675251,25296000562165297,3646481452526878,353747912885702686,364569069685953266,368171716658434995,87392179883294545,357165338909594115,79204912723902390,357277664440549356,678145750078100113,368821364600918797,22091019091638097,678144951052665123,100883010306392845,357278463505889091,368145062093961556,678108581269037714,364340496131113261,378919376311481904,349987470402678051,353519649058240565,25326540092634768,100844655174696963,21530156742508040,353747435172862467,364342844613750046,357200587309842723,357171686202069744,25664691460428530,80177909371996992,364569069685953072,346872840253797984,353706352664634147,4096575130171200,43172618802329137,346492457125148259,349986729346011985,22692552020490099,22692560385987312,364566701165824657,346494780696218352,25589538811920721,4753]
def TR_item_e_3_3_g0 : List ℕ := [tc_e_3_3_g0_0,tc_e_3_3_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_3_g0_chk : chkJobsTN 507375 304357 ones_lit_3_3 203018 RL_lit_3_3 false JL_3_3_g0 (decR (unp9 TR_item_e_3_3_g0)) = true := by decide +kernel
theorem item_e_3_3_g0 : JL_3_3_g0.all (sJ 507375 304357 ones_lit_3_3 203018 RL_lit_3_3) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_3_g0_chk

def TR_item_e_3_3_g1 : List ℕ := [80177971022526121,347177328958923312,79202976168605237,347171071056607307,86791022028200497,390156215079523056,364566701842647697,357547409941142357,346872840340492944,364311154817238577,43175766142702132,4020647624496968,79241323450521459,357541062566386177,21905917345829475,681901112107012848,7438168639881997,346531977819081456,58160497955466290,681825959884952209,364340496131113741,21682019783121457,21906655088703216,80178316625613462,678108581269010257,681827830530049066,21865984171132034,43139396102073074,357394731403553864,371928995027292914,681901104633223729,3723982544684074,25436900872189443,3795237878464800,354384966806208336,79205324401732468,393345586035034955,364341275752944530,364308048245445458,357204889032510289,58160473834489584,364341287168266998,357355157506408176,364310437286583024,385949735615845106,350212880614869841,364339705516430066,364310437287495313,371525115835088787,681829417076673361,371705456234742826,350137358202917904,3644932041870194,681751120234023793,79242880765871242,349911913681552907,350030546118540096,350259152203759152,350287649873639475,364341666780615216,3870836047314768,678144963288154033,43190622230639917,371632656495168296,80178284140859422,3645698525287440,349913957078016574,393272390315865648,357352026556626480,371703890545768467,357129747768830857,678709694237004336,87392179841708074,347102188541858640,678144180271108661,350138131105656578,100844671606567966,678145737637384707,79240923444115205,357351251866735596,79204978203735070,393238776109284972,382572853450274645,530259317004096048,357545020945135633,357125825744833393,349915497708119088,87391805027701297,357275732089531441,349911918012312915,678712042469261040,371554383807960202,43171065558922804,349989406753655624,357428745229888848,364492343284093681,357354423751906032,364339717714262065,371858886864382992,350063765515160592,80177946136220208,350287670288522163,350062219652700819,364343289287795762,383246812322911248,364340900924822352,349912712830818864,368514524188293174,43175758028825523,364415665890415112,371968854141648432,350033693456660259,43173422028058942,25286273376440936,50349725274640946,350025074967246625,43171081908416830,25286273376441032,371779047735639602,378957340064784958,393383594496577824,678108581098758814,25258093464333414,378992927649286708,43171839953321617,379068092223607304,681828613163094677,378957311781047045,346874405856621310,393196878566286672,349987091254788144,7663594224015218,385982571307857842,346872840338751072,371555174682777456,3871915527942718,681751136829874750,3722416943294213,357200954387767870,364640284252436117,350137388995762057,357125806378732181,350030546182642416,678144954876950641,350062986103041797,364340488016868382,350061833325187632,678144172287251184,357577477361465093,364339701406808113,683631329110801970,364414891286376197,678144172287260208,364340488441900805,3871129677875765,350063768860389694,353523574601372212,678112515060107283,371554383807950986,349987055336700243,371703907025764179,349912696405330755,681754704040235955,371781869602858757,87391874965663011,349874752859357545,8264748377341682,43133110004077105,349911527267308040,371553230057329296,349987054402423443,25438458107980851,371703907023985491,25515192915790705,683594143613006878,3795205392755821,353717270504580382,364339709591109462,227782816307760,25512828337124689,349912325657622409,100846624563836978,350026979414561379,3835142217847536,21644064393712227,393272414482102080,683594147859190323,349911522345545005,22692152701426227,378767525431523619,357163398320800080,371854966880466961,379219172801499888,393238776109285301,530335260479693374,364339721951409987,21680446412008035,678108552817660466,350138139134607661,678342580792957680,349987058938939693,393274738591014000,349911934705914867,357319586655687312,371632659589215262,681827096782311454,364490011062504490,349880256622434866,25366114671026739,371632659755545630,371854962766015296,3720892364984350,350062211413648702,530260091183485778,3871915698166321,382942319204312734,361605120795164496,87166346320434096,364419551272684274,360931166080787280,364489994924923536,349914270383774258,25474497621493488,21878068292725393,349913483486852928,364339713520221842,100844671867025042,530336018690860323,350063010564199057,4848]
set_option maxHeartbeats 0 in
theorem item_e_3_3_g1_chk : chkJobsTN 507375 304357 ones_lit_3_3 203018 RL_lit_3_3 false JL_3_3_g1 (decR (unp9 TR_item_e_3_3_g1)) = true := by decide +kernel
theorem item_e_3_3_g1 : JL_3_3_g1.all (sJ 507375 304357 ones_lit_3_3 203018 RL_lit_3_3) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_3_g1_chk

def TR_item_r0 : List ℕ := [346290736004631360,124914445003638174,240789994389815166,367922149747614743,240427971554785377,360718528076679199,146632092497199967,218699652789808159,220399792518449664,346280560155134244,382364697177674622,2711636990561669,96046011808273302,101601983617404676,58338449019400418,1055985643044881,260551513865644177,14620353056033887,151961454010176,223782877528934933,22620248993341632,14664174411718856,29007503572082888,22284331686568803,678342587102447826,160513120761348397,4058012768504640,418562532935793410,225984035577794021,1505357214676874,377491207616753808,22692746140289887,2505616105715713,10922210836672656,79202990863615585,418424923428719436,7290850836695232,679617693256329426,24123033724872586,7365755746990290,2357921123225281,24123627844340689,79202580689664210,22692748131846932,157359118437122,225285538395617525,2720955615906624,238294937876878230,391918998875125248,236382772294686,240554082419372350,353492292627480680,19932325805131790,79202583050876736,528460135712127092,130101456405805058,100844267897201474,15783016095037443,2269486485543006,391846986569607025,2278904137190334,240427971553870802,2345397782449652,382360207292507094,2280422130281886,683615644962908021,2709556889564461,683634042820547614,79957177877274925,101601983617827853,219140194220928386,81721481397520896,11272005855390852,7295343465904129,7326615460530144,12723909207893119,7590516269204737,7297659456169750,533910160032113697,7295311858757950,19914231301678180,7290614298978529,61693846198438659,19931369838654528,21717623125304161,61994433343399112,21758318366017633,93857168694518994,57796495305975575,57867742423664737,2488395510459457,161059733285182617,678107790654640393,40052167072037975,2347507116078914,57939749092280066,22692751876243682,14584359622036226,14584807901906212,225360682039273440,678108666503264138,145102944396948781,15486096466577672,36490791281762596,262074626045338667,2508229872758910,7240142654072977,145102942593451044,22692157665011816,97839635787264097,526731023701864128,238136168068182334,360706139480764513,100844274070886497,7290617010693219,238135866655428291,92373758733409,14528775755446274,683608999845915745,604297263818029,7817214641799314,8867879989060717,57787346676160542,9695833292623009,7290785522092321,21717627615332462,526691103025997023,158782483125348578,7290631702407272,65153635628885185,11497162808816641,7346436491300547,526695963475380408,7378299472979042,57937392578709526,7326614441465954,11196812148443137,100902431066268769,355772810211784515,2279034596820606,678107012651765621,126342195209119021,241665707498172096,678107454618306873,1820891337211018,130023912925513786,1827429683154627,679617693258977425,22995862507710346,14473381125372114,7306506006655682,259850794857425311,174810183980747017,15044694239103191,15030540726917184,191775836335490,167574372077058297,261211739127035935,22692173972461632,227388117487435794,22692746140289910,217928362682382144,173753716445415936,100986713004384,2256804690030910,526706768185503702,100844259886900322,353482606240441443,100844274091237663,23010037507052355,411211286529564882,145102942741788033,167740542582747848,678108666500499487,174810183980748682,225925035114962327,218708791338355200,168651036491431806,392070071447926368,227388278626618303,375151790398835556,219164610634475455,220399792770760734,536120205916271652,37127833136364005,7821610113365028,262415888678679566,39676566144333888,226375120971990341,14861096970511222,57903725415343310,104977229180554563,22692770641302435,527444939898556932,101602001960663525,100844319857331288,96116639295809283,225968957123401752,10896257608289164,238087778958289761,1503930596698945,220349073774637200,259801240647191520,259801240646037409,147885135568690273,683706054917076480,7290116946404653,418424923463125921,678134677741664138,227463406963467373,100844268046848013,3682289463831363,228006630327023714,19941553785627684,15086272812779841,7295325114737864,94012359762070273,14602372264820930,382364721638855638,96150055757104520,7843828961710116,18410581612634209,389578846597524290,226660441692942794,1014456943414212,63198895731870578,130101495727933633,353504648088855362,2372005301339070,225909785124019154,226000963244257056,2278123316582431,382362556557499253,101374784552045502,2709239584260577,1052875168365461,389578846597616501,60219529991110686,101074199403368617,346268221003146433,220399553574873416,225301965605826048,101074196791305385,346267797148256353,7593542170519880,528292242184572011,15481430581251458,25248656158433377,23937516138452174,22692770659879135,36449410468221444,376548459040619,60423236414208816,216568737542338368,79732931538837426,242342083609069835,2519699987653668,7815908010593665,8215189905310946,288631775673767041,11046534855537025,10971243255702657,7314879932905440,227688832348049091,526691700098113633,158782564662620258,223857426789247297,167723874253117538,14579654836627273,238135866646848193,1369834471517281,226001745422254224,262211580138064780,290810478376437156,144377581350850689,377491207630735872,9695252449096734,12700501980493956,225983747671339106,175652415009721153,100902188633780736,75938718191715,418424923463125969,22692756570006552,216492915183394184,96150055746488928,22692148495003008,14466148761592542,420153253129193778,529321171771297183,167740542582747842,19919628562877257,8878055840354408,389551955581274305,683685098565885246,219128778858111277,96150055746488928,7843828961710116,11196685822796164,262415889527556289,262211580152806464,133682763283056031,177116419448759808,14509793846556000,216581278832521922,3832626782225686,1529323775855760,226000178801641680,2819496150766368,346290728360512468,225997833543054366,7290214675227821,346268212844115648,220099235581638144,126243342567054760,14584959168957120,367918869374465856,238135285714199040,2353214640368449,58371430711396659,2745132673513536,2353219029504240,220099215536496051,227388255734362176,263758321998448416,3983063059762014,367947045255032976,112718822006719,346304574787958930,216567954230575201,269268144599276680,382360367296954388,678107786814120984,4057926966872365,216493598344679568,2255380617179272,353519250917329873,97838613003313995,2706788667696192,262445382678973301,5184]
set_option maxHeartbeats 0 in
theorem item_r0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true EJ0 (decR (unp9 TR_item_r0)) = true := by decide +kernel
theorem item_r0 : EJ0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_r0_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (328000, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(328000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 328000 3 0 262208 65792 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (393600, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(393600, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393600 3 0 262272 131328 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (393228, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(393228, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 393228 3 0 262148 131080 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (3145731, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(3145731, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3145731 3 0 2097153 1048578 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (9437193, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(9437193, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437193 3 0 8388609 1048584 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (12672, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(12672, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12672 3 0 8320 4352 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (10560, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(10560, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10560 3 0 8256 2304 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (3148800, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(3148800, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 3148800 3 0 2098176 1050624 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (12583296, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(12583296, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12583296 3 0 8388736 4194560 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (12300, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(12300, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12300 3 0 8196 4104 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (9437472, 3) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(9437472, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437472 3 0 8388640 1048832 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (27289626, 4) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(27289626, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27289626 4 0 10493952 16795674 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (22042272, 4) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(22042272, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 22042272 4 0 1184 22041088 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (23790272, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(23790272, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 23790272 4 0 2097344 21692928 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rok_0_14 : rok (27263834, 4) = true := by decide +kernel
  have rfe_0_14 : RF mm TT true [(27263834, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27263834 4 0 10485824 16778010 ones_lit_0_14 RL_lit_0_14 bz_lit_0_14
      (fun _ he => by simp at he) rok_0_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_14
  have rok_0_15 : rok (473102, 4) = true := by decide +kernel
  have rfe_0_15 : RF mm TT true [(473102, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 473102 4 0 270340 202762 ones_lit_0_15 RL_lit_0_15 bz_lit_0_15
      (fun _ he => by simp at he) rok_0_15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_15
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rf_append rfe_0_13 (rf_append rfe_0_14 (rfe_0_15)))))))))))))))
  have rok_1_0 : rok (28115776, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(28115776, 5)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 28115776 5 0 10747968 17367808 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (19923571, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(19923571, 5)] base.toFinset :=
    rf_entry_lit (RL0) [3145731] 19923571 5 0 2097249 17826322 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (26240800, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(26240800, 5)] base.toFinset :=
    rf_entry_lit (RL0) [9437472] 26240800 5 0 8397856 17842944 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (26240025, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(26240025, 5)] base.toFinset :=
    rf_entry_lit (RL0) [9437193] 26240025 5 0 8397825 17842200 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (11545611, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(11545611, 6)] base.toFinset :=
    rf_entry_lit (RL0) [3145731, 9437193, 3148800] 11545611 6 0 10494977 1050634 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 12583296, 9437472] 13645216 6 0 8397984 5247232 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (15139264, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(15139264, 6)] base.toFinset :=
    rf_entry_lit (RL0) [328000, 393600, 12583296] 15139264 6 0 10748096 4391168 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (14798, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(14798, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 10560, 12300] 14798 6 0 8388 6410 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (11534699, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(11534699, 6)] base.toFinset :=
    rf_entry_lit (RL0) [3145731, 9437193, 9437472] 11534699 6 0 10485857 1048842 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (459214, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(459214, 6)] base.toFinset :=
    rf_entry_lit (RL0) [328000, 393600, 393228] 459214 6 0 262340 196874 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (426413, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(426413, 5)] base.toFinset :=
    rf_entry_lit (RL0) [393600, 393228] 426413 5 0 295077 131336 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (13741, 5) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(13741, 5)] base.toFinset :=
    rf_entry_lit (RL0) [12672, 12300] 13741 5 0 9381 4360 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (473536, 4) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(473536, 4)] base.toFinset :=
    rf_entry_lit (RL0) [328000] 473536 4 0 270528 203008 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rfe_1_12))))))))))))
  have rok_2_0 : rok (32441280, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(32441280, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [28115776, 15139264, 23790272] 32441280 7 0 10748096 21693184 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (28339227, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(28339227, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [26240025, 27289626, 11545611] 28339227 7 0 10494977 17844250 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (28312443, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(28312443, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [19923571, 11534699, 27263834] 28312443 7 0 10485857 17826586 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (30439328, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(30439328, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [26240800, 13645216, 22042272] 30439328 7 0 8397984 22041344 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (15855, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(15855, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14798, 13741] 15855 7 0 9445 6410 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (492015, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(492015, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [459214, 426413] 492015 7 0 295141 196874 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (473550, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(473550, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [14798, 459214, 473102, 473536] 473550 7 0 270532 203018 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rfe_2_6))))))
  have rok_3_0 : rok (28340091, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(28340091, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [28339227, 28312443] 28340091 8 0 10495073 17845018 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have rok_3_1 : rok (31389600, 7) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(31389600, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [30439328] 31389600 7 0 8692896 22696704 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_1
  have rok_3_2 : rok (29223963, 7) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(29223963, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [28339227] 29223963 7 0 10789889 18434074 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_2
  have chk_e_3_3 : JL_3_3.all (sJ 507375 304357 ones_lit_3_3 203018 RL_lit_3_3) = true := by
    rw [JL_3_3_eq, JL_3_3_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_3_g0, item_e_3_3_g1⟩
  have rok_3_3 : rok (507375, 8) = true := by decide +kernel
  have rfe_3_3 : RF mm TT true [(507375, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [473550, 15855, 492015] 507375 8 0 304357 203018 ones_lit_3_3 RL_lit_3_3 bz_lit_3_3
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_3
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rf_append rfe_3_2 (rfe_3_3)))
  exact rf_append (rf_append (rf_append (rf0) rf1) rf2) rf3

theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hR : RR = RR_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

theorem chk : J0.all (sJ mm TT ones zers RR) = true :=
  chk_rlit 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hR r_hb
    item_r0

theorem range_getD (n j : ℕ) (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_range]

theorem bits_xs (j : ℕ) (hj : j < 25) :
    xs.map (fun x => x.testBit j) = PEqualNP.Represents.oneEach
      (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5) := by
  rw [xs_eq]
  simp only [PEqualNP.Represents.oneEach, List.map_append, List.map_ofFn, Function.comp_def,
    enc_bit, List.length_range, hj, decide_true, Bool.true_and, range_getD _ _ hj]
  congr 1
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm

theorem bridge (C : Circuit) (hC : FanInTwo C) (hR : PEqualNP.Represents.Represents AF C) :
    Rch mm TT true C.size (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 25 := by
    intro x hx
    rw [xs_eq] at hx
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := enc_lt (fun p => decide (p / 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
    · have := enc_lt (fun p => decide (p % 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
  have hok : ∀ g ∈ C.gates, Ok true g := by
    intro g hg
    obtain ⟨ho, hl⟩ := hC g hg
    exact ⟨ho, hl, fun _ => rfl⟩
  refine sim_rch (m := mm) (L := 25) rfl C.gates xs _ hok ?_ hwl (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 25
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hok, bits_xs j hj]
      have h1 := hR (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      simp only [AF, TT]
      rw [Nat.div_add_mod]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ 25 :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hlt3 : TT < 2 ^ j := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_eq_false_of_lt hlt3).symm

theorem lowR : ∀ q < 9 + 1, ¬ Rch mm TT true q (Cl mm xs.toFinset) := by
  intro q hq hr
  refine imp_of_chkN hT1_root hT0_root hm1_root hm0_root tt_ne0 tt_nem
    (fun w hw => of_decide_eq_true (List.all_eq_true.1 base_and_mm w hw))
    base_nd (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    rf (chk_of_liveN tb0 (by dsimp only [J0, J0all]) chk) q hq (hr.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inl (List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

end Inf

theorem inf_main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123701__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123701__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123701__k10

theorem PEqualNP.Outside.V_meta_123701__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790117 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123701__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123701__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
