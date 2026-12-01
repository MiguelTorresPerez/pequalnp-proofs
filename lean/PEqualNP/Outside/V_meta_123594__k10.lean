import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123594__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9605219 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123594__k10.Sup.C0, PEqualNP.Outside.V_meta_123594__k10.Sup.m0, PEqualNP.Outside.V_meta_123594__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123594__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 9605219
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(5248000, 3), (5280, 3), (6336, 3), (196800, 3), (196614, 3), (12976128, 3), (5125, 3), (6150, 3), (12595200, 3), (642067, 4), (27059200, 4), (642656, 4), (371723, 4), (372064, 4)]
def RL1 : List (ℕ × ℕ) := [(710304, 5), (709653, 5), (22729728, 5), (236551, 6), (14070784, 6), (439309, 5), (236768, 6), (13645216, 6), (7347424, 6), (439712, 5), (229607, 5), (7399, 4)]
def RL2 : List (ℕ × ℕ) := [(31388672, 7), (777952, 7), (15744480, 7), (777239, 7), (507360, 7), (506895, 7), (236775, 7)]
def RL3 : List (ℕ × ℕ) := [(16236000, 8), (777975, 8), (507375, 8)]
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

def ones_lit_0_0 : List ℕ := [12, 20]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [5120, 5242880, 1049600, 4198400, 0, 5248000]
def EJ_0_0 := exN 5248000 1052672 ones_lit_0_0 4195328 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 4195328 5248000 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 5248000 1052672 ones_lit_0_0 4195328 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [5, 12]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [160, 5120, 1056, 4224, 0, 5280]
def EJ_0_1 := exN 5280 4128 ones_lit_0_1 1152 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 1152 5280 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 5280 4128 ones_lit_0_1 1152 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [6, 12]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [192, 6144, 2112, 4224, 0, 6336]
def EJ_0_2 := exN 6336 4160 ones_lit_0_2 2176 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 2176 6336 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 6336 4160 ones_lit_0_2 2176 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [6, 17]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [192, 196608, 65600, 131200, 0, 196800]
def EJ_0_3 := exN 196800 131136 ones_lit_0_3 65664 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 65664 196800 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 196800 131136 ones_lit_0_3 65664 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [1, 17]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [6, 196608, 65538, 131076, 0, 196614]
def EJ_0_4 := exN 196614 131074 ones_lit_0_4 65540 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 65540 196614 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 196614 131074 ones_lit_0_4 65540 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [17, 23]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_5 := exN 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 4456448 12976128 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [0, 12]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [5, 5120, 1025, 4100, 0, 5125]
def EJ_0_6 := exN 5125 4097 ones_lit_0_6 1028 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 1028 5125 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 5125 4097 ones_lit_0_6 1028 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [1, 12]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [6, 6144, 2050, 4100, 0, 6150]
def EJ_0_7 := exN 6150 4098 ones_lit_0_7 2052 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 2052 6150 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 6150 4098 ones_lit_0_7 2052 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [12, 23]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_8 := exN 12595200 8392704 ones_lit_0_8 4202496 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 4202496 12595200 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_8 4202496 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [0, 1, 15]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [19, 19456, 622592, 33793, 67586, 540688, 0, 642067]
def EJ_0_9 := exN 642067 32771 ones_lit_0_9 609296 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 609296 642067 RL_lit_0_9 bz_lit_0_9 4).filter
    fun j => !(skipJ 642067 32771 ones_lit_0_9 609296 RL_lit_0_9 j))
def ones_lit_0_10 : List ℕ := [15, 20, 23]
def RL_lit_0_10 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_10 : List ℕ := [25600, 819200, 26214400, 1082368, 8658944, 17317888, 0, 27059200]
def EJ_0_10 := exN 27059200 9469952 ones_lit_0_10 17589248 RL_lit_0_10 0
  ((jobs0N ones_lit_0_10 17589248 27059200 RL_lit_0_10 bz_lit_0_10 4).filter
    fun j => !(skipJ 27059200 9469952 ones_lit_0_10 17589248 RL_lit_0_10 j))
def ones_lit_0_11 : List ℕ := [5, 6, 15]
def RL_lit_0_11 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_11 : List ℕ := [608, 19456, 622592, 33824, 67648, 541184, 0, 642656]
def EJ_0_11 := exN 642656 32864 ones_lit_0_11 609792 RL_lit_0_11 0
  ((jobs0N ones_lit_0_11 609792 642656 RL_lit_0_11 bz_lit_0_11 4).filter
    fun j => !(skipJ 642656 32864 ones_lit_0_11 609792 RL_lit_0_11 j))
def ones_lit_0_12 : List ℕ := [0, 1, 15]
def RL_lit_0_12 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_12 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_0_12 := exN 371723 32771 ones_lit_0_12 338952 RL_lit_0_12 0
  ((jobs0N ones_lit_0_12 338952 371723 RL_lit_0_12 bz_lit_0_12 4).filter
    fun j => !(skipJ 371723 32771 ones_lit_0_12 338952 RL_lit_0_12 j))
def ones_lit_0_13 : List ℕ := [5, 6, 15]
def RL_lit_0_13 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_13 : List ℕ := [352, 11264, 360448, 33824, 67648, 270592, 0, 372064]
def EJ_0_13 := exN 372064 32864 ones_lit_0_13 339200 RL_lit_0_13 0
  ((jobs0N ones_lit_0_13 339200 372064 RL_lit_0_13 bz_lit_0_13 4).filter
    fun j => !(skipJ 372064 32864 ones_lit_0_13 339200 RL_lit_0_13 j))
def ones_lit_1_0 : List ℕ := [5, 12, 15, 17]
def RL_lit_1_0 : List (ℕ × ℕ) := [(5280, 3)]
def bz_lit_1_0 : List ℕ := [672, 21504, 688128, 33824, 135296, 541184, 0, 710304]
def EJ_1_0 := exN 710304 167968 ones_lit_1_0 542336 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 542336 710304 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 710304 167968 ones_lit_1_0 542336 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [0, 12, 15, 17]
def RL_lit_1_1 : List (ℕ × ℕ) := [(5125, 3)]
def bz_lit_1_1 : List ℕ := [21, 21504, 688128, 33793, 135172, 540688, 0, 709653]
def EJ_1_1 := exN 709653 167937 ones_lit_1_1 541716 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 541716 709653 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 709653 167937 ones_lit_1_1 541716 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [12, 15, 17, 20]
def RL_lit_1_2 : List (ℕ × ℕ) := [(5248000, 3)]
def bz_lit_1_2 : List ℕ := [21504, 688128, 22020096, 1082368, 4329472, 17317888, 0, 22729728]
def EJ_1_2 := exN 22729728 1216512 ones_lit_1_2 21513216 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 21513216 22729728 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 22729728 1216512 ones_lit_1_2 21513216 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [0, 1, 12, 15, 17]
def RL_lit_1_3 : List (ℕ × ℕ) := [(196614, 3), (5125, 3), (6150, 3)]
def bz_lit_1_3 : List ℕ := [7, 7168, 229376, 33793, 67586, 135172, 0, 236551]
def EJ_1_3 := exN 236551 167939 ones_lit_1_3 68612 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 68612 236551 RL_lit_1_3 bz_lit_1_3 6).filter
    fun j => !(skipJ 236551 167939 ones_lit_1_3 68612 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [12, 15, 17, 20, 23]
def RL_lit_1_4 : List (ℕ × ℕ) := [(5248000, 3), (12976128, 3), (12595200, 3)]
def bz_lit_1_4 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_4 := exN 14070784 9605120 ones_lit_1_4 4465664 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 4465664 14070784 RL_lit_1_4 bz_lit_1_4 6).filter
    fun j => !(skipJ 14070784 9605120 ones_lit_1_4 4465664 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 12, 15, 17]
def RL_lit_1_5 : List (ℕ × ℕ) := [(5125, 3)]
def bz_lit_1_5 : List ℕ := [13, 13312, 425984, 33793, 135172, 270344, 0, 439309]
def EJ_1_5 := exN 439309 167937 ones_lit_1_5 271372 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 271372 439309 RL_lit_1_5 bz_lit_1_5 5).filter
    fun j => !(skipJ 439309 167937 ones_lit_1_5 271372 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [5, 6, 12, 15, 17]
def RL_lit_1_6 : List (ℕ × ℕ) := [(5280, 3), (6336, 3), (196800, 3)]
def bz_lit_1_6 : List ℕ := [224, 7168, 229376, 33824, 67648, 135296, 0, 236768]
def EJ_1_6 := exN 236768 168032 ones_lit_1_6 68736 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 68736 236768 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 236768 168032 ones_lit_1_6 68736 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [5, 12, 20, 23]
def RL_lit_1_7 : List (ℕ × ℕ) := [(5248000, 3), (5280, 3), (12595200, 3)]
def bz_lit_1_7 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_7 := exN 13645216 9441312 ones_lit_1_7 4203904 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 4203904 13645216 RL_lit_1_7 bz_lit_1_7 6).filter
    fun j => !(skipJ 13645216 9441312 ones_lit_1_7 4203904 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [5, 6, 12, 20]
def RL_lit_1_8 : List (ℕ × ℕ) := [(5248000, 3), (5280, 3), (6336, 3)]
def bz_lit_1_8 : List ℕ := [224, 7168, 7340032, 1049632, 2099264, 4198528, 0, 7347424]
def EJ_1_8 := exN 7347424 1052768 ones_lit_1_8 6294656 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 6294656 7347424 RL_lit_1_8 bz_lit_1_8 6).filter
    fun j => !(skipJ 7347424 1052768 ones_lit_1_8 6294656 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [5, 12, 15, 17]
def RL_lit_1_9 : List (ℕ × ℕ) := [(5280, 3)]
def bz_lit_1_9 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_9 := exN 439712 167968 ones_lit_1_9 271744 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 271744 439712 RL_lit_1_9 bz_lit_1_9 5).filter
    fun j => !(skipJ 439712 167968 ones_lit_1_9 271744 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [0, 1, 5, 6, 15, 17]
def RL_lit_1_10 : List (ℕ × ℕ) := [(196800, 3), (196614, 3)]
def bz_lit_1_10 : List ℕ := [7, 224, 229376, 32801, 65602, 131204, 0, 229607]
def EJ_1_10 := exN 229607 163939 ones_lit_1_10 65668 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 65668 229607 RL_lit_1_10 bz_lit_1_10 5).filter
    fun j => !(skipJ 229607 163939 ones_lit_1_10 65668 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [0, 1, 5, 6, 12]
def RL_lit_1_11 : List (ℕ × ℕ) := [(5280, 3)]
def bz_lit_1_11 : List ℕ := [7, 224, 7168, 1057, 2114, 4228, 0, 7399]
def EJ_1_11 := exN 7399 4195 ones_lit_1_11 3204 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 3204 7399 RL_lit_1_11 bz_lit_1_11 4).filter
    fun j => !(skipJ 7399 4195 ones_lit_1_11 3204 RL_lit_1_11 j))
def ones_lit_2_0 : List ℕ := [12, 15, 17, 20, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(27059200, 4), (22729728, 5), (14070784, 6)]
def bz_lit_2_0 : List ℕ := [29696, 950272, 30408704, 1082368, 4329472, 8658944, 17317888, 0, 31388672]
def EJ_2_0 := exN 31388672 9605120 ones_lit_2_0 21783552 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 21783552 31388672 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 31388672 9605120 ones_lit_2_0 21783552 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [5, 6, 12, 15, 17]
def RL_lit_2_1 : List (ℕ × ℕ) := [(642656, 4), (710304, 5), (236768, 6)]
def bz_lit_2_1 : List ℕ := [736, 23552, 753664, 33824, 67648, 135296, 541184, 0, 777952]
def EJ_2_1 := exN 777952 168032 ones_lit_2_1 609920 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 609920 777952 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 777952 168032 ones_lit_2_1 609920 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [5, 6, 12, 20, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(13645216, 6), (7347424, 6)]
def bz_lit_2_2 : List ℕ := [480, 15360, 15728640, 1049632, 2099264, 4198528, 8397056, 0, 15744480]
def EJ_2_2 := exN 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 6303104 15744480 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [0, 1, 12, 15, 17]
def RL_lit_2_3 : List (ℕ × ℕ) := [(642067, 4), (709653, 5), (236551, 6)]
def bz_lit_2_3 : List ℕ := [23, 23552, 753664, 33793, 67586, 135172, 540688, 0, 777239]
def EJ_2_3 := exN 777239 167939 ones_lit_2_3 609300 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 609300 777239 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 777239 167939 ones_lit_2_3 609300 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [5, 6, 12, 15, 17]
def RL_lit_2_4 : List (ℕ × ℕ) := [(372064, 4), (236768, 6), (439712, 5)]
def bz_lit_2_4 : List ℕ := [480, 15360, 491520, 33824, 67648, 135296, 270592, 0, 507360]
def EJ_2_4 := exN 507360 168032 ones_lit_2_4 339328 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 339328 507360 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 507360 168032 ones_lit_2_4 339328 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 1, 12, 15, 17]
def RL_lit_2_5 : List (ℕ × ℕ) := [(371723, 4), (236551, 6), (439309, 5)]
def bz_lit_2_5 : List ℕ := [15, 15360, 491520, 33793, 67586, 135172, 270344, 0, 506895]
def EJ_2_5 := exN 506895 167939 ones_lit_2_5 338956 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 338956 506895 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 506895 167939 ones_lit_2_5 338956 RL_lit_2_5 j))
def ones_lit_2_6 : List ℕ := [0, 1, 5, 6, 12, 15, 17]
def RL_lit_2_6 : List (ℕ × ℕ) := [(236551, 6), (236768, 6), (229607, 5), (7399, 4)]
def bz_lit_2_6 : List ℕ := [7, 224, 7168, 229376, 33825, 67650, 135300, 0, 236775]
def EJ_2_6 := exN 236775 168035 ones_lit_2_6 68740 RL_lit_2_6 0
  ((jobs0N ones_lit_2_6 68740 236775 RL_lit_2_6 bz_lit_2_6 7).filter
    fun j => !(skipJ 236775 168035 ones_lit_2_6 68740 RL_lit_2_6 j))
def ones_lit_3_0 : List ℕ := [5, 6, 12, 15, 17, 20, 23]
def RL_lit_3_0 : List (ℕ × ℕ) := [(15744480, 7), (507360, 7)]
def bz_lit_3_0 : List ℕ := [480, 15360, 491520, 15728640, 1082400, 2164800, 4329600, 8659200, 0, 16236000]
def EJ_3_0 := exN 16236000 9605216 ones_lit_3_0 6630784 RL_lit_3_0 0
  ((jobs0N ones_lit_3_0 6630784 16236000 RL_lit_3_0 bz_lit_3_0 8).filter
    fun j => !(skipJ 16236000 9605216 ones_lit_3_0 6630784 RL_lit_3_0 j))
def ones_lit_3_1 : List ℕ := [0, 1, 5, 6, 12, 15, 17]
def RL_lit_3_1 : List (ℕ × ℕ) := [(777952, 7), (777239, 7), (236775, 7)]
def bz_lit_3_1 : List ℕ := [23, 736, 23552, 753664, 33825, 67650, 135300, 541200, 0, 777975]
def JL_3_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_1 609940 777975 RL_lit_3_1 bz_lit_3_1 8).filter
    fun j => !(skipJ 777975 168035 ones_lit_3_1 609940 RL_lit_3_1 j)
def JL_3_1_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0)), (7, 3, [23552, 753664, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_1.map fun _ => 0))]
def JL_3_1_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_1_g0 ++ JL_3_1_g1)
set_option maxHeartbeats 0 in
theorem JL_3_1_eq : JL_3_1 = JL_3_1_lit := eq_of_jobsEq (by decide +kernel)
def ones_lit_3_2 : List ℕ := [0, 1, 5, 6, 12, 15, 17]
def RL_lit_3_2 : List (ℕ × ℕ) := [(507360, 7), (506895, 7), (236775, 7)]
def bz_lit_3_2 : List ℕ := [15, 480, 15360, 491520, 33825, 67650, 135300, 270600, 0, 507375]
def JL_3_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_3_2 339340 507375 RL_lit_3_2 bz_lit_3_2 8).filter
    fun j => !(skipJ 507375 168035 ones_lit_3_2 339340 RL_lit_3_2 j)
def JL_3_2_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 1, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(7, 2, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0)), (7, 3, [15360, 491520, 33825, 67650, 135300], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RL_lit_3_2.map fun _ => 0))]
def JL_3_2_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (JL_3_2_g0 ++ JL_3_2_g1)
set_option maxHeartbeats 0 in
theorem JL_3_2_eq : JL_3_2 = JL_3_2_lit := eq_of_jobsEq (by decide +kernel)
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 23949212
def ones_lit_r : List ℕ := [0, 1, 5, 6, 12, 15, 17, 20, 23]
def RR_lit_r : List (ℕ × ℕ) := [(5248000, 3), (5280, 3), (6336, 3), (196800, 3), (196614, 3), (12976128, 3), (5125, 3), (6150, 3), (12595200, 3), (642067, 4), (27059200, 4), (642656, 4), (371723, 4), (372064, 4), (710304, 5), (709653, 5), (22729728, 5), (236551, 6), (14070784, 6), (439309, 5), (236768, 6), (13645216, 6), (7347424, 6), (439712, 5), (229607, 5), (7399, 4), (31388672, 7), (777952, 7), (15744480, 7), (777239, 7), (507360, 7), (506895, 7), (236775, 7), (16236000, 8), (777975, 8), (507375, 8)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)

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
theorem item_e_0_0 : EJ_0_0.all (sJ 5248000 1052672 ones_lit_0_0 4195328 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 5280 4128 ones_lit_0_1 1152 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 6336 4160 ones_lit_0_2 2176 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 196800 131136 ones_lit_0_3 65664 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 196614 131074 ones_lit_0_4 65540 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 12976128 8519680 ones_lit_0_5 4456448 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 5125 4097 ones_lit_0_6 1028 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 6150 4098 ones_lit_0_7 2052 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 12595200 8392704 ones_lit_0_8 4202496 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 642067 32771 ones_lit_0_9 609296 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_10 : EJ_0_10.all (sJ 27059200 9469952 ones_lit_0_10 17589248 RL_lit_0_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_11 : EJ_0_11.all (sJ 642656 32864 ones_lit_0_11 609792 RL_lit_0_11) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_12 : EJ_0_12.all (sJ 371723 32771 ones_lit_0_12 338952 RL_lit_0_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_13 : EJ_0_13.all (sJ 372064 32864 ones_lit_0_13 339200 RL_lit_0_13) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 710304 167968 ones_lit_1_0 542336 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 709653 167937 ones_lit_1_1 541716 RL_lit_1_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 22729728 1216512 ones_lit_1_2 21513216 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_1_3 : List ℕ := [14586014490743616,364453205096899681,7326621194024546,114290876851346,7253041919772866,678107402928935617,93669505936607441,360921089133462730,353633168800986817,11008717914488930,14504901546028178,7301711273822016,14580824805338401,14505301080405602,14580845361736897,683593357076416802,371742241642630673,18037100321400002,375350001004145905,7291405248537696,14541299698738320,21642478366860482,14580441580151907,368059782208702658,18111466302032065,18111058659025922,346419244389924961,7290614250335475,360809100923397360,360770725236188257,678146932326509762,7291414135684047,349913479366508641,7440121030621104,25248647665788003,364341283014523632,73340116121724048,7330147680950881,7289831579231379,73339725757612178,346343337436751184,7402623311628289,683599728711647042,7328190915192001,7478868318861552,7327008579677353,357089019980875875,3608138469584017,418445106059890366,7441686546204862,346344115948259376,346531595881199952,7440924300572210,349911929944286304,350061811965886610,10860377200335408,368059774945021150,679322593714194723,93630763631176908,14334668035536386,418596178185004322,357125438561287920,351790534456344867,93630376454333328,3759606092934338,346342950135180385,25400115290023009,21754412730786914,375275248279308386,360807535407366484,353676583361848419,7364972462529025,7291013825405953,364529992948987682,11047068842830993,375355948722407522,93632337213765313,357089423590379818,7365759039710352,678870159540987026,346457599605689295,364339322170195776,357170944257147074,11047472831845010,7289831578798082,115273625136482497,7289831458160458,14503735393634546,368021485297944769,73339840164598514,360770725332596976,115280001010345058,14429488912540522,14617614632887394,346456817539725457,7290614292337296,7290628606047937,350025026216085601,678257296969241328,350025947415586767,116623214903628481,360770725322007601,18185420520769729,115274004155629299,346455251459702992,14579667187978802,21794341660969203,14579778407843326,364303408732885824,14654807860695600,21830723557079043,371779439031362402,346268975205334849,18072703440626930,14588240622239522,360922384645083891,116623083343827504,7327412105974561,7252267315714800,7290622361581154,18261747601454832,14580058568638608,7290626524273538,14590735503998785,14504516199277346,368060149000337281,357390006700926195,346380515472291841,151088731204802,368060556729590978,346381280771627760,14578101716636402,116623099565909139,375272887089222338,368672640791159856,73114274288516929,115272051510067345,349882572280440010,113508203996401,7289831577010417,7214678679025300,11047068967574018,367984629265572960,7290997517067362,7404114172294946,353668780169035873,14618417734310640,14618018116749315,14540525010634849,10823607883146434,7364193526352017,368060548574103696,3909100683783266,678258043162666082,115273616897803212,678182922662805802,226234681768911,73339716504251902,21792776029617985,7378258789077502,14578872850299072,15191746974203713,7374344928482114,227131575922174,115272908794045538,164362999145674]
set_option maxHeartbeats 0 in
theorem item_e_1_3_chk : chkJobsTN 236551 167939 ones_lit_1_3 68612 RL_lit_1_3 false EJ_1_3 (decR (unp9 TR_item_e_1_3)) = true := by decide +kernel
theorem item_e_1_3 : EJ_1_3.all (sJ 236551 167939 ones_lit_1_3 68612 RL_lit_1_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_3_chk

def TR_item_e_1_4 : List ℕ := [14580454023088320,346454876260878579,21794724841900131,7290626610530593,14435790225011521,25325374068108625,346425286044165362,353707918093914817,346418869402985666,115274792827828226,353632831608181258,115310007192748272,14579663077195594,14586038951952192,115280001012123938,189056433452554,678333286898474974,188281829376975,18222684238591585,347030954071013473,353707897922394676,353648599389094129,21829954973686324,349911538692784418,346458384076290096,14505288890150398,349986663014695106,371555945204184624,115460893785600,151349520770219569,371532959685595990,21905493182599728,159681023879703651,151379487384090865,151381467285267754,21794341720448842,73715613250683219,371516808858089666,159681171876553825,14653653936690000,530259512269105248,25361748139184691,350137753379518512,347930341909245219,3644668563416211,14504518153188962,678295656304330945,14580038186091468,14578097554852177,7326696230701249,353632753172442334,7366142351600738,7289831536312417,25324571011378177,7291409197123777,14504126857473217,353631191437269602,7439338314413571,10897961890627825,14618009962137792,187870194911472,14579287912719457,14503735606394928,14586014490743665,189060680632514,18260968834014910,346379724048513168,18074668445950900,346379732202240048,14540516898923714,7364976243425377,7441690623059042,129714070959797953,368174064806185266,375198516816749905,360958587191530369,25249809587078976,353556462529967907,76722495308065,7326633381710018,357314857792667425,353645403128156257,18111062540546880,14616053067645072,349913887094449346,7290610470724752,7289839774983313,7328586241778785,131051022790763665,7291201361126594,7290626439771889,353557245329358434,10822557324612242,346418078320281748,11008722032501761,678146133132974594,353669546568962132,14541439583457840,115274004122124098,7402960353678154,7306432287077184,115280001010345057,14586038951952202,364490027328817346,73339716587341875,7289827584657602,14586038944321633,73339791242697218,350212180066856446,160282198044458738,115272471510627937,526802262775381834,364303694467252034,349950289239549026,75943983824785,14616827628807265,151341933855983713,160056751484588662,115280001051941520,353556059047018090,7289460540417217,346431507339608210,367985403786041858,93638289178764385,7329356683623954,93644551241985313,115073634641010,349966417054934352,678369628245178657,353557225072863951,679471319065540705,349914259376291535,7289831536787280,115289434871576353,10971916235891826,349913874864324169,7326625187266849,350116771780818579,11084030786474593,349913874709167985,368022193360118883,353556829447225488,14592301006602338,73114274191062864,7290218837910768,364527954473900544,115273237705279584,347632111318768138,7289831450060019,18262921693911554,7289823381737616,360770733433281121,76722579814275,367984225741897826,350176173208884098,353631203712516290,7365833440708801,357200575197401090,678182148060111362,14543660203592655,14586038987636930,10822417535655744,364604281555018946,353557612165662914,93631929654813697,7327795457664114,95582570093052244,14503731573777505,11048635223198258,3908318010485905,14504502098849278,73339718044465249,94981421723203682,95357127780035806,7289823389340482,7977851171925502,678270713672338654,761607193569239,131201173179316322,7977851171841027,7297039175806462,73715448405952322,14435725002227521,7365759041488993,122110]
set_option maxHeartbeats 0 in
theorem item_e_1_4_chk : chkJobsTN 14070784 9605120 ones_lit_1_4 4465664 RL_lit_1_4 false EJ_1_4 (decR (unp9 TR_item_e_1_4)) = true := by decide +kernel
theorem item_e_1_4 : EJ_1_4.all (sJ 14070784 9605120 ones_lit_1_4 4465664 RL_lit_1_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_4_chk

set_option maxHeartbeats 0 in
theorem item_e_1_5 : EJ_1_5.all (sJ 439309 167937 ones_lit_1_5 271372 RL_lit_1_5) = true := by decide +kernel

def TR_item_e_1_6 : List ℕ := [7296973953094464,364454770613382433,14690822956807777,264580544130386,21680849975878753,678108968531219139,93669522244052657,360847509901231210,353557241296280257,25436525801619745,7440512409087314,21879792349120320,7291001510774977,7365759041042017,7291021980478561,683592566164006081,371742241728440849,10822438080341089,375274073497651345,14579655044558112,7477693404531024,14428582577916001,7290634593061058,367985411980010593,10896779514848354,10897162784271361,346343316968374370,14654016777996435,360809092769670288,360847443738240193,678146924087848033,21793559551654863,50946631084081347,14656002210058992,360922596641556674,72588672635092995,350029763359894078,115311205664128562,25587973126481194,21869498680966947,115277628274933443,14692779810150922,10903946301112656,527378348816971875,18187793256251038,18223466996381186,25286619403346787,346530412260191426,346531598883159697,3759989449623360,14655631765432894,14958485096122562,129701795695474371,357200970484156624,75927677248754,346268192476156656,3795205264883762,678642377151158834,7290626693253804,14583666222729025,7476960585650881,14579704260412609,364309613718580560,14616831664553666,530259512269096032,7750068569685554,21867529470497523,14690814676126035,14504909828484387,7290626438449442,14585957414590273,346457232518570881,678107378638084803,375274045002065861,21793542553248960,18187793170385042,368097741928950334,7364996837885954,18187801416225602,375280803975048482,7327016521933920,14542098763991328,7977851948611587,115272434651185249,7744593383161546,364415320161262081,368139647628661297,50946631084081251,7289848014105891,73339791242241121,21718022818950432,678182156299201632,678145754155402191,93631530772446735,21722360177028391,527378348816972067,7214810364509758,7328574095247649,346381672791914737,14654016989876880,21867918769848003,350026608038225187,678183709582398192,350029861204553679,116623214903628483,360921813797956657,43133476708131939,10858807652133991,349875919010121214,7328573925825025,14504135011642465,8428720945084609,51472644913299553,7290235101565680,357093426730125410,7294568659264705,347481821909859937,10897566391074962,190626069238320,7327024930521310,14540904201406633,43133501352591168,11008730228696167,25324587274576993,25436513697113090,346530017015884946,11122213673802482,115273616981866081,378955754220699472,357390777101191009,353596375025271074,678108173710505712,367985004464417295,21717614962713696,11009121480189170,364303710589750846,367984612917425714,8428719657821379,350175307642477106,18268131587033376,354242500725032446,73339708518996483,357125504254673185,353483641763776801,375349605464756737,7364201596052113,265371370246896,11048650748578083,7441690539884835,14654424677576019,10822434516154371,11086206815476273,11047085232980161,25249418108061889,346457232518095969,7214686830558817,7289843680654850,375198529048224915,678186877051432032,21867905231567526,14428574516330305,8428720435476577,7215544199872706,7451984448646654,678183005556394082,22405642749748913,678194003408790626,678344268442347471,116623165981271724,73339716757192897,678182930909577025,689]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 236768 168032 ones_lit_1_6 68736 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 236768 168032 ones_lit_1_6 68736 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

def TR_item_e_1_7 : List ℕ := [14654791635969312,357125439047842035,21904718577223778,151349520727305315,371521308007194442,3759610423703090,7291413569912978,73715432342529121,364339368873586654,172984000460065105,3759610386308935,346531195101185278,357202544323850206,73715440326405457,25288164787711966,25362135230215849,7478496503276688,10823217287215105,357277297648511230,357314141917347939,172983238254259249,21867141999937750,18147473031610466,7441706847352467,21797562041630307,14578109785009443,7328194821315075,364382467274068801,349989035709003362,21831131318653539,360850664120661699,21719184595868161,7439346512819760,172983625472222306,349876318816198486,346494961847702019,43140961617592610,357200978678595178,23313641879623537,43138613300447568,43135458235444522,14579663077103434,15183919554554882,14579671308650498,678862332133857986,43133501298927557,173040766790893066,263031339635542,93631533986728227,349911547017721351,21643668897712177,15033629974413602,21868703694116403,151875438004416,353669159437869310,3607734986173491,360771112455501313,25288173547370641,18037507758805824,371516440524816673,21719572025287971,21794337370008864,21905896959831262,151342333389499395,371598711331857610,7289839689606240,7328969426267280,21869537152870654,10934351803842193,7214686789386531,73114278439108706,353746256874357027,367984612914789985,14654400045622465,367984621026902113,7289848013211841,14692380191696208,14579671308650593,7289831746455890,11047060857203809,7441311474745584,10859998138730736,73114332282819361,349986691509396577,678258079768618178,21679276222542060,678143797259618403,21793542595726277,10896787669897825,15189404803619618,367985008245326115,188665054115617,371592360044817603,14503356331577858,11047068841918611,346344503166674113,10897170978682562,7253824718702787,10821634682987713,58160493847830336,10933581197039427,349911518266884243,357126588108928657,113903616840192,43138613344227984,43171844112437767,7326621157349192,364339367344733758,678146133132080785,25255092848109221,21873432434890561,3607747045106785,346305750836730721,678144172074923568,7477302624565925,43133501212217857,77505379614823,346342933742791777,14504110550014561,14584391897241410,7289848013649506,367983846466200673,51472586947189249,18185820094084802,160282185812518225,349911526420815838,151341530416805521,7289831553758038,58160535027665089,14580050329096752,160282181736087602,357094152413586529,678712042638236354,43133493101415173,3684066016310792,14580825061027011,526766655526944866,349880256623943646,10972307402915522,10858424361933456,7327008369082561,160282181779020432,18222617864360450,368059761824389778,10933569087625729,43133884394480736,58160481692253704,346342925503692482,76718419789921,22172384921232481,7291401297753602,18041197059155040,10821634724574915,357277294143982371,77505252669217,7215860965455649,10973090160696097,360845882216377441,367984641412118017,357125813594772288,14578873876592642,14690814634547760,151871405372928,14580437674042658,10822409372418192,7215486023190626,14468128194456627,80672805791998,72588285423083330,7825213401099362,7819735885461697,52299187116321022,678116428851225793,151343145190500012,7758679076545642,7294568595572739,7439346511553086,93647682272353246,678262078880731978,59513083589082068,14503727239954654,7984113324447555,151343087779291390,678181365984835690,7290615074863895,67266487587]
set_option maxHeartbeats 0 in
theorem item_e_1_7_chk : chkJobsTN 13645216 9441312 ones_lit_1_7 4203904 RL_lit_1_7 false EJ_1_7 (decR (unp9 TR_item_e_1_7)) = true := by decide +kernel
theorem item_e_1_7 : EJ_1_7.all (sJ 13645216 9441312 ones_lit_1_7 4203904 RL_lit_1_7) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_7_chk

def TR_item_e_1_8 : List ℕ := [7289839689606240,7216643683418256,10823208523485697,678182531369306258,360958188348979884,678220894654281554,7981764919226412,14502944567499409,22403294435252737,11009105173200387,367986569937546290,7290618369647617,10896779516622337,368060556857886913,7289831537224899,10896779430807553,14504530637703362,21830352382485600,353557604051762978,152016431126745890,25436521852609633,21793562978264258,25475663563278531,14616452602045634,18037112387982217,21755199565444944,18297762656412912,18035921935766115,21755982409933969,353556821293973282,76718462257249,25324974535044193,678106995285948195,21755211967670228,7294568600917824,43138613301322849,349876318799195431,43140961618500336,43170665856869386,7439342476225831,349876318799176993,357201353800931186,50354979678581568,50387313656987143,50352517244888167,51021722582761159,73715456847504528,50386530901390995,678874073414870311,368139655737493460,10896779431687921,7289831707301475,21905085451595040,357200950183432944,678221294362131264,3796012652858028,7981765174029411,3795992146049856,51021722410851550,21905884517281057,7328985731481889,346380106498698528,357089016032750691,14692388430380785,51472594974403923,25438079214518494,11085424227118249,349876697862551041,93630368301935953,3759606049582279,7253091348250270,21868303989187873,346497968366862627,72588289620520176,357090601635790851,346494797036002032,678258075821359299,152663084809157,349986744974076478,14579663070436082,21793954152830784,349876318805415817,264182543825040,364339338469563024,72588261082448163,350006256547591778,14653242345111746,21718006511468881,72588289620059331,21644044095232803,93632720609230947,364415628772639018,18035526565822755,678221352280014576,357170919751315404,7364976197879953,7289835526927874,151349520727291393,11008725944850250,357088636712802816,7289880879431230,349879473870427968,7364976326613651,678114202890138434,678257688305222309,364491584731359188,73715456549348449,151349520730402081,3608126110245898,151344286290312766,350025815173649109,346381671930214032,7744589307164400,14541299698309680,7289831576577122,7289831621265552,151343878774667041,364453608894133077,18035913824510978,14963964361288801,151341929949413523,14578872090522453,346343106581697121,15184702269407331,18224578665824499,349873954045830338,3794809894083312,364302149364601392,72588342914791152,678333228637086913,368060558402600948,14654803579075392,10821634784916361,368096940332366161,7215481902523585,349931498954070601,349875684332863825,18111457936853232,14503743673869408,368067633866906113,7289823381272065,16022252976547152,678371567375522354,76718462259188,22172380929736801,77505464558690,357276095101112929,7328573925425374,346803170775676513,371517590072507906,21718030801020001,50346993562943710,11085424142188135,7440125277805345,360808309757076576,75940036135010,21868699616142434,21733326937589953,151875608306928,14580820899210530,14580829137876769,227008083935424,14958485157215042,152016275614105246,75169295788606,153068465664903265,226396975998241,50946746510287970,14662007218096225,22173163687084128,151343260616715457,93630528102942826,93639071945511765,8808357967902919,678874073505223488,51021726402587636,21868770447673441,73715603907879938,255698113]
set_option maxHeartbeats 0 in
theorem item_e_1_8_chk : chkJobsTN 7347424 1052768 ones_lit_1_8 6294656 RL_lit_1_8 false EJ_1_8 (decR (unp9 TR_item_e_1_8)) = true := by decide +kernel
theorem item_e_1_8 : EJ_1_8.all (sJ 7347424 1052768 ones_lit_1_8 6294656 RL_lit_1_8) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_8_chk

set_option maxHeartbeats 0 in
theorem item_e_1_9 : EJ_1_9.all (sJ 439712 167968 ones_lit_1_9 271744 RL_lit_1_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_10 : EJ_1_10.all (sJ 229607 163939 ones_lit_1_10 65668 RL_lit_1_10) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_11 : EJ_1_11.all (sJ 7399 4195 ones_lit_1_11 3204 RL_lit_1_11) = true := by decide +kernel

def tc_e_2_0_0 : List ℕ := [3696377818668864,375310871141051902,73940866543056529,350213287788178942,73941261914430718,115310790777752113,357105168096975370,357321274522753587,93638354408593968,173021201878763734,349884317220927277,347034871200865534,131652037023561218,678108165429385777,349950673928043479,364340504368541950,361462662697349374,347034871415314993,18072703357033250,172991232558452930,173022742935392458,350032258443179629,371673921317630786,364312108758136466,678333987886975874,18073518812873975,346454942676678193,375274456681678992,95582977872491328,18072419884061331,21679367778655486,15423444048623619,364339721906606594,73715432174447618,357125829981854974,346492831901990449,73715448652227315,25440023878341121,93638354473175234,173023933462673110,347638377457055250,364565147955190320,172991208097272048,361462662780876397,364340504623274544,357126280047825794,3719681590615921,187878304396801,678143957527961278,357126597386681300,375274831582883806,93638313659519808,115310794026972790,375274831581467242,369572029321213826,93668319618978624,73114677841678870,368076301277810882,681977333065587934,681751116756007887,73340112255862860,375274831581113854,349987847103756337,129699855149612642,353632929622797526,73339791242678929,115280001054134833,357203706270128650,8877239828398226,681751687755792624,681750732755396559,349912702351522767,151875737049745,14579827500129982,73339791242716080,357426956629188286,681826832928281233,115280001054593105,364416415523274346,160056830215918225,349988620686838320,346531652939616819,16095053568987986,355148151495671664,681864615858304611,115280001051938897,93630751399240810,354244853075563126,678145753898832387,355148152350161871,160056751441232112,160056830216397698,361458748907878033,115280001011685936,364394249422866250,681750807408087697,371817798112494543,3719693767044144,15191751079435966,361458748909656578,21682407260897136,115272450913992337,346418177266948618,681826734914130577,360920627686362063,14580512243126932,681829029043011120,115274020423266255,678145753898827882,349911527198276559,225830041141442,346342534209793534,93630759552981552,73340099812938358,681826260938693854,14579663069999055,172991167393222900,347930341927520082,73114382139914065,357201765642392112,364339702684371600,357200982928410864,14586039007566385,346455255368560894,378843828090126144,129739373007058992,678870163619209846,357201753282637076,138415072183423537,349957048465115280,378843894498267888,364384840002785520,115310016928364593,14616048926389066,364320694641180532,3720068757080259,15191747002381825,3909112830743426,678145522618866910,357126589657627604,375274831581188350,129714119890255680,357352024231065622,349911600820837630,681826272999690434,14616065255327441,159681027959673076,357105168105946944,93668319823675440,678146924170105354,347930346027231183,7477306017117744,678146924136231792,14595407621279820,73114382139904848,350137132909318704,21875120294805792,347028605802072624,349987849637681712,8877239830167696,681751687755792624,681750732755415287,21680460221332436,10860846971715120,349876714039935216,357351272379871198,93630372251848898,378881400474620758,151343103925739380,679097159310753622,357354396965617740,350139720742654609,349911546730776384,681865089791049265,353746429077160908,346532748258714768,681865187635740816,346379724307741652,346380116446623792,346380123020352766,93630463297786416,678144172246553110,679101860308471884,129737827056137292,73715452514062866,678120424194437952,73114421973822540,73715580211269310,129710206094249470,115289434873331922,93638378885824338,129717250932105034,347930343787935762,346492827911831184,347930341953454416,349911534674460531,73114669569069937,7477302195081410,681750807153283585,346304965743684305,368904341002157904,3722812534158193,151380305591090691,131201184588918058,129700230219707905,131051055150867474,346419248421676034,346380131129283458,7327014324222001,25491396019543920,371553601048837920,14579663070977278,679769554486713218,371554389721037775,349911918577175184,357352837939611888,14595407639861808,360883055099309566,371628366795297600,93668329558849584,679095598032483958,349989406700913903,73114286335824435,349884268299896976,371628530782769712,349966417055404272,347632112732981905,357128158041557328,131201176394023008,375274831581499586,678114162121457472,93631140073029716,129707768147530578,115280041794158418,15794471498397906,679471319409703104,678867812137287375,1366680338088023,73339889511796990,14429504964816382,679775810474532094,160282289090397423,73715539442560510,94756044368407774,151355742021081790,129714054660412234,115286238611481618,679472883216995154,73715540121964241,131051055150952414,115272223626333694,93644575713976146,115289434880602966,679775810403796818,678258077443505100,131050957986286287,73339889766526942,14435724988976830,160056928485515230,73339856472141310,160056896125411006,129700700119002334,14595448359978834,95357135775448898,131051055830503678,131050982701764094,131201246801960926,7975502981795518,129714054651538654,93640727159193426,172984000476533578,14595448359978834,1671954512827202,129700797963800062,131050875789195478,678270729978945502,94756142892535895,151343104085860606,131050876556261581,73114422228737278,129707833373835074,151343087785399122,73940949904214218,115273691297189374,172991167347815242,129714070967866194,678114137660248914,679773462892888148,94981413569477580,93644575702346974,131652041663527018,678266775431893826,73715612571206900,678107852400201406,679778159444049996,73715458092743631,93638354420293440,115273625832739690,93644575711294290,678339596375580490,73339888832152532,160056830216117950,14429505389489662,73339889766637246,95131793248148734,73339889766554302,73114357423593982,95131792313839102,679472883047199552,7975503672589268,93640637454061822,679472884163524813,73114356744006353,14578097554595038,172991232567014210,14435749449124054,131051055830503678,73114357678444030,131201312456450302,172997494629285696,151358913840383826,115280001029080918,93638289187749714,679472884578465898,679778160119103569,159681025125367503,73715580211195870,131201247056765182,679471317531620163,679471318393142231,679775811170679767,679775811163601868,131201312456256209,73114356744199390,679472883047125825,73114422398486225,130825448662801630,73114455013559998,73114422228708574,151341703254929374,679773462133920586,131201165032668119,678198675494543614,1669606918799052,678264516846940994,679775811852811215,679472883898989519,678876423145373391,679472883898989527,131201165022936012]
def tc_e_2_0_1 : List ℕ := [678189282400070878,15189399462428375,160056896125411006,160056928485515230,73339856472141310,129700700119002334,14595448359978834,679773462201059330,678258077453237495,678258060119489487,679095595670650103,679095594647011412,95131686073744340,95131792313839102,151358938301592384,115280001018445654,115282414524284749,151349520736318285,151349455506428758,678867811360625494,679097161183575276,93630463297792241,93638313648902986,7306407817905997,93638289190422337,115282365601922902,151349520736244557,8881154437920790,73715539442670814,678273909940343616,94981503242808401,679101856015917022,679477579754786519,678870160403578964,679471319409704652,678867812137287375,1366680338088023,131051022790959070,73114356744089566,93630504066584254,8580574684219210,73114422228737278,115282414528708418,151349520736318290,151349455506428758,151343110130319190,151358938298081098,172991208112865098,678874075209086998,678867812134633167,679773462892888151,678870161090132943,73715458092744396,678339596375580480,115274474054812628,7981764968051538,678189282401030398,73715440326378444,7290003779906782,160056895615766782,131050957306227934,160282264884112606,172984882076928194,129700797963641878,678264492392791894,678189282399978743,16097398498475729,93647771965202686,678258075753013069,93630537190952183,347632111233815158,368672644741059216,73715831834006257,354242500766559454,14616045000198288,16099745913230067,357352813441400688,354846007850420784,350032168752201361,362358134348396592,361458748906979472,160507616022876819,115282414556011202,95132080967284525,129710157170397744,151379489921978902,681826289279385418,346350076066972620,18072328368739009,4994]
def TR_item_e_2_0 : List ℕ := [tc_e_2_0_0,tc_e_2_0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 31388672 9605120 ones_lit_2_0 21783552 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 31388672 9605120 ones_lit_2_0 21783552 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_e_2_1_0 : List ℕ := [3614905771573056,364565547191468254,51472998541417009,678114162155838003,681902196512450501,681901413754651313,72588660615098406,72588264989456209,21647313317721698,350212113658533699,349912359542440272,681825927864582384,51848738672413638,18222683474612784,357164568346613617,73339712765729378,190605769474750,15191751081951934,681752709952505713,378806259911953073,3644578872033982,681793882020708574,115309635901803180,346803171296753674,51472986479802192,368672644741059123,18072727864805184,51848714174662464,73340099939451074,73340108093191923,678646290814028019,678145741798303409,14580824846902956,129705460667020802,129700254936135175,371705901922745863,73339712433635184,678147307480711870,7476961010329265,678107069897495186,681790274549868209,15191750997394097,51472591025813427,364564802183086177,346347727793178867,129705460667481648,73339708605240103,364568274739659454,21679276351256212,7439354709042097,115272067818410545,349913100098884426,77493234419954,346342542363519550,7745372150773296,357202181903602226,93668319616324416,7977851384200711,371528214216523657,357164568768559106,350137042708360702,364566709907900976,14616073408712350,357127379882592913,73339712808183024,350104965183767230,371521218353158705,361234880264521968,15191753077440050,357276560201077346,129707792589570289,43171053201815047,360809080325881353,349881903675284257,353669147556526128,368589668507993662,10972323709904112,679313983215753024,51021735155252751,116397657082185406,50946656139953662,73339765931853310,162960219391486,679321028626790402,679321028890442405,678636897888652236,678637681077272079,14578098753190863,115277571205069634,678114920418066250,93631139904928817,129707768134259536,93638313654257488,51848393368343152,18073490323166016,14616073372455793,678145750431091345,354688673270152133,18111470167872048,378844204347837073,14580042089559889,678145354577238673,678642381484141073,14618421682440876,80703951811707121,93669913622076050,93635940911698759,93630413950751239,18036321903659623,678870159546405745,350026974997955244,354237021462846145,536177068139760,51472986480235203,371781380052306530,93630384608504883,228190291181575,678146149652746802,14583666253106703,350029820478814032,3608925346300126,93668332053404355,678642377025088711,3684078078355505,51472586821123587,25248655650083331,21797562041169456,346530008612754240,350061824083396464,51472586911011696,346267789121131006,14579667062346243,14963964964190210,371554383892866242,360808298475342675,25287382381049905,51472644913299700,357175657112228450,678144583839905714,360770745579356844,116773397649640080,51472591025813185,51472586950267489,93687921382454785,349882613057967943,188661147582288,346803170862459454,357276107170741107,357202536209934910,51472591024481520,93630767833668147,14963968477969927,346803171296753666,25362226192573681,350139696367814206,357126254907835586,7254211979593970,357164177394972818,93631546345595953,50359562064566983,79877384301777712,681826668539493936,678642377067980751,371553597869931461,43133105714453043,681976216935549130,43171852182120486,349987058599205386,350101341036149568,353636719408470864,349875528995326608,354237805032786480,353632830758853172,14616081613707121,357164609529254498,14959268674910257,349911608465290850,364416420420241971,350137042708359838,346458391201073712,678862336253626516,347099054075689925,349957757797323313,378812550088516802,349876697777607507,50946968965708608,72588656369221826,18373698913356337,50347376872123440,353633144211957035,14654873384243811,350100175081466929,43133109880706928,346418160449877514,18111507407304240,43133105714448578,681976558469348170,189072826722342,681826293341517411,10896853235494566,678862338208916402,349911919078816428,681826672490273331,349914294654715398,354237021464154722,72588265160205552,14586748361003664,349915049685301585,360770337935940147,3945964062979777,72588319048231486,115946838959800990,79877433224283646,72588318453661246,51021775916845250,83078163256130,51848441526297697,72588269109364414,73339766526340318,116397657082129918,50946705317035582,73114405921254910,678256510049797630,678636898318597649,116773504399245996,72588351153587710,51848368057876030,73339791242296894,116623099566048766,679313983292679360,678258076938320561,14579704259759141,679321034229060094,15191747474799564,115279919473214974,678269074772164810,129699925769669676,115277628283803472,72588343509319882,678181431887135422,14429447888653830,116773504569114818,50354865531684672,115280001011239111,679313983292679178,678636899093625521,1214824381987494,72663487747671550,72588342999860734,51848368057876030,73339791242296894,93643026494277118,72663414634690762,43145666275241470,93638289193058119,678264451614332746,679321028887788492,678636898573401036,678636898329213605,679321028890442703,50349411946268175,43145739666800455,678189306866632522,14579647191596550,14959267991147330,73339790987428034,51021809041435870,73339724826971806,50352509090360830,115280001015699271,73114274284093258,162870527510206,678181480809496126,51472595499006641,115272100725812734,115277571205060432,51848320000702666,93631978871849182,129699851977341131,7977851261254480,43138621456073950,93638289193058119,93638313646184266,115277571205060426,14959267995598666,678262029960139584,50946656394627750,7753982442302974,678186934126674622,536173641972396,43133926179816958,678264451614397255,129700676082412047,14959268750997703,678862331964068350,115273666326242988,51848319992739946,72663537434362078,51848368057903774,50946705317064190,73339766950985278,50352517245912574,51848392518992071,678870159716219713,678870160403577521,116623140670735311,116623165981326910,50946589809470686,116773430251439614,14429488657362430,678636898319481026,836752633215951,678181480979403454,678867811872751116,678870160914955793,678636898318597644,51848368057811628,73339791242296894,116623099566048766,50354938907163456,678870160150542631,72588261730500111,43134709362224350,678636897818019655,679321028632984524,678938260408253967,678258076418095781,115277571198831663,678867812206295248,679322594490957329,73114331773226028,129705460632179521,678636897733084999,50946705316989903,14429439989804254,73114331773300222,678870160139925698,72588278037953189,116773431185665246,79877433224228062,93639071946424130,678642377029650250,115277579352558543,678642377284352842,679318680617073605,678646291418267153,73339766016639951,73339766526265539,43133143422027262,93635981683015498]
def tc_e_2_1_1 : List ℕ := [158165835807562,51021801142484638,115277669045399038,115280759315911498,14429373578938186,763956158773442,50359635453892418,93638313654257479,678194019720723280,14963965218994854,678637681331189954,678637681076386758,51021719621057189,129702240663793150,93638289187749703,93638313648838471,129705362792791888,115280001015699271,93638289193058122,678189282405341002,678646292182678476,50354938902677009,129707792598094663,678862332141032272,678636899091856037,678867812127554511,116773504569133745,93638289185067841,43138711151400775,115280001018445639,678637680490856272,73339766950948815,72588277347085534,51848368142893726,116623165726551550,93643026503122752,43138711154147143,678637680482810698,51848335535782863,51472669374574078,116397731737922110,43134709362224638,14583609141285703,678646290983897090,678258076503915174,43134651622472655,115277571208691527,678946869812450122,678636898664528847,678870160139926182,7745372970007503,51848368142839006,51021734557291198,116623140670752770,73114356998864446,73339840334528158,116623140670883038,73114406091095710,50348604217837246,678867811360625479,1216389908183729,353669175616039486,93668719918528562,50946577622581351,72588676925182513,18036322161117793,18072369517363443,51848710100351859,371553609457401406,349913141280637630,50347001504291667,350101349355322183,43133480960283507,349987058641681927,93669126915780094,14959267813679818,678870163619182227,93668348108685989,678870163833297610,152250767327909,371555574295035550,73114677842219710,5042]
def TR_item_e_2_1 : List ℕ := [tc_e_2_1_0,tc_e_2_1_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 777952 168032 ones_lit_2_1 609920 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 777952 168032 ones_lit_2_1 609920 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

set_option maxHeartbeats 0 in
theorem item_e_2_2 : EJ_2_2.all (sJ 15744480 9441376 ones_lit_2_2 6303104 RL_lit_2_2) = true := by decide +kernel

def tc_e_2_3_0 : List ℕ := [3614905771573056,364565547191422174,15403519592225329,418413913721657907,15779243416214065,79501989474851376,349989415704451635,129740941823256624,378731115718437890,349950802710265392,357089553709816368,129740941780347070,364309581145231874,18148255833733730,678870159586113265,678108189721568465,353639141109181649,129737819155877566,682052102785553090,678144168183380177,93668728313807052,73340099939027138,349875617153209152,368069138485198995,3840340049386032,188257581878974,14592158613229246,368672644656124418,368672644741059218,129701546834282690,93630767621792354,14579675171831906,15778849359656592,15778835901928080,350138933965928784,678870159582653950,129700262880175313,360772674077767778,129699843738683953,129738210453812834,368066932687977986,7374344873969812,371706234879822337,349874745974784194,15778849359661392,678870159542774835,378920167266797777,353706719497404049,353558386980297652,73339708604825136,364339717617946846,418406763031815362,10858807522944193,349913092021991570,93630759510952126,25250306651504738,115329193477650770,678108189691496266,73340112043985089,681751120266759358,79501989730969537,681826668539493936,353669159225780175,15778914419151793,18073490318742336,14616073368032113,371555178938288785,349950673241494370,346456046362300606,357089553718787904,3647264380605073,678145758103549633,15403111905412047,371818581208717872,10972323709904112,116623213714544064,1216389469354226,679321029397395553,115311312848554956,15644181061582666,681876096093978816,15189399974689743,14576647376996544,116397731737847998,360846628367321090,80328252788731390,7226566521587520,73114291514328286,73339840334612158,678870159583593694,357127779654107345,350136969834783984,364453739039057090,354684759056534976,18111470167872048,378844204343413393,14580042089559889,678145354577238673,678266657745086993,14618421682440396,80703911043072241,93669913622076050,93632027118326594,93630373182116354,18036321478986338,678870159541982065,350026974997954764,18073567565830849,360920241145649713,353632854585236016,3872722999856350,160449042562659,350024260063012176,116623087421161200,371517215181064946,93668336013888049,360920615328811298,14588244739800626,80703911043072195,346492831903727953,346494103499842707,349876685461635216,678108569006983729,681750753052115148,681751136278620689,115273714485971148,346530004615429643,151871490745584,14579664000732382,371781383650997905,3721242848727742,18338062322388190,353632854543749952,378918574501317456,15403111950090481,357126987728245392,360782604964252894,353557709794515649,346343814004235088,418566411096325681,350139696196193470,678258532174390466,357171612863643852,357277680797087472,93630767578864177,678145762138379042,15403503286960332,15403125195473090,357171727013632656,18075080083512195,364414854222533474,360770354200037570,357201353878852417,15403120187443296,115571187245191922,347095140209768499,115310797978194768,682466270962457194,18075080081720353,93631942521543266,349987535546236418,349913495672732306,18072442476237361,14576515775156787,14590621381317218,14285345842450992,353633225919128170,353632769144060401,3720847478703936,353632765188926974,350137347890005873,14317043796340222,349911938107754314,11159015817406654,678934350656838386,14277897583608865,357878043911508587,346531187075268436,18222993659050032,422051735873189378,378807026066809443,349912326336067632,18824159157405936,7327004545705155,350625417961001523,349911534583203697,14580046295156593,79502050586649794,357171612863648354,10934368027670449,418632971751019393,423932654260532833,349912431566605534,357164951565095760,350140487277625534,349994494796424432,349987135889733218,678370010107004785,18075055624087585,10972323709908578,418566409776751258,115571074452111550,79501709485229566,14576532039351026,93638289180543166,115571064857002090,7289955282144958,115273714494919546,93631146692788042,73340117407222480,116623165726606846,361911178959538178,679321028028846962,419234098617761297,73340116219906802,14579778407788030,678182140074149374,15644181063187969,14579662730775746,116623678488624962,678264451652414686,158247414606351,15264543533451073,682477270339785214,93630372943214796,763955481071050,15264543533451073,679322593544325312,72287813865113105,73339724826888382,14278293080600062,681876112359130960,115272174959069377,115279886866138960,129739385232377680,678870160403581634,73114406091032079,678859201024966466,115311311659018191,681871375050789712,73114356744014799,364497509474059774,115280001053707966,678118858673504074,73339724823359436,115273755306051070,151840064452714,678265209906481346,73114274276001985,80328252533927422,14579736449992894,681863524529892862,73339791242692801,678867811268596222,360696485635238417,678270567158269438,73339725757621457,115311590090717234,15778841051510986,15264543563533534,679322593544409598,93631221424539841,116623490944776400,115311263671020766,73340120289825610,151871150704126,14279084075281630,73340116897609922,15778839864195168,678266653371061057,116623083268160463,678266657531874526,129700749296094159,14323701286877282,682464616873703618,115273625132934348,15778841039124586,72287813695261918,115273755298916542,15779243472076618,14279199416544766,129745234844927810,73339724826851426,73339791242251966,361909617520897534,73114405921254910,14290156542707714,93638313654257474,14576532038811856,93638313648930674,1216390247921675,93632027130712897,115284713877964618,15403519732994890,73340116219906752,14579778407788030,115273624795104766,678270567329777482,761608395013071,360846791109301114,678867815514490558,679321029400049868,14623889649482785,115311181211025218,116773455222623440,80328301880971774,678189282400880450,678270567258962892,678264451652322833,73339790987890191,14576598454192130,73340116205858014,73114747199345522,73114406091050686,115273698516616702,129707768137798475,15191747056318466,14285459953502016,73340181445294370,15403239772472542,14277584978529982,93631937859108674,93643010195668802,15778914419681282,195779306613982,14576598454192318,115273755256450558,115280759315911498,14429373574514506,763956158773442,678258044321647298,679318680617074193,14576525088307393,14579664000806110,681871285352613754,14277633901332673,678333220150394690,678867812130207953,116397731738364108,681865153792525822,679321028890442703,73114682651524044,129712464683651905,73339724669552450,73339790987446462,365054833020323518,93638313684321790,678258205862187850,15403117314227729,129738990020881630]
def tc_e_2_3_1 : List ℕ := [678870160403581634,14576516932812303,115273755257335294,682466181449831242,678270567244807681,1214824642984911,15403239772417534,14322919870459390,678870159711713282,73339726182313153,115317460503522526,129707792603403082,14617301604894914,678270567244843010,678258076499491009,681865008014408655,73114356999261231,93638313649833792,73340116205750987,14576606607994366,129701416383599425,14279067779401538,361909617522573506,14576598199463422,116397731737978558,129701416388935538,14290172814873424,7975502983379138,15778849359293662,350138131487540926,353563971856833122,360732781783665886,353601854457205297,18262130784235006,681940547356280640,350025947458938817,360859156694880915,18111470422676018,357246757567678272,350101051440321314,357125830026416832,681828234021126000,14576515776056268,73340099940349730,73114669857848882,350032193215161074,14576515731805011,80704313595320930,3946747415754385]
def TR_item_e_2_3 : List ℕ := [tc_e_2_3_0,tc_e_2_3_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 777239 167939 ones_lit_2_3 609300 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 777239 167939 ones_lit_2_3 609300 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def tc_e_2_4_0 : List ℕ := [3614905771573056,364565555345195230,51472998541426225,678114162155847219,681902196597385157,681901413839585969,72588660700033062,72588264989456209,14433417527883363,350212121897195330,349912359542440176,681825927864582480,51848738672413638,25436579264451120,357165359343064945,73339712765729379,265750517285566,22405646871790270,681752709952505713,378807050823469745,3644578872033982,681793882020708574,115309644056424108,346803171296753674,51472986564736848,368672644741943859,25286623739578176,51848714174662464,73340100024385827,73340108178126579,678646290814922067,678145741798303409,21869082626762412,129705460667020803,129700254936135175,371705901922736647,73339712433635184,678147307395777214,7401816262518449,678107069897495186,681791057307657905,22405646787232433,51472591025813427,364564802183086177,346347727793188179,129705460667472432,73339708519420711,364568274740544190,14465388630210196,7364201807504305,115272059664683569,349913100098884426,76710561574226,346342542448454206,7745372150773296,357202181903602226,93668319616324416,7977851299256839,371528214216523657,357165359680075779,350137042708360702,364566709907900976,21905113946361502,357127379882592913,73339712808183120,350104965183767230,371521218353167921,361234880264531280,22405648868163122,357276552047350371,129707792589570385,43171053201815047,360809080325881352,349881903675284257,353744292304336944,368514523676123710,10972323709904208,679313983215753024,51021743308979727,116397657082185406,50946656139953662,73339765931853310,238104968087038,679321028626790403,679321028890442405,678636897973596108,678637681077272079,21867147444566991,115277571205069635,678114920418066250,93631139904928817,129707768134259536,93638313654257488,51848393368343152,25287386113004352,21905113910104945,678145750431091345,354688673270152133,25326156869227056,378844204347837073,21869865384998737,678145354577247889,678642381484141073,21907462220090028,80703951811707217,93669913622085266,93635940911698759,93630413950751239,25251008605014631,678870159546405745,350026192240165548,354237021462855361,536177068139856,51472986565169858,371781380052306531,93630376454768691,152262784696327,678146141414085170,14658811000917519,350029820478814032,3609708103205086,93668332053404354,678642377025964231,3684860835260465,51472586821123586,18034768013971970,14583666251331120,346454863864943424,350061824083396464,51472586995946352,346267789036196350,21869498512396802,22177860754028547,371554383892866339,360808298475342675,18073486591211569,51472644913299796,357175657112228451,678144575687063474,360770737425629868,116773389495913104,51472591025813185,51472587035202145,93687921297520129,349882613057967943,263814134054736,346803170948278846,357276107170741107,357202536209934910,51472591024481616,93630767833677363,22177864267808263,346803171296753667,18148330402735441,350139696367804990,357126254907835683,7254211980488018,357164177394972818,93631546345595953,50359562064566983,79877384301777712,681826676778155568,678642377067980751,371553597869931461,43133113869073971,681976216935558442,43171852182120486,349987058599205386,350102123793939264,353711864156290896,349876319906843280,354237805032786480,353708758264453684,21905122151356273,357165392287044195,22173164464748593,349911608465290851,364416420420241971,350137042708359838,346533535948884528,678862336253626516,347099054075689925,349957757797323313,378812550088516899,349875915018933075,50946968965708608,72588656369221827,25587586549467697,50347376872114224,353708288959767755,21793624426271330,350100175081457713,43133101726979952,346418160449877514,25326185954932272,43133113869069603,681976558554282826,264217574533158,681826293341517410,10896853235485350,678862338208916402,349911919078816428,681826680644894259,349914294654715398,354237021464154723,72588265160205648,21875788898652816,349915049685301489,360770337936834099,3945964062979777,72588319048231486,115946838959800990,79877433224283646,72588318453661246,51021775916854563,83078163256131,51848441526297697,72588269109364414,73339766526340318,116397657082129918,50946705317035582,73114405921254910,678331662952220158,678636898318597649,116773504399245996,72588351153587710,51848368057876030,73339791242296894,116623107805595134,679313983292679456,678334012597648049,21869527555207205,679321034229944830,22405643264637900,115279919473214974,678344219519975722,129699925769678892,115277628283803472,72588343509319978,678181431887135422,21644126436291078,116773504569114915,50354865531684672,115280001012133159,679313983292679178,678636899093625521,1214824381987494,72663487747671550,72588342999860734,51848368057876030,73339791242296894,93643026494277118,72663414634690858,43145666275241470,93638289193058119,678339596362143562,679321028887788492,678636898573401036,678636898329213605,679321028890442703,50348629188478479,43145739666800455,678189306866632522,21869470487035398,22173163865920323,73339790987428131,51021809041435870,73339733066518174,50352509090360830,115280001015699271,73114274369027914,238015275321022,678181480809496126,51472595499006641,115272100725812734,115277571205060432,51848320000702762,93632761629638878,129699860131068203,7977851346189136,43138621456958686,93638289193058119,93638313646184266,115277571205060426,22173163870371658,678337174707950400,50946656394636966,7753982442302974,678186934126674622,536173641972396,43133926179816958,678339596362208071,129700676082412047,22173164540836135,678862331964953086,115274449084032684,51848319992739946,72663537434362078,51848368057903774,50946705317064190,73339766950985278,50352517246797310,51848392518992167,678870159801154369,678870160403577521,116623140670735311,116623165981326910,50946597964082398,116773430251439614,21644167204990462,678636898319481123,836752633215951,678181480979403454,678867811872751116,678870160914955793,678636898318597644,51848368057811628,73339791242296894,116623107805595134,50354938907163456,678870160150542535,72588261730500111,43135492120014046,678636897818019655,679321028632984524,678938260408253967,678334012077423269,115277571198840879,678867812206295344,679322594490957329,73114331773235244,129705460632179521,678636897733084999,50946705316999119,21644118537432286,73114331773300222,678870160139925795,72588286191680165,116773431185665246,79877433224228062,93639071946424131,678642377029650250,115277579352567759,678642377199418186,679318680617073605,678646291418267153,73339766016639951,73339766526274850,43133143422027262,93635981683015498]
def tc_e_2_4_1 : List ℕ := [233310583618378,51021801142484638,115277669046283774,115280759315911498,21644060365227850,763956158773539,50359635453892419,93638313654257479,678194019720723280,22177861008833190,678637681331190051,678637681076386758,51021719621057189,129701457906003454,93638289187749703,93638313648838471,129705362792791888,115280001015699271,93638289193058122,678189282405341002,678646292182678476,50354938903561745,129707792598094663,678862332225966928,678636899091856037,678867812127554511,116773504569142961,93638289185067841,43138711151400775,115280001018445639,678637680490856272,73339766950939599,72588285585747166,51848368142893726,116623165726551550,93643026503122752,43138711154147143,678637680482810698,51848327382055887,51472669374574078,116397731737922110,43135492120014334,21872649678934855,678646291069725699,678334012163242662,43135434380262351,115277571208691527,678946869812450122,678636898664528847,678870160139926182,7745372970007503,51848368142839006,51021742711902910,116623140670761987,73114356998864446,73339840334528158,116623140670883038,73114406091095710,50349386975626942,678867811360625479,1216389908183729,353744320363850302,93668719918528562,50946577622581351,72588677010117169,25251008862472801,25286265307201875,51848710100351859,371553609457401406,349913141280637630,50347009658912595,350102132113111879,43133480960283507,349987058642566663,93669127001599486,22173163604402890,678870163620066963,93668348108685989,678870163833297610,228178272928421,371555582449647262,73114677842219710,5042]
def TR_item_e_2_4 : List ℕ := [tc_e_2_4_0,tc_e_2_4_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 507360 168032 ones_lit_2_4 339328 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 507360 168032 ones_lit_2_4 339328 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def tc_e_2_5_0 : List ℕ := [3614905771573056,364565555345149150,15403519592234545,418413913721667123,15779243416223281,79501989474860592,349989415704460851,129740941824141360,378731906629060610,349950802710256176,357089553709825584,129740941780347070,364309581145231874,25362159863118435,678870159586113265,678108972479358161,353714285856992465,129737819155877566,682052111024214722,678144168183380177,93668728313807052,73340100023971106,349875617153209152,368069138486083731,3840340049395248,263402330574526,21806054403067582,368672644657009155,368672644741943954,129701546834292003,93630767621792354,21869490313543778,15778849359656592,15778835901928080,350138933965928688,678870159582653950,129700262879290577,360771891319978082,129699843738683953,129738218607539810,368142077435788802,7374344873969812,371706234879822337,349874745974784291,15778849359661296,678870159541880883,378920167266806993,353631574833643153,353557604137573300,73339708519890480,364339717617946846,418406754878973219,10858807522944289,349913092021991570,93630759510952126,18036410861666402,115329193477650674,678108972449285962,73340112044879041,681751120266759358,79501989730969537,681826676778155568,353744303973590991,15778914419151793,25287386108580672,21905113905681265,371555178938288785,349951464153011043,346531191110102206,357089553718787904,3647264295670417,678145758103549633,15403111905412047,371742661771918896,10972323709904208,116623213714544064,1216389469354322,679321029397395553,115311312848554956,22858076936355658,681876096093978912,22403295764528079,14576647376996640,116397731737847998,360846628453149699,80328252788731390,7226566521587520,73114291514328286,73339840334612158,678870159583593694,357127779654107345,350136969834784080,364453739039057187,354684759056534976,25326156869227056,378844204343413393,21869865384998737,678145354577247889,678266657745086993,21907462220089548,80703911043072337,93669913622085266,93632027118326594,93630373182116354,25251008180341346,678870159541982065,350026192240165068,25287463355678401,360845096397838897,353707999333056048,3872722999856350,160449041677922,350024251824350448,116623087420267248,371517223334791922,93668336013888049,360845470665935042,14588244739800626,80703911043072290,346417687240851697,346418958752031891,349875902704730256,678107786249194033,681750744898388172,681751136278620689,115273714485980364,346454859867609611,227807235892560,21869487296171230,371781383650997905,3721242848727742,25551175354436830,353707999291560768,378918574501317456,15403111949205841,357126987727360656,360782604963368158,353557709794515649,346343814004244304,418566411096316465,350139696196193470,678334459680875811,357171612863643852,357277680797087472,93630767578873393,678145762139263778,15403503286960332,15403125195473187,357171727013641872,25288975873350434,364414854222533475,360770354200046883,357201353878852417,15403120187443296,115571187245191922,347095140209768499,115310798064014160,682466270962457194,25288975871558689,93632733433069155,349987535546236418,349913495672732306,25286338266075697,14576515860091443,21879661918966371,14285345842450992,353709153424728682,353708704803387889,3720847563638592,353708692694527486,350137347890005873,14317043796340222,349911938107754314,11159023971133630,678934350656838386,14277897583608865,357878043997327979,346456042242522964,25436889448888368,422051735873189378,378806243309904482,349912318182340656,18824159072480496,7327004460770594,350625409807274547,349911534583203697,21869869675530097,79502050587534627,357171612863648355,10934359874828209,418557827003208577,423932654260532833,349912431566605534,357165734408704848,350140487277625534,349994494796424528,349987135889733219,678294873597855601,25288951413925921,10972323709908579,418566409776751258,115571074452111550,79501709485229566,14576540278897394,93638289181427902,115571064857002090,7289955282144958,115273714494919546,93631146692788042,73340117407222480,116623165726606846,361911179044482051,679321028028846962,419234098617761297,73340116219906802,21869601703226878,678182140159084030,22858076853026305,21868703269309731,116623678573559619,678339596400225502,233392162417167,22478439408224065,682477270339785214,93630381096941772,763955481071050,22478439408224065,679322593545219360,72287813865113105,73339733066434750,14278293080600062,681876112359130960,115272174959069377,115279886866138960,129739385232377680,678870160403581634,73114406091032079,678859201024966467,115311311659018191,681871375050789712,73114356744024015,364497509474059774,115280001053707966,678118858673504074,73339724823350220,115273755306051070,151840064452714,678340354655186211,73114274361830593,80328252533927422,21869559745431742,681863524529892862,73339791242692801,678867811269480958,360697268393028113,678270567158269438,73339725757621457,115311590090717234,15778841051511082,22478439438306526,679322593545294334,93631221424549057,116623490944776496,115311263671020766,73340120289825610,227015899399678,14279866833071326,73340116897610018,15778839864195168,678266653371061057,116623083268160463,678266657531874526,129700749296103375,14323709440604258,682464625027430690,115274407890724044,15778841039124586,72287813695261918,115273755298916542,15779243472076618,14279982174334462,129745234929862466,73339732980578402,73339791242251966,361909617520897534,73114405921254910,14290156542716931,93638313654257474,14576540278358320,93638313648930674,1216390247921675,93632027130712897,115284713877964618,15403519732994890,73340116219906752,21869601703226878,115273624795104766,678270567244842826,761608395013071,360921935857111930,678867815514490558,679321029400049868,21912930187131937,115311181295959875,116773455222623536,80328301880971774,678189282400880451,678270567258962892,678339596400133649,73339790987890191,14576598454201347,73340116291677406,73114747284280178,73114406091050686,115274481274406398,129707768137798475,22405642846156802,14285459953502016,73340181445294274,15403239772472542,14277584978529982,93632728685690690,93643010195668802,15778914419681282,270924054424798,14576598454192318,115273755257335294,115280759315911498,21644060360804170,763956158773539,678258044321647299,679318680617074193,14576525088307393,21869487296244958,681871285352613754,14277633901332673,678258075402583874,678867812130207953,116397731738364108,681865153792525822,679321028890442703,73114682651524044,129712464683651905,73339732823279426,73339790987446462,365055615778113214,93638313684321790,678333350609998666,15403117314227729,129738990020881630]
def tc_e_2_5_1 : List ℕ := [678870160403581634,14576516932812303,115273755256450558,682466972361347914,678270567244807681,1214824642984911,15403239772417534,14322919870459390,678870159711713282,73339726182303937,115317460503522526,129707792603403082,21906342142544162,678270567330671619,678334012158818497,681865790772198351,73114356999261231,93638313649833792,73340116205750987,14576606607994366,129701416383599425,14279850622125890,361909617523458338,14576598199463422,116397731737978558,129701416388935538,14290172814873424,7975502983379234,15778849359293662,350138131487540926,353563971856833123,360732781783665886,353601854542139953,25476809417682430,681941330114070336,350025947458938817,360859156694880915,25326157124031026,357246757567678272,350101051440321315,357125830111351488,681828242259787632,14576515860990924,73340100025284387,73114669857848882,350032193215161074,14576515817624403,80704313595330147,3946747415754385]
def TR_item_e_2_5 : List ℕ := [tc_e_2_5_0,tc_e_2_5_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 506895 167939 ones_lit_2_5 338956 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 506895 167939 ones_lit_2_5 338956 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def TR_item_e_2_6 : List ℕ := [116773372884151584,679322593885963966,32801077918975505,357839721609753988,129741357619049904,32500193287274896,116623515617875445,349881879222604612,4060980414051985,129702574631283934,21869494606329227,353708700937961808,93633569443118691,304113641739083,21869560679796958,29202035315867139,79501581788922244,80328173973802174,346530029248319710,4096571389421050,21945488185397470,29202039098523939,346495653045933028,353826877150237109,338962749557950,389896743231656158,32952232515700804,678143813438384785,25661960044260385,678109812272087331,353824133928893473,422015285966911537,21909011474263162,309205507014147,419234097288476794,393946368940325526,93638289230512465,4096571389880938,678109735067020510,3609332949068833,349951469492892963,339330428084880,389889702403836195,79501582216733232,346569158602695217,346530029248715185,29156561981402403,389893253521794481,3652820766462340,32541210445409284,21905501596881553,361004084690812515,34383822368647826,3609300249133344,93630759510090384,3685700669613515,28901386848061630,22469832883528752,357126601197376369,357165359386018660,21680446238544387,346530029248673329,357171612827830080,14279083780133425,353518494616710434,32464969187190192,21988265655288196,79501581748238449,353819069700033649,29194545919573897,29164788624310564,32464912114174468,350363648589493685,346530400114162563,14334680183445888,79502001960715787,364339399619842704,25366525929027121,678109727041523760,389889707242863649,681715892049477750,25366493395981260,357166561847989104,3684832596716598,80328765503808100,346534310079654960,21644822565582394,14277539289010609,346531183640705003,353743931108685458,530224092479356420,32462926638349828,683633648758980195,79501977499494348,32540810913262229,25626731781842353,29157743805548352,3719681492207806,378774965825989970,382640224043193220,349957717028684213,14576948089901956,382675020541507588,29158534889169466,357125891817282096,418446692174357428,382638637508935971,346530029248245028,25551986780335395,346418836787607994,678258042991055281,422015643615292609,4025385445921210,389896743231572158,14286128557773892,357130555409364587,678258043120171012,349987846155320353,3609687804673584,25737948742109374,79501610454792240,21869861562519940,79501578059759952,386431902436396222,418448657262335482,25627522999043908,32650421464526164,678145003849303872,33251951374940353,422015696493723984,393650490952153594,21683210566575552,349912325719457763,682092410570736049,32800772278554817,357839684959523380,378732791984846256,25251375174188932,353784608144216355,32541206709183076,29156639993008516,29122149261169152,300616240435588,357166558063411491,14315885841411413,354309036072155522,3610678782892465,357205292339876355,422015289521817408,393274041315955780,681791056927225402,357130510986295489,357201366329415172,79501981414003203,357896826322002435,393241091810656273,346567976694897552,3609687844910691,393272198788686436,3644610128373073,349882572324229778,28893184538982915,393278338165958065,25251008302020196,25738263002129904,4100525987232240,353781896984428515,349875527524950628,378787485709615440,32465666250340420,357200575194268081,681715899988217914,423929490278705185,25362531495084145,393235996245332016,32651958741101856,21906263622228676,32800814236279540,32877009715129632,25251012246205828,346494780778530674,339330428495284,340157565518115,347095143851816506,115275190648983988,379068075801722704,678934345682424244,360922596727386145,346494784594416050,346494870288143281,21869494734168771,21869494645685859,361003994959565140,4021426642070642,309205507894706,79501578051382714,3722824674764210,21680075456304634,33214382230795779,25738258803586659,29683728758301987,29159326136942016,379068075787461750,21683989244842324,14319391945351683,393611723768383307,14315885841411414,32540839499465090,393273564283551798,681791089633707889,347481823067487265,79501582301663665,375350388392955070,33214378408321923,21950892834522723,526881337780958644,678109730774630691,418746105221530657,346570732650668976,115272447179945520,30070411447030288,21945789090243504,25327306502258691,375350392214480163,32916922294473603,29159329962452356,357096468080019264,25251008301181444,382675807340831472,29164788627941430,357581378583166948,357472191853123008,364304102136210774,386056961885505082,28893588616827793,357201035714838864,21945397732107601,346418842820254129,389854087642381872,346418836659823178,25324171731417745,3684885388904304,116623083469939204,3720485018420734,21869861523703294,389553593541968208,347095143426304657,354695723732727217,353822200902885891,28896315190539552,357205669156021680,346530396844509795,357238167873316224,346530396844509840,115329588203128378,354309039555872272,346609095723744912,266945122764292,349957717031800030,339330471004132,682092024319798618,350664176531018785,15403132552937908,25251008297181700,21905505370303824,79501615255420803,14277538904214718,25251008263538507,349986695887601136,79501977544697905,29683724984455779,33259778273396598,678934345727066500,79501578050498593,389896755292813827,33251575716955968,346580231361721781,25251856155224068,349912741287454132,349988623909963584,393278256931258705,4358799543892032,357089423293518340,681715590272640337,350363173550811169,32465274878084928,393232869464850769,350625805051627066,353749000910063473,393654066110613694,32540061617026660,357542240997132149,346531178709651913,25362538756522441,4060986237831025,14316252714008496,418557798679325291,33214423424104090,382562311019733891,353781896985312771,28900983494288452,32541234947716608,393316236558466710,423930322005313393,3609740675142243,21793530193579198,418444702703461872,346605174674606742,25737948742095413,3720892706045424,4096648509618298]
set_option maxHeartbeats 0 in
theorem item_e_2_6_chk : chkJobsTN 236775 168035 ones_lit_2_6 68740 RL_lit_2_6 false EJ_2_6 (decR (unp9 TR_item_e_2_6)) = true := by decide +kernel
theorem item_e_2_6 : EJ_2_6.all (sJ 236775 168035 ones_lit_2_6 68740 RL_lit_2_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_6_chk

set_option maxHeartbeats 0 in
theorem item_e_3_0 : EJ_3_0.all (sJ 16236000 9605216 ones_lit_3_0 6630784 RL_lit_3_0) = true := by decide +kernel

def tc_e_3_1_g0_0 : List ℕ := [3995211910367040,79501660562812414,418443923767790782,386360256403109530,678144168296211744,25331737922815009,115313179557874320,346492860314420842,678145000541239632,681829395790824399,80328565353038017,353748206350748597,682051731663131188,3720472536914895,364639971646886403,347030953210216464,681750753061422961,73340112088645825,3720851936964094,682126531147230718,21680470700615631,357204117864348096,21644464148075377,14318605957778065,681826668494787170,14279083783677889,115274786916957698,115272446845206346,379071239867154250,14277519493895094,14576992736919376,678870164466452158,361456397886930444,115280001053836798,14290172820227920,682509999741253634,349912693253782561,357133246475457552,349911954415208305,3945189119184094,349911608040645178,682051698963726384,681751128167000268,378775332655737036,349951443377260560,346312401983406097,25286236218883636,678148118480997598,25363346355045409,682466271009329712,3948658365081804,357133270554432003,682054838196835349,682126843711537345,679321028962991633,3648079752884257,385981392972206691,357200583486033118,25332406529316288,21643358761013809,3648047652426288,364339705219637818,364339338342580272,3645699331747154,25257261740806800,14279083783672368,681826276991596034,79501973127119905,349911546762903600,357201736984115956,115571529535407936,116773454287947262,72288118111684416,357502348924614289,386057328288349632,14285459951733982,840669815291714,79502014364668560,418444739141373118,25250216964051600,378813300188041782,3948658745431488,346427451156395578,3945527680223093,15403197645190714,393496655137786896,379068854723606448,14290172854138512,418444714554458411,14280241907944080,678258047408988683,418443924540976321,115571074027295668,418557799484966398,379072022577505204,15403535902758336,14316253521311760,389813395744645643,361909614634782217,678114137653069690,419622346469063628,151838748077566,115311263671020766,93638289193058122,79502050586216267,3727888522302480,682126529958070462,418444755449178049,14279214248170129,828145690527563,357171612865418257,350363642393655217,349916643184698868,79501578604296241,357200954642645182,350287634235050929,73340112085642750,357201357952062577,678144172202901694,681827051723471823,115310051783001121,347095143806722666,14285345842450997,393241091767773802,678144172457705662,14318605957773516,73114710371652107,347095143551891089,93638289226093104,73339712468448874,115310051782659262,378812631625791082,349882572326893201,357878047953074741,115571187245191734,357208859255689872,385982175814941169,385981025797044672,79501582298627572,682052531493229104,393199989935488033,349886486069862960,357391164531967546,115571139511915537,73340103850873392,530560357570967185,79501709485228222,14322903410724442,349915827893359120,72287698353984058,393271212655692336,350365945821526033,72287698353984049,14576519765316720,347019998717896894,3946278026193553,354233894592596158,115571073093041718,357125809554211006,14576988518797968,350290777453908529,347470863131791926,378732272912848368,72287763584260752,378843110551480510,357164567998475382,14576598454178449,349886486113187473,378812631624897552,349911951689305014,393240309018347376,422351458689926976,349911648809280150,678934349798625841,379068124758009889,393278301484369728,349915044710596798,14576519688436752,25291304568801936,422810154875898046,682465003356105370,14576519683916833,349911648808888510,357200640424530485,357577468919727990,346530408267834816,681827124945143668,678143805204981793,393240309053276353,349915040888408254,357884705502480574,14277898097699761,422126808095199856,25362539603228593,3648862686280186,14316252798929086,14576988519682672,378845781622018609,14277905736109246,681826264718985035,422351450569370113,72287763584279473,3690719162455153,349912431566687422,357201818512482864,678370393407840922,350216406464358913,357885117650567664,3645699035871889,347470868011696318,357880387978851893,350287634235050641,115571061247380670,347470867205116944,357208814414624304,115571061247819249,357128937741667441,681827055765410357,349915824294673452,681827056524514321,349911951264627745,14277906246601918,357201785948424002,385951268473620288,393275137952508094,357164567998456465,346418841245903038,678870160403576835,357205655649171649,678147311392520209,378812517473608897,678934345976137918,682464995117384737,378850477318530241,14277938776045109,390303369635222026,72287764773364753,378813300188042161,354242501587487664,349882572280886883,25288185299430910,115280001053259696,115280001009907306,678147352414216810,357201741180746703,681755033800903870,419609827230410703,129707678451253114,353632733256923152,347095143551927953,72288077801817653,379068907598996401,72288126355654464,378843428559998065,347095140197386897,385989220178085696,378918569431825970,14285345842451472,357096468080019274,346531191033107472,14277946598964144,390303369635222026,72287763584279569,14277897583613041,357201745172711243,682051695819804096,378850477318530241,79501581792520858,14286128557773937,349986745568973419,353744765717340675,347095139398083217,378732272912848368,349886486069826193,350212125755082298,72287763584260849,678145004312486545,115272471765916705,682055621422663498,347095143806691279,678369602496333360,357580588476709839,73340104186658741,682052531536590769,14277894398983201,378847415848849931,4096261372677310,385951268474933763,72288085534410390,79501973166991971,418451359887512689,14277898007101630,349882572332229136,349987849347958320,79502022183089712,3720852280594992,682126843751009470,357129755873428993,3720852285074074,347470867290945178,79501973171397169,383164619231513713,385955965019017776,385981392595765114,393278301598938682,422426595284010874,14277930540922513,14279173428718192,682052169157599856,682130015551144993,14576519765321679,354233890559937169,682507273043344948,349886486069822497,357391164531967546,678145036837114801,393240309053285569,422126827876141246,357096468080019322,681827056478595120,14315469961053217,4096261373031947,349911608040663706,350663357335799856,357880388828190197,347470863137100433,347095143805810229,461952728801137200,346538260225479216,357878047953074742,350363646547491318,357171612827830080,378738155491103281,422054011613247130,682465003356105370,393235218069121057,14316257049209905,678370018124906795,346494013857064993,393650886153190897,422051732689434677,25369575556589617,354309040062789745,354309039340835377,393500597421943441,357201785942240309,353745160114126272,4358798985194838,349876689757963834,461692074281974704]
def tc_e_3_1_g0_1 : List ℕ := [346538260221056016,350362415758077264,353745082874382144,79501582218028368,386432293815291070,346494809098484210,14323309766014518,385981392628514411,14277979969380913,678934345722702443,25362539645691937,422051662534851121,393235209032877888,422050879776554595,357201814435619473,349882572326884323,26045878703603188,21684401224349283,21909011428256259,418451360397213123,346530136346934292,263398302835248,378767497263336670,25740231915258202,379526380941768820,357088245216233280,682127634962797104,25289730984425665,350288420181885219,678934349887108661,681830969808716833,14316252714004513,349916611033442315,353744711658201600,357125805607698774,678144204731944126,378771043710321697,14286128603789434,14286128600296043,393650886152678699,14277901915330848,3649690029496619,14576605418848186,25287394048533840,25588796610876529,422051662959017616,14316281464813690,681825897927802754,350363198856057889,393650886152678688,14286128557773456,349911946380045611,346495176267462192,79502050628236944,349987062759754942,353714954418810147,678108956215693974,349911913979751457,79502054831604048,418444706440986961,347095143550651582,357577093881451107,21869499325469616,682465003356105315,393235214036024353,25332406537291824,21867525265347120,350671230013985424,346532043009590833,682464995456288304,385946165344647361,14277897667662480,364493909397754384,25438458234065232,3652820765568291,349986667557832894,682465003354750512,79501981280846017,21869865469578430,349911954957980304,14576532035729329,346531227887228352,828145638756867,682202465617835674,14316252714004513,681863845373618786,385946165344648225,14576988518452414,357129719436119230,681826277883820080,350212125753263137,14277906246528049,349987059276899627,678369683781416547,349951831143266497,26038059279432336,354309039341300739,14576919172360803,678145003891407505,422504565456569377,378738155483592337,15403108721674896,357201737828062224,349882572290180977,346427447249387808,393460725186528816,4098609646391856,385989220206480574,116623478594336401,357205680195292276,79501667527900608,678258042992349840,385985303234132929,357577468918843248,349994963470275216,79502014445649562,418444739141373118,357541453940410558,393241091767774129,4099698383058586,682126851871917946,21680487012520993,3720537633526659,357133645160959198,25286599020335619,25294125075337872,393271248539285050,350362831174793329,79501667527817137,678144584092511523,21793526121489601,346533527875668624,357090585368592720,350628137865529152,682465003356049974,79501606250102977,393650861691571390,353632732449624720,353632732577445937,14576943724314481,354233894808015408,25250216919385974,14279083781018164,14277526547918114,15403112415917675,378738155483592250,25286211757771966,350634019758986160,393270433166670480,681826313734244209,3946286528032801,357200954557212730,350667272187721786,378742069280051860,347095144316302896,357201036179329584,422050565938549393,347095144272950832,422050953201246768,681827124979201685,79502022175123489,422764796119647888,14322906244993968,349986679404931691,3]
def TR_item_e_3_1_g0 : List ℕ := [tc_e_3_1_g0_0,tc_e_3_1_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_1_g0_chk : chkJobsTN 777975 168035 ones_lit_3_1 609940 RL_lit_3_1 false JL_3_1_g0 (decR (unp9 TR_item_e_3_1_g0)) = true := by decide +kernel
theorem item_e_3_1_g0 : JL_3_1_g0.all (sJ 777975 168035 ones_lit_3_1 609940 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g0_chk

def TR_item_e_3_1_g1 : List ℕ := [678266654644948489,354684760235882700,350287634659719217,15403125195574462,354684763080783508,349987058427603604,357877261162985520,357200962415022960,386360247909335230,349951842565706016,349912431566590512,349914677837091696,682466270970958705,21684360281877708,346427447249392180,349886486069835888,350177264632023700,678266654230006320,357426017604680737,357577460758909494,349951456238178864,346530404923034161,93638289222549841,21680446238125346,349886486112293425,227799927102480,14316252713995486,14315469957103120,681827055630603074,678144168178956492,679310073623504076,357426123590366412,357201785983366806,14279173430104896,354684763419637259,346492836147866257,93669114641315761,357090190127059787,393271213165300369,14279867767277758,379071206832752464,683634484689827478,115571448859834577,385981086989357616,357164567999861616,350287670085470065,681827088371927230,678144205075573249,349915827468691969,349875527462258554,357576413085955729,357200575194272406,678270567924288145,349911913769092609,379223070536614078,14277632711806654,79501973171360267,79501981406054590,14315510725268593,386733631104460802,357201745639096510,530639737378062526,357205650848706046,350062982676854838,115311584650512192,378813300231403114,79501606334688766,14277898007401393,682127247486528107,678144963117377487,379038065869265871,357125817717315505,357501574070604720,357133241730157493,138264860315884560,350664144043046544,357171612862772785,379067770190790576,678144213310689844,14576951911966753,357200987175572986,357126592279136137,14277905695328116,385984523660981771,422054011069581120,378768284581022352,129741749001529393,357125842427762128,115311584768705424,115571460355683859,350287637424109680,393165164326704144,346569126283233841,418444706525981334,357126589735488144,357576413085964944,678144172117381686,3946277601516481,350362831177083070,418447055224498366,14277930283510321,422802319057169003,357433824745650289,349916619229604406,393240309074523697,29004702681876336,530335244175276145,393270441319951870,14576911024342848,378845776993503793,347030953251337873,357201734483299057,349915049680882321,357546667951969296,378845780859907582,357126600856651584,347707260142626868,14316252800251537,350287686392923979,393273250404438576,357577146921384049,422764779640509552,357584114155452433,418633739263462321,422015647481123382,678144955682106865,682056395983798481,393278293359378641,390378518171928436,393499007105398417,3720069475914720,93676151222453758,393503727607239170,349882572290180977,379219197312681840,828141477051840,678370389289358834,350363573166588961,678144954875217553,79501985398408225,681827052415339152,115280669661521871,393241091811079795,115280669624813425,357201785956515667,349987136781077184,357201473293776433,14286128560008534,423934236255647339,347095139527637040,422053998787215408,357201769598940816,350634019758995094,393277893912672817,418451384429199648,350212125752824368,353714954461705878,357133686054349878,357126596519238193,14280254103260350,423929490358381163,349990197702686256,14576960032524096,3720851937409585,357128634861615034,346531187075287062,357090218539893648,385988828827585726,378767492976808126,418443923767721618,393909163607951281,25587182646268561,21684356124042531,349882572280462896,26038046793060963,347095145590369393,3723273083317584,23081949939207358,346418841075513219,116773376787141123,115272438640510512,353747435002975216,423929539240432182,349951842481623600,3645331692092976,21905921166598810,350024630761198225,350663361157878097,349987066708677173,346418842818903702,349876322661487200,115310793899570746,14316252798938419,678144954874756619,357126592226918593,14286128557782672,14277947015591531,3645706763958731,14323338813358270,422055577127932418,393650886153190906,378807026197768800,681826313734244209,393278342282210497,79502177095940209,678147311303152278,350666500343667745,357397047062005297,357128634861697684,357203714254908049,357551380806170161,357165334915905174,357391172557817664,350363259285262993,357208386468231217,378731905820398224,349873962282814654,263410355566128,379219156582557178,389596249642554294,378843505885555345,350262209874406518,115571061076981296,4399502520734357,14316252714123454,357089512943047499,357426123589910161,678144212886016662,93676200230054401,350363597499942722,375283030154835601,15403190425745328,357125809899567024,347095143899813808,357878047952983056,683632877982700182,422050872002790433,347481821738193552,79501582128674928,364340496179833443,264193537749502,357133645500779710,349916615196461620,357126600475104821,3645747536661694,418447062868981402,379218842444625795,423930281275161072,357427172071494769,357205387252142644,4630280304]
set_option maxHeartbeats 0 in
theorem item_e_3_1_g1_chk : chkJobsTN 777975 168035 ones_lit_3_1 609940 RL_lit_3_1 false JL_3_1_g1 (decR (unp9 TR_item_e_3_1_g1)) = true := by decide +kernel
theorem item_e_3_1_g1 : JL_3_1_g1.all (sJ 777975 168035 ones_lit_3_1 609940 RL_lit_3_1) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_1_g1_chk

def tc_e_3_2_g0_0 : List ℕ := [3995211910367040,79501660562812414,418443923767790782,386360256403109530,678144168296211744,25331737922815009,115313179557874320,346492860314420842,678145000541239632,681829395790824399,80328565353038017,353748206350748597,682051731663131188,3720472536914895,364639971646886403,347030953210216464,681750753061422961,73340112088645825,3720851936964094,682126531147230718,21680470700615631,357204117864348096,21644464148075377,14318605957778065,681826668494787170,14279083783677889,115274786916957698,115272446845206346,379071239867154250,14277519493895094,14576992736919376,678870164466452158,361456397886930444,115280001053836798,14290172820227920,682509999741253634,349912693253782561,357133246475457552,349911954415208305,3945189119184094,349911608040645178,682051698963726384,681751128167000268,378775332655737036,349951443377260560,346312401983406097,25286236218883636,678148118480997598,25363346355045409,682466271009329712,3948658365081804,357133270554432003,682054838196835349,682126843711537345,679321028962991633,3648079752884257,385981392972206691,357200583486033118,25332406529316288,21643358761013809,3648047652426288,364339705219637818,364339338342580272,3645699331747154,25257261740806800,14279083783672368,681826276991596034,79501973127119905,349911546762903600,357201736984115956,115571529535407936,116773454287947262,72288118111684416,357502348924614289,386057328288349632,14285459951733982,840669815291714,79502014364668560,418444739141373118,25250216964051600,378813300188041782,3948658745431488,346427451156395578,3945527680223093,15403197645190714,393496655137786896,379068854723606448,14290172854138512,418444714554458411,14280241907944080,678258047408988683,418443924540976321,115571074027295668,418557799484966398,379072022577505204,15403535902758336,14316253521311760,389813395744645643,361909614634782217,678114137653069690,419622346469063628,151838748077566,115311263671020766,93638289193058122,79502050586216267,3727888522302480,682126529958070462,418444755449178049,14279214248170129,828145690527563,357171612865418257,350363642393655217,349916643184698868,79501578604296241,357200954642645182,350287634235050929,73340112085642750,357201357952062577,678144172202901694,681827051723471823,115310051783001121,347095143806722666,14285345842450997,393241091767773802,678144172457705662,14318605957773516,73114710371652107,347095143551891089,93638289226093104,73339712468448874,115310051782659262,378812631625791082,349882572326893201,357878047953074741,115571187245191734,357208859255689872,385982175814941169,385981025797044672,79501582298627572,682052531493229104,393199989935488033,349886486069862960,357391164531967546,115571139511915537,73340103850873392,530560357570967185,79501709485228222,14322903410724442,349915827893359120,72287698353984058,393271212655692336,350365945821526033,72287698353984049,14576519765316720,347019998717896894,3946278026193553,354233894592596158,115571073093041718,357125809554211006,14576988518797968,350290777453908529,347470863131791926,378732272912848368,72287763584260752,378843110551480510,357164567998475382,14576598454178449,349886486113187473,378812631624897552,349911951689305014,393240309018347376,422351458689926976,349911648809280150,678934349798625841,379068124758009889,393278301484369728,349915044710596798,14576519688436752,25291304568801936,422810154875898046,682465003356105370,14576519683916833,349911648808888510,357200640424530485,357577468919727990,346530408267834816,681827124945143668,678143805204981793,393240309053276353,349915040888408254,357884705502480574,14277898097699761,422126808095199856,25362539603228593,3648862686280186,14316252798929086,14576988519682672,378845781622018609,14277905736109246,681826264718985035,422351450569370113,72287763584279473,3690719162455153,349912431566687422,357201818512482864,678370393407840922,350216406464358913,357885117650567664,3645699035871889,347470868011696318,357880387978851893,350287634235050641,115571061247380670,347470867205116944,357208814414624304,115571061247819249,357128937741667441,681827055765410357,349915824294673452,681827056524514321,349911951264627745,14277906246601918,357201785948424002,385951268473620288,393275137952508094,357164567998456465,346418841245903038,678870160403576835,357205655649171649,678147311392520209,378812517473608897,678934345976137918,682464995117384737,378850477318530241,14277938776045109,390303369635222026,72287764773364753,378813300188042161,354242501587487664,349882572280886883,25288185299430910,115280001053259696,115280001009907306,678147352414216810,357201741180746703,681755033800903870,419609827230410703,129707678451253114,353632733256923152,347095143551927953,72288077801817653,379068907598996401,72288126355654464,378843428559998065,347095140197386897,385989220178085696,378918569431825970,14285345842451472,357096468080019274,346531191033107472,14277946598964144,390303369635222026,72287763584279569,14277897583613041,357201745172711243,682051695819804096,378850477318530241,79501581792520858,14286128557773937,349986745568973419,353744765717340675,347095139398083217,378732272912848368,349886486069826193,350212125755082298,72287763584260849,678145004312486545,115272471765916705,682055621422663498,347095143806691279,678369602496333360,357580588476709839,73340104186658741,682052531536590769,14277894398983201,378847415848849931,4096261372677310,385951268474933763,72288085534410390,79501973166991971,418451359887512689,14277898007101630,349882572332229136,349987849347958320,79502022183089712,3720852280594992,682126843751009470,357129755873428993,3720852285074074,347470867290945178,79501973171397169,383164619231513713,385955965019017776,385981392595765114,393278301598938682,422426595284010874,14277930540922513,14279173428718192,682052169157599856,682130015551144993,14576519765321679,354233890559937169,682507273043344948,349886486069822497,357391164531967546,678145036837114801,393240309053285569,422126827876141246,357096468080019322,681827056478595120,14315469961053217,4096261373031947,349911608040663706,350663357335799856,357880388828190197,347470863137100433,347095143805810229,461952728801137200,346538260225479216,357878047953074742,350363646547491318,357171612827830080,378738155491103281,422054011613247130,682465003356105370,393235218069121057,14316257049209905,678370018124906795,346494013857064993,393650886153190897,422051732689434677,25369575556589617,354309040062789745,354309039340835377,393500597421943441,357201785942240309,353745160114126272,4358798985194838,349876689757963834,461692074281974704]
def tc_e_3_2_g0_1 : List ℕ := [346538260221056016,350362415758077264,353745082874382144,79501582218028368,386432293815291070,346494809098484210,14323309766014518,385981392628514411,14277979969380913,678934345722702443,25362539645691937,422051662534851121,393235209032877888,422050879776554595,357201814435619473,349882572326884323,26045878703603188,21684401224349283,21909011428256259,418451360397213123,346530136346934292,263398302835248,378767497263336670,25740231915258202,379526380941768820,357088245216233280,682127634962797104,25289730984425665,350288420181885219,678934349887108661,681830969808716833,14316252714004513,349916611033442315,353744711658201600,357125805607698774,678144204731944126,378771043710321697,14286128603789434,14286128600296043,393650886152678699,14277901915330848,3649690029496619,14576605418848186,25287394048533840,25588796610876529,422051662959017616,14316281464813690,681825897927802754,350363198856057889,393650886152678688,14286128557773456,349911946380045611,346495176267462192,79502050628236944,349987062759754942,353714954418810147,678108956215693974,349911913979751457,79502054831604048,418444706440986961,347095143550651582,357577093881451107,21869499325469616,682465003356105315,393235214036024353,25332406537291824,21867525265347120,350671230013985424,346532043009590833,682464995456288304,385946165344647361,14277897667662480,364493909397754384,25438458234065232,3652820765568291,349986667557832894,682465003354750512,79501981280846017,21869865469578430,349911954957980304,14576532035729329,346531227887228352,828145638756867,682202465617835674,14316252714004513,681863845373618786,385946165344648225,14576988518452414,357129719436119230,681826277883820080,350212125753263137,14277906246528049,349987059276899627,678369683781416547,349951831143266497,26038059279432336,354309039341300739,14576919172360803,678145003891407505,422504565456569377,378738155483592337,15403108721674896,357201737828062224,349882572290180977,346427447249387808,393460725186528816,4098609646391856,385989220206480574,116623478594336401,357205680195292276,79501667527900608,678258042992349840,385985303234132929,357577468918843248,349994963470275216,79502014445649562,418444739141373118,357541453940410558,393241091767774129,4099698383058586,682126851871917946,21680487012520993,3720537633526659,357133645160959198,25286599020335619,25294125075337872,393271248539285050,350362831174793329,79501667527817137,678144584092511523,21793526121489601,346533527875668624,357090585368592720,350628137865529152,682465003356049974,79501606250102977,393650861691571390,353632732449624720,353632732577445937,14576943724314481,354233894808015408,25250216919385974,14279083781018164,14277526547918114,15403112415917675,378738155483592250,25286211757771966,350634019758986160,393270433166670480,681826313734244209,3946286528032801,357200954557212730,350667272187721786,378742069280051860,347095144316302896,357201036179329584,422050565938549393,347095144272950832,422050953201246768,681827124979201685,79502022175123489,422764796119647888,14322906244993968,349986679404931691,3]
def TR_item_e_3_2_g0 : List ℕ := [tc_e_3_2_g0_0,tc_e_3_2_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_e_3_2_g0_chk : chkJobsTN 507375 168035 ones_lit_3_2 339340 RL_lit_3_2 false JL_3_2_g0 (decR (unp9 TR_item_e_3_2_g0)) = true := by decide +kernel
theorem item_e_3_2_g0 : JL_3_2_g0.all (sJ 507375 168035 ones_lit_3_2 339340 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g0_chk

def TR_item_e_3_2_g1 : List ℕ := [678266654644948489,354684760235882700,350287634659719217,15403125195574462,354684763080783508,349987058427603604,357877261162985520,357200962415022960,386360247909335230,349951842565706016,349912431566590512,349914677837091696,682466270970958705,21684360281877708,346427447249392180,349886486069835888,350177264632023700,678266654230006320,357426017604680737,357577460758909494,349951456238178864,346530404923034161,93638289222549841,21680446238125346,349886486112293425,227799927102480,14316252713995486,14315469957103120,681827055630603074,678144168178956492,679310073623504076,357426123590366412,357201785983366806,14279173430104896,354684763419637259,346492836147866257,93669114641315761,357090190127059787,393271213165300369,14279867767277758,379071206832752464,683634484689827478,115571448859834577,385981086989357616,357164567999861616,350287670085470065,681827088371927230,678144205075573249,349915827468691969,349875527462258554,357576413085955729,357200575194272406,678270567924288145,349911913769092609,379223070536614078,14277632711806654,79501973171360267,79501981406054590,14315510725268593,386733631104460802,357201745639096510,530639737378062526,357205650848706046,350062982676854838,115311584650512192,378813300231403114,79501606334688766,14277898007401393,682127247486528107,678144963117377487,379038065869265871,357125817717315505,357501574070604720,357133241730157493,131050964526046224,350664144043046544,357171612862772785,379067770190790576,678144213310689844,14576951911966753,357200987175572986,357126592279136137,14277905695328116,385984523660981771,422054011069581120,378768284581022352,129741749001529393,357125842427762128,115311584768705424,115571460355683858,350287637424109680,393165164326704144,346493981535423025,418444706525981334,357126589650553488,357576413085964944,678144172117381686,3946277601516481,350362831177083070,418447055224498366,14277930283510321,422802319057169003,357433824745650289,349916619229604406,393240309074523697,21790806892038000,530335244175276145,393270441319951870,14576911024342848,378845776908569137,347030953251337873,357201734398364401,349915049680882321,357546667951969296,378845780859907582,357126600856651584,347632115394816052,14316252800251537,350287686392923979,393273250404438576,357577146921384049,422764779640509552,357584114155452433,418633739263462321,422015647481123382,678144955682106865,682056395983798481,393278293359378641,390378518171928436,393499007105398417,3720069475914720,93676151222453758,393503727607239170,349882572290180977,379219197312681840,828141477051840,678370389289358834,350363573166588961,678144954875217553,79501985398408225,681827052415339152,115280669661521871,393241091811079794,115280669624813425,357201785955630930,349987136781077184,357201473293776433,14286128560008534,423934236255647339,347095139527637040,422053998787215408,357201769598940816,350634019758995094,393277893912672817,418451384429199648,350212125752824368,353714954461705878,357133686054349878,357126596519238193,14280254103260350,423929490358381163,349990197702686256,14576960032524096,3720851937409585,357128634861615034,346531187075287062,357090218539893648,385988828827585726,378767492976798910,418443923767721618,393909163607951281,25587182646268561,21684356124042531,349882572280462896,26038046793060963,347095145590369393,3723273083317584,23006805191396542,346418841075513219,116773376787141123,115272438640510512,353747435002975216,423929539240432182,349951842481623600,3645331692092976,21905921166598810,350024630761198225,350663361157878097,349987066708677173,346418842818903702,349876322661487200,115310793899570746,14316252798938418,678144954874756619,357126592226918593,14286128557782672,14277947015591531,3645706763958731,14323338813358270,422055577127932418,393650886153190906,378807026197768800,681826313734244209,393278342282210497,79502177095940209,678147311303152278,350666500343667745,357397047062005297,357128634861697684,357203714254908049,357551380806170161,357165334915905174,357391172557817664,350363259285262993,357208386468231217,378731905820398224,349873962282814654,263410355566128,379219156582557178,389596249642554294,378843505885555345,350262209874406518,115571061076981296,4399502520734357,14316252714123454,357089512943047499,357426123589910161,678144212886016662,93676200230054401,350363597499057986,375283030154835601,15403190425745328,357125809899567024,347095143899813808,357878047952983056,683632877982700182,422050872002790433,347481821738193552,79501582128674928,364340496179833443,264193537740286,357133645500779710,349916615196461620,357126600475104821,3645747536661694,418447062868981402,379218842444625795,423930281275161072,357427172071494769,357205387252142644,4630280304]
set_option maxHeartbeats 0 in
theorem item_e_3_2_g1_chk : chkJobsTN 507375 168035 ones_lit_3_2 339340 RL_lit_3_2 false JL_3_2_g1 (decR (unp9 TR_item_e_3_2_g1)) = true := by decide +kernel
theorem item_e_3_2_g1 : JL_3_2_g1.all (sJ 507375 168035 ones_lit_3_2 339340 RL_lit_3_2) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_e_3_2_g1_chk

set_option maxHeartbeats 0 in
theorem item_r0 : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (5248000, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(5248000, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5248000 3 0 1052672 4195328 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (5280, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(5280, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5280 3 0 4128 1152 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (6336, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(6336, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6336 3 0 4160 2176 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (196800, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(196800, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 196800 3 0 131136 65664 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (196614, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(196614, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 196614 3 0 131074 65540 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (5125, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(5125, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 5125 3 0 4097 1028 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (6150, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(6150, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6150 3 0 4098 2052 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (642067, 4) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(642067, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 642067 4 0 32771 609296 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rok_0_10 : rok (27059200, 4) = true := by decide +kernel
  have rfe_0_10 : RF mm TT true [(27059200, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 27059200 4 0 9469952 17589248 ones_lit_0_10 RL_lit_0_10 bz_lit_0_10
      (fun _ he => by simp at he) rok_0_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_10
  have rok_0_11 : rok (642656, 4) = true := by decide +kernel
  have rfe_0_11 : RF mm TT true [(642656, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 642656 4 0 32864 609792 ones_lit_0_11 RL_lit_0_11 bz_lit_0_11
      (fun _ he => by simp at he) rok_0_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_11
  have rok_0_12 : rok (371723, 4) = true := by decide +kernel
  have rfe_0_12 : RF mm TT true [(371723, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 371723 4 0 32771 338952 ones_lit_0_12 RL_lit_0_12 bz_lit_0_12
      (fun _ he => by simp at he) rok_0_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_12
  have rok_0_13 : rok (372064, 4) = true := by decide +kernel
  have rfe_0_13 : RF mm TT true [(372064, 4)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 372064 4 0 32864 339200 ones_lit_0_13 RL_lit_0_13 bz_lit_0_13
      (fun _ he => by simp at he) rok_0_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_13
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rf_append rfe_0_9 (rf_append rfe_0_10 (rf_append rfe_0_11 (rf_append rfe_0_12 (rfe_0_13)))))))))))))
  have rok_1_0 : rok (710304, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(710304, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5280] 710304 5 0 167968 542336 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (709653, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(709653, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5125] 709653 5 0 167937 541716 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (22729728, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(22729728, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5248000] 22729728 5 0 1216512 21513216 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (236551, 6) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(236551, 6)] base.toFinset :=
    rf_entry_lit (RL0) [196614, 5125, 6150] 236551 6 0 167939 68612 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (14070784, 6) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(14070784, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 12976128, 12595200] 14070784 6 0 9605120 4465664 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (439309, 5) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(439309, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5125] 439309 5 0 167937 271372 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (236768, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(236768, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5280, 6336, 196800] 236768 6 0 168032 68736 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 5280, 12595200] 13645216 6 0 9441312 4203904 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (7347424, 6) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(7347424, 6)] base.toFinset :=
    rf_entry_lit (RL0) [5248000, 5280, 6336] 7347424 6 0 1052768 6294656 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (439712, 5) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(439712, 5)] base.toFinset :=
    rf_entry_lit (RL0) [5280] 439712 5 0 167968 271744 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (229607, 5) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(229607, 5)] base.toFinset :=
    rf_entry_lit (RL0) [196800, 196614] 229607 5 0 163939 65668 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (7399, 4) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(7399, 4)] base.toFinset :=
    rf_entry_lit (RL0) [5280] 7399 4 0 4195 3204 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rfe_1_11)))))))))))
  have rok_2_0 : rok (31388672, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(31388672, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [22729728, 14070784, 27059200] 31388672 7 0 9605120 21783552 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (777952, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(777952, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [710304, 236768, 642656] 777952 7 0 168032 609920 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (15744480, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(15744480, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [13645216, 7347424] 15744480 7 0 9441376 6303104 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (777239, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(777239, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [709653, 236551, 642067] 777239 7 0 167939 609300 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (507360, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(507360, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236768, 439712, 372064] 507360 7 0 168032 339328 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (506895, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(506895, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 439309, 371723] 506895 7 0 167939 338956 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rok_2_6 : rok (236775, 7) = true := by decide +kernel
  have rfe_2_6 : RF mm TT true [(236775, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 236768, 229607, 7399] 236775 7 0 168035 68740 ones_lit_2_6 RL_lit_2_6 bz_lit_2_6
      (rf_append (rf0) rf1) rok_2_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_6
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rf_append rfe_2_5 (rfe_2_6))))))
  have rok_3_0 : rok (16236000, 8) = true := by decide +kernel
  have rfe_3_0 : RF mm TT true [(16236000, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [15744480, 507360] 16236000 8 0 9605216 6630784 ones_lit_3_0 RL_lit_3_0 bz_lit_3_0
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_3_0
  have chk_e_3_1 : JL_3_1.all (sJ 777975 168035 ones_lit_3_1 609940 RL_lit_3_1) = true := by
    rw [JL_3_1_eq, JL_3_1_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_1_g0, item_e_3_1_g1⟩
  have rok_3_1 : rok (777975, 8) = true := by decide +kernel
  have rfe_3_1 : RF mm TT true [(777975, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [236775, 777952, 777239] 777975 8 0 168035 609940 ones_lit_3_1 RL_lit_3_1 bz_lit_3_1
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_1
  have chk_e_3_2 : JL_3_2.all (sJ 507375 168035 ones_lit_3_2 339340 RL_lit_3_2) = true := by
    rw [JL_3_2_eq, JL_3_2_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_e_3_2_g0, item_e_3_2_g1⟩
  have rok_3_2 : rok (507375, 8) = true := by decide +kernel
  have rfe_3_2 : RF mm TT true [(507375, 8)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1 ++ RL2) [236775, 507360, 506895] 507375 8 0 168035 339340 ones_lit_3_2 RL_lit_3_2 bz_lit_3_2
      (rf_append (rf_append (rf0) rf1) rf2) rok_3_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      chk_e_3_2
  have rf3 : RF mm TT true RL3 base.toFinset := rf_append rfe_3_0 (rf_append rfe_3_1 (rfe_3_2))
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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9605219 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123594__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123594__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123594__k10

theorem PEqualNP.Outside.V_meta_123594__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9605219 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9605219 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123594__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123594__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
