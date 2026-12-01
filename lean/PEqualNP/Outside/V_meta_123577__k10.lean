import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123577__k10

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩], 19⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123577__k10.Sup.C0, PEqualNP.Outside.V_meta_123577__k10.Sup.m0, PEqualNP.Outside.V_meta_123577__k10.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123577__k10.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 8590435
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(101376, 3), (10485770, 3), (9437472, 3), (9446400, 3), (12595200, 3), (10813440, 3), (12976128, 3), (9437193, 3), (163845, 3), (6150, 3)]
def RL1 : List (ℕ × ℕ) := [(709653, 5), (743446, 5), (236551, 6), (642067, 5), (473102, 5), (7347207, 5), (11545611, 6), (371723, 5), (7569415, 5), (11894795, 6), (15138830, 6), (15153152, 6), (7576576, 5), (439309, 5), (13645216, 6)]
def RL2 : List (ℕ × ℕ) := [(777239, 7), (506895, 7), (15153166, 7), (7576583, 7), (29197179, 7), (28340091, 7)]
def RR : List (ℕ × ℕ) := RL0 ++ RL1 ++ RL2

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

def ones_lit_0_0 : List ℕ := [10, 16]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [3072, 98304, 33792, 67584, 0, 101376]
def EJ_0_0 := exN 101376 66560 ones_lit_0_0 34816 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 34816 101376 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 101376 66560 ones_lit_0_0 34816 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [1, 23]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [10, 10485760, 2097154, 8388616, 0, 10485770]
def EJ_0_1 := exN 10485770 8388610 ones_lit_0_1 2097160 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 2097160 10485770 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 10485770 8388610 ones_lit_0_1 2097160 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [5, 23]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [288, 9437184, 1048608, 8388864, 0, 9437472]
def EJ_0_2 := exN 9437472 8388640 ones_lit_0_2 1048832 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 1048832 9437472 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 9437472 8388640 ones_lit_0_2 1048832 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [10, 23]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [9216, 9437184, 1049600, 8396800, 0, 9446400]
def EJ_0_3 := exN 9446400 8389632 ones_lit_0_3 1056768 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 1056768 9446400 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 9446400 8389632 ones_lit_0_3 1056768 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [12, 23]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [12288, 12582912, 4198400, 8396800, 0, 12595200]
def EJ_0_4 := exN 12595200 8392704 ones_lit_0_4 4202496 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 4202496 12595200 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 12595200 8392704 ones_lit_0_4 4202496 RL_lit_0_4 j))
def ones_lit_0_5 : List ℕ := [16, 23]
def RL_lit_0_5 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_5 : List ℕ := [327680, 10485760, 2162688, 8650752, 0, 10813440]
def EJ_0_5 := exN 10813440 8454144 ones_lit_0_5 2359296 RL_lit_0_5 0
  ((jobs0N ones_lit_0_5 2359296 10813440 RL_lit_0_5 bz_lit_0_5 3).filter
    fun j => !(skipJ 10813440 8454144 ones_lit_0_5 2359296 RL_lit_0_5 j))
def ones_lit_0_6 : List ℕ := [17, 23]
def RL_lit_0_6 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_6 : List ℕ := [393216, 12582912, 4325376, 8650752, 0, 12976128]
def EJ_0_6 := exN 12976128 8519680 ones_lit_0_6 4456448 RL_lit_0_6 0
  ((jobs0N ones_lit_0_6 4456448 12976128 RL_lit_0_6 bz_lit_0_6 3).filter
    fun j => !(skipJ 12976128 8519680 ones_lit_0_6 4456448 RL_lit_0_6 j))
def ones_lit_0_7 : List ℕ := [0, 23]
def RL_lit_0_7 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_7 : List ℕ := [9, 9437184, 1048577, 8388616, 0, 9437193]
def EJ_0_7 := exN 9437193 8388609 ones_lit_0_7 1048584 RL_lit_0_7 0
  ((jobs0N ones_lit_0_7 1048584 9437193 RL_lit_0_7 bz_lit_0_7 3).filter
    fun j => !(skipJ 9437193 8388609 ones_lit_0_7 1048584 RL_lit_0_7 j))
def ones_lit_0_8 : List ℕ := [0, 17]
def RL_lit_0_8 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_8 : List ℕ := [5, 163840, 32769, 131076, 0, 163845]
def EJ_0_8 := exN 163845 131073 ones_lit_0_8 32772 RL_lit_0_8 0
  ((jobs0N ones_lit_0_8 32772 163845 RL_lit_0_8 bz_lit_0_8 3).filter
    fun j => !(skipJ 163845 131073 ones_lit_0_8 32772 RL_lit_0_8 j))
def ones_lit_0_9 : List ℕ := [1, 12]
def RL_lit_0_9 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_9 : List ℕ := [6, 6144, 2050, 4100, 0, 6150]
def EJ_0_9 := exN 6150 4098 ones_lit_0_9 2052 RL_lit_0_9 0
  ((jobs0N ones_lit_0_9 2052 6150 RL_lit_0_9 bz_lit_0_9 3).filter
    fun j => !(skipJ 6150 4098 ones_lit_0_9 2052 RL_lit_0_9 j))
def ones_lit_1_0 : List ℕ := [0, 10, 12, 17]
def RL_lit_1_0 : List (ℕ × ℕ) := [(163845, 3)]
def bz_lit_1_0 : List ℕ := [21, 21504, 688128, 33793, 135172, 540688, 0, 709653]
def EJ_1_0 := exN 709653 136193 ones_lit_1_0 573460 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 573460 709653 RL_lit_1_0 bz_lit_1_0 5).filter
    fun j => !(skipJ 709653 136193 ones_lit_1_0 573460 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [1, 12, 16, 17]
def RL_lit_1_1 : List (ℕ × ℕ) := [(6150, 3)]
def bz_lit_1_1 : List ℕ := [22, 22528, 720896, 67586, 135172, 540688, 0, 743446]
def EJ_1_1 := exN 743446 200706 ones_lit_1_1 542740 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 542740 743446 RL_lit_1_1 bz_lit_1_1 5).filter
    fun j => !(skipJ 743446 200706 ones_lit_1_1 542740 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [0, 1, 10, 12, 16, 17]
def RL_lit_1_2 : List (ℕ × ℕ) := [(101376, 3), (163845, 3), (6150, 3)]
def bz_lit_1_2 : List ℕ := [7, 7168, 229376, 33793, 67586, 135172, 0, 236551]
def EJ_1_2 := exN 236551 201731 ones_lit_1_2 34820 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 34820 236551 RL_lit_1_2 bz_lit_1_2 6).filter
    fun j => !(skipJ 236551 201731 ones_lit_1_2 34820 RL_lit_1_2 j))
def ones_lit_1_3 : List ℕ := [0, 1, 10, 16]
def RL_lit_1_3 : List (ℕ × ℕ) := [(101376, 3)]
def bz_lit_1_3 : List ℕ := [19, 19456, 622592, 33793, 67586, 540688, 0, 642067]
def EJ_1_3 := exN 642067 66563 ones_lit_1_3 575504 RL_lit_1_3 0
  ((jobs0N ones_lit_1_3 575504 642067 RL_lit_1_3 bz_lit_1_3 5).filter
    fun j => !(skipJ 642067 66563 ones_lit_1_3 575504 RL_lit_1_3 j))
def ones_lit_1_4 : List ℕ := [1, 12, 16, 17]
def RL_lit_1_4 : List (ℕ × ℕ) := [(6150, 3)]
def bz_lit_1_4 : List ℕ := [14, 14336, 458752, 67586, 135172, 270344, 0, 473102]
def EJ_1_4 := exN 473102 200706 ones_lit_1_4 272396 RL_lit_1_4 0
  ((jobs0N ones_lit_1_4 272396 473102 RL_lit_1_4 bz_lit_1_4 5).filter
    fun j => !(skipJ 473102 200706 ones_lit_1_4 272396 RL_lit_1_4 j))
def ones_lit_1_5 : List ℕ := [0, 1, 10, 12]
def RL_lit_1_5 : List (ℕ × ℕ) := [(6150, 3)]
def bz_lit_1_5 : List ℕ := [7, 7168, 7340032, 1049601, 2099202, 4198404, 0, 7347207]
def EJ_1_5 := exN 7347207 5123 ones_lit_1_5 7342084 RL_lit_1_5 0
  ((jobs0N ones_lit_1_5 7342084 7347207 RL_lit_1_5 bz_lit_1_5 5).filter
    fun j => !(skipJ 7347207 5123 ones_lit_1_5 7342084 RL_lit_1_5 j))
def ones_lit_1_6 : List ℕ := [0, 1, 10, 23]
def RL_lit_1_6 : List (ℕ × ℕ) := [(10485770, 3), (9446400, 3), (9437193, 3)]
def bz_lit_1_6 : List ℕ := [11, 11264, 11534336, 1049601, 2099202, 8396808, 0, 11545611]
def EJ_1_6 := exN 11545611 8389635 ones_lit_1_6 3155976 RL_lit_1_6 0
  ((jobs0N ones_lit_1_6 3155976 11545611 RL_lit_1_6 bz_lit_1_6 6).filter
    fun j => !(skipJ 11545611 8389635 ones_lit_1_6 3155976 RL_lit_1_6 j))
def ones_lit_1_7 : List ℕ := [0, 1, 10, 16]
def RL_lit_1_7 : List (ℕ × ℕ) := [(101376, 3)]
def bz_lit_1_7 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_7 := exN 371723 66563 ones_lit_1_7 305160 RL_lit_1_7 0
  ((jobs0N ones_lit_1_7 305160 371723 RL_lit_1_7 bz_lit_1_7 5).filter
    fun j => !(skipJ 371723 66563 ones_lit_1_7 305160 RL_lit_1_7 j))
def ones_lit_1_8 : List ℕ := [0, 1, 16, 17]
def RL_lit_1_8 : List (ℕ × ℕ) := [(163845, 3)]
def bz_lit_1_8 : List ℕ := [7, 229376, 7340032, 1081345, 2162690, 4325380, 0, 7569415]
def EJ_1_8 := exN 7569415 196611 ones_lit_1_8 7372804 RL_lit_1_8 0
  ((jobs0N ones_lit_1_8 7372804 7569415 RL_lit_1_8 bz_lit_1_8 5).filter
    fun j => !(skipJ 7569415 196611 ones_lit_1_8 7372804 RL_lit_1_8 j))
def ones_lit_1_9 : List ℕ := [0, 1, 16, 23]
def RL_lit_1_9 : List (ℕ × ℕ) := [(10485770, 3), (10813440, 3), (9437193, 3)]
def bz_lit_1_9 : List ℕ := [11, 360448, 11534336, 1081345, 2162690, 8650760, 0, 11894795]
def EJ_1_9 := exN 11894795 8454147 ones_lit_1_9 3440648 RL_lit_1_9 0
  ((jobs0N ones_lit_1_9 3440648 11894795 RL_lit_1_9 bz_lit_1_9 6).filter
    fun j => !(skipJ 11894795 8454147 ones_lit_1_9 3440648 RL_lit_1_9 j))
def ones_lit_1_10 : List ℕ := [1, 16, 17, 23]
def RL_lit_1_10 : List (ℕ × ℕ) := [(10485770, 3), (10813440, 3), (12976128, 3)]
def bz_lit_1_10 : List ℕ := [14, 458752, 14680064, 2162690, 4325380, 8650760, 0, 15138830]
def EJ_1_10 := exN 15138830 8585218 ones_lit_1_10 6553612 RL_lit_1_10 0
  ((jobs0N ones_lit_1_10 6553612 15138830 RL_lit_1_10 bz_lit_1_10 6).filter
    fun j => !(skipJ 15138830 8585218 ones_lit_1_10 6553612 RL_lit_1_10 j))
def ones_lit_1_11 : List ℕ := [12, 16, 17, 23]
def RL_lit_1_11 : List (ℕ × ℕ) := [(12595200, 3), (10813440, 3), (12976128, 3)]
def bz_lit_1_11 : List ℕ := [14336, 458752, 14680064, 2164736, 4329472, 8658944, 0, 15153152]
def EJ_1_11 := exN 15153152 8589312 ones_lit_1_11 6563840 RL_lit_1_11 0
  ((jobs0N ones_lit_1_11 6563840 15153152 RL_lit_1_11 bz_lit_1_11 6).filter
    fun j => !(skipJ 15153152 8589312 ones_lit_1_11 6563840 RL_lit_1_11 j))
def ones_lit_1_12 : List ℕ := [10, 12, 16, 17]
def RL_lit_1_12 : List (ℕ × ℕ) := [(101376, 3)]
def bz_lit_1_12 : List ℕ := [7168, 229376, 7340032, 1082368, 2164736, 4329472, 0, 7576576]
def EJ_1_12 := exN 7576576 201728 ones_lit_1_12 7374848 RL_lit_1_12 0
  ((jobs0N ones_lit_1_12 7374848 7576576 RL_lit_1_12 bz_lit_1_12 5).filter
    fun j => !(skipJ 7576576 201728 ones_lit_1_12 7374848 RL_lit_1_12 j))
def ones_lit_1_13 : List ℕ := [0, 10, 12, 17]
def RL_lit_1_13 : List (ℕ × ℕ) := [(163845, 3)]
def bz_lit_1_13 : List ℕ := [13, 13312, 425984, 33793, 135172, 270344, 0, 439309]
def EJ_1_13 := exN 439309 136193 ones_lit_1_13 303116 RL_lit_1_13 0
  ((jobs0N ones_lit_1_13 303116 439309 RL_lit_1_13 bz_lit_1_13 5).filter
    fun j => !(skipJ 439309 136193 ones_lit_1_13 303116 RL_lit_1_13 j))
def ones_lit_1_14 : List ℕ := [5, 10, 12, 23]
def RL_lit_1_14 : List (ℕ × ℕ) := [(9437472, 3), (9446400, 3), (12595200, 3)]
def bz_lit_1_14 : List ℕ := [416, 13312, 13631488, 1049632, 4198528, 8397056, 0, 13645216]
def EJ_1_14 := exN 13645216 8393760 ones_lit_1_14 5251456 RL_lit_1_14 0
  ((jobs0N ones_lit_1_14 5251456 13645216 RL_lit_1_14 bz_lit_1_14 6).filter
    fun j => !(skipJ 13645216 8393760 ones_lit_1_14 5251456 RL_lit_1_14 j))
def ones_lit_2_0 : List ℕ := [0, 1, 10, 12, 16, 17]
def RL_lit_2_0 : List (ℕ × ℕ) := [(709653, 5), (743446, 5), (236551, 6), (642067, 5)]
def bz_lit_2_0 : List ℕ := [23, 23552, 753664, 33793, 67586, 135172, 540688, 0, 777239]
def EJ_2_0 := exN 777239 201731 ones_lit_2_0 575508 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 575508 777239 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 777239 201731 ones_lit_2_0 575508 RL_lit_2_0 j))
def ones_lit_2_1 : List ℕ := [0, 1, 10, 12, 16, 17]
def RL_lit_2_1 : List (ℕ × ℕ) := [(236551, 6), (473102, 5), (371723, 5), (439309, 5)]
def bz_lit_2_1 : List ℕ := [15, 15360, 491520, 33793, 67586, 135172, 270344, 0, 506895]
def EJ_2_1 := exN 506895 201731 ones_lit_2_1 305164 RL_lit_2_1 0
  ((jobs0N ones_lit_2_1 305164 506895 RL_lit_2_1 bz_lit_2_1 7).filter
    fun j => !(skipJ 506895 201731 ones_lit_2_1 305164 RL_lit_2_1 j))
def ones_lit_2_2 : List ℕ := [1, 12, 16, 17, 23]
def RL_lit_2_2 : List (ℕ × ℕ) := [(15138830, 6), (15153152, 6)]
def bz_lit_2_2 : List ℕ := [14, 14336, 458752, 14680064, 2164738, 4329476, 8658952, 0, 15153166]
def EJ_2_2 := exN 15153166 8589314 ones_lit_2_2 6563852 RL_lit_2_2 0
  ((jobs0N ones_lit_2_2 6563852 15153166 RL_lit_2_2 bz_lit_2_2 7).filter
    fun j => !(skipJ 15153166 8589314 ones_lit_2_2 6563852 RL_lit_2_2 j))
def ones_lit_2_3 : List ℕ := [0, 1, 10, 12, 16, 17]
def RL_lit_2_3 : List (ℕ × ℕ) := [(236551, 6), (7347207, 5), (7569415, 5), (7576576, 5)]
def bz_lit_2_3 : List ℕ := [7, 7168, 229376, 7340032, 1082369, 2164738, 4329476, 0, 7576583]
def EJ_2_3 := exN 7576583 201731 ones_lit_2_3 7374852 RL_lit_2_3 0
  ((jobs0N ones_lit_2_3 7374852 7576583 RL_lit_2_3 bz_lit_2_3 7).filter
    fun j => !(skipJ 7576583 201731 ones_lit_2_3 7374852 RL_lit_2_3 j))
def ones_lit_2_4 : List ℕ := [0, 1, 5, 6, 16, 23]
def RL_lit_2_4 : List (ℕ × ℕ) := [(10485770, 3), (9437472, 3), (11894795, 6)]
def bz_lit_2_4 : List ℕ := [27, 864, 884736, 28311552, 1081377, 2162754, 8651016, 17302032, 0, 29197179]
def EJ_2_4 := exN 29197179 8454243 ones_lit_2_4 20742936 RL_lit_2_4 0
  ((jobs0N ones_lit_2_4 20742936 29197179 RL_lit_2_4 bz_lit_2_4 7).filter
    fun j => !(skipJ 29197179 8454243 ones_lit_2_4 20742936 RL_lit_2_4 j))
def ones_lit_2_5 : List ℕ := [0, 1, 5, 6, 10, 23]
def RL_lit_2_5 : List (ℕ × ℕ) := [(10485770, 3), (9437472, 3), (11545611, 6)]
def bz_lit_2_5 : List ℕ := [27, 864, 27648, 28311552, 1049633, 2099266, 8397064, 16794128, 0, 28340091]
def EJ_2_5 := exN 28340091 8389731 ones_lit_2_5 19950360 RL_lit_2_5 0
  ((jobs0N ones_lit_2_5 19950360 28340091 RL_lit_2_5 bz_lit_2_5 7).filter
    fun j => !(skipJ 28340091 8389731 ones_lit_2_5 19950360 RL_lit_2_5 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 24963996
def ones_lit_r : List ℕ := [0, 1, 5, 6, 10, 12, 16, 17, 23]
def RR_lit_r : List (ℕ × ℕ) := [(101376, 3), (10485770, 3), (9437472, 3), (9446400, 3), (12595200, 3), (10813440, 3), (12976128, 3), (9437193, 3), (163845, 3), (6150, 3), (709653, 5), (743446, 5), (236551, 6), (642067, 5), (473102, 5), (7347207, 5), (11545611, 6), (371723, 5), (7569415, 5), (11894795, 6), (15138830, 6), (15153152, 6), (7576576, 5), (439309, 5), (13645216, 6), (777239, 7), (506895, 7), (15153166, 7), (7576583, 7), (29197179, 7), (28340091, 7)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (10)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex1 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g1
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 3, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 3, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 3, [31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 3, [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 1, [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 2, [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 3, [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0)), (9, 1, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(9, 2, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ (J0L_g3 ++ (J0L_g4 ++ (J0L_g5 ++ J0L_g6))))))
set_option maxHeartbeats 0 in
theorem J0L_eq : J0L = J0L_lit := eq_of_jobsEq (by decide +kernel)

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
theorem item_e_0_0 : EJ_0_0.all (sJ 101376 66560 ones_lit_0_0 34816 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 10485770 8388610 ones_lit_0_1 2097160 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 9437472 8388640 ones_lit_0_2 1048832 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 9446400 8389632 ones_lit_0_3 1056768 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 12595200 8392704 ones_lit_0_4 4202496 RL_lit_0_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_5 : EJ_0_5.all (sJ 10813440 8454144 ones_lit_0_5 2359296 RL_lit_0_5) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_6 : EJ_0_6.all (sJ 12976128 8519680 ones_lit_0_6 4456448 RL_lit_0_6) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_7 : EJ_0_7.all (sJ 9437193 8388609 ones_lit_0_7 1048584 RL_lit_0_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_8 : EJ_0_8.all (sJ 163845 131073 ones_lit_0_8 32772 RL_lit_0_8) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_9 : EJ_0_9.all (sJ 6150 4098 ones_lit_0_9 2052 RL_lit_0_9) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_0 : EJ_1_0.all (sJ 709653 136193 ones_lit_1_0 573460 RL_lit_1_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_1 : EJ_1_1.all (sJ 743446 200706 ones_lit_1_1 542740 RL_lit_1_1) = true := by decide +kernel

def TR_item_e_1_2 : List ℕ := [382489139186389824,353631986382717217,18186610964908273,93631941928770194,12701044288890155,7291401340225730,18111845621081281,14654033087657666,8355140341540035,25286232187128002,21869873624107155,7291417521618435,375349605475092289,346344499343508820,21832696664368274,114674274105168,3909891637758242,151871575689410,14691189833400914,14580454022627522,349911921790568642,353633148502502641,21904718705519810,14579663197400400,79501594143817922,21869869632178370,18186594742822224,346492452627182953,357126009364643330,526766659475107153,3609695913279266,7402560804145442,21867920765807618,353632760943888578,151867708959987,7214703095531714,10821634683872545,14278297158268464,11010679013265602,21793526203788385,7440112876889282,14580445826446896,21681620463274081,7214694942689569,360695580491036161,7291784269458770,7289848012755457,371553601303609441,10896783508546849,360922979952553249,7289831537197347,7374345010624513,346494809223217249,526727117936310051,10823192088196995,357200956298732880,27128048992782627,678143805158089874,21794333378071984,371780996434362096,25251012248399139,21728711929448643,14655386862932257,7364976409774275,360922992053087380,7290614462644464,21642486690452355,7291413358912707,7291013740471442,11047468628031123,7289048778564291,353556821380211810,11010271155692737,14579663026176097,346267788951181826,7289843892539954,14504110550433985,7290626609208002,7372779493275649,14579667146391649,353632757081135714,526727900692325474,346419244434175682,360883042868190145,346382866450990226,7289052855395522,353593619063359586,360959369905972369,21908253431093954,382451550496072801,21679663353808992,7366549868946722,7480445457245378,367984621112726305,360771516234851522,14579671996058402,678333232883819714,386360659246852138,21680845773382848,263805855114530,4020252248319265,7365767109396769,7289048778983523,386244794745833812,7289052984124560,375275235318819937,3983462846318785,21717615002527009,25248647496821954,7364976282805442,116260087749648,14503735563512930,7214703095522403,7289839858581602,75956131243298,25512824259800305,25551570853993345,21794341533548641,7440895719622659,367910267361380450,357353221121436961,14579259715321634,21792784170839042,7366538063038755,836751941351570,80177896793613505,7253050071730366,678257367631350049,7290606224849962,835186340883555,15403116125141090,21718405958280242,22481570342053057,1935169]
set_option maxHeartbeats 0 in
theorem item_e_1_2_chk : chkJobsTN 236551 201731 ones_lit_1_2 34820 RL_lit_1_2 false EJ_1_2 (decR (unp9 TR_item_e_1_2)) = true := by decide +kernel
theorem item_e_1_2 : EJ_1_2.all (sJ 236551 201731 ones_lit_1_2 34820 RL_lit_1_2) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_2_chk

set_option maxHeartbeats 0 in
theorem item_e_1_3 : EJ_1_3.all (sJ 642067 66563 ones_lit_1_3 575504 RL_lit_1_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_4 : EJ_1_4.all (sJ 473102 200706 ones_lit_1_4 272396 RL_lit_1_4) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_5 : EJ_1_5.all (sJ 7347207 5123 ones_lit_1_5 7342084 RL_lit_1_5) = true := by decide +kernel

def TR_item_e_1_6 : List ℕ := [7289831662405824,14616452686980336,7290231067634785,353632765278191713,10971924177724706,14579271605274723,10898728213137410,7327412231616195,7290622362912914,7289060922869953,349874337272325313,371742649328968898,678350408539825346,346379724992528279,354992382731239154,14579658908633234,7364601340545218,8735560669380098,7365359507530992,14617630773135553,7440903873340467,10896779429918209,7297667020670787,21756385974297697,3835130200943811,172983609120550081,364302532462362740,346343325035848995,14428982280402531,10971924220201154,368060952311866514,14277901798268736,14578093435521123,14579263578488929,14579650668635233,7404118334092802,367985032833024240,367984621027362913,172984783300572961,364527976898617155,18036321468397345,11011066186088593,346419831200827539,7289048777200321,7290223043494082,145102946882144498,367909488509690978,14578872072643731,351430488466606274,7290610430492208,371517618610971842,346342941896057952,357164955767771234,79203740037691441,21790435979312756,678333191987349698,360809080539494689,21790435978842866,371592736527366241,145103106514176194,678314055276394225,14617227289273633,7346581519426801,151863295426754,14616044871008353,7440879285204816,7365375814989554,18224586871409473,681790274253932352,10971924137469239,7364976453531840,10861164077893874,490545704706356737,14317842861937220,7289831536772931,112725361290339,364354965046149456,21717639504870980,21790435979280483,678107378467316833,351414421547563297,351430092842319363,350025022437834384,364304097934820496,7440125022991872,7327791126614064,681789475246178640,7327403868636193,346342941896057952,357353593643501666,14503348261454017,371531483853405744,353669703440597138,18034747799086225,7289823381267553,678258452354808001,18111466091015063,14579666976983331,14504510296742402,368173281963460946,678941390584784066,346454888406516778,678107007559895235,14578488889067831,14615669969022147,80177880610916546,18300486688192848,357090581251487234,367910267276450643,79204929030015219,371628762071436107,79204933150212339,7215865212630539,7404506409351314,364310437253483329,349876310433578832,18074285265424898,227024432997218,367947444065426160,371524333075978992,7289057016751392,115485609742848,371553596975043408,371779059710965587,371781383566156371,360921031212229825,79204522872453123,7291414205185547,80177971022521633,678108952307395779,14279084843121898,678182144278279691,371553597873470506,351828492180558675,346304967910841235,79202972177579568,10898365286891723,681714330363104064,21755203602039850,346418861247940800,346457604447406370,14580054576285890,80177896876787904,3870045135774864,11048243273676386,353631974194165443,360809863127894113,151088561759330,18261759619703906,353631603116422754,173021984511344736,357350864734568643,14671995830028290,14504522441932994,14671999991821824,14277518563613427,7327416267777219,7216260456070850,21763031261783233,113512407377041,14503808944396801,681790653400914433,21718809397012513,79501582042408081,152653909699681,440274732798256292,678107003406501697,678333204174588970,14503735562610730,678190048850341054,77688540778474,8042037395706910,14503809708785762,14503727239992574,79204545643023170,7364976366864587,75952134983710,146079915956335870,26497946878]
set_option maxHeartbeats 0 in
theorem item_e_1_6_chk : chkJobsTN 11545611 8389635 ones_lit_1_6 3155976 RL_lit_1_6 false EJ_1_6 (decR (unp9 TR_item_e_1_6)) = true := by decide +kernel
theorem item_e_1_6 : EJ_1_6.all (sJ 11545611 8389635 ones_lit_1_6 3155976 RL_lit_1_6) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_6_chk

set_option maxHeartbeats 0 in
theorem item_e_1_7 : EJ_1_7.all (sJ 371723 66563 ones_lit_1_7 305160 RL_lit_1_7) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_8 : EJ_1_8.all (sJ 7569415 196611 ones_lit_1_8 7372804 RL_lit_1_8) = true := by decide +kernel

def TR_item_e_1_9 : List ℕ := [7289831661521088,21830348475933936,7289823381276769,346342933827717217,7289831536782434,21868312142933138,10897945454462979,7476914808529922,7290622363797650,14579666976103201,21867929086745186,18072315927152977,678350412701181218,18261747558109079,364318313743932147,146079852768921891,14468124203417187,146079828392661793,3797174558522881,3795617240022627,346342950049794145,454702051379487841,368021410643027103,353708700937546898,353593635455734563,10898728187682624,346342542450596353,151867328938081,21754416892594273,364527962670970563,7401774137158947,14579654956950625,360770733391260913,11047468458157153,122497818744628513,10897945454462991,172983234050864834,7365755049099459,14580038056928353,347407459706594498,21790831364858689,346380498004525250,7366549699086192,14279866495027298,122486729928975459,371554400085009231,21790435978838259,371628742966327393,109484360755347696,679246666294418256,3872722832189872,14277901829465186,366181942111635555,18223384187741329,353707877196550704,3870861018513650,75927676373089,346268200887341616,371779035250245171,371781383820411027,11086618535319519,10971924177729025,371527512989227392,346344515480449630,7289947043603038,455841330796707937,7479642357292225,349885825630921539,7215469504741201,349931507107806794,3758415901807104,7327791126127198,10859322564477264,346342562590417776,7440903788396641,371564959318792705,10972323796170338,678257284737761377,354621355752113584,367946275513153587,21718397845707459,21792780009460227,14504518193016003,346494413810396496,11047089521742338,25476426192453315,23443604040969555,25438870102996222,346454876175953139,368173673552466435,10822435698180195,14505284771629106,360921817791217153,16019121904238785,371741092093652259,14579671309544739,349928523078617282,14655590449528656,3869975193864482,18112257128623395,346455279717304131,678369383532532272,14580066808186864,360959390463278834,122488316042973938,678258079937616404,371555164243705840,21794345780074323,346532744394197138,21907433810783593,346304961922498754,367946653408708848,14692388216707779,364492340197669155,173020802431527938,264580541922819,14542098850700066,25326140561768688,679685793159619875,371781399873505249,7289831535013203,346379715332140323,681901185405616466,7289852133853153,21869494647897699,14315886053720401,678182144278279700,371553598714855393,526878577661612883,349874357571270192,678144583923531267,353709071717135329,346380108198230017,226608635395647,18037112295859491,25288975889727171,346418074456630274,364564909115389776,349875904421541891,21754404746929443,21719204854557985,172984004466794306,18035913781624340,360770717168741617,360770725278655777,75935958382369,10823196035874914,357163795600888656,21791997295027297,346418877552731329,14429777098931714,14654807922161808,18185832324675168,14580624912933986,14542482074089248,14542490230032720,112741753656146,8342616300964129,11083858753107457,7440126297882720,11986394580629232,7327420218579457,678296422682104656,19162706954176801,7440259726261442,14430148190069568,8354357668684802,90938350218339,87024559060222,7440626647693918,21717738623280382,678333212243361888,22782149461584304,122486738082711555,172983217701832527,172995146360414019,2875221]
set_option maxHeartbeats 0 in
theorem item_e_1_9_chk : chkJobsTN 11894795 8454147 ones_lit_1_9 3440648 RL_lit_1_9 false EJ_1_9 (decR (unp9 TR_item_e_1_9)) = true := by decide +kernel
theorem item_e_1_9 : EJ_1_9.all (sJ 11894795 8454147 ones_lit_1_9 3440648 RL_lit_1_9) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_9_chk

def TR_item_e_1_10 : List ℕ := [14579654958729408,14578089314872560,7365375815427169,14580454065988705,7289831620836866,360770733561111649,7289851836165217,7364197518280896,7326629517178561,14578093309004017,21829565718144097,15778848046261443,353708700937539262,7364984523674403,346418086518250178,10823365223060163,3758823333817682,346342933742340193,21906267828710401,21794333420077104,7328186711387233,160507789073273086,3647264040451587,360807535196107966,11047068925535331,3797549503423539,21680837492440318,350100171219576144,10971920270734896,7289831534114306,25250225369490674,21755990476966032,14653641749451555,349876442374668626,346494788667712658,21831905752418448,368174064806194512,3684449325544702,21754433115104353,7442098438136977,244204314015841,7289456675471043,357165346934596707,346419831200818514,7216635614630497,10823200367562430,346494401578022593,152767707040410915,371779051684821598,14655591931006654,353708700851718338,678108947976152067,371607354324469744,353707909941087934,21869487720844990,678270567076291875,18051315874163921,679697534695463761,3872722916240368,18149617631688195,25251395386397186,23233017691892930,678108169550928528,15779239424724976,14653234147595089,21719588207542369,151640539940791440,678108564751445281,21869495878072513,678182139989959971,679685794687532737,3872722745477089,681789104192351521,21869474260462288,14279862590696545,3796783096020501,347846587121857726,7291535411054451,131201312456692225,349911546721930942,21881357866469184,7329352691414206,349890399876925249,15778845924245330,10971928171423009,7291419514928976,21867129854295888,371516428207526448,349876442374673138,678333995212631090,678107382503915713,16230107825770193,150301898740560,14616049202675810,350137908447238801,360921399676876803,21718422391385330,227024392730208,678369235409160483,21869881949907952,153293736581655840,3871693292774544,346342933658732738,11048234994321506,7289835611858113,21719188674492001,360845095463110846,353594410016463361,10822435698180385,7214686788077617,11086618535313409,349911522555674112,371555945204203347,14576532035291326,371781383565625534,346418869402976354,14278678105208834,21793558856744450,14576532035733699,678108177617504354,129700625818761505,678333232839163394,371554379858884801,351828492094739283,346304967910841235,14277893675761200,25400510703747170,681715121266575168,7364976242540737,7289835611862530,18036321127773793,7452624982395070,364303694282660449,7289971504811614,131126167623499873,14576531953886305,371780600807835838,8579793369249793,364565155769173826,346418836913286145,14279083739901075,7254236651770370,131126023577433602,14560085927711233,346380106414634544,349888173891328752,7254207987632641,14579255424328850,10821650990441568,7327408197226078,14279075839190017,371517214832524802,14578093308119232,10972315599971427,353557237218522626,21718006384080578,7440895719622657,14579662729370114,189456220440914,7365768635561474,681865031784190563,14579259376453841,7364972418287954,678182523216030816,371516444643273409,371516807568623712,7327004378259314,678294074269408080,10858815677113655,681750744897955105,7290218796328247,10858432467142464,129700254639320400,7214695023200354,7365897399168193,678258988612062814,678107166552714433,7305494588836151,15781946335121086,14277526631960254,7365946321529954,76856862543454,7378258790054494,7440129266614561,678182922748625184,14278301317426369,21792767861597282,227930810960062,153293868822253822,26497863934]
set_option maxHeartbeats 0 in
theorem item_e_1_10_chk : chkJobsTN 15138830 8585218 ones_lit_1_10 6553612 RL_lit_1_10 false EJ_1_10 (decR (unp9 TR_item_e_1_10)) = true := by decide +kernel
theorem item_e_1_10 : EJ_1_10.all (sJ 15138830 8585218 ones_lit_1_10 6553612 RL_lit_1_10) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_10_chk

def TR_item_e_1_11 : List ℕ := [7289831662405824,14690814676135200,7440512409511009,7365767279708257,21717631394924739,360770725237515361,14579658822362305,10822433662854336,21754429166532193,14578101460961425,21830340322206817,80628765405235395,353707135252173406,14579663071302435,353631982308088514,18110840245129731,3758823333817680,353557237218527329,14428965802189921,353556841593784514,367985411938865664,7289996560471294,678107382714510433,353593627344038988,349875902890303298,346380913802580816,10822808836693824,14504893392278305,76327123603970,18110679212565601,10823583508674241,367984625189152034,25325370034145520,14654037119837281,7291397094833667,368022976158606481,678942956185307233,346530016847758380,678107782162179361,14653625483152631,349873954045830241,350136952555028304,11086618535313459,678942960389144064,347103750627736620,25249438706941488,122485967472347427,681976249550452245,681790661640024108,7440138198006828,122496220611509859,346454950914892907,93639071938332915,21682028231456267,371573194477741057,350137347880702537,357088715148169731,80328170107432272,371524349383432848,7326637460333664,114290876851345,347103749979345118,10934351814592371,679472887242456576,678106995242150609,21717624573574865,347103750627735841,129699847252440624,80328194456389458,346417299768955536,14579283759878978,349911608974545118,10933585353064275,349911527879522354,21754796126487649,3720843231515136,93667940419407550,346343325035871755,14503719341864451,347106880840541377,7289048777656467,14615744242600033,353632753087516894,357125431822202882,349875527716012129,346419268849350241,681940567910467778,7252267315702007,353632357547615329,7290626736158305,14438162960473921,14503723419161425,357201357912253537,10822517235449954,678181369378719793,7326629305722928,18036325504991377,679773462031190210,681978902614919249,14579663847636016,18186610965793058,129699855148285536,681977122424345110,681865031868697648,14579663847636016,122494687710829250,353744073075179723,129717201992730963,14468132442502774,21830737731900048,14615673961812528,346434654676912323,129699863431174801,354320780666992246,7365750887752755,346418090636262913,8877239831052385,93630372207151298,14579663084245835,93631146769622114,93647682288276306,7254236651770390,122524302387815618,7365767154057330,159681040017279169,678144963072259920,371532959678842956,7289930736130654,679472101824219696,3644911860076240,678258207465377374,7290243213707244,357125594455481566,8053778740723539,346380506072893538,346342941960192243,346418853009279219,357350856495906864,357125431822202929,93631937682456768,122485951205162507,347112364180787826,14429357223561267,353633144214606337,18075061459335409,357164564109778752,151088732946626,14429373574367377,122487895996867778,151875526049398,347863807667414210,14468113564416097,7366142351573137,7290222957246049,360808313962682883,75935871678241,7365751099213922,25250218033231970,346417308089469169,353707909948302145,80629156742547696,10972715216200994,353556054842752610,173021984510460096,357350856495906925,93631146855441409,346344107835663474,95582574084980883,349875902702536801,681752298269196385,8579791826299127,346454868063338594,3869962793856098,14503719171199582,80628757210894558,95056550163560546,95582553803412290,159681023762125635,122488304461756513,678182924202227819,151089506630711,131201173265135906,122487521703966721,8050647560472683,14503727239889089,15793687710028610,7290606224969950,8050648505333858,679477580540393473,995653490818103]
set_option maxHeartbeats 0 in
theorem item_e_1_11_chk : chkJobsTN 15153152 8589312 ones_lit_1_11 6563840 RL_lit_1_11 false EJ_1_11 (decR (unp9 TR_item_e_1_11)) = true := by decide +kernel
theorem item_e_1_11 : EJ_1_11.all (sJ 15153152 8589312 ones_lit_1_11 6563840 RL_lit_1_11) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_11_chk

set_option maxHeartbeats 0 in
theorem item_e_1_12 : EJ_1_12.all (sJ 7576576 201728 ones_lit_1_12 7374848 RL_lit_1_12) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_1_13 : EJ_1_13.all (sJ 439309 136193 ones_lit_1_13 303116 RL_lit_1_13) = true := by decide +kernel

def TR_item_e_1_14 : List ℕ := [14579654958729408,14578089314872560,7365375815427169,14580454065988705,7289831620836866,360770733561111649,7289851836165217,7364197518280896,7326629517178561,14578093309004017,21829565718144097,51472603256399043,353708700937584862,7364984523674403,346418086518250178,10823357069333187,3758823333817682,346342933742340193,21906267828710401,21794333420077104,7328186711387233,160507780919592190,3647264040451587,360807535196099134,11047068925535331,3797549503423539,21680837492431102,350100171219576144,10971920270734896,7289831534114306,25250225369490674,21755990476966032,14653641749451555,349876401181360466,346494788667712658,21831905752418448,368174064806194512,3684449325590782,21754433115104353,7442098438136977,619928477743201,7289456675471043,357165346934596707,346423744989766994,7216635614630497,10823200367608030,346494401578022593,145102942763707683,371779051684811806,14655632275013854,353708700851718338,678108947976152067,371606522644318090,353707909941133534,21869528064852190,678642377026397475,18050484194012844,679617693400914769,3872722916240266,18149617631688195,25251395386397186,23153176397343938,678108169550928528,51472994634862474,14653234147595089,21719588207542369,144727223142196368,678108564751445281,21869495456938661,678182139989959971,679613780549745893,3872722745476997,681789104192351521,21869474260461802,43135445750049889,3796783096020500,347774573405196862,7295408435745651,94756068575138305,349911546721884382,21877403304416064,7329352691405374,349889649733195585,51472601134382930,10971928171423009,7291419514928976,21867129854295888,371516428207526448,349876401181364978,678333995212631090,678107382503916197,52299586774961388,150301898740560,14616049202675810,350137900293511825,360921399591942147,21718422391385330,227024392730208,678369235409160483,21869881949907850,146079840791817504,3871685139047568,346342933658732738,11048234994321506,7289835611858113,21719188674492001,360845136571530814,353594410016463361,10822476466815265,7214686788077617,11086618535313409,349911522555674112,371555945204203347,50946631084146238,371781383565671998,346418869402976354,43134261260138498,21793599965117959,50946631084542147,678108177617504354,93631147289819909,678333232839163399,371554380287097509,351828492094739283,346304967910841235,43133476835114544,25400510703747175,681715121271035712,7364976242541221,7289835611862530,18040267531630177,7823652174757438,364303694282660449,7289930226522142,94605778909200481,50946589894321249,371780600807882302,8199372653475841,364565155773634370,346797691683499009,43138613303110803,7254236651770375,94605676141377026,14560085927711233,346380106414634544,349884211180018416,7254208415844865,14579255424328850,10821650990441568,7327408197271582,43134658998543361,371521161236381191,14578093308119232,10972315599971427,353557237218522626,21718006384080578,7440895719622657,14583609133226498,189456220440914,7365808979523074,681865031784190563,14579259376454316,7364972418287954,678182523216030816,371516444643272933,371516807568623712,7327004382682994,678294074269408080,10858815677114135,681750744897955105,7290218796328727,10858432462672704,93630775690128720,7214736131573863,7369770419481793,678262861632329758,678107166892453541,7304744445954839,15409353627271390,43133109791359198,7369860110478439,80729882810398,7750068740150302,7440170374988065,678182922748625184,43133925585153701,21792767861597287,227889617698366,146079932263826686,67266544894]
set_option maxHeartbeats 0 in
theorem item_e_1_14_chk : chkJobsTN 13645216 8393760 ones_lit_1_14 5251456 RL_lit_1_14 false EJ_1_14 (decR (unp9 TR_item_e_1_14)) = true := by decide +kernel
theorem item_e_1_14 : EJ_1_14.all (sJ 13645216 8393760 ones_lit_1_14 5251456 RL_lit_1_14) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_14_chk

def TR_item_e_2_0 : List ℕ := [3690841431794496,368247631637192734,350026217041540610,353593632482173537,353593627317029668,14766737977465636,353556829574185154,122486371422474385,10973114877708107,32538471002818804,14579664425406142,678146915889437426,18111083203399889,368212428007985858,18035542788360627,526918135423804516,32764300715364958,353557216875792627,353593631338205617,346418944056562660,368212798999475762,350026217044195010,79214395080614497,346418944056562191,368212798999475762,18036321478987680,357164168721486576,346418873736441220,28969482657309936,368221095161441668,360882667840656245,93633910925534354,14579663070090050,15403125195473138,32578391608505858,18035542833504772,375238437464024164,368212428262379665,79501700907358180,7327024846848194,368249217918750865,678146161670111472,18263704409230762,32578387488742082,122486352024605476,353557216875792587,679241969535357361,350063393578372129,368212799254717537,7403714725501732,353819841330078817,360846734362684852,29157377399640578,14286128561340196,187878348638411,10822499059535038,32465698908157633,7292191954033397,28969507160958049,530600627814175108,346454876260979583,32576043250202162,353593631424914212,32538850164380452,353557216875792627,678934345725776305,15779346145523916,7291017988098303,28932309562115905,129749181420405124,14280666083297090,79204235546612555,14589911973159759,7372885152107330,109559600540614753,79501594143957598,109033471797479614,29159416929882718,14589969041295231,15262978017125186,14617236562163906,93642235647215618,79501611232475243,80177902060540510,14578864016394050,14580054460532546,93639055638924096,122487520980736715,7300871435455307,8354357676739393,14576524659210337,29996828653271042,109484341142501631,678942956112896833,93631146769632298,678182140075751531,678406906984081456,15403140586322129,83844606533662,79203363426083422,14576523899222415,14429764964901698,360884307500531954,8049082138813250,14278375465371838,109033497122125922,14579769829397086,7290696676839454,679241969576027137,678409948171156528,7289856856111297,79501594143837406,79204253456222402,14317047661676747,79211264059247426,93631937429016975,360859152491956619,109559513657807295,79203470698874882,678445937604606351,29045134377457073,129702983587172740,93633577936561167,8050647909196619,158989354223806,15264543698979698,360997080597827614,29159301521258930,14581302899854558,360859152491956226,79211312973564159,79203355202423627,7365735782627435,109559513657807236,8049082258114562,14289381895414366,109559510697425282,7516448069816350,109484341147809889,678409947222755518,358215136647155921,93630392550310128,364380030576083339,357390002241418946,122523544856480449,346268955020839115,14592158528730674,18074395295635970,7328578088936594,360884340115918993,353820618908153857,18186611742558817,364313568284642112,32500136425314916,14586829899637732,360771124896225984,375198904245326257,46928305]
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 777239 201731 ones_lit_2_0 575508 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 777239 201731 ones_lit_2_0 575508 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def TR_item_e_2_1 : List ℕ := [3690841431794496,368172511350562846,350026216956633602,353819066725596772,353819061560462115,14691617690835747,353784636552167618,122486371336646065,32614802162288459,25326947947530484,14579664425406142,678146940608076530,18113431391825105,368136492602577602,18037891061729619,526842200019308931,25552753198895710,353784999392594163,353819065581628753,346418944056562659,368136871496557106,350026216959288002,79214395080605284,346418944056562191,368136871496557106,18036321478987680,357166517252313840,346418873735556387,21981021368389872,368145950413630755,360882667840656245,93633128422576562,14579663070090050,15403125195473138,25364520282530306,18037891106864643,375463896426123651,368136492517223857,79501700907358179,29194146459795650,368174064932278705,678146153519038704,18262921906245034,25364516414888642,122486352024605475,353784999392594123,679241969535348049,350063393578372129,368136871751771524,29045402095016739,353744721043449220,360846734362684756,21870685049541122,14286128560455459,187878348638411,32464186429050046,25251012206830276,29158530811845365,21981045869384068,530599844970556707,346454876260979583,25362171924226610,353819065668337443,25327302647911203,353784999392594163,678934345725766993,15779346145523916,29158139601045759,21943848015710020,129749173180858659,14279875086845762,79204235546612555,14589911973159759,29014572521622338,109559600540615044,79501594143957598,109033496516118718,21869593634443870,14589969041295231,15262978017125186,14617236562163906,93642235647215618,79501603078748555,80177902059655774,14581212289763138,14580054460532546,93639055638924096,122487520980736715,29167993048402763,29996045301058372,14576549120391556,22782932863432706,109484365603682559,678942956367700804,93633519761640490,678409947053734283,678331762236298288,15403132432595153,309278849966110,79205711699452510,14576548360403247,14429764964901698,360884307500531954,29690769763132226,14280723738740926,109033488968399234,14579769829397086,29157818289786910,679241969833512964,678334012511829040,29159318588700865,79501594143837406,79204253456222402,14317047661676747,79211264059247426,93631937428122927,360859152491956523,109559505503186271,79205818972243970,678370792856795439,21831238587609521,129702200829373731,93632795178799119,29692335193776971,158989354223806,15264543614045042,360921935850016798,21869502687000914,14580520142064862,360859152491956226,79211312973564159,79205728191777611,29007423152142731,109559505503186211,29690769627629570,14289381898068574,109559502543698210,29082990946324510,109484365608991108,678334011481147582,358215136647146705,93630384399237360,364379247818293547,357390002241446594,122523536702753476,346268955020839115,14592158528730674,18074395295635970,29195699956715954,360884340115919281,353745498621523972,18186611742558820,364313568284642112,25286232396814947,14586829899628515,360998907413027520,375426686762118481,46918993]
set_option maxHeartbeats 0 in
theorem item_e_2_1_chk : chkJobsTN 506895 201731 ones_lit_2_1 305164 RL_lit_2_1 false EJ_2_1 (decR (unp9 TR_item_e_2_1)) = true := by decide +kernel
theorem item_e_2_1 : EJ_2_1.all (sJ 506895 201731 ones_lit_2_1 305164 RL_lit_2_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_1_chk

set_option maxHeartbeats 0 in
theorem item_e_2_2 : EJ_2_2.all (sJ 15153166 8589314 ones_lit_2_2 6563852 RL_lit_2_2) = true := by decide +kernel

def TR_item_e_2_3 : List ℕ := [14765967789134208,29159684942893444,21794733082764721,368136496509585699,29996828999202819,682090865602283761,14579667189329964,375281586731506658,681866181673455838,682015720812006833,14277910716169260,360735513454264706,375312036998423230,353781596526420670,360959390251794864,678146928460651299,364604289877316652,360957829669926962,346495963062735746,32466053807640772,679246666040927620,25438874032992688,682015729006430450,25401301613973697,21906288213028130,14579663113355043,682015313122099444,122525105363186881,14319008972753103,80328173972834114,681863865843285508,682015704630203824,349952222875172272,25401681017971204,14277926293752051,79243288154947970,25251782771151371,21980654447579378,353819078025431472,80177880780804484,364529919693819934,375314377116179139,14692388472373682,360959361923902755,375312024977417042,360922597413899234,18336900460534563,364493533856090356,360957829669926961,80177896874120066,80178304606502404,346605549149851678,18187785229008388,25252174028856194,360733268372115698,14277926291996164,29159309884714379,14576548518485426,21644851365070660,15403133182851363,678334011395448862,21869593124761642,122497826909119296,14286128559114063,678268324630186178,129701914093505584,21867137922189506,79214395094000451,365440796571636107,29683725883324419,678265242521472190,79204912691596336,15569036479171403,14579793190444226,678942956958529538,678258079866391594,22481571459447850,109033488968399139,79501668461678980,455312186531334334,109484846079206210,15264543702518595,80628766142183618,681912879209091460,29690770702548010,678934346624612740,21802136663789761,79205035704405214,15403231533662507,15563556996728643,152001610206910,678296039669424963,678107787594909905,678295648123141162,14280724248358954,29695466131900226,14576549118626546,21794448376940734,109033488963090723,14279875073436963,29157833504609090,15255933355348804,80628766476613826,360846632442415298,80178003637080094,129711722729785538,93631937428122914,129702998709162827,678258042950901122,79204930300497322,29007422131341135,678258205855009023,679246666294422737,109559885422935466,93632027119092050,80628766128912779,122525077000872770,678370793629169867,15778865085364428,678941390755694402,15403132504738858,14429373574468419,679246666980931778,109559884650597424,15778864482897598,22481570427896740,80328186369875998,80628765194668222,129711714533738306,14289332975263119,678265242521389250,14592154579717168,109484422668308158,681875329643745310,151839649511617,338970818695780,360959761415016670,14316248766265347,346268955020839115,22476877828379282,360696746558472626,122525106677439025,364305280523167119,360959390251370686,353819852457818115,368743871538137282,32540147314311410,80178312729397104,18262612785222339,346605169833805826,109559877614258883,14315486437956482,945769058]
set_option maxHeartbeats 0 in
theorem item_e_2_3_chk : chkJobsTN 7576583 201731 ones_lit_2_3 7374852 RL_lit_2_3 false EJ_2_3 (decR (unp9 TR_item_e_2_3)) = true := by decide +kernel
theorem item_e_2_3 : EJ_2_3.all (sJ 7576583 201731 ones_lit_2_3 7374852 RL_lit_2_3) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_3_chk

def TR_item_e_2_4 : List ℕ := [7458099958791552,7327412063986177,122535425342772240,347638373295247893,357128941750575984,454666863887112097,347858328322635408,678106987215423413,10858420136420663,346343325121240080,346342937735144501,385944329988168193,346343716461625440,11989896563008608,346342534125216961,11950016643357840,7251904389035618,172983225898907137,7365392164463715,11122641659082338,346343716461625440,458159101158256513,349915823435179201,10897570302064129,346419366736545985,10862721398592049,386281971638046768,7365139440202709,349911530413443266,458495699212758816,346380110490162096,353556829407421538,458420546251376784,7291001509881024,7414017170102882,357164943325111393,10836515034455089,386356729069491120,7330135408321695,351042217584288961,346418871016280021,458195108016582576,349875120047376255,378779238219230256,681826264762899504,351001920167757697,10859207016678914,385944725276711425,10897570383446208,14580082817625602,454514193588142335,354985342325945919,351050439005111905,458421088529636400,458420929477604542,386361071351124577,7289048967395497,678298371410018352,385944219831444791,14540517071437922,350216402467562641,681751244441581104,3945107500508471,7252646421090879,11087372798862480,378767117861111905,378730320050119872,349998408499995807,14540516902458000,10897566434869344,7327412107347457,353631203964670992,357129719364796514,351038701676289025,357350864649209909,378731110916966402,14589871238444546,368059774058961410,14429777141390210,14589871237127090,368059765905234434,14619196245483070,436396046114]
set_option maxHeartbeats 0 in
theorem item_e_2_4_chk : chkJobsTN 29197179 8454243 ones_lit_2_4 20742936 RL_lit_2_4 false EJ_2_4 (decR (unp9 TR_item_e_2_4)) = true := by decide +kernel
theorem item_e_2_4 : EJ_2_4.all (sJ 29197179 8454243 ones_lit_2_4 20742936 RL_lit_2_4) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_4_chk

def TR_item_e_2_5 : List ℕ := [7458099958791552,7327412063986177,79501741675320336,18376417369230526,172983613198455838,682051467512378989,79203783261055009,349951051997480564,14541303690667060,8042037436661857,113936104797840,10897562377893889,385944602970341473,10821634643607650,346388337686947056,14503731783017525,7289056939788145,353632357466657328,349874728659633985,7401770357111329,7327412062189584,7327412064608064,385944228239523937,14503731783017473,375199299583395697,11122214523554305,353594797658219760,386360255553055104,79501667527462078,10822425679439041,14286128557773360,378783184569096587,7401769932865584,10859207056003969,79502005740257378,7291001509881024,491373059602143842,18035530471941218,14279866495465105,350288037011146571,79502014359807028,7290251367008353,385997080416883298,14579736450075838,357088632654094896,79501667527462078,14277897582294529,378783151961720651,347095139602839600,346379804893509168,3949404640874594,353557995430629985,346417723633241278,681714729972615312,490696789571685409,14277905821850114,682051707209041731,7290259606104097,79502132164614596,14286128603781504,353609694093164747,12741385239332496,378730332194469118,172984391921664098,346384020329644035,346380506073778325,496069239168226229,7290614482979377,349912704608506800,346343716456768561,353631974203901812,18111454197498050,7440883700474978,357125819279537665,681789874634593296,385944219831445537,7402556726862384,7291404950824128,14654779575257328,350302897204646928,14469670057462369,14429761002031249,357089835269965968,364303319389535089,18337299992266996,18374472665022098,364303319389535089,79877717418157300,11047859967564290,493250]
set_option maxHeartbeats 0 in
theorem item_e_2_5_chk : chkJobsTN 28340091 8389731 ones_lit_2_5 19950360 RL_lit_2_5 false EJ_2_5 (decR (unp9 TR_item_e_2_5)) = true := by decide +kernel
theorem item_e_2_5 : EJ_2_5.all (sJ 28340091 8389731 ones_lit_2_5 19950360 RL_lit_2_5) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_5_chk

def tc_r0_g0_0 : List ℕ := [1520515180350528,160301359149476976,95583158541789792,383877728156169700,153035411661808512,25248660001641428,678107790273438724,375131330449773815,535148943529610321,227391139706110,346270149413135284,21885891495132720,18148638890294784,187940961804072962,138662554613476337,347882611820005248,189105673375865283,683680672406570321,346270149412669751,21887135275700784,905691882774336,355397869420206004,181667125842013634,346283609277938705,160586880017895957,160000600970958432,124179828510436608,173041298413277204,14591824267207971,375131334202352651,152833354201169,1243447780470000,23443596059015376,86718747647510115,152789666257119744,126694184881830932,346307876962350074,124530714714960501,189108021642159072,1203907979079281,22962591154018420,375132367454995587,122800032810506132,181667125842013637,126844474377452564,155098965154334714,122800032810501425,1520515175457221,160301359149476976,59513679592598112,95583158534551011,383877728156169700,153035411661808512,25248660001641428,678107790273438724,375131330449773815,535148943529610321,227391139706110,346270149413135284,21885891495132720,18148638890294784,187940961804072962,138662554613476337,347882611820005248,189105673375865283,683680672406570321,346270149412669751,21887135275700784,905691882774336,355397869420206004,181667125842013634,346283609277938705,160586880017895957,28869102252136032,367911058443660772,526955675310683140,14616436590084387,7516864080590212,27130050693826563,25248663802515555,18109920999140643,21871060122341762,25248667966963776,21908608033291776,29138187854080704,21867932908813824,21719221416834436,122863627724645379,346270158076018752,353483266692759555,145595297413850118,152806846132385472,126844475056874513,375164234470915994,535347788809164404,306449677350142,59513074922682001,126482316995737059,126243295076339723,346268589926346391,346286995313393954,21885891495132720,18148638890331648,123015891117127682,1294039492425216,376741325813264022,181870669961773077,346278097361138708,180500228100159665,184445915934675456,36447618228093219,148185544789868561,187750143168291220,1297172857514993,347882611792621207,353498318493747072,403995525407267449,360710587592895958,1294041486617201,123016010787654291,102501390922997642,145571455706227296,23444200894653312,357201341819338755,36448441754517698,346278398312449073,152833354201265,353522025517575408,228178015027586,303318646191358,95582553871873681,389563852228900324,155416200397159889,146172401942201856,126243291941430240,353482485716184727,375135500694454658,29851234763077014,160625196968030693,124227787224061536,188881804393183296,155399731677759477,18129852719465785,124179045492485210,153035411661808512,353494225321710548,830548229181075,390868537718893681,173041273609685012,379030132631273667,227925419361844,126506967143871742,162312753545340098,188881021631852016,346276034071365429,382352337582125685,123927403726663124,364301868019212170,122864219419706897,939492806603237,124553203296032692,181667125842013634,346275781700041745,88447922119509621,123927208204506720,124179828510390528,173041298413277204,14591824267207971,126468753360675851,535148161111528083,227391139706110,22962591154267060,353494225321703427,347957755758988949,124594048534874129,389563819639605141,3924388810554833,181870683620043792,148486186210784273,115575165991611002,126806763312327552,1315216545657123,184271000792796818,124594044457784928,396780128931743349,1598534776416881,180586311177178132,1957816030533216,1615616239940470,29385340441954416,29234487280186949,148185842228122085,36299658983072640,151879729020101,29385322819347504,36448374831363653,542357218559657009,29007519964425410,346268588063330500,526842566597251968,22021349873642691,526766647244488898,36374004690260452,375137629284494789,126619065347162133,14731524295114766,72365982292897252,119029680066751682,50801802126884736,86946420049238500,124591956938233728,346283611725658176,187749937053826944,375138660239400982,21797472737265716,1279042795109570,840298650716401,72290837543096980,14807453740536002,346279946073145539,14657947004224803,353494217064527522,146235735719129282,375137629284497568,382349996180504064,14730549075468308,21793624090528227,119329990155749861,939310369537536,124594044485863828,155700060748964928,18110088362857344,1615616239970801,22020372398704752,22096494536537479,50856696416056613,36374795600026084,375160937410115044,22097283252572180,14580453985929701,50855007359439360,36374004688509412,126243294891053669,14585933286918411,152654504675716,21904698149130288,36447600396257641,14616440283875523,29234471142602185,1444628438526437,382352344311400468,29158340682057041,21794341873333634,346305353216477386,29235033409572880,36448374833132935,187749937054273548,1594926088132625,18110065730900016,126243319182732314,353492020142175840,21925995938505600,14955394965434022,18110275603089699,43661487866054498,1281415529622821,126243294891053713,14585941440645387,18185062012471587,346286990893252803,50950511923479843,346268579992750563,50726649224452704,123015890843790820,1444628438530560,382352344311400468,21869300144407889,14806271282033954,180500049001166019,27129631111008768,22096502857479461,939310795994405,1297832884773268,3607120955475606,160661435887420756,1316602934098176,36459106621490834,29236044559756337,102501390915736133,542585784343859808,14955411525950019,18110275603089699,29236044559756130,375131330449773028,14654814031724558,36371656412449731,353521601184024866,43510405162139136,346268579994547494,50801802125990496,1297853612209540,25248810909479958,126243291965130650,36298859769925899,14654808498161954,21907826419438176,29310398648202697,160625030500464005,1319731100342880,180613536471514135,367922157449241622,14712100148667264,14955436073797922,14616437652670755,840298650744305,21794155398367156,14806662829074626,3606964458965285,14710391900210740,22247582839916739,37348525646963906,155549768832517253,146234418902323219,20077362252117984,36296503595873666,14654808497277218,122864434952454160,184255023553819109,126694185632916492,25549605644503200,403991683323495577,27293622623096852,14654848587320070,353494217064527522,126468753340861634,14654814031761419,360697937087122370,346268588063339810,27129630771270528,50649150178253090,14616437652670757,187950728859107340,1444628438793236,1297854630936628,21850823806158773,14654832406364546,14654832534669514,86794923388391440,184255023723738624,389563891970333280]
def tc_r0_g0_1 : List ℕ := [375139475609435156,37348904732327424,26]
def TR_item_r0_g0 : List ℕ := [tc_r0_g0_0,tc_r0_g0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g0 (decR (unp9 TR_item_r0_g0)) = true := by decide +kernel
theorem item_r0_g0 : J0L_g0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g0_chk

def tc_r0_ex1_p0_0 : List ℕ := [189856583646992286,151515686729210714,155174068342112268,27136893495511057,22545801154769196,22402556564106434,353483361544009077,25634143485620547,152395978674470880,346276492927498380,68532100630500204,80932544607007778,21874240245704747,14335518409703449,52004153515853675,404015737543604267,153377552562500521,683522855618421,65157571841543185,908859254354229,22394716933451088,65625705505488480,65082473969726409,87250553645225472,346276644801527838,389560022587258879,52376146151760031,353490376658283463,353489895435433162,911154791237093,68532100630500336,15187124317043042,65304709583737826,14335518409289001,80183433690105707,870430739107301,14335518409289616,65605352869593035,404015737543604267,77306825246653470,346276563303241740,403987582049283093,353483258454559018,526881313341684010,382344329198666026,155098858178691082,382353316134619020,21651471852616533,22395939740347692,263789633562915,227016238133237,25774675092533233,396772120743866377,87506060618198421,14586707613270528,903319739449355,152026525016065009,65304708046065707,14335516280863785,145253232861005675,66210163296192000,65729737889169420,908954814215232,65618194139792400,14585982809310816,925318324970508,90287198273490015,534773326213779274,346274989667059071,346283888999105866,72931993461039093,87442656474849438,534753525323331168,868253694097791,76296624838899888,88865028694979722,87506059855809504,80195347476104448,383399635828076401,459969703098571614,81702909372140031,389565259043434368,408186482925406712,346276482138835418,375138248500449804,65020954014890932,353519326294268832,7402540503942240,8815426468886784,18034747777866720,65041693106365441,16383125172586369,66504651070244649,152169688758639458,70412626364101634,678147691180051298,65076991055366113,64963419492344858,68607228992223744,3682178681642976,758932607628478,220399792515524504,683687702027798549,349873959736453168,725621189833742,12005592869644176,353488012257864001,7252650464855925,3982785913552993,382337345318308030,189933049294829665,2354146727955386,1916974783368145,22361825472105314,526806168505399491,382343538201329865,184029577846318089,835449343674731,828174985004113,14885721365824760,16012892668811232,14585143031880672,1885680355046409,834583792390225,353489587720612849,678114239827770361,72934663815449569,80045610469964841,79501578612798336,530296693263435372,8123068972321023,87488132857040163,84087055193177186,69717195419204645,152842852135094121,346275632973694464,384632307268864080,353500577735037899,678149349776138425,375133617141140465,2274003626154005,79501579891885013,151726663427164044,21904695016800768,86830539109779756,22743631232529706,90173787331198560,22395931877671253,346283461308879756,14663010306135171,65158723465169090,65200413770219817,228956656224099,88558476697037141,903318938113920,376061891447407152,181857930774626325,72253241308495884,65639328599623881,87250350566854668,90815559836064798,1601620395245599,72891708115353461,72214958798585867,183954350881392481,4783433645150209,1544817683215920,79502173936601045,65789618097024289,353500887618257963,353489587283249195,65602164072186826,678114427278551331,181143100663024609,678129777527781984,181218245411720161,382353160322225664,65008833395204094,7296869093180457,389551163825636457,678144561546756202,375123441289874401,81650456145880085,22355563409793001,86718694987138083,1882627526195808,69717195419204688,346316312511268713,181857338599211909,65207711826984972,65638938234812259,14580502990110732,65610831614017834,68832687611920896,86718686798991273,84087219968202336,170657549411348,191813233065882814,15720336859456523,534020084915523571,101182403109686878,68532085172385794,65080069007275022,353500479890328002,15106255861580834,18410862768408770,14505309240385547,16029331131728067,18034756611070944,65116838533653513,382338214371487017,353487955595911010,188239207920796514,72177313987819104,834505502986196,760457355753553,76387768038356158,218678343345533977,535805969367271422,104639066733184383,102096481038815246,1519732410472608,3644521231042517,66810803084413257,94689503090726784,72822380029477737,75821305438066176,683747100851050,375129833896757097,14585982895015807,678117244434932748,75859405844428993,353505277894165834,678114113371574218,65985789377629153,184330181428352064,189826806132168864,124986281989730234,80654836762756236,184029579203341931,19922215289391467,22469865580367051,79502181232739523,828272106012878,18412452725309521,353500553294318793,72928761451989035,74055932583775605,79522793844597610,14616437150218848,65684582647852330,72934240671350794,353489594706398027,123546591874356606,84144513674138112,346275617422726656,72895942787171625,534678457260635330,37352501276231583,404015737543604267,216649446569018411,353500577735037899,1320606244118713,382345177660981108,80203360805375243,181183053926112768,188862491431731582,389571284647481393,496054387036664312,77249017548768769,14277716339318810,3607340165628875,77884400988097,76726657557656,25624369307133937,346267809293018281,1278325139669091,1210170215011252,22396347680329784,25323809059925098,396766821409749600,22395570861634563,32463085556368330,191205813021797674,72853616525230081,944789543977929,73799741666231188,14579655517495305,109033466149307330,10934347736245259,357163202976454673,184353981287971802,109034069190953952,1089990223663105,75745993106622484,8042043473261569,74055149404629313,7289827414770730,3757661396743680,7289835950712720,217176589060384618,123546591874495322,490547474234528256,346276607808506314,389552860899846435,22413515173167171,534096803502519664,101257547942385694,1060245435617283,187794577161212119,86829757881790752,21869551743073536,86835235527329763,21793558860791040,382339031528766048,754195286852451,22400991388330320,22431490235910338,22450305298888042,396772124557142314,191205813021797763,86718618058936332,90173796078113280,123369771382605846,10971207370802313,68569583143570282,152212389062443392,490568495059883520,353497434264503434,399060099188306037,346275690636015564,65602229219804172,396765128999052386,75745993106571285,155399481806681089,21725458655296373,80186584544576547,80217803217084000,72928761461205001,21874239903319872,389559065416482826,678129777527962570,408036071239760929,182610358260206411,79502182027283424,72147967776507745,7291462959940705,775370514138624,349874035666357438,220324543915226113]
def tc_r0_ex1_p0_1 : List ℕ := [828179464525685,80066729729388432,84462782238535874,79732736805668839,759349212011498,3606990112309316,87250488418060905,65864372269367808,152212389062443392,14585982809200608,454499162878141452,180506310928074347,14616437151112800,683668654451813675,15481774945401889,18335339454882827,79503584421233909,831378676877666,158198783340625,15180894433143031,375124199586417610,847347623111522,75821142030870577,16314255012087754,18109974772048907,353488803754209218,217176589062237131,382356292992649162,490556392311311550,400747055459254340,382347550558704535,220324540053100032,101671239243896693,101678284064365248,65638939773685920,65984221143586953,65609364503642122,4065260742605674,87476401827349353,1059519790449518,72823170555152407,101746392230375618,389558372316069898,72890512318348618,74435570121719818,189535659659311977,80196096853591883,86691807616154160,346283452993688064,65638938240600204,346274116966582297,224314508432886672,403985286511544169,245816634028905,346276407484045342,86794923384466608,534073317119294976,29088926782516383,87477908681005059,227237970249409557,72891708115139713,72214958798585867,67292123450066785,375136344570922081,87511795482420213,220399645771547616,90774954261873804,346275617337693036,83035151111145552,152251486185063275,758565768480576,353500546734881328,759666443840458,16383718318271480,828182303695680,14616437149343280,16007486662370315,65083978341992330,14880657945526473,180446413632999467,683675771465700864,83035036794333217,22325043838953408,73717792675956702,1544630147643648,404846243564242326,346275700533855294,84144204793775147,22355563409856000,353497348815815819,69717197546274841,52004218745669481,404015737543604267,181031133685957680,22320934370721801,65608801048490121,904257242514793,21904695008806800,353488012208309091,233278301390115,25248733366699345,25323805324570467,224314549201586313,65639720998684521,69133242176373602,151737622036497225,22546368868631040,90173796279388140,68532108121661283,72371510603007273,22550497786358978,346269370944062595,353505257340863619,22545801579608355,22402556564106434,353483361544009077,25634143485620547,22545854457380832,14662643675038851,23522736897745923,346275633646178282,397031971863560460,188437296566136771,3690919180570777,767967821661226,80105948453727313,353489586467734562,181100489511463106,353489586467734562,157359033575618,72967980106672368,65684423373457374,72934240671350794,1880396378074974,79505108241879121,83035151110278409,75821140424196971,80037065705416906,21800603721499682,18034756718552067,14335444273711979,79514122177236299,382527469980753504,14661852645870434,79514191652677845,375124604173517858,188389521836039138,8701493707595]
def TR_item_r0_ex1_p0 : List ℕ := [tc_r0_ex1_p0_0,tc_r0_ex1_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex1_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex1.drop 0).take 128) (decR (unp9 TR_item_r0_ex1_p0)) = true := by decide +kernel
theorem item_r0_ex1_p0 : ((J0L_ex1.drop 0).take 128).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g1 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex1_p0_chk

def TR_item_r0_ex1_p1 : List ℕ := [220423452071792617,346275865712793620,65638939773256752,65733725403694975,72928763150092142,353491927827085161,69133243505330025,67296037245207566,181256193704651721,72177712573833225,80112528304370510,101789823840123853,69058227957296064,189558889283129289,383409100883999712,81327361170145758,9974264]
set_option maxHeartbeats 0 in
theorem item_r0_ex1_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex1.drop 128).take 18) (decR (unp9 TR_item_r0_ex1_p1)) = true := by decide +kernel
theorem item_r0_ex1_p1 : ((J0L_ex1.drop 128).take 18).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g1 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex1_p1_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex1_d2 : (J0L_ex1.drop 146).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex1_d1 : (J0L_ex1.drop 128).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 18 (J0L_ex1.drop 128), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex1_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 18 + 128 = 146 from rfl]
  exact item_r0_ex1_d2

theorem item_r0_ex1_d0 : (J0L_ex1.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 128 (J0L_ex1.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex1_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 128 + 0 = 128 from rfl]
  exact item_r0_ex1_d1

theorem item_r0_ex1 : J0L_ex1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex1_d0

def tc_r0_g2_0 : List ℕ := [220324655940897600,918177477823322,527557617621764016,14663010306125955,23536769332248866,101231015745652107,346275636870934467,346283534523036675,153408003683636736,68607232211765109,904257242514793,72290838177645744,87325315952108547,4208497264286304,3607049816619984,541986975481433046,74470092345705610,88187059130812610,155174071380853248,346283827215451104,346276465841788416,72296312598513673,66519980035393737,353488329909485580,90248940137245545,51325445449378921,460037752553761826,14579688217799627,75821148557558981,101757559740533118,808671195852117,14602363725442032,864166430347776,16314333754780656,84144913363012811,72591465458682826,90775246743254506,152602645284813408,759357791337422,1540468306872344,382377964054211574,220099215706472460,460207034502712273,189535619334539721,67220893280584542,65622173167072704,375143008722795390,12799296623142392,10820851925631002,530672368632482400,68982952071345609,403998591882148734,10820853623114618,11422010848234569,75821058866488521,527332181683178305,1690756918651009,8123109732172944,191468984573804554,9093376834647552,81614681251886688,11196812121956353,7891054811076576,7891380857442816,3607021373410272,353519251089852337,543037435674331998,65007260607430657,14540512778272609,3607347428868097,16764401382154133,1451308920574464,3682191260316720,227262374277952470,83035038145605216,353489598230533728,834583792739353,789803553164689,22320729761013649,65717213843746665,216649381296836521,83260471032474921,14587498903423177,227016330209955,22321993837299697,65835425621044707,22024530164284713,79581035780114019,541910264436905472,65612398028620142,733843591750681,21890629574969233,382360033789088256,678122855239332703,407885790007675873,21875715651910572,217178117961265346,14335528533783573,151640536608978251,386359853097959433,72933714322183326,86792575118193822,22580997778835427,181927868422450370,22701570039878691,829340034656558,1994548687110480,752838028540464,79066861249880,7346198589318294,14506858363070410,87355770351077953,181857933821412864,18635970990587916,7326612999162145,65677732646630498,375132051625559234,18034753044760447,88145580179607745,1601624359595904,83054713901237,346275690635520144,14504514073672682,1543602438153332,7291062669918197,7290271751353443,72221220936336677,21872609326937185,184029578022371339,353489587283252832,14578893050692777,36146980252385378,72366814564521985,65188068819457536,184255003255219299,25248644247255648,80029947416039713,1601616205813632,65007325825994837,530296575764311393,8719147428922473,3982839125557249,68532109989332016,904257242514793,72290838177645744,909173181146115,86718686798991316,454495216700607072,224501620150769481,83359440222272555,69659273129791466,220441455498253824,217100671870797707,187711983726023723,16383921240432482,1960825336907618,137227773557441624,15115664665313493,346268636986559817,21799099230674786,3607021456312521,357163199107946741,834583728153626,70448984723129425,65166959494250506,382356469808852265,384632307269057386,217476063213786170,69717220661461454,3990107845854816,528892465009307007,217113606013142933,375133935136585545,869901171614741,183954417221472816,65911411099422729,758566458640393,90249009357415824,14335541162473056,762805632759746,101784344865555601,1060253606505802,218394226848009173,346291478081375162,81231729311116831,79560378865129056,180500057953764386,101672800695586005,79540715740023650,181181052516063840,181963790525486688,72346474411813849,864948293896130,72823172294569969,353489903619936768,22545798869502827,353483266608360391,683669289092410570,72369896680010785,346274083933701507,864951434639616,102884730852437904,101714678996715849,375136287496823833,83335957479559017,218789415153308160,188801181092411546,2278863351984602,403990821023609717,74401382062615514,220324492530653210,75947890157738,1243804719218832,753258987553684,188336304932282356,91591729298688,84791475726480,76726657640600,382337691793303537,346267862301097834,227613450123362326,1315037163645036,84875992779721204,375130420965027169,216493257810448330,79485225793501152,353521601184016321,65008903230859201,1996033850970720,382356477980523505,72222048453148730,346305353193465793,3682104873329857,72931109695967280,224857774977712350,75745999986278410,14277675531914698,90817125306228683,14663491195614366,182609666808054914,79502182112218080,72967099343285390,227807214453029376,217176582728320620,187787120235145356,23597042171413347,1961616334252995,22931698918884536,181552144683401280,72372340245150723,25248660068100398,72291678096458761,396801841667107107,191205813021797763,7483165320412032,7330526791640257,7973179149109729,14804314473342057,155098858218062978,346276465841788416,14654029644776617,50573989073387619,65076991353999361,65112924072531456,155549701437760610,18034748542342656,87318987953661121,1902203435681856,72222012612284597,530221431102319585,8492930342774890,537735958449537025,7440121164202849,22018202151026791,7296877041657001,828965301120101,353500862189277072,12737818464741385,7365767196598281,80632461768288,346274850214167700,683674827293787178,122862473966528545,220474781892191329,541910264776662528,65037779323242337,14335825702930273,122862470017056875,375136320144015457,346276465841115648,65734042292600844,65678279123261952,68907909557339330,528907091245222857,80203798718680523,182610439765259328,80454798257343456,101783561819259962,375135980327161824,1286163295557630,83035150353745969,16025416793464416,65086383809103243,353489524422102338,353501686472527874,80944281855298033,181100489511467616,22431490956952610,220474780660630467,220399751746963402,101757338536875511,460047221419715930,397553289531310090,225980821565392704,76272001463930815,349874029991845850,220324543915226126,534887363856827477,104601604040872946,346278030755512329,68532263545882953,94689818467679246,346274900070826857,90248916361725909,346274940492117600,217402449885463509,218015369169908666,22627163130018732,88822740028253196,123558416147072906,399136026289670016,220634804824290250,90173796263949324,346287448489844748,403986006293744112,7331309590118499,7891063665442658,209282078060992613,1579690833855744,12719422714371984,346267805218430985,7331309589233763,346274117014786560,683423609391074,12702022970204208,7440129186619402,14804310816733056,7440138110444713,903319307292770,90173799294678000]
def tc_r0_g2_1 : List ℕ := [72891269822870883,72892843596573795,227313037942484355,72891800709677568,8835770780412010,148185585373253578,90549853270295616,403985223539495424,7332092347023458,7966200174591843,209282077976067172,181176412705759488,528230788437726816,76718721467233,11271724741960945,758570438541313,72928762640677200,526785056413585920,14504510216209249,36145846757412865,14504575991922530,79505540468057281,353489903580206592,65007266202252491,65083978334020809,346290529784168649,65059005939793945,69133241476556649,375136287496456033,382377963968796692,64962639239233547,27164827120582668,68532108113691945,904257242514793,389557446009532752,22394716933874697,72291673127895648,65626062496883715,346274063201711049,23597803163110656,86801607487438869,23227371193024533,65603738340900876,86830539109780419,2371760179674624,21793567908006769,106632951046470240,72375376410017376,263007554724867,14663010306189653,106632949524194307,22395597540452650,29118590713728292,188445236929763331,534678454060455769,220324540152058239,80036651864754101,382345336575489035,403986868334596158,1992518130503723,768284934137905,79511835235541905,72346474411826784,864948293896130,346268637068839921,65719563397577002,3682342011322378,353489903592526274,353500552517444459,72327603461982217,83035036795300034,68532030472744226,18034859998838114,346268677757848905,65116055222453282,15115664637020459,15481457123347785,18335338935192779,217527821566756038,105202860144263630,384631524157227854,349874040197486612,65626021735889760,65612397745457388,181115354328959914,90774930874848864,224405814698767968,768000404823648,189859683905024504,189552628584369120,23248128]
def TR_item_r0_g2 : List ℕ := [tc_r0_g2_0,tc_r0_g2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g2 (decR (unp9 TR_item_r0_g2)) = true := by decide +kernel
theorem item_r0_g2 : J0L_g2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g2_chk

def tc_r0_g3_0 : List ℕ := [346290904685742912,70731991567918110,21874590435299347,191168454929237186,382360206781792730,389591077018521626,382360359155613727,14660867672034170,65602947428499468,375132074565814466,22433838572188831,72291612152679266,533982508217976005,18335343779049502,14654808078861513,217206677325957698,683468083786773,88529988413713776,375124171856118697,346268580501474146,72931893248936832,3907918288502804,14585723263952784,65603739784790027,375131283654307107,541910264436920383,65612528488204238,15142450270770635,21874191172071266,382352224302273024,3682308801614697,1110949802213233,542114678782901616,25549288449639273,106517684183648451,101677963207399296,3607195081589210,939310328809396,2367062236793809,1210773636811633,14580454705202166,189535797083796490,1995252181690303,153455565599540310,187749153426337801,224383798964938946,27136747493721228,15180878129527680,15112721555638562,72374657579698658,36828771079311363,86718637275835586,541985409524464224,102580491074946926,22430708135573964,14585925153541058,375135988478611968,3607163968841674,77644306429526068,21874977728990402,80203793200377802,382356291362278464,66014661725197355,808680705915753,21943815570672624,3606972619779370,123319999986603989,182640096474020448,188650890634738656,759887801287118,14580458226543605,76121749927236096,225605001339759946,1318950952789951,528606512294659156,527525776536894924,14585142466990083,79260504754406603,15106083822102829,65304773789829506,15217595258245632,73198886106665118,88530021999969226,87326464853495825,3607050241668108,3607371931191800,81691197964330896,102880287365928779,188398919510738793,65643635504186987,346276040442348587,353519252995816704,188633785420977630,375136004703783374,353490678184679444,346287781809195482,2274310933812480,1899178318073232,353498130870241680,73719370508689270,353490370209433465,86794988646040418,75746003787989013,70411427850002498,677264957678785,76003021550832,9093468727369776,14510845592285281,7593631252817377,73719737304224256,367924381650110602,15187246275575829,14585723028506690,680258071065891,73799261340429651,404015737371485196,346276782395458851,534773079268690854,144657578059390148,72366923874240288,396781880510859466,217208242841538924,145253237419192805,72891987642828288,88822743297014124,72594539413933034,3607046168851594,1617962139832376,21884384128593077,90549604656027842,7365567342376227,160362813865181196,184330074704440609,72271342235133025,451667641476202,90173799634408848,382356461673736704,217208242841538924,346316317069455847,72594914320632005,46890424555649386,496115466618055711,1654766532532812,1580413506455665,75746003724746640,7441688348448865,7289833281454178,36145488842967173,375131582790608065,217208242841538924,346320230858404325,72528379908507845,216575406619592842,126243266185394124,36454694484695621,81045963544117260,108658345340376672,21944630984050275,16383137108133894,22037787319175258,21871092737245440,384629175643318851,218394543888124800,36453203278318272,70420119894862868,36452420522929346,65608613760052233,346274063201711062,264576379848960,88449322902691390,46890441032975040,160594167631260703,3757335448487050,382357035000301976,4152921465851358,227407983528980886,189482963055220512,346286665642162202,346274067450121056,73799261340495843,404015737371485196,3907743172266480,526691502464921665,65017435937163369,7296290068879872,7478468057240064,7308619424216258,160586882945058817,189478266529715808,189554194099902048,683686731285970176,407585325402078629,166671299418101594,76347146592368657,7981080790100065,21869495120029537,353500536796121097,66810811492953033,1920892372338654,72933457947624432,114284848278819,789804487444464,76121809790331891,220324607018538240,21883562117040986,90549596502282725,70449770835146019,22334603488506147,15111538670712291,903352269064057,88447032812943411,46890416571794112,45171835005330463,86946632512341122,2349304900720896,1916192025854837,688092849821865,21869495119881368,353500536796121097,68607570613920777,4208183932558201,227407967221526934,218338546214573664,187789171837777946,21717256134597312,77502068491394,10971141589884818,65039345512049770,86642752534808546,36445993706826722,22318381501341708,360701859072246915,65621365949713257,182641658848598985,184179984911852566,382353944715224090,108657740266583070,22023005002850330,182325097554639939,220324607018535770,36461643194108762,86794964161440788,909381263099925,680258071065938,65608614286028115,3757310989075594,90324086845630808,396784253253413568,23224523168994252,382353330632832483,530372037753695532,43967129986428201,680257545423861,86718686798990451,14597751941734176,534733982536707084,360710550476430910,72291220605713381,216575406619592842,830678522450892,87476396081891570,1922457378337253,189839547879001971,1965553575745418,72158926385724724,403986114622588531,73799984291006314,21719188644406377,9093370755612771,2255211061061593,353481690822764693,7890990204921814,367916920568616970,21869495206179850,74025481972156442,217176564600529940,759871174313962,3682215456474096,181106743996810229,1668065026166795,7897699949977150,10971141591573793,117415368262761,116633460040755,1692322427817461,346280736943218238,189482182313518945,184180033919158297,678126802729404793,364452239136928806,902536124387354,70449766675836914,14510776305853731,65004128928203617,353498155227916153,12708896327967865,14804310476990410,22318381500880994,360701859072246915,65608614286047369,146180433076439242,678107981927388768,44111626928107494,382338215220833570,678108169294799714,14580078781761510,1973748250100934,384632307269058961,43133200674903002,1091572058511183,14447751918848020,101186317907196110,360701059841556692,156959246527490,602927512022256,83505815927802097,346274157649402368,65621009336501091,65001063911703649,1886650413614025,1916974889535411,382347521169648970,189816428213536729,1899178827681246,182245998253937042,144727824293992608,81350891891970622,678121990624876032,65684415304518533,144353925623596201,360695596966603873,10896192368650081,65041695568231200,7907810571304809,375130417568524233,382343937544194057,360701859030691689,714659993409408,181043340699011473,68532084216092832,69058414634784576,375131273717012352,144727220650779678,7440121803497473,10820856085226787,75971352777090169,528609642395962177,144727220680851553,346268172064453633,22552091585391553]
def tc_r0_g3_1 : List ℕ := [3907743174035907,21875356887819457,77518311819265,360701842636597394,10971305173997665,7305878003374177,7973185210463329,36146205945607872,904110473134105,43967129983774034,15186361763166070,353494407020840066,353501453579688025,191718166569010009,144727219970463626,382347847403754046,101145038473558231,123690268879572290,18185094286341122,346268632904391456,353487174196995362,868327417341122,25248709845029616,68682544897932302,65001063911703649,72823292313601536,72158926386816009,184405294491993038,189460505631322954,360715239979628570,360704190785128946,82789036729546,18185102447551826,7296293447858017,155174083915682496,72271341895396705,7590418808242282,3757245973475430,360704256011405720,1585264205169507,367918160684961173,180596768376030050,218333849753005081,43191223888025184,101145038473554255,602372889733442,15481979001667826,101070486062134286,189428113244372,156959246960883,602927512897680,644209848613105,15481979001667826,14578873178176526,14540508878800899,188645308794050,180500044745558834,187722555161150210,1544630147643648,64964591387166102,65621341496561006,180423396549117025,152175574999296874,678765963608362,181407250959926456,72215301266273098,382357045317300206,189538968883383578,1974571777571520]
def TR_item_r0_g3 : List ℕ := [tc_r0_g3_0,tc_r0_g3_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g3 (decR (unp9 TR_item_r0_g3)) = true := by decide +kernel
theorem item_r0_g3 : J0L_g3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g3_chk

def tc_r0_g4_0 : List ℕ := [183954734063126880,27297511977816576,23540904530196794,3757263978193945,103290371565946520,360718696265421408,1072027585096729,367933358482200624,23240182844537881,22545813641841795,18109909552427148,191168447030691852,353498318517441024,3757453549691929,360715264008894872,227809209316803,850466361738577,183954591669768241,346275816592928352,184029744231323712,678122855239335072,22545789945966630,75971364670468236,187789529664009507,1673144821486272,1677066763274641,375163287074245109,382361158215567390,25399138036274330,23898402816436538,184029581496531936,227388215305654283,188520385326847776,36973590447274005,21793567871758467,683669304882363168,152016260348032038,43510391063004864,375161721172062147,367928653777049088,106651181012470368,102884331570301632,3832504952778073,187807102222252082,126544163026332963,90173791565701632,227388215305410144,43192783350241056,189517614548191695,389570928479235363,92073091774758923,86794622278633466,14580528215372070,534057661205720067,50347081096990366,21793567101585419,3757449644992804,1916975293415476,543037435994170419,181419106533378062,360706579676857166,23597889369739968,382375617386573114,346276032257212433,23240182844482572,227881383506220,79877905040591859,43511964646554060,360704223789429699,346307705564282112,353519253165673827,181419889206466014,123711853955385806,83410837561308672,382357044722778624,144321754479967200,196318784872014720,1504633441224596,124180610993097649,196318786149173858,166087681497716,152806846132474518,1505448560002658,346282826591464085,110254174349545365,124251842311128960,180588692150344034,124553204316771936,122802316193720931,122799989347776480,126243316403468352,144523061760255189,123970993718294688,148185550149318720,124251841967901905,375134544415164386,180511166429330805,353500488574460945,122875177558305337,396777593090405396,153091003517496881,181966139153155584,155098777251889173,175182375646725329,124553202524296800,1298738542963299,126844474363832981,1293539880076539,145872002053428148,124180611012518496,124681215782972273,196094917673275405,126318461482450961,145877230065256345,196390800205088256,181641684773537664,184029692953125908,382349923823674395,124160400958843793,126243317244303377,396780128927319669,126694184931055217,124235542949659899,196390800202434048,181641684773537664,184029692698321937,382352272097043483,123934966885280369,375143890837240827,155098899920980341,353502236167605617,1290908375287417,123927139137606296,3907689984751872,1315817585641396,95098810848004757,1315034578359168,346282826636429233,146194111282987029,123952048433763936,126694187924092896,148411044162860544,198682823796877993,375160155271595637,353500862194718208,396778007488919136,346307705394363387,3682492197705216,123955180059388561,153387292207846656,95416055371040640,155098915518187008,94767878145956857,346276595964741120,761831759215609,353491279604795376,94777495478425849,1594584742781965,95396258468793360,987165397353709,403999405805493264,94467234604337389,94777495478431605,403998623055101965,182245656885250285,396774526956420109,184029595522100473,353488046687355757,94801363730483449,528202682713202697,987165397353709,95697620123049366,94764678961695177,181963791384083433,984034370618601,95701535015263253,346274998884239338,184029595575175018,94767910845798637,155173995036218976,181963008201546745,346274933314684149,94542443902495989,97988825645015067,353491181770725229,65918805749094649,403998598593921035,182245656885250285,396774526956420109,155098867275197689,346283641498633165,181109193380556021,184029561898951693,195759221032452973,94801362201700608,155399445640149225,80114685447362413,184029586094458368,94467234604493677,1895480621237101,346277351216897044,996625971589365,181341105771600912,95701534690000908,353491279604808192,987265577900281,181963008626220433,155098866603147277,195762351722988781,94768159461042432,94777495478431605,94801363645662720,95702316768102637,996557791509517,353491277558439313,987514205526265,987654590126360,87563640457223184,94801363645699680,181963791384082669,155474590342247437,346283543995418989,95716479557175289,95697620210751072,155173995047052301,95676093269997817,993711025718784,94801363730521104,94814840652130560,95399389492876896,97988964265377803,184480464019609837,95368968993670381,1895480614356480,95669615119686672,996850210641504,94801363730521489,94814840652130560,95701533999662976,184029586356584459,987164724955597,95416059012010005,97387703238311424,4058207771530752,353491469097705360,1014455898104845,94795100509963536,99282760526979099,403998907324326925,95669888281426957,2039483618136672,987654590521400,1992119641769232,1018369031899160,346304572117551509,97462848070999465,1218864038911584,97387984584181008,99282760526979099,346276032253682701,396774892759375898,346307705394289645,3682492187088384,152512532500959505,83410780485179689,4208322036220416,148185460452446228,122803122988045549,122543969191617504,94768163866139439,95252231033492736,126694151928963085,1292508416094451,375132113894257301,11271820050146321,526690479840963361,8191570086199411,8658475307543629,153070643832731616,346267937420478241,122712331238065269,137180651003426784,158782026261839725,382337414626351117,141046701472982131,7326613008000097,7304069682562870,7289835950813289,11422140366436320,1285395780798049,123955177003547280,152470366313841890,346277349427396628,163771683269877,126619040120364048,1063906345278101,102061831320937054,102135009097484160,122543970118714465,382345944103758159,141046848175961101,65602156952871817,109484336563614739,346282026722723054,398083216772258613,65984135224100081,68832664509666816,65614745916114158,66334883044147212,1291628153227117,912085250477718,530597212264269077,130533480018682462,155098867024336913,95099593259346162,145039649881090274,148185550444779757,15944417423780077,126243315796539456,93944384761024725,1519439729260608,95396258451937296,155098777251889162,15944425581045709,126619007179355149,95294172695714029,15420411110449179,346280387451623441,15718999493857265,389560631159494669,155098867275123953,346268703867274189,122796869079362805,375136003395245005,126782936755758068,1513926967836685,66813930818160528,65608866280134912,66334883044147212,1291628153227117,66285169006087830,97999359155723246,382345976814332160,131394506792601613,155098867024336913,95068429752730866,126619007179355149,73126472103908557,99279625599936768,389560655623311373]
def tc_r0_g4_1 : List ℕ := [73132668923997425,403998623051609100,1502977609231597,1513238298782644,95074193299241904,138577197933943659,97988892318325553,987518598241069,403988796702600248,1315034712446989,7227626676840725,403979106496142413,8192016878946145,382337651014937677,115849767713761,11196706164573072,162312663574734816,526731023671105549,85328884629619,86648951276745840,4208244622595040,145869653777275542,95100376020678624,1017760431921133,346280480099916816,97777055947024629,102283034994673035,353496362523744493,93867669826219123,382346115682546573,137154046921122829,140671123588454401,3982782181330958,106521595471431475,94464108426840393,382349893819351104,101671019093289137,1017585913577481,527328268789664405,1318164890343282,102347257018430742,346277614080291858,1287744053282033,95340788663179544,126543862767444864,126243316055218196,389560688606676885,145893529592092913,124251841628356621,126619040130172416,126619007550457076,2044674101598445,126694184544360728,389566200521688685,987200772758129,155098867275225750,95396258808741901,123747069184869888,102283067918473454,389564113425925742,101671019093289137,66813930818519060,68532108662150400,126543829472955145,382346763467577408,912019977147661,126619039879595285,126844444380096576,95099593263215629,97988858297453101,148185549850274029,346277281253623021,1964082409354485,375138237343160600,97763459592283008,138577197933943659,97988892318325553,375132117534893952,97763484053436480,1014455812843584,382349926434521136,94846096848852013,528080499676773613,65007261275443201,88831375393675502,382347076748973024,912304215880721,527635110271841333,3907634374509812,1018369625556630,346277565160290582,97763457001591296,198983399352538080,147885006891677952,97838572234729536,3607339316282613,94768625467415184,375136003562592973,987448963700753,382377964055519285,97989207778027488,389560972507967345,403998948092067853]
def TR_item_r0_g4 : List ℕ := [tc_r0_g4_0,tc_r0_g4_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g4_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g4 (decR (unp9 TR_item_r0_g4)) = true := by decide +kernel
theorem item_r0_g4 : J0L_g4.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g4_chk

def tc_r0_g5_0 : List ℕ := [151655591423602752,124326986698674313,73652212164842787,375135995697168490,987225064069748,160020741497510836,389560688607561606,123623429200009457,375135904432703437,97763424009841652,382345977069527096,375123380222665741,382346796082517569,2039191531390193,123623396754970904,95324244735118633,1964082409353798,1294079124134168,94775147205094513,148185452547058272,382349956715054989,95209977195059828,137107855559324544,7973627466571789,73157327229350113,126393604941654634,389560688606676885,360704990077868273,155098899920979189,534846799447485037,137215858711588030,97805227059592800,1469238001832928,7296949909370933,981627362399523,25248643511060496,43434879141335041,65057425635419238,43360105726486369,7289824446481549,346267829679119328,1287744053282033,95340788663179544,7302429818381184,382352304733619814,152479012359363185,155249156693311508,1290793519300621,990620763182741,145298633070303893,44571175493787675,126694209682704401,389560655992653041,95397823984261361,95396257615873536,14578888463052017,981631710351377,1504468718422032,403985233598110322,12706898579929344,11121431001449577,97763424054018918,382345977069527096,382337276097438733,126844444379981377,95099593263215629,97988858297453101,978464713468141,155098865995013044,403998623422710925,346275004883753197,346280321292127202,7973337997366563,97688282569275264,1507982892627840,123655380221363478,130827805090594861,375135904432246082,97989183304455750,195793558712054796,15461954386924800,382345919432885474,353491469101522970,1543598464361485,137154649833309842,137141537575118785,375133213534500961,43359441716699149,389560980668221457,346306136908559341,12860359889647104,101145629705320032,72215040427214018,248925218466913,18410573629154357,912304215448130,527635110271841333,7302429852697844,1018369627326054,360705356739967254,1018369343356416,2072743743255605,389566435508510360,95369301136447501,95095678651863744,15790581216037035,1279042622539982,987448963258996,382377964055519285,97989207778027488,47191007795408753,1995250667619558,238908617183288,181888646540647348,979370352969315,95324244741413812,1287744054167139,123956742520048273,989496470367459,115466168189413686,119630545632092173,1212624020571373,94996700277131665,977666224030765,115498684148327572,8473361326792705,977770563753216,117339307824227476,180423454071518209,87877302239353,7309009023872401,11196575663837201,7326612998047984,7329745047762816,120908691544965232,8191568522474497,115498684137715200,7966135552808544,382337267859256331,144354299925242977,95701740888943981,124553203030365792,1290793183110147,80178484894057109,119029411935959054,79260158684529998,534815428408355147,80112136995377182,1214844761139360,7300089770887733,678149391054422986,116640727763614762,375135995071010400,72158926387438580,767967820776398,145037639319387126,527373753413373898,130643841474156498,95670305656492049,1363710848726027,72215000500163479,991138853055178,382346760166707601,94801362881081585,990784941808233,124179827904305814,22939116574935267,184029561898951693,145562529494827313,126769295825303520,94767810329937133,97988972415248640,996556931196781,22939116567747985,95697619871012448,123696954819009123,126694185168167808,101746196540938903,94540006023129044,76347178826859477,527373753413373898,131393724031227858,76347146851227658,97763424026721234,80336887382017304,375136003635144672,991114646678228,95143883200139665,987200687823089,97988972402858645,123620262121046893,94467291340724521,184029594502953024,188548491223601005,686585356052736,95324245091242004,148185583437800468,375132864666010865,1287779764037876,95071861336017553,116710076318341707,97988884249532945,987518768110093,403988796702572600,1240672467603469,93855957506953493,403979081865095040,8192016878918497,113501239824397,11271842738537621,375135900269640288,346267795035976705,382337394495580032,93857004922067809,10896123309244417,115538968049716330,391467347944368384,124553203380937741,126619040130209376,101757338536874263,120918973445232877,80177881758552576,81692624094189793,115510009748645856,1210156113209857,1020386356624944,396777224727576631,123395618497260937,123651466685449454,1916974978196352,389558375534390602,353489586442583053,389558282879607658,1018368830656529,97688315438992722,94771266031056480,527601589960531985,375132864412976369,124553203720346228,124553203380937741,126619064591390304,126619007552226545,2042325828229357,996557784045848,353494408589598097,542032481007011065,101985619533725294,126634979225992529,1916974979938368,94570449330623818,834876462072789,1285395155077105,94801362322785268,94768159499085792,1288566100915211,1015238006048404,382346795827714712,987514205526257,987654250387736,94771274184743860,95099593089554016,144288198762651674,1315817589183360,1318165268006164,542062119379895958,123851958388901104,1020717544265968,181364980856390934,3682492187304977,1110843803724433,527679841277925744,11196581792366608,123623295610153066,346308485036923120,97688315438950368,97763749059257952,389560693328142353,97462878659334157,1516601414619744,987489768998165,353491274550217304,542032772417819232,101985619533725294,97838604679801169,97989183304459872,195793558712054795,94814808075146496,83035056915998592,375138240983972832,156993141075740276,155098915525509133,155098865737516921,389566953255188077,184029595575249137,184029593558870989,996625971608557,979255228587024,126619007515188240,95099593263215629,97988858297453101,184029594556033261,382345195021665517,94767813595737329,534818620167084401,987518768109563,403988796702517304,97763398610872611,138057731032476981,346277247933777408,353491086052907253,123924072996367609,95099593296508896,97988890874476512,389560693327747693,95074935286626545,181963008449349120,353494405534510953,15189622914144889,382346792816838545,987165062038769,123623742632814872,73135808109021421,382346792452776962,126619007550457073,403988450837254381,346277285977348333,912056024946933,188551911297146257,145871717770815744,124180611012518496,98029455663069133,97988857908682765,7907492724660480,7441686716070144,14578880233453056,11196706131403777,14655652151515104,375131331171681122,65057423435080721,382349792068365430,82784924467305,21868084518110360,7440125446333634,346274054962947363,75821058866488513,382337691781805664,693914781466473,7947352494057367,162312664190400480,7966199496001827]
def tc_r0_g5_1 : List ℕ := [403991483769123849,152806846128846912,184029593559015281,996850210499533,98029455662619838,97988857908682765,678676231052544,181963008201546005,686653886813475,383655425196121104,95099593263234061,146169948526610029,990784945387488,375132835657407126,21760666658030688,990620766545089,155098899890137396,993711025548593,184029628133608468,73135808108808401,382349923847997329,95068425116837873,95396258452665325,95396258132559744,73135808108808409,126619040130209376,725617716555029,1018804448656272,382343953837114421,93932525043745641,72897528267076625,130916241477698605,72897528251709408,1287744053282033,95340788663179544,126543862767444864,126243316055218196,146194891345218165,14585991317185549,117010655935857908,145893529595708928,123916111920119821,95099593265543136,97988858259568608,146169948526610996,94585924770854880,403979127220966272,148260726130812193,375132921151592461,346282677802719476,375132932228111253,353496565357399413,123398059761720217,126619043361518609,94770941361095924,346277338664142741,180580079482307829,184029595108402196,145596864131353549,95099593263215629,403999462919505133,95100376356902125,95716545694285841,93932582677452384,181888645779887712,996625971562477,95396257608719376,126619007552226545,403999405809398797,527902136374396141,375132865088029933,836943382417652,94768159472540309,95071861336017517,94801801738518986,1020717270766848,83152558606328,77517569959064,7365759125603472,116632355535456,14580454706086901,1543599307551754,8874922182581185,8006830875592803,11422010734917888,14580453914339434,21867928918225921,14540509467131905,353489120813500609,527407326430987873,76121712980656225,382337347358094337,21884733664192609,752311866074306,152512529104696373,375132932228109603,16316761431428469,353488829445145826,97927345442646265,75745993106264042,4133071848600590,72933457951163338,1287653044060128,80337645297793972,396778473762449376,95066015868711953,97988890874476512,389560693327747693,152482167681833201,155098866942885905,124517270921859085,95697620214290016,95071845028488394,94771266031057056,97988972751839245,155098867275225709,346269421711577101,73135808109021429,460046461689160706,389564113425925742,987139967473841,80340022016337173,382349899424983008,984791609588753,382346795827714712,987514205526257,987654250387736,80343482605067188,95697620125779456,97988964261884939,121069]
def TR_item_r0_g5 : List ℕ := [tc_r0_g5_0,tc_r0_g5_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_g5_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g5 (decR (unp9 TR_item_r0_g5)) = true := by decide +kernel
theorem item_r0_g5 : J0L_g5.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g5_chk

def TR_item_r0_g6 : List ℕ := [156993457372399488,22325426316066829,3607047226000611,72928761635130006,346283611216008386,979255228907533,3983103793162512,123656949341606165,82959911743510825,97763484732996576,14585933298522123,97988770087521218,94008603769432128,984004002233856,75821156711434512,382347084875429472,128132427492583392,1014455388542989,94008501975123792,15217595336984185,382377964175329169,181368113246504173,95096461291545613,2039516236583904,987654250782776,864948424606992,1315817592719861,65603086388039957,216568802261551394,403988764088033282,346280745141929009,75821156711440241,15865797266474218,216568802262436706,403988764088033282,979258533103597,97763457001587600,148486161438577824,530672316547033056,65377569666347241,375132830478059810,25248775673401357,124522315978900707,123426032142998112,396774876455433236,375160154552333293,353491086053228553,542060553581650954,72822380030393198,15111538671339849,16683716008701129,382347076748973024,80337645297792017,97988890909709280,375132899952942025,146213818501068864,14585994352387680,346279694415299828,122869098881630228,97763749061391377,382352588650340365,15180822251373613,94533674741582788,375132924583995264,1014455796823021,1504478911057968,382349923249915153,145866563511579665,22358697581864448,15217595336984473,382377964175328881,1321297491789037,997047374710422,83035052501134321,1014455473104480,396774586982625168,4208327179080672,97462845077973272,191544055937736576,94590910250280192,14579671230867664,1020716355078346,152509397697037590,717010212345123,789803715744144,73249801702107793,101681876638025582,15180887002448905,382338295314204867,1320513542263296,382345194053846932,128132427492583392,124224867988346893,22358697581864448,15217595336984185,382379529690908561,152512530087150829,346269423986196493,126318338270135545,72822380030399533,375136002883078857,94765436877477905,3982762478670816,404022000972395573,1017586242931309,864948419298390,49547765]
set_option maxHeartbeats 0 in
theorem item_r0_g6_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g6 (decR (unp9 TR_item_r0_g6)) = true := by decide +kernel
theorem item_r0_g6 : J0L_g6.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g6_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (101376, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(101376, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 101376 3 0 66560 34816 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (10485770, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(10485770, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10485770 3 0 8388610 2097160 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (9437472, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(9437472, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437472 3 0 8388640 1048832 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (9446400, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(9446400, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9446400 3 0 8389632 1056768 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (12595200, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(12595200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12595200 3 0 8392704 4202496 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rok_0_5 : rok (10813440, 3) = true := by decide +kernel
  have rfe_0_5 : RF mm TT true [(10813440, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 10813440 3 0 8454144 2359296 ones_lit_0_5 RL_lit_0_5 bz_lit_0_5
      (fun _ he => by simp at he) rok_0_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_5
  have rok_0_6 : rok (12976128, 3) = true := by decide +kernel
  have rfe_0_6 : RF mm TT true [(12976128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 12976128 3 0 8519680 4456448 ones_lit_0_6 RL_lit_0_6 bz_lit_0_6
      (fun _ he => by simp at he) rok_0_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_6
  have rok_0_7 : rok (9437193, 3) = true := by decide +kernel
  have rfe_0_7 : RF mm TT true [(9437193, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 9437193 3 0 8388609 1048584 ones_lit_0_7 RL_lit_0_7 bz_lit_0_7
      (fun _ he => by simp at he) rok_0_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_7
  have rok_0_8 : rok (163845, 3) = true := by decide +kernel
  have rfe_0_8 : RF mm TT true [(163845, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 163845 3 0 131073 32772 ones_lit_0_8 RL_lit_0_8 bz_lit_0_8
      (fun _ he => by simp at he) rok_0_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_8
  have rok_0_9 : rok (6150, 3) = true := by decide +kernel
  have rfe_0_9 : RF mm TT true [(6150, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 6150 3 0 4098 2052 ones_lit_0_9 RL_lit_0_9 bz_lit_0_9
      (fun _ he => by simp at he) rok_0_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_9
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rf_append rfe_0_4 (rf_append rfe_0_5 (rf_append rfe_0_6 (rf_append rfe_0_7 (rf_append rfe_0_8 (rfe_0_9)))))))))
  have rok_1_0 : rok (709653, 5) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(709653, 5)] base.toFinset :=
    rf_entry_lit (RL0) [163845] 709653 5 0 136193 573460 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (743446, 5) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(743446, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6150] 743446 5 0 200706 542740 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (236551, 6) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(236551, 6)] base.toFinset :=
    rf_entry_lit (RL0) [101376, 163845, 6150] 236551 6 0 201731 34820 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rok_1_3 : rok (642067, 5) = true := by decide +kernel
  have rfe_1_3 : RF mm TT true [(642067, 5)] base.toFinset :=
    rf_entry_lit (RL0) [101376] 642067 5 0 66563 575504 ones_lit_1_3 RL_lit_1_3 bz_lit_1_3
      (rf0) rok_1_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_3
  have rok_1_4 : rok (473102, 5) = true := by decide +kernel
  have rfe_1_4 : RF mm TT true [(473102, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6150] 473102 5 0 200706 272396 ones_lit_1_4 RL_lit_1_4 bz_lit_1_4
      (rf0) rok_1_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_4
  have rok_1_5 : rok (7347207, 5) = true := by decide +kernel
  have rfe_1_5 : RF mm TT true [(7347207, 5)] base.toFinset :=
    rf_entry_lit (RL0) [6150] 7347207 5 0 5123 7342084 ones_lit_1_5 RL_lit_1_5 bz_lit_1_5
      (rf0) rok_1_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_5
  have rok_1_6 : rok (11545611, 6) = true := by decide +kernel
  have rfe_1_6 : RF mm TT true [(11545611, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 9446400, 9437193] 11545611 6 0 8389635 3155976 ones_lit_1_6 RL_lit_1_6 bz_lit_1_6
      (rf0) rok_1_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_6
  have rok_1_7 : rok (371723, 5) = true := by decide +kernel
  have rfe_1_7 : RF mm TT true [(371723, 5)] base.toFinset :=
    rf_entry_lit (RL0) [101376] 371723 5 0 66563 305160 ones_lit_1_7 RL_lit_1_7 bz_lit_1_7
      (rf0) rok_1_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_7
  have rok_1_8 : rok (7569415, 5) = true := by decide +kernel
  have rfe_1_8 : RF mm TT true [(7569415, 5)] base.toFinset :=
    rf_entry_lit (RL0) [163845] 7569415 5 0 196611 7372804 ones_lit_1_8 RL_lit_1_8 bz_lit_1_8
      (rf0) rok_1_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_8
  have rok_1_9 : rok (11894795, 6) = true := by decide +kernel
  have rfe_1_9 : RF mm TT true [(11894795, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 10813440, 9437193] 11894795 6 0 8454147 3440648 ones_lit_1_9 RL_lit_1_9 bz_lit_1_9
      (rf0) rok_1_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_9
  have rok_1_10 : rok (15138830, 6) = true := by decide +kernel
  have rfe_1_10 : RF mm TT true [(15138830, 6)] base.toFinset :=
    rf_entry_lit (RL0) [10485770, 10813440, 12976128] 15138830 6 0 8585218 6553612 ones_lit_1_10 RL_lit_1_10 bz_lit_1_10
      (rf0) rok_1_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_10
  have rok_1_11 : rok (15153152, 6) = true := by decide +kernel
  have rfe_1_11 : RF mm TT true [(15153152, 6)] base.toFinset :=
    rf_entry_lit (RL0) [12595200, 10813440, 12976128] 15153152 6 0 8589312 6563840 ones_lit_1_11 RL_lit_1_11 bz_lit_1_11
      (rf0) rok_1_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_11
  have rok_1_12 : rok (7576576, 5) = true := by decide +kernel
  have rfe_1_12 : RF mm TT true [(7576576, 5)] base.toFinset :=
    rf_entry_lit (RL0) [101376] 7576576 5 0 201728 7374848 ones_lit_1_12 RL_lit_1_12 bz_lit_1_12
      (rf0) rok_1_12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_12
  have rok_1_13 : rok (439309, 5) = true := by decide +kernel
  have rfe_1_13 : RF mm TT true [(439309, 5)] base.toFinset :=
    rf_entry_lit (RL0) [163845] 439309 5 0 136193 303116 ones_lit_1_13 RL_lit_1_13 bz_lit_1_13
      (rf0) rok_1_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_13
  have rok_1_14 : rok (13645216, 6) = true := by decide +kernel
  have rfe_1_14 : RF mm TT true [(13645216, 6)] base.toFinset :=
    rf_entry_lit (RL0) [9437472, 9446400, 12595200] 13645216 6 0 8393760 5251456 ones_lit_1_14 RL_lit_1_14 bz_lit_1_14
      (rf0) rok_1_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_14
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rf_append rfe_1_2 (rf_append rfe_1_3 (rf_append rfe_1_4 (rf_append rfe_1_5 (rf_append rfe_1_6 (rf_append rfe_1_7 (rf_append rfe_1_8 (rf_append rfe_1_9 (rf_append rfe_1_10 (rf_append rfe_1_11 (rf_append rfe_1_12 (rf_append rfe_1_13 (rfe_1_14))))))))))))))
  have rok_2_0 : rok (777239, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(777239, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [709653, 743446, 236551, 642067] 777239 7 0 201731 575508 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rok_2_1 : rok (506895, 7) = true := by decide +kernel
  have rfe_2_1 : RF mm TT true [(506895, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 473102, 371723, 439309] 506895 7 0 201731 305164 ones_lit_2_1 RL_lit_2_1 bz_lit_2_1
      (rf_append (rf0) rf1) rok_2_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_1
  have rok_2_2 : rok (15153166, 7) = true := by decide +kernel
  have rfe_2_2 : RF mm TT true [(15153166, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [15138830, 15153152] 15153166 7 0 8589314 6563852 ones_lit_2_2 RL_lit_2_2 bz_lit_2_2
      (rf_append (rf0) rf1) rok_2_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_2
  have rok_2_3 : rok (7576583, 7) = true := by decide +kernel
  have rfe_2_3 : RF mm TT true [(7576583, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [236551, 7347207, 7569415, 7576576] 7576583 7 0 201731 7374852 ones_lit_2_3 RL_lit_2_3 bz_lit_2_3
      (rf_append (rf0) rf1) rok_2_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_3
  have rok_2_4 : rok (29197179, 7) = true := by decide +kernel
  have rfe_2_4 : RF mm TT true [(29197179, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11894795, 10485770, 9437472] 29197179 7 0 8454243 20742936 ones_lit_2_4 RL_lit_2_4 bz_lit_2_4
      (rf_append (rf0) rf1) rok_2_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_4
  have rok_2_5 : rok (28340091, 7) = true := by decide +kernel
  have rfe_2_5 : RF mm TT true [(28340091, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [11545611, 10485770, 9437472] 28340091 7 0 8389731 19950360 ones_lit_2_5 RL_lit_2_5 bz_lit_2_5
      (rf_append (rf0) rf1) rok_2_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_5
  have rf2 : RF mm TT true RL2 base.toFinset := rf_append rfe_2_0 (rf_append rfe_2_1 (rf_append rfe_2_2 (rf_append rfe_2_3 (rf_append rfe_2_4 (rfe_2_5)))))
  exact rf_append (rf_append (rf0) rf1) rf2

theorem r_hmm : mm = mm_lit := by decide +kernel
theorem r_hz : zers = zers_lit_r := by decide +kernel
theorem r_ho : ones = ones_lit_r := by decide +kernel
theorem r_hR : RR = RR_lit_r := by decide +kernel
theorem r_hb : base = base_lit_r := by decide +kernel

set_option maxHeartbeats 0 in
theorem chk : J0.all (sJ mm TT ones zers RR) = true := by
  have chk_J0L : J0L.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
    rw [J0L_eq, J0L_lit]
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨item_r0_g0, (exN_ok 1 J0L_g1 (item_r0_ex1)), item_r0_g2, item_r0_g3, item_r0_g4, item_r0_g5, item_r0_g6⟩
  exact chk_rlit 0 mm_lit zers_lit_r ones_lit_r RR_lit_r base_lit_r r_hmm r_hz r_ho r_hR r_hb chk_J0L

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123577__k10.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123577__k10.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123577__k10

theorem PEqualNP.Outside.V_meta_123577__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8590435 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123577__k10.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123577__k10.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
