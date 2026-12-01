import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123839__k9

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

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
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997985 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123839__k9.Sup.C0, PEqualNP.Outside.V_meta_123839__k9.Sup.m0, PEqualNP.Outside.V_meta_123839__k9.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123839__k9.Sup.eval_eq_outM u v]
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

def TAB : ℕ := 15997985
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RL0 : List (ℕ × ℕ) := [(295200, 3), (304128, 3), (337920, 3), (405504, 3), (294921, 3)]
def RL1 : List (ℕ × ℕ) := [(371723, 6), (439712, 6), (14070784, 5)]
def RL2 : List (ℕ × ℕ) := [(14071200, 7)]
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
  jobs0N ones zers mm RR base (9)

def J0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  J0all.filter fun j => !(skipJ mm TT ones zers RR j)

def ones_lit_0_0 : List ℕ := [5, 18]
def RL_lit_0_0 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_0 : List ℕ := [288, 294912, 32800, 262400, 0, 295200]
def EJ_0_0 := exN 295200 262176 ones_lit_0_0 33024 RL_lit_0_0 0
  ((jobs0N ones_lit_0_0 33024 295200 RL_lit_0_0 bz_lit_0_0 3).filter
    fun j => !(skipJ 295200 262176 ones_lit_0_0 33024 RL_lit_0_0 j))
def ones_lit_0_1 : List ℕ := [10, 18]
def RL_lit_0_1 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_1 : List ℕ := [9216, 294912, 33792, 270336, 0, 304128]
def EJ_0_1 := exN 304128 263168 ones_lit_0_1 40960 RL_lit_0_1 0
  ((jobs0N ones_lit_0_1 40960 304128 RL_lit_0_1 bz_lit_0_1 3).filter
    fun j => !(skipJ 304128 263168 ones_lit_0_1 40960 RL_lit_0_1 j))
def ones_lit_0_2 : List ℕ := [11, 18]
def RL_lit_0_2 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_2 : List ℕ := [10240, 327680, 67584, 270336, 0, 337920]
def EJ_0_2 := exN 337920 264192 ones_lit_0_2 73728 RL_lit_0_2 0
  ((jobs0N ones_lit_0_2 73728 337920 RL_lit_0_2 bz_lit_0_2 3).filter
    fun j => !(skipJ 337920 264192 ones_lit_0_2 73728 RL_lit_0_2 j))
def ones_lit_0_3 : List ℕ := [12, 18]
def RL_lit_0_3 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_3 : List ℕ := [12288, 393216, 135168, 270336, 0, 405504]
def EJ_0_3 := exN 405504 266240 ones_lit_0_3 139264 RL_lit_0_3 0
  ((jobs0N ones_lit_0_3 139264 405504 RL_lit_0_3 bz_lit_0_3 3).filter
    fun j => !(skipJ 405504 266240 ones_lit_0_3 139264 RL_lit_0_3 j))
def ones_lit_0_4 : List ℕ := [0, 18]
def RL_lit_0_4 : List (ℕ × ℕ) := ([] : List (ℕ × ℕ))
def bz_lit_0_4 : List ℕ := [9, 294912, 32769, 262152, 0, 294921]
def EJ_0_4 := exN 294921 262145 ones_lit_0_4 32776 RL_lit_0_4 0
  ((jobs0N ones_lit_0_4 32776 294921 RL_lit_0_4 bz_lit_0_4 3).filter
    fun j => !(skipJ 294921 262145 ones_lit_0_4 32776 RL_lit_0_4 j))
def ones_lit_1_0 : List ℕ := [0, 10, 11, 18]
def RL_lit_1_0 : List (ℕ × ℕ) := [(304128, 3), (337920, 3), (294921, 3)]
def bz_lit_1_0 : List ℕ := [11, 11264, 360448, 33793, 67586, 270344, 0, 371723]
def EJ_1_0 := exN 371723 265217 ones_lit_1_0 106506 RL_lit_1_0 0
  ((jobs0N ones_lit_1_0 106506 371723 RL_lit_1_0 bz_lit_1_0 6).filter
    fun j => !(skipJ 371723 265217 ones_lit_1_0 106506 RL_lit_1_0 j))
def ones_lit_1_1 : List ℕ := [5, 10, 12, 18]
def RL_lit_1_1 : List (ℕ × ℕ) := [(295200, 3), (304128, 3), (405504, 3)]
def bz_lit_1_1 : List ℕ := [416, 13312, 425984, 33824, 135296, 270592, 0, 439712]
def EJ_1_1 := exN 439712 267296 ones_lit_1_1 172416 RL_lit_1_1 0
  ((jobs0N ones_lit_1_1 172416 439712 RL_lit_1_1 bz_lit_1_1 6).filter
    fun j => !(skipJ 439712 267296 ones_lit_1_1 172416 RL_lit_1_1 j))
def ones_lit_1_2 : List ℕ := [10, 12, 18, 20, 22, 23]
def RL_lit_1_2 : List (ℕ × ℕ) := [(304128, 3), (405504, 3)]
def bz_lit_1_2 : List ℕ := [13312, 425984, 13631488, 1082368, 4329472, 8658944, 0, 14070784]
def EJ_1_2 := exN 14070784 13898752 ones_lit_1_2 172032 RL_lit_1_2 0
  ((jobs0N ones_lit_1_2 172032 14070784 RL_lit_1_2 bz_lit_1_2 5).filter
    fun j => !(skipJ 14070784 13898752 ones_lit_1_2 172032 RL_lit_1_2 j))
def ones_lit_2_0 : List ℕ := [5, 10, 12, 18, 20, 22, 23]
def RL_lit_2_0 : List (ℕ × ℕ) := [(439712, 6), (14070784, 5)]
def bz_lit_2_0 : List ℕ := [416, 13312, 425984, 13631488, 1082400, 4329600, 8659200, 0, 14071200]
def EJ_2_0 := exN 14071200 13898784 ones_lit_2_0 172416 RL_lit_2_0 0
  ((jobs0N ones_lit_2_0 172416 14071200 RL_lit_2_0 bz_lit_2_0 7).filter
    fun j => !(skipJ 14071200 13898784 ones_lit_2_0 172416 RL_lit_2_0 j))
def mm_lit : ℕ := 33554431
def zers_lit_r : ℕ := 17556446
def ones_lit_r : List ℕ := [0, 5, 10, 11, 12, 18, 20, 21, 22, 23]
def RR_lit_r : List (ℕ × ℕ) := [(295200, 3), (304128, 3), (337920, 3), (405504, 3), (294921, 3), (371723, 6), (439712, 6), (14070784, 5), (14071200, 7)]
def base_lit_r : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416, 0, 33554431]
def J0L : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (jobs0N ones_lit_r zers_lit_r mm_lit RR_lit_r base_lit_r (9)).filter
    fun j => !(skipJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r j)
def J0L_g0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(8, 1, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex0 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g0
def J0L_g1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(8, 2, [31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_g2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(8, 1, [31744, 1015808, 32505856, 1082401, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex2 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g2
def J0L_g3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(8, 2, [31744, 1015808, 32505856, 1082401, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_ex3 := exN mm_lit TT ones_lit_r zers_lit_r RR_lit_r 1 J0L_g3
def J0L_g4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [(8, 3, [31744, 1015808, 32505856, 1082401, 8659208, 17318416], ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), (RR_lit_r.map fun _ => 0))]
def J0L_lit : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (J0L_g0 ++ (J0L_g1 ++ (J0L_g2 ++ (J0L_g3 ++ J0L_g4))))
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
      ((jobs0N o_lit z_lit m_lit R_lit b_lit (9)).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    J0.all (sJ mm TT ones zers RR) = true := by
  have h1 := exN_ok d_r _ h
  unfold J0 J0all
  rw [hm, hz, ho, hR, hb]
  exact h1

set_option maxHeartbeats 0 in
theorem item_e_0_0 : EJ_0_0.all (sJ 295200 262176 ones_lit_0_0 33024 RL_lit_0_0) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_1 : EJ_0_1.all (sJ 304128 263168 ones_lit_0_1 40960 RL_lit_0_1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_2 : EJ_0_2.all (sJ 337920 264192 ones_lit_0_2 73728 RL_lit_0_2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_3 : EJ_0_3.all (sJ 405504 266240 ones_lit_0_3 139264 RL_lit_0_3) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem item_e_0_4 : EJ_0_4.all (sJ 294921 262145 ones_lit_0_4 32776 RL_lit_0_4) = true := by decide +kernel

def TR_item_e_1_0 : List ℕ := [7289847885800544,7289048778098832,14505692373034275,7290622533657794,14655582336047617,360770725324219586,7289843681544291,21716852502988896,14690806563986113,7289052770470033,14540516940967011,8114075530896482,353632765192382590,7289831536317218,346344499132282561,10822533118235330,3758032422291698,346419660228240675,14617243512686595,14504526601961520,21906267956555043,116848641248144158,3647264040442370,21831143294882559,3835146507512931,136914142571818083,18036309238235343,349911934278617283,346344898705173795,10971924347593730,10822800665949794,368060552694752449,18185828080592016,25436888694337344,25286224116575234,18036317478233330,136953671799481538,21867521317226787,25325374068090145,7289839818349297,360845105060719390,21793566887041587,18223783807509793,353743908744738817,86418808468153536,360921398044575937,14615669885419011,79214395080591458,86456800591345167,7289839773757249,188661106418785,109033463770693777,86456781446072880,86454831507416257,14579663069196097,8114076419162353,371591953344907778,109033586796340321,346417707625192081,346343329261804081,7290997646681136,357089530350998114,109033463686220018,371591658401379986,7440129100293312,10822425721929552,14579676403416579,14580148130040144,21869494604974274,371779035306095389,21794349771353139,14468103872252785,14690814677019842,3796783265889855,22542278800366143,681750749232296062,15414051201989867,94680820845822192,346530518386137214,364339828799106387,14512313433374547,346531594633759010,346494796971393267,346418853180918003,364564768763068464,364339327182944306,349950672635019456,361681048002581043,3869964278434128,346493214998429378,10934351845839696,678108165514437406,14542482076288434,10896004825860336,7365750971811938,354616659159828579,14578097554856787,7326736829457603,360770721373561630,7290214760181025,7291417605193825,25326153002516065,3720464168592531,353558778229587649,7454186125604451,21719188629808464,371779035249779808,346307314312544403,371515645707664944,349911921919293264,7290214760628051,347478690664562785,14578876194181731,7289831577908929,21717712595091602,7404497523976318,371781383650997858,530484950631214176,349911522301073232,357089023929890355,357126196942808208,7441682681230849,21869869506969697,353594010359522595,364379255133719376,94606083742777347,226241550112798,7289930226522142,364339705344795745,79212829565026131,364565155810747501,25512041626748931,371779035293574338,3684844526496819,21905089443616798,346267792943097001,79202976168591696,3870358124843533,7326625144831681,346343732722639873,10898756623862593,353556845754679393,360770354200037616,7440903787534849,10821638846113010,25400107223460961,7214694941343891,10821651074482275,371516436489549409,86419199719651010,7327012614939745,353631975127124066,371591581237355664,21718422096749856,21831139524584784,10822413447959376,349874754638584656,346492460909150305,349949898031573825,346379715290557776,10858832156371824,346343032433738019,3869979145519440,7215860925638782,14503816761034851,353558484400887838,77647772138498,440198724604751199,353482467457314625,678257286263940289,678108561689356522,7365065718999466,150297820554242,10897953566607649,14503743631402129,136913747000242033,136925626640771905,2829121]
set_option maxHeartbeats 0 in
theorem item_e_1_0_chk : chkJobsTN 371723 265217 ones_lit_1_0 106506 RL_lit_1_0 false EJ_1_0 (decR (unp9 TR_item_e_1_0)) = true := by decide +kernel
theorem item_e_1_0 : EJ_1_0.all (sJ 371723 265217 ones_lit_1_0 106506 RL_lit_1_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_0_chk

def TR_item_e_1_1 : List ℕ := [14579654958729408,14578089314872560,7365375815427169,14580454065988705,7289831620836866,360770733561111649,7289851836165217,7364197518280896,7326629517178561,14578093309004017,21829565718144097,51472603256399043,353708700937584862,7364984523674403,346418086518250178,10823315876025027,3758823333817682,346342933742340193,21906267828710401,21794333420077104,7328186711387233,124062537038037790,3647264040451587,360807535196053054,11047068925535331,3797549503423539,21680837492384542,350100171219576144,10971920270734896,7289831534114306,25250225369490674,21755990476966032,14653641749451555,349876401181360466,346494788667712658,21831905752418448,368174064806194512,3684449325590302,21754433115104353,7442098438136977,616014684371041,7289456675471043,357165346934596707,346423704221132114,7216635614630497,10823200367608030,346494401578022593,109033463814516003,371779051684765726,14655632275013854,353708700851718338,678108947976152067,371602608855369130,353707909941133534,21869528064852190,678642377026397475,18046570405064364,679241969661860689,3872722916239786,18149617631688195,25251395386397186,22777452658289858,678108169550928528,51472994634861994,14653234147595089,21719588207542369,108657744193004688,678108564751445281,21869495456938661,678182139989959971,679238056810691813,3872722745476517,681789104192351521,21869474260461802,43135445750049889,3796783096020495,347398849666096702,7295408435745651,94756068575138305,349911546721884382,21877403304416064,7329352691359294,349885735939823425,51472601134382930,10971928171423009,7291419514928976,21867129854295888,371516428207526448,349876401181364978,678333995212631090,678107382503916197,51923863035907308,150301898740560,14616049202675810,350137859100203665,360921399162845187,21718422391385330,227024392730208,678369235409160483,21869881949907370,109634638103571744,3871643945739408,346342933658732738,11048234994321506,7289835611858113,21719188674492001,360845136571530814,353594410016463361,10822476042141985,7214686788077617,11086618535313409,349911522555674112,371555945204203347,50946631084146238,371781383565671998,346418869402976354,43134260835465218,21793599965117959,50946631084542147,678108177617504354,93631147289819909,678333232839163399,371554380287097509,351828492094739283,346304967910841235,43133476835114544,25400510703747175,681715121271035712,7364976242541221,7289835611862530,18040267531630177,7823652174757438,364303694282660449,7289930226522142,94605778909200481,50946589894321249,371780600807882302,8199372653475841,364565155773634370,346797691683499009,43138613303110803,7254236651770375,94605676141377026,14560085927711233,346380106414634544,349884211180018416,7254208415844865,14579255424328850,10821650990441568,7327408197271582,43134658998543361,371521161236381191,14578093308119232,10972315599971427,353557237218522626,21718006384080578,7440895719622657,14583609133226498,189456220440914,7365808979523074,681865031784190563,14579259376454316,7364972418287954,678182523216030816,371516444643272933,371516807568623712,7327004382636914,678294074269408080,10858815677114130,681750744897955105,7290218796328722,10858432462672704,93630775690128720,7214736131573863,7369770419481793,678262861632329758,678107126123818661,7300830657006354,15409353627271390,43133109791359198,7369819341843559,80729882810398,7750068740104222,7440170374988065,678182922748625184,43133925585153701,21792767861597287,227889617698366,109634729150907166,66841871134]
set_option maxHeartbeats 0 in
theorem item_e_1_1_chk : chkJobsTN 439712 267296 ones_lit_1_1 172416 RL_lit_1_1 false EJ_1_1 (decR (unp9 TR_item_e_1_1)) = true := by decide +kernel
theorem item_e_1_1 : EJ_1_1.all (sJ 439712 267296 ones_lit_1_1 172416 RL_lit_1_1) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_1_1_chk

set_option maxHeartbeats 0 in
theorem item_e_1_2 : EJ_1_2.all (sJ 14070784 13898752 ones_lit_1_2 172032 RL_lit_1_2) = true := by decide +kernel

def TR_item_e_2_0 : List ℕ := [367984613001480384,165769437589019472,15569823180575239,347258740014863041,346381700509063966,136951443111034611,371703894663780879,7329356683216030,681901409471413056,681902192308636919,371628474216728178,15569822979468146,15720108385222850,361826645040442229,681750864738980402,52224466532126322,108658159778714160,349913925482715985,14579769405095472,109634745458783477,357127407684559921,136951410495665905,165808887911949325,124062425564345863,357205650734656368,124062825153309504,350105046728269632,52224442112964578,109033883603596946,109634625831873363,354017070729208606,346803175065328369,347410591436224561,678650208805896432,364642657409876662,679398525595271090,382493223939393138,678726132152376051,681976562409033140,350025802109173170,679248231599430146,124062833252450998,357352537648255537,679248231597227664,368528617263541942,109784915412401714,59513494711325186,364569457473239088,7215869163410258,1143597115593601,151381072125962494,93669897315493071,172983602131978765,350100179287036424,361838386689827329,94756381607116946,375197746217186160,349911625282371312,349880403389064339,349949890735852272,109033856052448081,79240528646092848,347252477781358189,681903485096836656,14579769405064428,682165693242999024,350063496006452460,94756356936916800,349884227529492674,371602568089391667,349911913903248242,18487189967689587,3694005081437046,364415632938459649,1143596911776577,18072379114983937,354616658960845633,357125434397692563,357098123321147614,79240243667351377,678726132155011599,18524358594478871,369204133118460098,94230343702241136,108658159778709651,385981104061339678,371628742377977905,357201742292858978,109033522585736019,346457603638372126,172983332699054110,79240157081326088,1143597198795277,354467939259361534,357502329269734082,678146542015892305,349880403389525783,347252477740785694,79202687431491217,109033855149164751,173021960346183934,357128162477591048,93673036668545278,3949408516395853,346457619860936926,79240528646092848,679241969577377389,3872731070879156,357089531200406686,93670704497470321,52224038301422413,165769733802180674,350362778230158151,14439704018383732,93630796285893170,681978152350605133,361838386435037975,346427552845288083,349914258448206864,59513181681553922,357168653058101813,368528613189318288,678145762180003056,681751157776792812,3871948143210166,385986089134662622,15047719484195998,360846648879487829,681753468753257474,349986720512803493,357126205067541361,346797695644535664,681976594982794801,187919453916394,346797695506863169,14579275603433280,353558007575401009,76347428944752,7402931838582334,349949890734082704,123611953433430577,79241311387957296,346801609295378509,371553605170361856,361300631918018590,382524355210116670,50947014013765826,350287250117262910,94605684336686641,678143784778684274,51322305606599429,371555163558922896,347554622427171649,58160535027651696,14580091097731632,51322355248260336,346872836177846832,354015501052165681,51322301616453168,349986729770745886,51322355248251123,18147860212930368,681976594993056624,681825934999093942,354017070729530602,346803175065328561,172983626001266736,681714775834237448,50946993461772972,346454876274250560,350137010008489534,346886930113025906,357202974259026483,349879473870428022,350061873414345748,346872836176920819,678183334431427441,378767534102821546,50946631084086099,385949841613420034,3763548212483955,371554383766037470,346422954091705152,43138613347767408,346454880210339847,385948952824974144,681901454995278672,79260101094860453,347410595195044039,51322301318297136,79241314826134078,678146520475685479,349987054520550167,375728419893196849,385981413570169584,349875570350560080,678145466222535222,3870358164228887,15723239416386242,357277326566473968,350104908151411344,136919258568774672,136952481100976749,43172288871012872,354624491114099911,349911910174832694,364415646066559682,346883012600150065,354096911854195248,390686142155000690,681865419182404416,678145745872512684,346456042768448172,93668323644483358,678111789420827143,109634625830957490,346803174939672816,136951443111025297,681902200382837583,165811706509641330,165769742212490215,346883016190869703,165808859942767152,151380784068678151,15]
set_option maxHeartbeats 0 in
theorem item_e_2_0_chk : chkJobsTN 14071200 13898784 ones_lit_2_0 172416 RL_lit_2_0 false EJ_2_0 (decR (unp9 TR_item_e_2_0)) = true := by decide +kernel
theorem item_e_2_0 : EJ_2_0.all (sJ 14071200 13898784 ones_lit_2_0 172416 RL_lit_2_0) = true :=
  all_sJ_of_chkJobsTN _ _ exN_filter_jobs0N_len item_e_2_0_chk

def tc_r0_ex0_p0_0 : List ℕ := [346309267003213983,526802254868376674,21718789013578945,346267789036093825,367910259078468096,21717643667982505,14505716749284864,116630996525952,115848367866098,3607339274708117,21774421893620880,11046294491365536,28933540943869440,14472408859550976,29308857208018272,683677246185036576,50685132573592818,227020398170691,151867242233904,678108968360043411,187862172106869,32763126525981746,18185057933395970,382375619167542048,346304574363027650,227599652515009,18260190328947031,29008685692574208,4327867990910208,346309267958249473,85516184139264,367909576075339923,3832390422139392,346311615192514608,346268196511004448,7326616988431872,411192855349383174,3907536165262273,115848239173680,10821235064979504,367909576075339873,3832390422139392,570630514950192,346311615192542259,3607339274713056,132701912736912,4132973615459385,367909576075339923,11046286211977728,7326613038961152,411192855009690625,11121846675126048,364341670270534657,47115818794807273,445613548443121536,490789734051744,43846964424483988,268486487899296,346306922636389438,3607339287287690,86416470002958672,75976940666881,7338354364359742,11948052273224259,43791833004897121,346304574957566112,119762456799744,375127742386142929,50953226983833697,56027454828029184,43739347460382726,346267793155494240,396769020116691456,346304574363515905,25774702262803014,23067872197706311,54555478332014883,534321426376765322,25249075571120254,488444937666528,25249100032319614,411196781369438016,346314746223700998,678107166280247808,683672003550905781,25249026685797813,678108943898154816,454478174412974517,7328961697223238,109860056172233286,118196942718049,488444937754750,29311555882401846,43814092809536067,32988601879968096,534323774651903808,32462971360958686,411196781285397312,346314746223700999,678107957191764480,32462922475636150,367914189307637664,683672843347688545,25249026685797813,678108943898154816,109935200787343797,46890714018825313,461150166726816,22173579445321782,43738948061725251,86474441734830432,382339216561472077,86416512982106115,268486481904207,3607412662804702,48075866387906165,48808866647933088,4133360663608326,3606956184011376,537435701110758000,25249075571120254,453648908758848,346304575467168921,109860055888221126,454478174454551040,678106995453592134,86416508990630325,500182787654223,454479022405933401,54369630991844358,368023804061866566,495950449210345,678125186015949598,84521535391026,678118116670076158,5410447236073746,7300952963041342,8865515364880992,136913788965795847,8865514991506384,1219520342356800,87823623612478,678108748037761150,46965476552934933,124362992622910272,22466715540535302,9033791346256778,360699885578133510,678111098517657504,136913793023278391,4792053209039440,116848518621050944,22466714184235014,43367896328606304,501748255678272,50665547152550686,86416657538678953,12704168947286593,43367896294299456,90000839448384,244204128249982,8640084644491294,23443596311998272,10954312044383040,678145348249643808,44578822578861333,50802572564693641,7447924076746560,678111308541592129,539474868099372,165769328029946014,165769362774374424,15403107972298754,22466714355873798,490789263997632,43527782535717960,23443596325361472,117149096833816423,519405201656515392,174785118041968224,8865515236699968,43367896273922880,234028274540352,678111709027959505,678107166214774290,678111098517652914,519405609256731959,678111414520582752,8865515238423863,158555467071433610,48771387277894657,678111716676722496,43359327638323414,678112091279039232,451748919573803,22541864244030526,43367896294299456,526849203688740672,8114069305866241,8640080587044870,23443596311998272,79260887804414784,136914317584966755,172983258478393359,43518968532034563,16154555860177728,4024565526117888,109784911312049046,1219520375788320,346304570372407344,683706836873282215,3983120134079924,396804189192763443,3983087488407360,47190955303950960,79260096937480704,563586119516163,3757628811903600,3606973374229206,22542462760845938,346309267386733056,495486246228480,43396092461510686,500186304539136,403984067534641785,360732362132116422,43736681020889094,346272868600985088,534359834750939040,490010453241982,500186304921654,4133014383689337,367914222222410367,367950176861469702,346304574363515910,47041003511230346,3606973288617024,454513007644655664,411197270258156550,350475165282392646,680999542444999,451748919732478,165769328029936702,165769362774374424,678107084677531202,678108748037806283,84521578070314,534072492576499966,360751148607504529,165769362869262144,43527578867942993,79202704672752292,678110926355104323,346268750793735372,389555489413993012,43285820752779895,1822243829833536,92349117048958,469850193406078,346269435772237054,389555489413993017,415475364974985847,349874341560189510,452042626304905,4057869551328240,22617599357583985,375165633304761600,500186899082016,454480522727916153,678110954605609599,346304990203665706,43396092125270928,681598576028160,43377476732219518,678144563623293696,453412279869719,678111700959167105,389555476926824662,360732362132116422,43736681020889094,46965858765977088,47566678448467296,7332092855747142,109860061199745030,534281896629637920,346304574617953342,346304570390525955,11948023154054976,454053111847489,11346905928202128,7669974553160257,346304571579611137,454478174454551040,3832407616979041,454517704193163312,367913431266296838,683596520975568774,396769380873929003,367951737225597894,47566679637998598,3832798020899328,3832407702596215,43518185817145971,4133014384103430,22466714639893119,10821235106124288,411197270294790721,346304570550663174,43771819676719201,683671673962041216,244204128239916,452539831249150,678107875588984990,366258044622922007,3682679716850689,117073952086157470,22224899274946566,22466715459139590,350136952689899527,47533750093177536,43779325188240288,350212102525946688,346269435771769344,172983264625558081,174709973410854915,172983617210548801,461694836352025176,360737058966409728,54104276100252678,47041003511230346,531517932901440,490010453268624,11346910173527673,165769833598157377,263010694680591,534397353876956319,346304574617953342,346304570390525955,43514296539125568,10821259581249024,10821235112313409,456078762437185,109935200617906224,454478174454551040,25248660827996257,47566679637989382,43285820752789159,1822243829833536,92349117048958,469850193406078]
def tc_r0_ex0_p0_1 : List ℕ := [346269435772237054,389555489413993017,415475364974985847,349874341560189510,452042626304905,4057869551328240,86473658937213553,530747407042329603,158555426138929158,158555466898716696,8114067344406529,22467317731670022,454518486992982816,54104609808516102,43852440206937888,47191317468042121,4208529916335360,22466714639893119,346271702740111872,234817320881664,48017942311873591,563589685505376,79202613673230963,459998574234418083,54104650572217248,500785864915974,533920637562909751,454513789977385599,11948406323282017,367920605926637569,8865515023372800,76318926968736,403982909786006590,7338953577388422,451664815242246,3832846906678327,454514393777809008,7669980794299974,346267794175091713,3606956189323776,359044789749996144,43773385871775841,500186899077217,48017546850779193,43739331196654944,459998574367998628,534279952602814561,454476226186828850,456739212755041,353481685129099255,54104609803582368,3907991654489091,451664814800496,3832846906678327,50991191206493808,54630284919155719,4134176036386758,494368626065235,346272164062752735,450893966174355,678125185951364350,678107166214772843,678111098517651563,414799033310079287,400822138122504240,47611243124186118,371516147125991430,234034514804784,360732969318537360,47566678448904198,678156117284542561,25249026688452021,22542454560242592,367951737514923168,411197270300988192,346304570550663174,23068471361329249,76367807764992,11497154702377587,7290422594813953,346269500936994817,11271720537690624,346267788910101505,451664814292998,48017899674215575,346267794174649446,367953303041118720,75935744322048,11271765340726416,50609991727973377,566769978759750,4283258863934072,382374049506932793,683668089761961024,389551571291604203,367946258770416577,119762028140545,76318926962835,3606956178702489,10821235064546448,683668146802249729,389551579445331180,7329744078078049,346267788951163392,986264793626112,76367808212016,346304570416201881,7290271756200961,10821235106119777,7346630317059073,411192855603768096,94681420231906464,7331309588353536,346267793155438944,112717207549440,530822560028304528,411197270302753407,3757628772264768,346304574873105456,360732362137424839,534321426410279424,346306139878617886,500186814147360,346272159227305017,454520052519178752,234028277498886,346271702698967088,54405213260474880,346269501002083488,389555493234283200,500187068952480,3606973288612473,346304570796647568,3606973968771751,4057869636255794,411197270302753407,3832443291746310,22466714638123635,3607339279131745,490793465872080,367948610601023479,4283304898968582,136972046017069695,367946261902835715,4283304898959366,22466714639893119,451659525788160,3907576360600176,2503073858260]
def TR_item_r0_ex0_p0 : List ℕ := [tc_r0_ex0_p0_0,tc_r0_ex0_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 0).take 33) (decR (unp9 TR_item_r0_ex0_p0)) = true := by decide +kernel
theorem item_r0_ex0_p0 : ((J0L_ex0.drop 0).take 33).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p0_chk

def tc_r0_ex0_p1_0 : List ℕ := [519410762240772266,1143592837650240,8865515321985073,94681421480245255,1143592824379200,174785117980117054,158555817414438720,117073951849691137,165769362869234496,678109475841049154,151341548588826741,94605674033461263,46965530573199721,14654115511866048,533920637565665287,21734036487143487,158555817425046336,678155518081087512,43511352775467287,302331872744544,172983260442507327,8865515237263011,92349117054822,79202580672698494,678107141753988109,678108748037806194,94605672149905643,360751148606421600,124362992377727808,678107166214752099,227020228292843,21877395139097854,21955752455349984,44268850491678528,93630404823816960,678109353535144621,678110910557257842,165769362742597943,151888741742594,490613998999582,235699616277576,21952548040755262,8865515045529312,14616436473409344,165769338407860227,678108748037778736,50610776523726058,678107166214772905,94605672149905643,136913740277027424,678111710047175233,226396213402859,452588753407774,678125185951364350,3682679717053746,274749098047538,282585582600541,86416859517725758,678107166214752109,5410474926567659,172983234093439006,8114069305866243,678109360013162499,244204125622486,3682679716501534,461142013050002,94680822142413886,86416484547999750,92349117054829,79202580672698494,5410474992460813,92349114505246,273182726183038,461133859288318,136913740277022888,158555444378665537,678144559472031768,678111098517652914,51484311799557431,109634621882121024,23443596332457792,678150822731404182,3607339316282901,151399894628662416,678146129563954191,4133409629700213,396776971778310195,4208155354502112,382379529832446004,94606271324508678,346272085844508678,86474445721449984,94681420659229261,346306922636875782,454480539035374080,678146128969466886,488441376637162,43773381711249456,500186644733959,389555176299522681,44268850534814208,346304570923156038,683672452517265985,367946262242188523,47041003550937600,4133014893293472,3607412663245875,456400791060533,3832830599231479,94681424179150896,678146128969439238,346272085880341738,490010453227008,47116205382795903,50988064504344480,411197270298334464,986264708742864,527066223115033446,93630374031458881,79202580677941645,678107141753997325,678108748037806290,534359888003139863,79202971942650481,34345986861367693,22627945878165312,23443596142926432,33439445657136960,172983242430388032,93630405808502787,678109353535144621,678111098517651570,534284306523150647,23443596311124094,174935407492380678,526698914203643712,678107778190129154,678108750244284683,151341645414334571,86416474251486072,172983227827599361,79203151266709443,86416470002958925,47867213526663469,985475752648512,469850193406750,494360471893246,346308920554739088,174033670563800065,76359695598145,75939736633392,4283258928933945,115069471977598,10821235064546454,389551352965304832,3606956180476416,411192851059703952,350136952979701440,461133924291072,172983264584417328,5410471879489539,3740416252794910,43527578867493118,3607380084921408,454520052506788464,93687550904992383,47191325667656269,4208538075370656,48017885272474227,367946726495022432,491209221017621,3647259976947742,346271801390618160,65433084145090566,678145342707597892,55381728659679466,678144559718218560,453412279869719,389555176299522678,44268850534814208,346268172091392582,4283303709436608,43771819677152304,489228035668999,158555937808319097,158613394956954639,263010694671375,346304574363020350,346267790117222403,396769018751953923,3606996903681028,54312481051804231,346278918491219526,25249026685800960,75936304304640,488445192558718,47116172720554038,530718495179335,43584007069293175,346310832743945376,459209562369371140,94681412508681222,44269639537572870,4133377014797472,48017885272474227,47416751753827680,375165633271255946,43739046788535168,367913797713695904,346304571400009734,112717673796096,54480406975709823,346277263284693792,43396095937669632,500186644733959,94756556786227929,678110910812062272,93630553498386646,5410475076999757,158555443455866929,440050025184049168,678107166214752103,227020228292843,22861990458881278,94605672254257155,15853977387251719,23443596332457792,350587821471012870,379069246404233088,378730043765176326,44268856731942960,678111496141017600,79203151266278517,360744886590363757,23443596332457792,346308488152455174,534391874657413632,3607388201605246,456405981345843,47041003509792816,4133014893292224,346272159227185203,3907651143800809,54780936998142000,1144381872946182,158555446419308595,263010694643713,11948039449060414,3832431103181377,346304570419741296,3606997332656070,3607072152551568,47567016747122736,461150166721633,47116180875165750,534359789785940550,23443596311124094,174935407492380678,526698914203643712,678107778190129154,678108750244284683,151341645414334571,86416474251486072,172983227827599361,79203151266709443,86416470002958925,47867213526663469,985475752648512,469850193406750,494360471893246,346308920554739088,174033670563800065,76359695598145,75939736633392,4283258928933945,115069471977598,10821235064546454,389551352965304832,3606956180476416,411192851059703952,350136952979701440,461133924291072,172983264584417328,5410471879489539,3740416252794910,43527578867493118,3607380084921408,454520052506788464,683597303953588863,367948610600492267,451661265175177,43519082508594238,79203151266709446,86416470002958637,172983239102721325,8640081596528643,23443596312062784,396805759445744646,454513011210644256,456796252210182,454518486950511315,346269737567665155,21907829604515808,47611243124186113,375166416029045641,47266511184991104,346277263284693888,50609991727507968,4133011166712775,490793806015539,47566679637934128,411197270297449632,7706687131620870,530222172798736414,346308488916839487,396769485006471751,43739535099082755,346306922636829697,367951737046067712,3832506311735808,92349114826800,25248647495467071,11948023154054976,454479022405048609,396769013952731233,4132973954783881,455618033298483,527070010841487513,3607347428481606,7289876295106611,46890714063278592,55983628544237574,455614466973702,3607371931189399,375123828597185136,50953226986492704,346837628855887104,366260210286779040,4283642005051975,48811993523896368,367946261817468486,50723496235897344,375163288808334433,396769020116691456,346306922891688961,25774702262803014,50573206748234311,459965759649602113,3832435780780609,21759884099223649]
def tc_r0_ex0_p1_1 : List ℕ := [453216846085632,25775096957328439,4176012895649280,455573337320449,533943354114717749,382374049746052222,346268172091392097,346304575127430241,3606956180476416,7346646619628688,451663475258880,346269500937040951,346309271164564992,12744079659874272,490789220484097,367946257927256119,367946257921070017,7333657817978881,3606956176052736,75939736633398,4133010179358864,158613350382581813,11196958850482296,10820855915790337,3607388246605921,346267793325735984,4283258865205249,683668118258007891,43527578867270891,1822243828045632,19914238602631294,86416476377702208,86416486503266328,174709974429186049,8114067396624649,23443595992719168,94605678093593258,94680816830429190,498616807569411,678116469617227006,678111098517651570,346272147500489015,10821280378950201,9026746524877920,346267793325735942,411192851059708416,678150821525313312,389551571291603243,112721198589025,4057826593388592,346304570372453424,4283258865205249,455460910515371858,683629734630735360,526727113856834794,94680817002067974,85410120867846,469850193854449,3607388201514238,46965520381427765,678156117284547936,25249026688452021,43359815979864864,47611243124186113,367951737481408393,3983136445076256,985475755551799,454476608902250544,77647837234182,396768977643552822,3606956135364576,678107378382389136,389551546830422322,7326613043384832,7290214675743745,455569110527328,7669513973127319,46890714063278592,367948610600445025,7258513498827264,530672258048606209,75935792037985,75956043672720,75939736633392,47611243124186169,396768989455691335,266142319936416,453812238019920,25775096957328439,229160584281600,367951737302636887,403983651947986948,375578603228888166,33590158885490694,29193734909367552,26376254941923169,21904694290322592,47611251227489185]
def TR_item_r0_ex0_p1 : List ℕ := [tc_r0_ex0_p1_0,tc_r0_ex0_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex0_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex0.drop 33).take 80) (decR (unp9 TR_item_r0_ex0_p1)) = true := by decide +kernel
theorem item_r0_ex0_p1 : ((J0L_ex0.drop 33).take 80).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g0 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex0_p1_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex0_d2 : (J0L_ex0.drop 113).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex0_d1 : (J0L_ex0.drop 33).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 80 (J0L_ex0.drop 33), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 80 + 33 = 113 from rfl]
  exact item_r0_ex0_d2

theorem item_r0_ex0_d0 : (J0L_ex0.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 33 (J0L_ex0.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex0_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 33 + 0 = 33 from rfl]
  exact item_r0_ex0_d1

theorem item_r0_ex0 : J0L_ex0.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex0_d0

def TR_item_r0_g1 : List ℕ := [4057825552957610,50657725854793776,174785721400885345,25249075566589728,367909859460907105,7291780240343137,7328182504439809,375127285899465216,7328961273904135,7665644774832480,7289859987707905,76335234421248,158613350197248048,346309266919173144,112721198589027,47115818794755219,76343346593952,360695584905412665,10821235106119777,12742514613191329,7482382266438432,7328963242808257,75935956603968,346267793070932016,11497154698838113,411192855263983104,33063750529505379,360739406772218881,367914556007650656,125082503958534,7289835526499383,538111592412231456,367946259715307583,240290339816454,3606996903542837,565934483128368,240296667808371,490793636146224,346267878345464887,46890376397646624,403984067535065094,3607388240417280,158555491830411984,47566678618718232,47190951099634464,360732366537297696,396769485133486086,47116148277712704,346304574617873760,125066450889408,43359314475691063,460073722548645216,7326617243728897,534323774684528737,234028319441055,389551183947574320,367946257920185281,11948455204093440,7290020766749760,7307997783013728,529152505906177,451663475687479,565934397308976,678149256489284215,411197172450068758,3832443291783174,12006379285383216,7290214719460512,460041307412769793,346269435707234305,4057824832787328,11497154654824414,3606973289293921,454517703768490035,7307997783496705,396768989535372289,346271702740111872,396769485133942272,47116148277712704,346304574617873760,125066450889408,43359314475691063,563589685505376,125062422626931,75937716320310,21717627530821689,453225063988230,151341962393705527,683668163103925368,25249051146977578,4057829886892033,11497154654824414,7332875571962977,51060860214755334,452267445644064,4283258908999831,490793635685523,367909916496001015,451659525788448,4133015470522425,490793211226174,3607339318936185,396765571216638578,451659525788448,678148473306802809,25249051146977578,7307997783496705,10821235065062401,43771816151876161,500790359822208,488445362336542,531504770236464,240296667808371,454478231493946416,678143777173443744,411197188757522711,33063750529505859,47266437773352768,54104609850463584,367913439507148780,396770171744807424,382374050435020804,460191572447265798,490793211509766,346278054196592691,4057870145481696,490010453683248,4132974700118064,452067086057525,47040673537769529,94605676564724714,533945702246552064,115069472069662,389551669096955958,86192878003393,7328178515165241,8274516291468295,346272085880345952,375165633349891584,346308488746515434,548751566219553793,375127327098962559,101969861595434496,495486237381120,47040665468977206,94605676564724714,346309266963829248,683667706623492196,389551571291604202,11271725676264960,411192957863264354,8274516290583558,346272085880345952,500802511615488,3832435392823351,382374050435020848,3607388202009606,3607001064456243,3983120090429424,47566674416664720,396765571213989024,43398440261522400,460041274834556256,3607355582650369,43416109265790101,4057829886427296,985482036292663,25249075567045680,76723003603872,678107451766045726,526825294932298,411192957863264696,50609991727890438,4133010203753478,7289835781303347,396804193759849824,396769485170152224,346306919114248704,47266437764394816,367946262242192736,125062418207232,367946258769524790,360695600788248577,4283259977742337,460037320240250928,112721623759873,537435290106648723,382376397642301599,47116221645141504,125066281476103,10821275877408919,525318]
set_option maxHeartbeats 0 in
theorem item_r0_g1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g1 (decR (unp9 TR_item_r0_g1)) = true := by decide +kernel
theorem item_r0_g1 : J0L_g1.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g1_chk

def tc_r0_ex2_p0_0 : List ℕ := [21681022815463486,228173898383424,43546409894440176,43510111712902944,21829549496942595,25474118727532032,7289069245590819,360695580489285120,360697529145079776,101894712773787649,367909879972756606,3757757322466133,346316316154988595,368174040429948003,3607339276495968,12700257623221584,11196575663390208,76318885822465,21907042516399155,346268375977923264,76359654024291,7346573236085904,7476902493005089,77884403171331,21758322526921874,25398953467983552,7476906993679872,382379528625698496,360809072432677729,25513990457311008,21904694306298147,7253033936804352,77884403171331,76359654024338,382337273179570512,346269354425170921,453245553524739,25248643675647312,22703091824572419,26433379950958752,263011458646176,678675552906290,21911739061792087,411196779077893632,452825593675970,199326011443440,200202960002454,346268954857144566,18485681516665824,43548758422613186,679092462755053344,94680923742629099,389552749462711875,453632900235554,526878965048601939,346277271438481534,187863162107907,346269375148815410,228173897963523,364452150970360798,683633261546763315,3757669582308788,14693147585132597,683634851646041379,43491196934877419,440085216065863682,3983063026332480,43548734216227061,986264795414304,18034862713012560,346268954809401312,3983087487513408,360697166897900885,94681420368261001,346278828800245248,346304570544092162,986264835195170,21829549496723518,263006877482496,109784915367745875,228214711227072,86474413022054455,22627945925738797,86416566999017763,79202592730672429,3983063015079951,263006877478128,109033463815842873,268486223565504,453632650740048,396766739952894291,360697586228264928,683669700552135411,530747379363724523,86474408780290174,263007732086797,3606968279366686,22094933092936757,526842566556582240,152319778966082,198535100350704,382374049411084182,349911523501867202,18753311342790624,21869886026318114,22627952080404483,346269737576116106,4057841957713922,346278046042451280,47416364831784962,94680923741946217,346277271503388675,21904694243868675,679241969492876640,3870345892941226,79202580758005781,3871927727557455,526884892553775125,86474832516634750,43511182831761421,14880824881081923,440095391617646790,3607071982682306,21907046762201141,94680817840804803,109033463855186211,266924483172864,3832506226114800,230159753358389,452483159703609,389552435546406969,191779735910402,346269370904718390,235707769587558,86416566999017808,22095295511325997,346278828800245536,411229636896669698,3606964385614656,3832505376768245,527067634183078229,21836594317049859,235707834599427,3757286612828496,25624379387944990,679241969493295107,79260137660566954,25248659897272527,346271719221858816,21904694159404323,237265144777536,109034063281553815,25474534273465347,65152861234500288,21924287395463328,86416851362296320,453648910924814,207479971528755,18410475444370462,346271706690011142,4132978635847682,101895320563172597,1061409587433984,25624750385507379,151101216161280,3982692442991952,14710416322047027,346268576847529827,526841417180091360,25248660027752643,25249026648669696,27167175119748105,14880824881081923,678108161144600064,18410870946891082,367919741631596546,382338474567013152,14654799811833123,228173938164003,526841421210114387,346269358416218403,346269395405242659,3757751120462403,367947823429186611,21868703755403232,43491196934904102,14579658821487170,382374050434136066,1061409584780256,21831901844567088,526877399533022402,346269370903391425,25248651829380963,3606956146068288,3832497307975829,27129631026410549,101819567940632064,10820868447633505,3982786803601920,526879747806852147,14655965478700323,25624367254637376,25248659811876867,25248660045037056,101819571844967521,360699515001405600,3983063014652810,14505880080872502,346269737567186115,360699515086390563,7366558339418403,346269395405242657,678145342647048195,25624791195256244,526881317311724547,526841417181856035,678108943898864931,11196958803601738,27129993614678305,14655965478055491,25774763583799393,3607459758052032,389552749887375509,14654805695318307,360705837622127907,79202593325219808,679083199856942,25474098301203511,389587945285315945,21869102973943872,454477025033847145,346269375148340736,367920597707440129,25774673261990880,21904694306270569,25624371234659330,346269358416642051,25249075568787459,26375831115770886,4133034814837920,396766647379031091,21871842940284483,678107378384220672,382376397812172107,19918071536113152,346278046042442306,14540513203372033,1060620499851266,86474832516117552,21833467529969678,21907046592387075,21868717795688451,25661947834400256,346269370903382306,346304570543638374,101819567943272713,526881317141362176,43546381612969251,21794761364684643,3606956146068288,382374049321737269,382376398708389889,282624742407171,346278046042448784,526877399787402241,14552070983516451,21869902080741888,14655981788167680,14656169620247232,351755304157403427,79202588826323093,678106999658299406,228214665226570,263006875469136,454477029068298576,346269375148340736,453648908663712,22703090667356304,415325094835623072,86426733508574185,61318138930108429,396775324725460993,21681608529540099,11271721047294049,367909496577603072,367911449396099040,86473992727319040,101819568087908365,346271723421709824,4058207766001152,44269639537554480,455672049505056,79202589166077840,3983063014195214,454515355972436112,3832814332776960,346269395427803199,3606964499644993,22094920610399573,79202588781183270,360736280156749838,360736276853569539,4734526801117152,367913435252862005,386360638780686384,44269634361349062,396770921884980000,371741116483146531,21868703693494560,14579663410386432,112718320515074,264576634942512,21904694244984146,526690435248488643,360697154374877377,683677971866728416,3832814328350027,367911058187971827,86416875869410272,3647259932700493,530221447569692208,44269633247920131,43566341726016192,101819568024668451,382377967101163008,10820958769451712,3832814332776960,79212829630478544,985476863637517,346269350262965808,101819682852770305,386319560301084769,21877395139655573,3983063013768096,3607054825881697,75935788499088,86416472638144562,3870345903648590,367909920996558869,367913488845068121,61318138934947177,1061403256700931,48017926043763031,3607054910821152,678116469683109936,530221731974481130,1060620500293923,79202996382597264,116634987537518,382377967356083326]
def tc_r0_ex2_p0_1 : List ℕ := [86426733508619040,94606275488071693,346308879530973214,10820958769447200,678144168002944992,382337268971748682,172983217700060137,382374053482512387,459998626723191366,47266054667403555,3606956134050822,382375614836745360,114283189370977,367951738074944400,3832895865623040,124462565895219,679167607505955893,415024455031162187,367951742376145971,3832895873586144,43738952428339251,371553255027731232,389587945283306592,78088375079424,526727110035631254,10971145410997537,7290255485436001,7330526832333312,367909932846219363,226812309580803,382337267902120080,7326613038956641,396771325916986369,7346190522295465,21868295750526054,526731027646187523,43360892350562403,11196958803600481,11196975111059136,265354978756614,263006707590291,11196958845174102,7440125531268457,346267789334691843,396765063854176224,7346630316603360,11046286213747872,11046307230678720,75935808857185,7326613210595477,382374049532613120,7496484092559363,116634987542592,7326613167271061,7326613169028961,10971145836085249,452251138212961,264572223188119,526694242236530841,264572223169633,7440544939484304,21719193130902889,346269370796324352,3606956134926337,11196958803600533,346309270909779936,396765483347326944,75940500612265,3607388198858064,21759101126231189,10971141469470819,11196580079517697,677517683392609,367911449396610102,346269810949604449,346267793325302881,389587945283076097,78088375079424,21718055177291670,11046290923653121,227796872085507,346267788952928400,382374049321170912,346269354595513345,411229632652164961,7330530777375841,11196580079517697,677517684277345,55]
def TR_item_r0_ex2_p0 : List ℕ := [tc_r0_ex2_p0_0,tc_r0_ex2_p0_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 0).take 14) (decR (unp9 TR_item_r0_ex2_p0)) = true := by decide +kernel
theorem item_r0_ex2_p0 : ((J0L_ex2.drop 0).take 14).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p0_chk

def tc_r0_ex2_p1_0 : List ℕ := [469833907378057,4026155514474393,227431909223472,25624388136646704,382385513418375174,530597460554814487,411233550261009471,3607339276689216,46890372071715888,7251904388192880,3607339316287370,7454192410368053,7326616988432448,11234148079295329,7330526832333312,346304570435675233,346267793325302881,382379528626126849,7290423104062561,43359693624419430,4057924162098144,533944923436007472,76367807863774,75936170262576,389555077862716464,7665559774746793,7293745324606561,7326616988473441,683668195766599782,3606960635127090,7327010491573392,116634987542544,3607339316281493,7346190096341045,10821235110543457,76318885822465,4057889851634743,7333658242159152,11921401223331846,124978459940928,411196765231757718,386319543993630817,117413809800341,346311615616800921,7327004291348448,7214691287909473,411193234163303430,12741731386933249,411196765232240641,445609569465925729,389591862891010560,18034752214809386,3606960889930849,7289831580991637,389551167639664992,7331310223604064,46927895565239137,4020635441304582,227831696656227,22094934794302512,346304570798435619,25624750395847488,346304570798440416,237346669117443,452864519741371446,3606976858134531,21924292064210261,25624750437241920,346304570543636448,346304570544129027,65153236007420931,21909391046531136,382374053906771238,3607412660066595,389553153127022928,526881317141855235,227807280562467,4659002902757433,228214667473968,25248663802921017,65191987101336384,411196781071176768,453608436400419,43557157016202576,678143777131413507,25624791193486772,3644911650871299,273686134261781,382374049496018838,21911739319277859,451920538092731904,25666277356786176,389553224505399360,22094928899708714,109784911333294374,25624750429278720,21904698828183846,389553153114642240,415249906184552739,25699533628437507,382374049532613984,346495220738288931,396812799743514912,452859823194633219,389552329592640000,43551078670204896,25624750430163456,43513534576881001,396812799684210025,346316136772976643,21908607988143072,526841417135882304,22094953308712227,227028764219977,3983063015126078,382374054501313781,43511752735856643,3606968279815107,25248659983561781,382385008017358854,382374049493283842,273965523665186,389592642339468342,158568121218149161,21686308689494032,43550295448786752,151342019470987776,3983063015964687,4057844919884117,75540204016656,109784915112941712,1143599155352064,10820852349465648,3832814328353568,346272134761129104,109785035123786352,4027721018494464,389587946317763477,544649629557036192,47416459956388422,3607080221349600,382374053737316400,389555118672450048,530259304311286950,346304572344030205,4584221001188358,389591862891429936,158555858187956166,346304574363451416,382374054501811206,389555574734886918,445650624208563552,683671661582948160,440089129857966357,46890714034280256,382341226407455712,43782595378942464,382341370964416224,3607145451160134,3607339324244592,678150821953955902,346304575127478549,445650623954141190,455619137476614,447303811967926325,174785122478905926,488444938076166,493137972652665,346304572344023097,65381018526876678,499220645221440,4057870145992758,346304574363232318,47942402866997760,1820678361814080,346272159227166768,386360639244813894,47926747711205257,158555931566708544,3607388201935896,45104053105060464,346314746653019718,47416459956392448,3607080221348832,382374053822251061,534321426370904070,43739445351481981,455956467357024,346304572344023097,411196765232420352,346315533481686816,3606960635131872,499400029864565,346285963311805497,3607001658611881,65001421809451166,411197188757525568,47341265019715590,444689054422379306,21867586418363904,382374049538807616,151342019522298144,3983063015964676,382374501767672880,679926882561551385,526840222824532245,3606972616240419,22710135450332496,158613774147261408,25624387966648344,411194433052611072,411194433058799907,346315529198666019,3644524770394080,444631497563013699,230160497448963,174709973402514480,228177972783070,267357055799856,282624739279253,21871842940284247,351754562220392643,3606972529116674,538487291859987797,3983063015079998,346269375233289557,530897696707346400,386510929388869405,3609744625930752,414799444781537150,386360638778032176,533903829118747206,346268220972200734,10859011366565376,11196958804084225,7665555337754592,451663475687425,85491657962544,12700636559179926,678147694484530273,346268172091393271,122897474533344,346267784789360790,76392273360385,386319543993636734,371741080462885013,112721518467073,396765051285206064,77142461350465,389551587599057049,447266248256928480,683715263149817918,3607339316283669,3607453476422256,389555566623130229,43753208625541062,678110954895406086,346304575127478549,389555534002917888,386319202004299488,158555472069701717,489225676437505,445613548489114233,3607001488743049,4283299697541173,116634987751390,43735466286296117,47915548318177248,4283642058758208,440095895073616944,158568121217636989,21686308689494032,268491187842627,440095391660602416,1143592825974054,3607380084916560,3644524394790965,375124958987185731,346269737577968448,385943856946353120,10820851881394224,346278910337496576,3832814328353760,151353434516235411,386661217775468559,43792599492776448,346304575467220128,678110954895486869,3607412699825685,109784915113328688,47266437798793728,346285963332753216,453220879569463,678108992822645817,382374049532610836,4641435703351299,27170309715508285,22094924938758435,382374049538807616,3607339320710976,349874341730058869,4283299674980448,4057829037490238,43359693671301267,382374444691672896,454476396729790251,389555468752066368,382824921799590918,455614516500486,456034382573438,47608894850824085,350437531976303622,4283299632960000,9033791391203487,349873954088293728,158555472051041328,353499859101735937,456165502654470,158555471474729950,346304574788124688,411197262145491456,3607339295250240,47271207687975984,43739380081908294,534298122355414921,349874052738242590,101819568023322677,346271723421709824,8274517486221360,7289836865123329,3757628772310848,46890372071715888,346308485188965264,47266054624152384,346271702703409158,174785118033734258,451659913521214,79212829565053680,25248659980879885,101819571844967521,360699515001405600,21719571770484000,25248647495033953,360695584905431041,346308879531313155,452042626259232,27130034423070960,346269395368111298,3607062979608865,79202592901002293]
def tc_r0_ex2_p1_1 : List ℕ := [21908612023022606,382374460998996672,79212829630524437,25248659769852493,678107500731662496,350287243977998613,14655623274091008,10820958769447202,47041044323996160,79213612322792550,386360638947901454,530416654930497504,21924670623373342,7366562096901414,268487120664577,174785123243750450,75976980042240,382377967271148574,79213612322843328,365017178140701710,3757685901940704,346267794175165493,361184796383243232,75936169829472,346309267946747952,683668130530595328,360695584650176746,7293749315420161,10971145836085249,360699498694379521,4716906595808262,389587949102527536,11271720596952001,116631042494976,349931095365795888,396765059484893281,132294306019296,11196575663800368,65001380994367489,382341181648394304,3606956134520929,382374053821930750,95583157202981376,382374049321654273,43396095937619521,43416101112063073,11346865583667264,7290418603337281,3606996903109734,7454192410432560,116634987542592,7290214716801173,117022375825993,389587949102527536,7330531371918433,3982679873535841,112717207978032,346308488152519728,123496481493504,11271720596952054,116631042494976,349931095365795888,3606956180914273,346304570417971349,995651602596961,3606956134907952,360737059177866389,360699950806988690,460080763813923648,455619307355142,492358726591641,451659484424254,985475792241273,346308488152418352,94606275911422464,360732367217203206,346278046042948614,174785122733714400,43359310525764096,47416409767144800,679091680000350912,3607384161780970,1060620500911683,3606997118976144,346309270909802640,25699528531902432,230155570796838,3606960125639710,678108568996823093,396767048904475978,4132986789574659,530672605090366805,346279701249120286,10820958769447273,43359693628866528,360696379726812672,21869519128100832,678106995453591747,25775080690877770,346269354427367427,382339273602272064,1143592867529283,396769018412233778,386360638779801606,44268851602674630,530221447484758080,10820958769447203,21870065664889344,678106995328876032,382375615054382410,174785118448882368,346305006510762046,10820874351504432,101819568070656291,266924483163648,94605778909882997,346277263296236352,10820868188410896,8274517486221360,386360638947901441,985475761376137,7300088668274741,451659954885120,346269941919945458,21924287650741251,25624766691634470,21924287565331968,79202580757544448,25661947834377326,21718047066882338,3607459723643712,389552749887375509,382339257326567715,1060621696382982,492791299250736,461133923904917,94605673092109303,530221472879542854,1060620500293923,3607380084916368,21871842940265616,678106995328876032,382375615054382410,3983079333786432,346285963311805490,678116469682727424,530221731974481130,1060620500293923,79202996382597264,7330530777375854,1060620503353350,456013494383666,396769080072666142,396769484919767673,360737841256694790,681048755900928,55927]
def TR_item_r0_ex2_p1 : List ℕ := [tc_r0_ex2_p1_0,tc_r0_ex2_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 14).take 2) (decR (unp9 TR_item_r0_ex2_p1)) = true := by decide +kernel
theorem item_r0_ex2_p1 : ((J0L_ex2.drop 14).take 2).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p1_chk

def tc_r0_ex2_p2_0 : List ℕ := [469833907378057,382385790860228505,47115806356247328,7254232322803488,76343351510022,7665995490377625,11196958804116486,47416409338001184,22627945882861344,158555443456758726,386168908453189464,43363224232897587,7290418603341312,3606956138899009,346267788953813141,25816135217135622,158555524897396224,490793465834800,382374053312781360,48066811711193670,11046302474835456,116631166367520,46890376972268599,3607054910821728,455618457944112,367913406544985712,3606976687800096,453648956424543,396766624910672503,77501494310880,76343346570581,530747362068922707,226241595998307,76343346570583,11046302516773209,11046693769675777,451655916143713,12741731386933305,411196765232240641,76359695597665,119762027652243,14694716063395827,117413808045120,14654440729801776,75940500612193,411192851018646582,11271785641426945,21679264414909537,43736622166490118,367946258167978275,4132990942101507,367953302735908181,4734147650158368,94680817284317525,21683173789948030,346269371159080297,21871842940288992,3607339279150371,266924483290078,25249026648665429,389552845012406784,26359026116820960,382374049537037376,228378042335523,266924483721270,25249026646011221,25249026646016352,678679541743968,43511597562431382,25624750431043875,346304575127449155,25699532714588163,27130034423076000,411194433013291011,346315529192477184,411194437256904672,263006914613760,679083198972254,44269639489290582,4734143839678346,346271747883319344,21904694538932736,683672044319544384,94680821312576747,678116477836450374,4734143833431275,346308488152399920,21869667442561536,47116172767887939,396769397177849760,411196781304944448,490789688873760,681431473226367,986264755573303,367948606186637374,396776971778337798,22861207710019466,3607001149418499,43775733466054719,151341913512350208,43775733890755599,382374469152337056,86426733574089749,22627952125084237,678116477836901379,21869504368018667,346315533227338755,3832814328353280,174785315448619637,678156118048954659,3983185321455851,386168912424124467,11046286127508531,11196958804116486,389551180887692640,25248660840364033,21871842878997792,678143780695600422,382374053736903092,382339257324803978,346304570588725539,227811819285795,346311615363738966,382374054501318144,86473996757332995,227889533381197,461142013427760,21869496405375030,490793466332166,382374053312643134,22627952168039430,346277271449972544,22627952119775575,158555813337022467,227831970207576,43358939659059219,346267788910018561,346269443860477920,414799062244692480,226632843979872,3870345892506672,346269370902087701,3832797981109827,47266437798789471,226632842187264,21719775740166485,25248659981773825,7440920140087393,7366546044256320,43396091945695584,116634987542880,367909908342248502,11497154741314657,3870345947470854,527110310492407829,86474832519288958,678110950828652557,3832406857019925,683709968639637555,455672049501419,367911058273912894,3607339329557280,346304574363497520,3983087487513408,21886087012512819,678146129224270854,683672003550905579,3607054910817515,678116477836901424,22861207703772395,454515359738785059,3983063055340032,367911058531444798,367946258221011744,367957999574586336,454480184900381664,530597118104470143,367953303034036863,47266437794370336,683596520975582790,21877395204595989,47266054624161600,537660719595039750,7293788064626751,396774541967698950,22627945921314918,3607339320705315,227889533381237,43736618018322495,3757344406437985,101894712606637104,3832814332776960,382376402010373246,47116189070033478,683671719145444128,7669658379683051,382341621905621569,47266054667407872,86416867670132742,389587949526740269,94681420658348544,21886087012521990,94680817840804806,76042675224867,678108577065661488,683672003552675051,3757344406439147,21871869139925040,7338354836668513,86416509036630528,47266099797344270,382379529061969728,7254252964971366,3983063025364874,136971666818777142,114282770006115,76359654503472,678107582310924336,351753738681581874,75940203340944,114282723603504,86201031737235,346304574788124722,10971141605708737,11046290583896065,10859011408138752,3832390378391041,346304570435675285,346267793325302881,526729458564218881,3606962249770081,76359654024336,3607453468459152,533945706618470448,346268220972200734,10859011366565376,11196958804084225,382379528625698784,11046331437106273,7289835951209473,12700636559179945,3607339316287296,7330922199401621,346267793325302881,346267793325302881,7346630319257088,526728679627171398,10820851924359265,95357123957938273,3607388238647808,389551263190050965,7293749315420161,7665979224490081,43359718090512390,4057924416902112,533941009647105072,76367807864062,7665979224490130,678107582352069120,411193234199938282,7330530777375841,7290288058777441,76318926967776,530747402837557392,411192857133425761,346304574787691617,526690711585161313,346268245433361505,26225949181280353,533945706618470403,7291413404909725,11196958804116481,11271785640998880,75941903798976,360695584480306329,3757344321508320,533944923436007472,76335192954910,7290288059203632,43397657508155904,396765063684352800,3607054825886688,533945706618470448,346268220972292126,678107582310495744,411193234199938282,116634987537505,382337691809218706,43416109268444257,3832390807009440,75976938471314,360705160862816403,10971141605708737,11046290583896065,10859011408138752,3983063014245889,7290418603769904,3606996903109734,43359897552961584,7665555337749601,10821235068970081,396765100207577094,683668089761961696,3606960635127090,7327010491573392,116634987542544,11272144361619605,86416908438362209,389551181482911853,11196958804051969,10821235064551392,346269500936568673,346343320938198528,3983063013762197,346304574873105456,7346190137426017,43359316599914497,95582554210280545,349912113530540544,7330530777375893,367946261732579425,3983087474943145,382374053482192126,95583157202981376,7454192410331137,11196958803605184,526727113856792352,76363730892336,346268196511478832,95582553849312768,346267788951163392,7290418603341792,7326616988906497,367913394059097600,382379528626154502,3983063024480064,86474396289908790,7454192456761453,367909875726792768,360695598322876585,11196958847828065,4020252289456993,346268375978360880,10859011366565376,77647772616193,382337691809218710,382337691809218657,526690711585161313,346304570557741057,11234148079295329]
def tc_r0_ex2_p2_1 : List ℕ := [360696004439703649,11196580079517697,12700257368850433,530221731943624512,346304571400009729,114282772660321,11196958803600530,3607055930032297,11196958803600528,7290255485436001,411192851081838433,10971186349934593,985475796664417,533944923436007472,7326616988538910,7330530777380544,7290418644910177,346277369283572737,683668130530595328,351753738681582839,3606956134958640,7326612997383317,7326616988906497,372041719922299392,51]
def TR_item_r0_ex2_p2 : List ℕ := [tc_r0_ex2_p2_0,tc_r0_ex2_p2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 16).take 8) (decR (unp9 TR_item_r0_ex2_p2)) = true := by decide +kernel
theorem item_r0_ex2_p2 : ((J0L_ex2.drop 16).take 8).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p2_chk

def tc_r0_ex2_p3_0 : List ℕ := [469833907378057,491204979584409,411196871737277566,415325075480046201,45104055108286470,371515686990742086,678118100429435952,454476396729784427,396769364523233088,678110955916898186,3832814331004340,351790138254735411,346304574575838768,1820678358274560,678111365559757875,3607339316281643,3664897450666613,350287637440905264,346308488152538162,43358910871537344,11046290158794912,7214691033547777,4057829886919686,7289835526252510,48074643450893664,174785122733714592,382374054076668486,678341015280009222,3757633143570731,683706836790116931,3832431320853803,382377967271158750,18485999384592675,683669712313843200,43513534661815595,3757360628962656,346269370952024405,411196765232420352,346315533481686816,527066839400855520,25248659991017475,79202589213823488,678147694484539599,21908612617105834,495486192047616,11197007726524464,21924312071603041,264572692959744,382338059968198706,679042425029187,530597460045206551,683822366393039998,678110909962716594,234811085193333,47116172766118513,537811375964557824,43753208625000574,234811034825766,678143780696042547,3832814331004340,1219520374014579,346323356738507760,3795205284850176,360732366367801407,346304570801522694,46890754823951040,43518192059464710,43739054942262432,3832579694597472,47566678618745907,3607339276578624,534320647175079984,346269443860492414,47041003572171264,346308488152538118,158555833766023872,47566678618745880,346269443860523808,683672044319544000,47041003572166955,234811071926860,22542466280785968,351757652470536960,382374054586686000,43773381669229056,3983063068611072,455972725730355,4025724082569264,109784911301432214,678146125452120864,151399910974981556,22541863499541519,22541859343277856,3832797991891776,346279701249487923,385981394751853056,151341954280985328,346308488406817359,86474775452129088,495489758321667,460075288064744498,234811071926784,4020655814007696,43775733465668223,10820858081186304,112721453826054,683708405822661598,7665979224491444,382374053567018496,46890730368073825,4020635392588806,12737035019342736,11873261538837510,389557425756935232,22542462757310976,360699950843565984,4792450917341088,346269443860906032,454517316591211081,455997223600710,3757628811903600,47341241242866672,3607339321590411,234811035224112,534320647175061552,346304576401469566,4734530918210406,490010453701680,3607000894200434,47566678533783615,389593425099483936,4057865569555398,12737035268878462,115070236416102,116634988099638,683672019858358422,455590512230699,360732366707540031,530221748281939872,4734555381158448,4734583880288304,346304574872679504,411197164296345504,500182787654214,411197270297444985,346304574957613034,86416900289699328,382374053312643075,3795246031756134,47566678533783615,43778860934885280,86474437106762598,683634040268009283,3832846945911083,678108650258939957,4283642050117931,346278046042884144,678111332981543616,371553207608459541,4283299802857152,21876504686817406,360697569957052710,4283299697541123,1819895601365139,452083393557552,86427516266409369,386360639032836110,86416509465363462,3647259923853123,683671637608846896,3607412699824427,4057865569548338,452250543810526,346268220972641337,101819572609411776,47266437796139520,12737454670933344,11497195464832512,373436520923114497,116634987542016,386319543993636734,7214691590406293,3607412662679328,346267829678883984,346304570551547905,678147694484530273,3606960635127083,346267780805394581,18035253209825857,77582542832641,382374050434136118,75552435569665,346306140643055763,79849597805665,3757262869168272,346268196510999696,11271720590751746,411192863162906400,411196768798123009,411193274968577952,454517703768148800,411192863162906112,22541884306975297,346269443863228224,234817272157008,3646089861792816,415475730605414367,367911131229987936,371553209627885569,411229632649969344,264572390485824,7289509546880991,360695988092546880,75939991008768,386319568454811888,22541859093074837,3832895865623328,411197270255419449,22542454606238208,678108650259004422,1143592828655915,678146129224270899,544875031183787444,151341547569611334,382376401840843791,1219520371364352,22541859093074928,4283642059850310,360732367217166384,385982958144738816,132677487825408,367948606056431760,3607071982682209,678145346636267573,411197172452722965,136973635955896128,158555466898716687,353483339650882561,367927650681338886,3607001658616608,22541859387703920,132677487825408,115070236416144,3607453427318838,534318294957097109,346269443860492414,234817357091328,346316312167936126,4734526840903008,349912117480458288,411229637746066994,360699999767695872,86416851404505600,346306139879169027,678341015279627232,43416056558518571,7326613422061920,533948490692579136,43359771593554911,349873954096251457,12005168923210800,43363229028595776,76359695603040,389557425710937648,495486191370337,451700253508755,7289837650289808,382374049325590081,3606956176053216,76527568954512,119762452371607,7290239136887856,47566674372049929,119762082501120,538111548425779250,451700300611743,4283258865343545,7290214675706928,451655491894281,11046726388498329,12700253377378080,75939736200769,346306140133401747,396765065601515617,7290214679651905,3757702153876992,411192855263978640,65001002100009985,346311615616750752,125066705648544,454520052464375959,4283258906345569,10821357370930224,10821259526243329,86474437652726881,346316825340555075,75932397310800,346268172054242451,48066808147052550,367909476278736576,11046685615432801,460073718599123521,86416856245076607,43784070654209859,4328332627235328,346305186317652528,364343619048592896,3607461582483264,48075071819268146,22541863669000704,4283642009481120,4020635392570416,346316311918400400,346316315899784544,3607339330239168,349912117480026238,346271748732716594,43772206984063968,234817272211968,3832435902458943,396769485008241279,48017885232770880,382374054077082630,47416385343067104,396768990467151360,367948611280355334,452251818132486,4283258908999831,3832846906107027,43777295674104432,495486211921801,86416875828347955,396769485008241230,411196806020929344,7706254516480800,3983063024480064,346304574873105456,4057866418901958,490793211226174,1061403300495993,678111365559776304,7290214716802283,94680817840804806,76441232871936,454520056031161392,678111332981538913,86474433067067627,3832431147113485,460036942360740912,48017600867008609]
def tc_r0_ex2_p3_1 : List ℕ := [3607000894153830,346271747458646069,43739388235639296,679092463267757862,86426733573643499,389552745641149453,22095499653518112,346304570543622339,3832497307975784,7852626404195381,25774763668738560,225850088849376,244399642630270,86474413022063670,86416484701105741,22280421802798381,678108943908679562,678108577491644651,382375614963254698,1143592825093920,3832410931688499,86474409242001749,109033463815815181,25624387796359680,346268971119919107,367911449408664384,25474118731928544,117074083900101792,679092469080509952,4283670584624363,27130034423071011,101819567939743014,678107378428383744,43550295272719690,986258510221824,86474413022036040,86416484701105741,367950175522053133,25474583194877955,346271723421719040,349874464843284483,460002492065267763,3983063055340032,346305194046380158,86416892172441504,360732366112997389,683629396208179782,3832895825834219,683634823028831285,530221447569016043,346285955158152195,21869524055195616,346278910338044931,382374049532613600,346269737577968448,25248684488496096,3607071982687296,43775733890755632,7251472750275072,382374053736888096,11196958817064842,94680816853450854,678143776750539264,367948606059087083,10820851887145057,3607071982686720,382374050527925237,79202576423200321,3757250046246925,530221352783829022,678143777129644033,151399878357419444,79853950255119,3983063057989776,3606960125979699,346267788954495125,1143592824619009,367950175521961008,4132969416032353,396804190466790288,986258550034944,678146129224243251,47266462259971508,367920597720462144,530597501327872855,396807324451349470,552088569181967328,151342035781212286,109860055879366671,151341571536417600,986258513378319,346279701249469491,86474775484666368,346316315730303949,3832814328353760,47416385306345523,526840263168547447,367946257915800867,21871842940288992,21904694502211587,25624774857028416,346304570801094624,396766740802245984,86474832519200736,367911465751314734,526882882656960480,1061403304034595,228214667473971,21870065660461392,346304570604655104,21869499188805600,27052139879055363,263006919037440,367946261732579673,27170306405236512,346269395365936134,43737023691920544,346269395620267878,3606977707508739,454478198876356661,396801845486452704,228378040570656,21870065660461399,274752825490944,21904698488832048,266924738534403,263006936783189,25624750385617977,27164830410915846,11497171195653411,389552745683091745,228378040570368,7333657989147990,266924483721219,382378746091733333,3832846948565859,3606972656025939,21924291894773815,46890347352621216,411194799675731305,346304570554321728,109033463855191008,43550295447016128,3606977197403497,25624750385176606,263010694643718,25624807461265438,396767130402438153,38020836884448]
def TR_item_r0_ex2_p3 : List ℕ := [tc_r0_ex2_p3_0,tc_r0_ex2_p3_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 24).take 21) (decR (unp9 TR_item_r0_ex2_p3)) = true := by decide +kernel
theorem item_r0_ex2_p3 : ((J0L_ex2.drop 24).take 21).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p3_chk

def tc_r0_ex2_p4_0 : List ℕ := [534289430472634249,349874052823177342,3606972611429427,14580454322783573,3983063025355584,10820958769447056,225825627668448,382374055350753406,21869519923434435,346316312767739907,187862169457632,382338433759030335,454513007430992451,386657304235130943,3607339330230240,346277271438849072,3607461622190668,360732362980571189,346271743935189504,3832489154926086,382377967356533817,350136952982766150,47566674372036096,382378745922753024,495486192047616,3983111936686128,533945706618470451,451700299726995,116634988099641,7331310223598742,86473992685796361,367946258213929549,382376402859649824,86474041608158214,346271745439217677,678150825515739648,47266478565655988,3647259926903814,389555184368310293,158555467917939846,454513790163105793,346309267343486784,454480539035374080,94680821228110854,47266437794370048,3607534974873482,86416851404501616,346316315900166157,47266437798794208,3607339279564806,683672060592544370,530672259077094635,4283300062615678,679092462758163507,94681420616817899,86426733508679806,411232376123873869,101819568028216608,21683177609246208,44269633258204992,265360241618211,459209986061893872,4027680252449280,346305186317680176,986258554458624,986264755144752,411231981183096958,3607380087576480,385943820509381237,454520052464375904,678148473297277440,12737039340415210,346315533736532070,115069981571040,21682015708456086,534063996218115078,227807490365566,346270226618741810,21951649434627363,21877395139100160,367910642189601600,21829553741039619,360697553618733888,459209607465697248,86475599009763840,136913740531827277,8114072599323651,3607412663162886,492407819255856,461142077631895,94680817840804855,43739137328874054,678150825516122118,3832814331004340,683671662166652981,455672049501419,346304575637554224,46890714059739648,382376402859649824,530484738555165702,25248660030849603,440050019991607632,230160497449021,109784915112941904,228214711226880,386319543993631062,530672238736828757,21908611852693117,346269375488121126,346316034428960259,389553157620601392,445650623748228441,22094953309602528,346278910337515008,22095336319751136,447263915781915654,21909390835290624,270491741933376,411194848598652821,21908611852697088,43508833746223971,10820958769447273,10821235068993504,230155571183622,346268591965919376,21868703755403232,678107378384197926,3983103823971658,360736276853569586,3983079323008992,346309267131924818,25699528531902432,230155570796838,3606960125639710,678108568996823093,396767048904475978,4132986789574659,453221431723349,678146125404810297,43519082574082283,454513007646452739,346269375148349952,86416851364010496,534095212931684365,22095344433780862,86416488775812102,986264795409709,43513530247960702,18035253162519555,227391184802304,25774677462270015,65191987186271136,396769484023590048,396769484919767673,346304574363534342,8865515247316876,4734518647532352,48017934157686910,3607054910821728,86474437483216944,346316315730303949,3607380084921312,43739355657831026,86473993195404297,227889533381197,43775733890755647,683672044322198688,453245892877547,4133014553963583,86474437483216950,44269633294369357,86416566999018054,367957999280020045,3832814328353760,43771816714549301,986258519175050,43739137328874096,411231985170066438,382374053736935328,346316312165285856,94680821397515232,174785119007134662,346272126651630150,454520056285555200,396769018412233734,396769072004430816,346271743902560064,367913773254283776,492360000662304,396769478677982551,350137400887503840,986264804339593,158613391394760766,86416892135332440,174785122139553805,346308484627173888,46890714059735622,86416509426020234,47266097353242637,1820678355616326,986264798478384,454513011210705022,3983063055340032,174785121969767472,158555882693689926,3607054911498840,411229636472134704,3606997377323520,683709967776596016,683672003550905579,4734510533444843,411229637236408368,86416851403801158,382374053312643085,461142078516288,346304571400894518,94681420653924864,3607339285425984,382374053312643135,3607461630153216,490006934618741,537435701154054783,488444937857086,3607445314732665,534321430357524528,1820678359155325,488444938076208,492358727153721,411234329505890934,681052785952326,4133011166712823,3982721071372414,101894716593193014,47115810471205446,46890714024456000,346272208155389834,346272208186249728,86474848863781446,346311615663637070,346277271438420672,65413507810650624,94681420659233952,411203116305192966,678111308483705862,46890714055312619,986258519175050,678116477836836912,4734510533444843,346308488152399920,411229632960042336,44344778044838400,1820684646978720,411231985000187952,3607145451846144,440085216114082416,3983063055340032,678148473729706614,3607339316283669,3607453476422256,499400027210357,47341265019798582,3607054910821152,534316733386168373,3607388201605246,382374050435020850,986258513378310,86474437058543664,346304571400894477,346272208194212352,44344778041299456,94680817286091936,346277271503890944,48017885272479072,3606997377323520,86416513576289904,534814553246515213,346304576401561726,94681420658348544,986258550034944,346304574788124735,346304575637489670,456029838513504,500186304921648,43778864497296432,386469511926649344,411196871737825301,158555467917939846,678125169644461057,46965574397657195,346272110344180896,158555524897405440,4734174409906776,678118116670167166,151341646263681131,367918958807931471,151341913512350496,3983103787318287,94681424178858046,351983086713969408,3607054910820864,382377967101729842,3606997373784576,43771820101834800,461142078516384,455615155648567,43774165072853049,86416513236528480,12737038831239181,94605676819568742,382374054586718209,7666146333923329,4057828867703814,11271724827328574,986264798524417,519438073319250046,48017543333515776,411229632946770912,382381094577549120,495486193817376,382375615016319027,453265940164490,382375616043497523,3607355583954912,25774673257562358,227880257158848,678150821951134039,411194840485922218,12737038830824739,115070236416102,116634988099638,86416490649176214,411229632691962147,151978249617702,237265131893808,12737035011879993,11873261538837510,389557425756935232,411229632652822082,79202971882063878,346271723421714639,678111349254520320,411196770963948779,4057829886836742,47566674436571189,3983063057994240,43400788538222742,3607453476422209,123675863482517,11271785641473078,683672044325733217]
def tc_r0_ex2_p4_1 : List ℕ := [47567016806843627,86416859517935500,8114072599452685,986258550034944,94681424179169328,351983086713969408,3607054910820864,382377967101729842,3606997373784576,3607380089340543,65413507046234745,49437338784]
def TR_item_r0_ex2_p4 : List ℕ := [tc_r0_ex2_p4_0,tc_r0_ex2_p4_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p4_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 45).take 15) (decR (unp9 TR_item_r0_ex2_p4)) = true := by decide +kernel
theorem item_r0_ex2_p4 : ((J0L_ex2.drop 45).take 15).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p4_chk

def tc_r0_ex2_p5_0 : List ℕ := [461142024597385,44269634361349014,61318138932270432,1061403256719363,225866436084055,235707769673854,346277271503859504,79202671208497443,360697553607573508,151341542984941536,3983087477173263,683704940489045043,94680817840798955,411232376123938942,346278046042451232,678108557020151809,3907633902060779,382374049447674195,346278046054910784,349874382838436688,346304574429852723,3607054910821344,86416566999013394,382376402859617581,986264754688512,346277271438481534,151342019522298217,3983063015964676,346270300002284592,3832814331007488,386661218030300213,43509229069326918,679092462755053920,86426733574058219,526878965048629549,235707769673854,317000600082768,25474501699633392,530638982648142528,86474408777635966,25248660840364045,360696746390031168,382376397808636896,19915734981307683,19059369593472006,346268612574697536,679926099800185824,346268583854606612,382338479072973360,526878965047717113,986264795502718,94680816938385744,94680817840804803,263006877478179,453608142271538,18034773022015833,228198403773120,21904694244984437,679092462755044704,94681416194879723,227391141003267,151978249756702,3871927716872019,79202580758005781,21907458113669967,25666277359459008,27131974970808288,21924292064260608,27129626865921318,678107794479464451,385945004626782538,346308488321854659,151871490349321,3982683864693790,10971162143539250,537661102746414912,346306922891312254,227016323947488,43511752735847475,3832789827373251,527067425959603541,18485624440111106,346268172061412160,47040641092312032,346269162726780265,21904694244984097,526690435248488643,360697154374877377,11948422590955488,25624750384740289,25248660025545504,101894712647717664,3983063025364874,228198401999093,266924737981782,94680923741946485,21924287435718144,21904698063744582,237346669200390,101895320393690165,21908608077501216,282628561337856,25624750424850792,228247282335747,46890351427267639,411194799675731305,382374053312234400,27129632943145251,21867917365767459,382374054501318720,367953302733714435,27132341888024352,678143776876692483,382374053312229802,678109000975842816,382339257326568874,266924738534403,679092468995506229,86426733574085867,21686308938104845,112718320515075,94680816981341232,25474493513281344,346308488151980544,86474038332363600,382376402350451725,44269634361341958,86416566999013440,3832846906153549,43566370260517493,273679848636768,3606972868931478,151360479336361301,349873970566053912,415174760664855600,10820874351504387,151879732522345,346306140303391774,389552749887799297,112718320515075,43509241133134896,683669370872075616,187862129668331,678108992822204542,187862169454868,678111332942214192,371553206749379914,119762452320768,4057825649375285,151341986858745744,3982684289679384,346308492361531539,986264924558160,461916617077534,499401526818888,3982725058314294,534316733385791614,346304574428600446,3607380084921312,527110310492403314,22627952167671934,86474437483244547,678110950828652557,411231981220136171,382376402010304416,44269633293488640,367957999534800960,382341605598172128,986259622319046,349874052823177342,21924291469667379,25248660030849315,3832797991799616,86474775440913458,382376397805977902,3832797981523971,986259622318992,227787358551600,3606960125639710,678116477770951733,346269762071692523,371553210052558850,94681416072402432,3832406865948480,27128041092071477,360695596797149187,382374049321626625,3606956135138401,10971145665782933,11497537796631651,346267788951159075,679091686245241824,94605778909201642,225825669665280,79213612323225744,382376010206684270,94680822133348373,22627946991826947,683629343514574851,228206513287403,367958512750215216,678106995201446931,346304570416202027,21867909254480499,226632843966240,382376792964483408,86416566999013397,360697163341215757,7289938465067520,48066812093841409,94680816811513344,986259622311939,263397997131603,367909480525386768,94680816811868257,367946261987342112,382374049321165993,115065660487681,460001317453479984,3607461591330698,94680821228027952,4283642046583296,986258550030969,460046419624378416,3757628814562080,346278054196675632,94680820802972640,986258550034944,454485708352784405,4734518647578432,495489757751422,683704489071458357,3607339316964587,94680821228027957,4283642007443232,14619571485024286,526878965048684352,679092462755141758,530221369730827499,382376397766285438,683636388332940336,3607054910817515,227889532698768,382374049321286782,12737035011419424,21754404578834208,21904694243454243,3832895865618723,3983063061528915,21717301381361631,367946257911819267,386319568454816544,367909472116464245,76359658452769,533945314814902608,346267829680101502,86426733508572961,350287242217832461,77517483687937,21868295750544531,7440137294709026,112717379188512,94680923741946009,367918958872958977,76722919096321,75939991004307,411196768799440897,349911523587686497,11539415468017632,85410131807040,112718235587478,10820852009727024,43396104091352929,346316034427173216,389551592105022000,530672221570498713,11196958804033587,11046286082810977,526727114112107526,7290214675273825,94680821228027905,119762069230368,86416924746249264,132701954310253,346267793665087635,79849597810176,382374049321165968,10821235066416960,678150821570646528,678106999742801195,371553206750264651,986264804339593,3982721071474750,678150821953853566,454485708351463701,3983063055340032,346304574363129982,537435627764323680,346304574363129982,454485708351465984,3983063055340032,346304574363129982,47266437807641952,389555176213910688,3607145451846144,4283303624884272,4057869806125118,47566674843992701,389555176213910688,3832797999863690,683704492798445616,3607339316283669,3607453476422256,389555566623130229,382374050435020806,461142013492230,3607054910816886,986264798478384,3607002168689712,346277271438849072,683783983142595072,678111015961167083,86416657538678901,489224733308929,44269633293484665,86416515116642186,109784912150771726,317783367751488,43777295419384798,534814553283236832,346278046042865712,530447206986552288,1135765295825475,86416892133110834,22094929609058595,21906259804132032,678150821949986304,382337691809220884,227012499224352,411229632652822130,3757253881236288,47040636856154165,678150821949986304,382337691809219914,346309266929421120,174709977985898665,367950171576439296,415174780663437313,94680923742619206,461142078077958]
def tc_r0_ex2_p5_1 : List ℕ := [678116477836836921,79203028997506283,382374053312643086,94681420658348832,86426733508679806,43511162097162829,10820868867883299,367911482022604608,986258510222304,227807238215806,346277271503859504,43511264271728931,187863153260547,346269778377376083,265356183287810,678147694739813427,350437532794142229,678116477782536074,346271744496090347,22094928641364816,346268172061412160,986258510222304,454477807754598526,3606968279269152,3870345947470901,382376792964958608,3983063055340107,530636206258641022,43744516752136318,3983087529787683,678116477835998256,43739046788531435,440095391725142022,1143592825974054,3607380084916560,346304571578726453,3983087520944928,86474045679653712,43744516752071245,43566341692492608,678146907907888131,382374049532609972,1143592870187520,367950175521914928,11046286124389344,346308488151971616,86416566998340576,7253820768789613,151341534321587712,382374053737316367,8199371551214400,112717271678977,3607071982682256,367948610431008821,109785035123785825,4027721021148960,94681432757583699,678118116670626822,151341646263681131,86416513576262223,346304574618283021,94680817840804757,1219520379322950,94680817840804848,4734583916986950,346308488152399920,1143592865763840,43775733720904755,4283299802857248,22627952165017726,382376401755467046,21951649435594560,21869576902213926,25248660075959235,79202588920196928,360697553607573519,155008592516064,109784911208223796,346308488151980544,151341542645202912,265359392713743,309962065572915,29756358250786128,22627945880174595,187863153260547,18035171666362707,22627945927508547,22094928857345930,109033463859614400,266924653051680,346269375148796983,198042562124041,18034936945901814,267703380840960,411229632652822130,534092860847370048,678108943899759742,1135765248078059,382375615050842352,25474085998562112,109033463774679744,266924737986336,94680923741946487,86473992722923008,21904694545121869,492358981966854,86474434095993751,346304575127863309,346309267354103616,273187309934953,43550117820315702,109784911294043139,346269737611399680,678108984708174816,382374049532610836,1060620503390211,492358727024688,94680923742628471,346277271449972544,986264750265168,3644524346213424,346269939541774896,346269370948489728,346269370946720544,367911062857608553,678143776876199712,382374053312229802,382374053312234400,678116477782536074,346271744496090347,22094928641364816,346268172061412160,986258510222304,454477807754598526,3606968279269152,3870345947470901,382376792964958608,3983063055340107,530636206258641022,43744516752136318,3607461630153216,94681416450097200,44269633258204992,4734143833817094,3607380048245811,683636392403583029,3607054825882858,27164827447474224,346278046042451523,382375619252895745,3606956146068288,678116477771511701,3607339276497131,94681424943148392,44269633249280928,346304575637056806,3983063057994528,367948611280401459,454516924999974918,678106991886336639,11046384944088299,367909883922092544,545025275831259936,353483437495146622,84521589577632,86416892135718960,86474037695791117,396804190203131917,158555524897406112,86416892135718928,367957999280020045,3832814328353760,3832830599224377,11046286124384885,533944923436071942,10820852349098110,3983063024480064,86416851362706480,367909883928281197,43396091945695008,11196958858450272,396765158129865792,346268379968976384,3607453476422209,389551571296911509,382374049362744096,10820855915362154,3983063026332480,7289835781321776,367919741578161984,44269639663588179,158555931566708544,94680816821581848,4283304219044448,385943816141024307,43738989255539718,43739046788651134,6]
def TR_item_r0_ex2_p5 : List ℕ := [tc_r0_ex2_p5_0,tc_r0_ex2_p5_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p5_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 60).take 12) (decR (unp9 TR_item_r0_ex2_p5)) = true := by decide +kernel
theorem item_r0_ex2_p5 : ((J0L_ex2.drop 60).take 12).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p5_chk

def tc_r0_ex2_p6_0 : List ℕ := [346277271449972617,346269376847909712,228377870701056,382374049321184400,10971141589804129,7289835780865824,7346573236090848,115065481393153,346269358671031634,21924275162218464,7330530777380352,12737034839762209,25398933426054721,21924271341480961,3606956136248832,3607339276477589,11497154700607637,11196958845174051,228381815762281,114282724893840,7330530777375891,11196958803600673,76359654024289,79212829630104624,985476863637517,678108556595529264,43550295272719690,382374460998996480,79212829630524437,21679264287866893,679091680037058048,225846176570602,79202588826332496,21794341578234734,79202572478157504,3795201155828558,94606267286620181,21924654352962048,10820958769447206,44268850535698944,3607062979613376,679166824747705493,12005588368992586,346269541705196641,43739371962634944,678156037913111040,228375700467947,94681416025014677,4734143883804963,382376401840816176,3644520820900422,534321079747269456,227889532819582,94681416025014672,3606972656910627,94680822132675120,3870345947470851,367950591616845845,11046303406817376,346272110426460672,21756753022067769,526729458309889536,346304570543724670,986264843157795,454477808009402494,3607339329552675,454515359739245616,3607461591330624,46890375888448565,367950591616938912,451663730058336,414799061212201104,367909883882302560,10820855915375713,3832902070276608,47567041246790256,986258563306848,46890372071715888,86473993232056944,94680817840797709,3607339320705315,227889533381237,21877395139510322,1061403266985792,678106995242628144,47266054612560203,349874337191804934,3606978536893493,346269778378260821,5410813223962467,21869861268354096,346271723252296707,230155511519593,360697166728473648,346304570587846560,4283275343890275,228190206274611,21924291894773808,109033463815405056,263006919037440,25624750385176606,3606977707425798,683629347285817685,371553206665329899,382374049492800864,151879732528995,346308488152087582,112718320515073,678108556595091797,25624750446085355,21869494868717450,3607461591330624,454477391657413685,25624379387838240,459209945253888006,4027680252449280,346304574363596693,551863134938534880,382374054586662960,3757628781047616,46890372071688240,86416566999012912,382376402859617581,346271747883365382,346272213495103494,235707769562169,367909480524948627,7326613422056595,75931583791105,11497154654617491,382374049365400320,22542462330868704,7326616988432160,43359310530187776,346323963925771776,86474775480243168,3606960125952013,7289839688721557,10820851925203296,382374049362739777,46935331212751849,679092462803327328,371666342631703787,48017958656022505,411196953189487296,1812067978456896,346308488152418352,349874337228526560,678116477837767728,4734632840233271,346304574363019390,3607345570590602,382374053737316415,94680821227646880,43738993240773120,94681412500253184,683636388332940291,346267887685928171,3982696361570112,86474437483216944,21877395139095853,10821235075264320,11196958815203136,382337268972632065,526842199681303110,25248643674319873,11046286168206339,227807275259040,25624750424850768,21904694244339049,10820858081181987,21794349687289632,3607461582405120,4132989922913333,4132989922913343,4133014383652181,94681416025014485,25249067426322240,382377967356533763,48066811717386822,3832406684997792,11196591971281971,396769484919772320,346277271438885894,47266437797024544,346723011959095878,382337272444409952,7449603624871009,346267788951158886,21756752852216833,346269362750963713,21794355800815392,112717209337344,11046286167764115,385943453336868000,21684751873090704,25924950650004769,683668146796475904,21867570068844779,7326613216788577,75939736246374,7483947314872464,226241548250473,226241592459408,346304570542746960,263397997615105,396765075661411344,7440121032410977,10820872987223139,265355024302369,367909480524948624,7289835825954913,451651330980873,454476229748204697,459267490991112351,43363224323168257,526728675381328224,411193356513804447,411196765232185345,346268954809469760,117413795861472,526731460218376752,7333657865257119,3607363736404998,12700257368417429,10820892693464070,11539415476058113,7334098034389994,346267793665087590,459962220803756592,7666011798312961,7330530777891846,76322961833760,389592295463637552,346271706689582953,537811351474369344,367950175521612766,346267829724221952,373470192117752929,10821265772839059,10820851970314752,447262334722824336,386360638778032190,11103427536427009,7290239181323328,151341534321587712,382374053737316367,447306156674924545,7331309590123008,7289836035720289,677093728080384,530897692290720919,3832798027088449,7665561389343891,7290418603341312,367909476703819873,382381094187274752,7346630312179200,10820892697376928,367948606064394337,12744079659873792,411196765232249857,11196958847828065,495486192047904,7665561389343891,7346190096285702,346267829682644065,76318931391456,12744079660302384,411196765232249857,86416472638144513,3607380043803651,86474396799562800,43398440266825827,7326616988432736,3606973373546665,7290214675273872,3606960550625281,677093777178773,346304571400901623,86474824407028224,346304570418856045,986258509120609,3606956134907952,382374049370701973,7289831620408321,7290214716801193,346267793665046880,18711490660775424,65001002439361633,43519082573616288,270051694908576,3606997375549776,270051697613091,47266494831221808,21682023860031264,21870065621173251,43551860958167334,7440528632698368,7483947315314691,226225410665833,21869494433759280,346309270909779456,367948611279945696,11046307060804777,226229487141889,683629343509294135,678148477836909803,21908611852721387,492358981966854,3983190669716023,367953302609363521,21716840401113888,3832846901706912,415325070159031347,101894827685567046,382792511334242886,43779308880786409,3875849662699872,454520052519851859,454097193403398,360732362131224633,3983063059763712,86416512982106166,4283299697541123,9033791391203487,530371638329873760,411196765232185345,124463329852320,86474433067499577,454520056031271939,469744195405830,350136956501803065,678111007808135136,1820678367117429,353491167228209278,48779214921317382,151341629106886560,109860055879366671,151341571536417600,158555850034166799,351837982842273808,3983063068611072,382374053312689200,367953302997872448,346277271438420768,94681420658348544,86416859517935498,8114072599452685,86474775480242688]
def tc_r0_ex2_p6_1 : List ℕ := [346316315730303949,48017926041113568,492819454628832,346268229130331184,3832798028857441,4283299632522387,8274516335198367,411196770963952992,174709977731054496,346285955158115329,382374053737316353,43735038214289472,43777344341689926,6]
def TR_item_r0_ex2_p6 : List ℕ := [tc_r0_ex2_p6_0,tc_r0_ex2_p6_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex2_p6_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex2.drop 72).take 36) (decR (unp9 TR_item_r0_ex2_p6)) = true := by decide +kernel
theorem item_r0_ex2_p6 : ((J0L_ex2.drop 72).take 36).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g2 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex2_p6_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex2_d7 : (J0L_ex2.drop 108).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex2_d6 : (J0L_ex2.drop 72).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 36 (J0L_ex2.drop 72), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p6, ?_⟩
  rw [List.drop_drop]
  rw [show 36 + 72 = 108 from rfl]
  exact item_r0_ex2_d7

theorem item_r0_ex2_d5 : (J0L_ex2.drop 60).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 12 (J0L_ex2.drop 60), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p5, ?_⟩
  rw [List.drop_drop]
  rw [show 12 + 60 = 72 from rfl]
  exact item_r0_ex2_d6

theorem item_r0_ex2_d4 : (J0L_ex2.drop 45).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 15 (J0L_ex2.drop 45), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p4, ?_⟩
  rw [List.drop_drop]
  rw [show 15 + 45 = 60 from rfl]
  exact item_r0_ex2_d5

theorem item_r0_ex2_d3 : (J0L_ex2.drop 24).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 21 (J0L_ex2.drop 24), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 21 + 24 = 45 from rfl]
  exact item_r0_ex2_d4

theorem item_r0_ex2_d2 : (J0L_ex2.drop 16).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 8 (J0L_ex2.drop 16), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 8 + 16 = 24 from rfl]
  exact item_r0_ex2_d3

theorem item_r0_ex2_d1 : (J0L_ex2.drop 14).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 2 (J0L_ex2.drop 14), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 2 + 14 = 16 from rfl]
  exact item_r0_ex2_d2

theorem item_r0_ex2_d0 : (J0L_ex2.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 14 (J0L_ex2.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex2_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 14 + 0 = 14 from rfl]
  exact item_r0_ex2_d1

theorem item_r0_ex2 : J0L_ex2.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex2_d0

def TR_item_r0_ex3_p0 : List ℕ := [174785117988925321,8114667056752702,1219520340504384,94680816821588976,10821357412029120,455997228028704,10821251413574256,3832506226119168,43775733890755637,349873999400987808,360713754956021763,678107084742978048,4734510535214315,47266478565654672,10821235069403142,382374053822251014,455614051505094,360699537018894390,678107084742978048,86416509419772011,346316315730315277,382376402010685441,461142012999168,382376402010685503,461142013492230,4133014553963583,350400037096839797,47307964726328832,43735123659534218,43735123723622406,537435285786537792,43735123658549374,3607355593755456,3983063014195252,492358981874739,174785118402992254,530258917006983171,534316733555550334,360705837622110334,8114067375395328,101819572354603590,112719178708998,492358981874736,346269354342451253,21725426146459489,360695580489285120,678106999658299393,7331309544139882,116634987542208,8114067333365813,367909480779752547,11196580079517697,25398949316776902,76318887158880,7328961272521776,346267878345879360,43367902515560784,346306137000523782,86416509456889344,346267794230378605,371741504116069200,10971141419529267,3606956559249216,526882878837522576,21719189561868385,75939991008768,226314676565040,454485708285963600,3832814328348769,158574383279908469,386360639032836120,75576940936992,11271720415602814,47608112037607104,396769014420811657,43367896273858442,678116477770979910,84527861466645,678110950228830334,4734510535214315,3832814328348816,346306139879030837,382376398801287169,3983087520944928,1820678316808318,534316733555982384,678143780865452158,455956454965355,8114067343528944,986258512927302,112722473041970,678147694739813424,3606956189320427,158555430536555573,382376402010713112,174785118407801862,12700253294659587,360695580530835745,263006703645697,10820868273340560,382379528626145281,346310050403746081,76343346570336,719354664907831,226314741602455,10820868231758162,75536169173089,86416472213056659,530221369133629549,360705063018047614,367909859474182656,46890372112815072,76446541730304,75932007612243,346268172054242450,367909481609229313,3983087474947584,678143780865452158,43739371962631403,346755439325145600,7346210988911904,11196575663827969,86416851362660355,76441232867629,396768993951052851,21679259834170371,346269794646408195,235707769995270,382376397649379664,679926882561997827,3983091850840341,396768973270745185,47609677553679369,47416751765116896,411197188760179872,47266437763510080,69063168245226049,21773997902523552,3606974413977601,86474396714582064,7291397055016045,226812350697984,7289872475379742,10821275874754657,382374049321171296,526690332649663489,75935916795169,46890330919501968,10820851973853696,11196579909676033,12700693598579718,7441686716728419,7330526827905121,75939736250880,227889447764112,79260500924743734,21868344672888397,94605672234599523,75935745202467,7289835526517808,10821275874754657,7326612997862401,68532059057656992,3832435392395424,346304574872840254,94681420233675264,7291401551225958,346269360582038016,411229632652164961,21758322357052513,77517632378881,7331309545890969,7330526832333312,7330526832333312,411229632651052201,346277271438369889,226812309170688,7289872475379742,10821275874754657,367950175521481825,367950175521481825,7346190141849697,7326613216788649,112717208024065,7290288058777488,346309267090374144,11271720644753376,7289836290450723,7330526832333312,389557430127138817,4132969369583619,12700257963033749,7326613216788649,7440708099391489,11196958805395200,7293761811975050,7330530777375843,10820851924317696,346272085838772192,367909476320678400,488440947078145,7328961312325776,69058072292332704,346309267088153760,544874615595864576,10971141590264833,346268196512776035,7291397262021120,346269395364120577,25474118727504384,173041524917176323,7405671577485421,382376401755909122,360733927681327395,527067638211313440,537585554377064451,18410487760771870,7326612997834753,346268172054265824,382379528636476298,396771321544114274,396771342224440323,43491196982624544,18034788609299808,174785725939605290,346268955019500386,389557433991172608,677888630636546,678300441182454,683706836742810678,346311619183145386,346311615662752009,447263601905369666,382378745994416640,367950955009278146,346269370946716227,237265131439974,14634444477874224,453648952890048,678143776831045968,396767032598791499,396771729103978464,228173909160844,25474098301175856,25474509851590950,189427643034630,360734711431779312,1818336335671104,3832398617905203,346306136059313278,396765850480902338,228214711227072,25624766734074199,25248708916153228,25474477236683043,346311615366398112,346311615617685769,14619568004902850,534020847076643328,678108201956573437,389552329588212978,4057837191217154,527102833776454995,25248661009355715,265358967602688,109034071775428656,367919015883992258,14619571315047936,79260509078470658,991737860751567,18410911670863923,25774677462288386,25925329376953923,21793665619819200,18185444812088138,187862041198272,14615653621303347,346268954812055520,683709967444478858,79260896000510229,360734711338874895,14580861498427395,14580062432745984,14581024743283488,346304570458245123,360734710357721954,4132990262265026,133538258175317,21774022488391830,367909476322443363,136913837527886113,346308485189842947,79202590266456576,101819571845428237,47266454101819489,346268172054675462,3832773529743168,367913435252862005,346304574873086982,94681436965802496,455591106773574,490793211445299,117413758713747,12006354823769235,3607054910821440,678150821524663443,367909900229543243,79262445205983744,534054518104965133,678143781120366622,3757628774799666,7299411974406192,995651604753216,112721199022130,533944923435574416,172983625301581054,11046290159250445,382377967101619201,7331309599652640,86416892172440928,452083437305966,346277263352315955,94606275439867872,3607054825881889,101819572270055477,683704492033600609,8431067846256887,76318928736768,346271747882886288,85516184567809,346306922891191443,3832814331003457,371553258804664949]
set_option maxHeartbeats 0 in
theorem item_r0_ex3_p0_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex3.drop 0).take 11) (decR (unp9 TR_item_r0_ex3_p0)) = true := by decide +kernel
theorem item_r0_ex3_p0 : ((J0L_ex3.drop 0).take 11).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g3 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex3_p0_chk

def tc_r0_ex3_p1_0 : List ℕ := [494360472431403,273782192656944,1820678314540086,25624799307887664,492794959444995,349874143363622974,11271725656372272,7290255485441184,389555505932097696,3607353674662521,47266437799674487,346309267396466016,47416385305963488,450917966611351,227791186118263,382374049321379902,396769356372110304,382374053312256097,382374051293214726,396769018412242950,7723153121384457,47266437798793728,440048434177530505,3606972657799680,382377967101720629,3982779669772800,346308485450840112,3606997369360896,346271747883319349,3644524393021446,373506969553699393,411197188716444673,7326616988860422,3892312033007625,346304574957560981,451700299726945,10820856340463673,349873999316075617,679926882610720710,174785717662877973,263010694726659,3983177168262192,228214712107344,46928286434526096,3982697707821408,447299115845981232,3607339316286432,46890375633230453,7251859585598976,119762048194442,677097719119920,3607001658611862,537886117060853822,112721198609182,452083393124502,7290239136869433,349873999316080128,385981002451059270,47608894837458432,3606973968766944,47266437799674480,46890714066818400,713928103483974,43791409260583542,396766643233536003,346272085880345088,3983063034304320,389555122622349365,527106751385223174,158555471389710630,227807297400120,389552749463126073,266924483721219,3607412663107637,3983063067722352,158555858187829301,3607412660045688,26300686492238160,4057890067027008,46890714063274608,346308489341102592,346271747883374598,346308879531350025,43546386197698848,25624750430163456,228214672327468,22095344434102320,445610731330077702,346277328514956291,21908612362305024,534095991913812480,23462372014719325,3606976436064841,25699577392742448,389557442229834240,389557446434592771,4057841418541104,537435289342669872,353523166699725790,1219520377557504,382377967101637680,346309267391152710,346272085880345952,3983063026332554,346308488577073214,3983063060644422,349873999316048501,444691015859893296,23068471832839014,440085219631432707,382337414370193251,349911522682633728,350287246464565254,21869525014300224,227813225107968,396766645252964409,382374051293214723,3982724633687043,389552776179942000,3607339320709632,444689450297376825,3720448333191174,273782192656944,382374049538802006,151341927871611509,382374053822251022,174785315448619590,11930443663200768,346305357545486400,346308496815306720,382341610104132144,43511605716124281,228279895087753,7308005937214512,11196958849602048,492358727144449,3607145451160182,3982725058314293,43509204438668304,25624556475481440,3606977197431081,174710576822944080,349873976471731203,315435132224067,346269786489962544,47266075336163331,382374049326267744,3983175343378944,346308484346689584,537435668532957696,678143781120367870,172983600886284690,346308488152399885,47266437794370528,7251859585598976,11104666772387328,43396096362297504,3606973968094560,382374049368047760,396771325812578305,389551167640092673,400897283813665345,315435183519750,488877085656624,102571015602721686,47567016790036992,346285963376396256,385981005433517568,136914178967746608,11271724402701313,396768965540368896,678150821995319808,389555460623794482,526727113856787625,346268176173121633,23067876563892192,346272085839255553,382341610104132144,396766690613619321,488444937693696,346309267090404438,43511212420895712,46890714055316640,389587946317763526,47416727290876512,382374050613737478,3983063059763712,346304574363534384,3607071983368704,346278894030600245,3607380047817216,445649844758344752,396801844977309702,273789921761286,25699528470389814,3983063034304320,678111332942214192,3607380084918549,46890714060620405,445613442486244704,346278894030535686,382374053821868544,382374049787417568,47990701219682310,683633689151197344,447274217911037205,76318926962785,396765556772438160,389557425752510976,4020635429687808,47341265019720720,530897696877238278,396768973698957894,12704591116763233,382337267859440737,10820851965891072,3983120089855488,4057889851588656,681052276749360,537811013893423734,346310054262134886,47341240595255808,3607339316286816,43776512916314741,267703260613515,9034574102590512,76359701790817,94606292219757463,683667706626150912,985475752437994,678147694485009456,346304570541844810,136913738761691018,10821251413573744,43775729475010561,12887324760061440,537435285392719971,3606956304455710,75937717205045,493920251606066,537435285351193202,678108707269236766,7669852249229589,1060620540052033,382375619252914224,360733927935246918,47266437794370048,136913779954879372,360732365943174147,7440161863403526,21727097555203584,11196958814309184,76125061840995,3607355582641200,95583157161450096,360705160863203329,75939906074112,683706057974314032,75939736201463,382375615261851698,3757286869406400,79260895961155637,346308486132971533,94605672249840582,8274516329894880,43775733635923969,451663475304960,3607062979609200,455997229793906,3607339322475410,79262107208958006,43771820101420621,537886157999357958,79203004494862366,25699516407005197,346267790881634305,346304574787696608,382374050349208710,382346742299323489,455591106777600,683704492034033712,315435082688759,346304574533000446,346267792900634112,534318295334893536,136914178967296030,11271724402673665,382374049362739297,8199377830573062,360732361951656096,493920930608640,460154343294268471,678108577235549187,396767048907131157,396771761718886368,490793466332166,21719628851021715,346306918815218016,396766731884101923,27282688465043424,453265979867233,227807064389619,7330531032393790,346272142916648928,346272110344176198,456085046039520,367948610430696574,346272085843241472,3607339279182816,21886087012612080,265359222899715,282628561333587,23462365723361631,265359222402342,3606974413977648,346271723422166064,263010694671363,265358967700606,716223635518519,389587949526740311,65200430332482048,3606976432991523,396767136732217971,389552745641619264,3832579694592289,25624387966648373,530447190687056451,21904694290317891,411194433011056704,346278054196178017,346304574787715040,43359330782709798,21869861268453315,537435627766977024,21726208906011807,1820678353846563,382374049321645107,537661086429146694,678117260528769663,3607339318935666,3607001149436976,48075470927262768,3832391904072864,47116189072687728,534320643654259200,3832814334542463,47416409767526451,372041720351397024,43518192184180565,488445192452256]
def tc_r0_ex3_p1_1 : List ℕ := [719354924089394,683706836790116983,174785122563840299,367948606489068097,493920935078400,451659663791289,396769017987542071,396768973229272970,346306923230982048,455618033289222,537435289767297081,346285963311345790,3832435902049056,490793211133054,367946257927263225,678108650193533958,47116148261642517,86416512981724512,12737038831285251,119762048194442,677097719119920,3607001658611862,112721199151155,346304570557748214,11196576088528897,7289835781358598,534318299410945536,346308489426006142,3607412699831040,360700073151234675,43523671403303424,136914121932673536,519438073744382979,3607412699824710,3607000894200435,4133038844861040,389591862891448368,22542479062995456,3607363777463142,389555460622025331,678149256435609482,389555460622024811,3607339318051393,43518192104079986,3832408211526816,9034574148993648,495486234726912,460041307412788272,346269443860961286,174785122478910240,453608183370240,382374050435020857,3607339279647750,411196768798130064,346268229132990314,11104642306782720,43396096362297504,3606973968094560,382374049368047760,460191539827906561,47041003553591808,678143780950964166,3607363777462571,22542466280767539,84521576305344,346304574617823358,346311619183130112,86416509470833344,346306918831110158,7290337022710272,346306136355574272,4057870720560096,490010453436478,44344778039526009,454518486991895904,43753208625469446,346311615660102144,43775733465672672,452250544094217,396765473366606457,346272159227212801,389557425752510976,7330531099908097,76318926967968,346311615616800918,65001001844750304,346316931890091072,47266437757266624,3757262869855008,3832390387611696,3607000894200432,48075825619731504,7338355478083590,46890738518262337,48077391135227910,346304574447952998,346271748798136326,86474816248877760,454513011380462691,3832538671153249,346311619183172208,455956454970336,43777295674490928,5783334]
def TR_item_r0_ex3_p1 : List ℕ := [tc_r0_ex3_p1_0,tc_r0_ex3_p1_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex3_p1_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex3.drop 11).take 15) (decR (unp9 TR_item_r0_ex3_p1)) = true := by decide +kernel
theorem item_r0_ex3_p1 : ((J0L_ex3.drop 11).take 15).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g3 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex3_p1_chk

def tc_r0_ex3_p2_0 : List ℕ := [461142024597385,21644467793188990,4283281201727334,3832814328349032,3606976433019221,534063996218032176,3607412660234302,447264384663159120,382378746079351776,267703970955555,265359392373886,716223635518519,86474437101010999,21683179703402797,346272085841052675,25286211758112771,79202590266448224,101819571845428237,47266454101819489,136971263214600198,346269370957332771,346269762070813440,228214709457408,519438069539537520,226221884965512,346269358841013022,112717377428256,4020635429240976,23068471786422291,488444938076166,23067876564320313,3607339320711072,46895410564946546,346269370689317376,4283279163294624,3607396352780350,268486434616371,11196575620006515,10820872647982083,116630998263145,10820869436749872,367909916495427072,11346869150051689,3606972487925859,678107378382512926,75935874319794,86474392261264275,3607339324244078,11346930388813968,101894716593275910,683709184630854144,389551546830422322,411196769222796865,114282733833024,7289843679877150,21679264414914336,346269794646343683,25474099320373254,3607380054945600,101894713074155859,367950566900497534,382341642842073941,47116148259105673,411197188757525664,47116172729069376,368399474930870784,22097856294337545,683704490014586883,519402869913453803,3832773559718400,3607000894200437,678143780696014903,3983103826626837,493920680703027,43519082574495795,21869983582728074,3607339316288256,488441376175155,3607000894586928,1061403260710239,47266494833765424,3832830601740294,47416385051772533,346277271438416163,27132341888669184,519445114359644451,346308488152399875,14581024874201379,21904698064241667,382374054501318720,1061403258516483,46890754784621619,346304570807365514,263006875469379,3607339316281689,3607339279786041,678143780950864949,3983103826625867,94680817284317811,263006936783209,25624750385700921,346304574363451398,3607412660045667,4132977734320464,389552751589192752,3607412660029635,25624750437237072,4057846108946400,86416489030174037,679083199856942,527600657456676919,346269810951143427,683704492034015238,519402869913453803,3832773559718400,3607000894200437,3607002933101616,346271747883346997,678143780696014854,396769380874814795,396771729106660320,3607388198892534,538111954919107637,678148477242450910,3607396392371435,382376398887106610,551863476382985184,3607355623735647,538111930497270387,101894716593220671,47116189067383584,382374053312643078,537435627764318790,678147694739465182,3983103826625867,382376402180168307,349879090814249952,267703730118197,1061403261143088,47266494833765424,460191580603591686,367946261902835715,460080767369161734,1061403297846048,43774168375148595,47266437794370048,488444938076166,548748438754793520,455614213506687,48075858234584112,43511264271733824,678111308520363072,3607363777463627,460191181620806261,3607355623735587,94680816984094707,455980916146758,346306923976393776,1142027320209216,367950171959967795,3983063055340032,460041250336653360,367920581400050694,346306923146045952,382374049790071776,453816059673606,445645927404748857,25249100032668675,3607453429088262,228214712107344,3607388243952528,25624432696504661,25699532289785859,21904698828183846,95206834632164138,382378746079351296,389553153114636579,158613790415466435,263035198522680,678679542153264,65153236046709078,65191987101335616,4133015468371008,382374053567447091,493920935078688,349916998255801399,541497802742761011,43964481032083582,527067609718358598,4283275599323139,3607339276479262,65160769878540339,227807249585091,65198248654454841,346304570387871747,90000841503747,349874377957813299,371931282107449392,21869525014300224,79202671209183744,315435084475694,367948610006335536,346269941922655200,263006874830694,3607339277131833,526882878837964853,3607412660029635,4659003411950928,678108984668845104,382339257327453515,389555485084979712,346309267347828362,346311615660987360,360732362133113740,22702314197389824,3606997338500928,101820175985590323,1060620540056352,382374053567043358,3607339316286240,360699539463023669,79260953036811315,411196781796212751,25474477236683043,228173909160844,21871846952994864,228214708572864,151399910935192464,411196773641647128,18485628346220546,526807734023549834,4283299760357378,187865946429214,382374049447674102,27132358195934210,109034071775428611,346269374724096003,360697553649603936,526767046917884810,187862084103362,264576464623390,3757266183407858,396765957195786485,360734711422931906,14579663112914786,315435132224066,1143599110686771,43472806455944158,227016281048930,382375615050842354,453736735994883,86426733508619478,21681612136562701,25249083722569734,94681416534645027,25699895143658304,10820897109126147,367909932804645984,7476902709756003,346278054196164672,21680829760550880,25248664567388161,1060620498966529,453648909136944,349874060976913534,415174785126036531,46890351766591494,3606972611816809,174785122733682000,226649191219297,12700844946386256,7440125786072355,11196958803605568,367909932804650976,411193438128046369,346267788951159075,7331309545895904,21908607907631616,25624750394879808,349874341560194016,4057865571437451,47116148262045744,360732362133113740,4283642049237504,43519857178558512,86474434095986697,46890714015526189,389555485080552006,683711533289756160,453290445474068,389553112346001753,25774675017290691,411196785148035433,25249026647042880,3606976432996416,101820171700371797,367919733412445190,678117252440517120,3607339318936906,346306918916044857,490793636173830,492358727024688,349911518492308085,25248659980451616,3832407121637184,7289052768295541,7476902707101795,3607063064543521,7476902662441013,678108960205433953,351755344965797194,21761449460887107,10820868402097153,460038926561181793,227786848589950,349911518478336345,346271743647756096,283778706609168,3606977197403472,21877395204980784,94680820803354627,349874361694126662,236482440413235,346306922636838960,346304961707513184,985482170307408,79260512816526384,23067876139693069,3607355623735878,678106996281693168,95582557776651666,10821235106124480,21766761889579009,78092745255939,21917038987008336,227937268187139,346304570544073776,455980920575978,678117260528752414,228173940818034,490793466249264,48067415469637680,1061404455057414,371741101647014686,371553209674776629,79202598420174336,411229636472024078,12700253292917808,3757249668469249,101894712601836670]
def tc_r0_ex3_p2_1 : List ℕ := [3607380043508544,43323715558490160,678147694484530278,3982697707144523,367910067338919984,10858852283957089,382374049321170624,346304570557741057,526690006245370656,21717643413602307,226632854743946,115065565867152,346306922891624496,7497690805670736,534096774630047232,25248660022886751,346306922891624451,456085054001952,367909622790618238,3983063057994240,47266437798789747,452067085619712,284153308692533,43360876211208336,22783720963719169,151084738838016,136972045967966256,346269358671086703,3832822440502465,452042624434323,11346866187031545,4283299674985248,112721198609182,382374049362739350,65010472294717441,14540512778270496,132677493129313,115673612212368,452042670440599,346304570557741113,11196958804088833,11346930433719360,11271720452755968,44344779109159873,678196205088985248,385943861280670098,315441329799792,492358981526494,678109490092818489,79202955616616850,411229636472024078,360695580404806662,451766414278825,3983079321217822,7346191209707568,10821235106612784,10821235085088650,447299547610752169,382337414370671617,86416472722650624,90000887021678,678107427305177141,683668089761957195,385981005433514315,8640080569064496,3607380084920832,4133010057740115,136914195279541296,530672262039696387,7346589544000513,678147694484990977,12700257538286898,3606960168470017,346304570372637840,10858852283957089,678147690539487744,346267793410237746,23067876563892192,3606956134963201,346343520726402192,3606956134912565,346304570557741109,382376792964524832,48849251887803413,3832431575658342,545175198621969456,382374053821836582,43738964494604064,47116172759929632,346278910403478534,86416566998340672,346271747713449997,3832514464780992,460224012469349429,3607355623735587,94680816984094707,455980916146758,346306923976393776,1142027320209216,367950171959967795,3983063055340032,109785518489124912,1061403302269728,43774168204976926,3983087519175648,460041258490426419,346277271438858246,27164831005076256,346310049848629254,3832497307975971,47041003555357013,47266462225575744,460191523561542816,43566341725131264,678108943899749955,455997223601483,346306919134169136,346271743647756096,551863419343999776,346306139878616415,86416484754848544,43774167950088781,3832902158750208,109634622740084784,3982721108415264,382374053312643123,456085054001664,367920581399673982,3832773559718400,3607001149436981,94681424179196976,367920581400050694,382376402180172576,382376398063440864,26432997238029318,112717680482310,265355026071841,25248664312096083,27128468907496512,21868344672910848,1061403256756225,678107419151496240,65041697690626379,389551179914482848,4057844919861600,25248665927218224,21759101126055937,382374050434136065,8274516288795649,25774722014483616,43509241172906496,228173944362048,25624807461256318,101894713028656137,495934141299838,411197205028274069,367948610515562400,681048755900928,55927]
def TR_item_r0_ex3_p2 : List ℕ := [tc_r0_ex3_p2_0,tc_r0_ex3_p2_1].flatten
set_option maxHeartbeats 0 in
theorem item_r0_ex3_p2_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex3.drop 26).take 26) (decR (unp9 TR_item_r0_ex3_p2)) = true := by decide +kernel
theorem item_r0_ex3_p2 : ((J0L_ex3.drop 26).take 26).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g3 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex3_p2_chk

def TR_item_r0_ex3_p3 : List ℕ := [7442274086978112,158555809262896131,396768993950573688,43551861171423073,25248664057315392,530747378346396480,7290288058777441,346309267090374144,11271720644753376,7289836290450723,7330526832333312,389557430127138817,367911449396610051,346269810949604449,346267793325302881,389587945283076097,78088375079424,526727110035631254,7333661808553249,75940161306625,7290255444341808,25774722014483616,22703090627575296,47416409553867936,349911518492298822,453265937432544,27130034425725267,678108577239494211,25249067454432587,43737023659290432,112717676915718,25474098300724513,25474077747445248,21719775744594432,346278054196182528,11196682593440736,7291780192572096,264572220966913,27128468907491666,101819568023797248,1060620544479744,43513534131858581,77957785179936,346269370776846675,228377870701056,382374049321184400,7330526786331745,411232376123850240,11196958814309259,226323932866657,346308488152078366,21717729959810016,3607380054051722,346278046042452766,455997182031552,3607339316281968,985482210604080,43736746250649653,537435627766092288,7330530777487390,8209553720279619,346306136927090689,7529330914103808,533904648143639040,116848517416180990,7326617158729729,455997182031360,3832406855809104,519402853436811605,382374053312228643,526690752353802144,453265979867235,346269370958014803,346323356730731328,346269762070811424,346269737567191008,346308484332994566,21917055593452032,227937268187139,346304570544073776,382376397596328938,21871826610684265,455980920575978,21904698318531358,315435124265472,367950175521602686,382386398054902560,1217172060891936,43771819931597950,367948610005953024,346271747883319302,346308879531294726,346306139878622187,411229636726418208,86416851406460906,367950175521942542,3607339316281926,459267873404148341,101894827685511750,136971662826420192,346315528981592080,351753738686009856,346267788910023696,101894716762680000,86416575152062561,346304574363497486,346308484176827329,678145342261694976,7529330872527179,367949026101215233,455960956507155,526690369596211824,678110949804156006,3607355623737138,367910064461297717,3982679873535841,382374053312643134,7290259562748769,10971186349916161,101894712647712865,10821235110547968,10821235066481546,7330530777380544,382376401585579105,346272085843241472,346304570605544505,367911041838907491,346271702742766368,43363823911354369,346306922636829702,538111592072538624,382374049750309503,3757628813677056,46890372071715888,22095295509563376,3832411271408646,43784164419793977,3832814298378048,493920680656947,346760918592943159,541158819820001376,77884401401859,10820852349004947,76318926967296,10821283986933847,396765059649896737,346268172054242881,367948606056436224,4133034598971168,79260879698362945,490789267734637,3607339275141177,389551603872015504,76343357279116,10821235106119831,411196765232240641,116634987988993,346272159226740624,47266059198150506,346304574363069792,552313909149779041,346310049676981299,7665987336648192,533944923436090374,411193040335497363,7326616988860417,495486191867913,112721199151152,346304570557748214,79853780441089,7289836290496661,112721708275200,11105780260893744,10821235065043977,452042624931841,136914178967652345,11271724402655235,11497195464823776,7331309590123008,7290214722110305,396768995777166345,43511548637887489,367948610005953696,500786155492128,4133011427702839,488445192907829,94681412506387061,494368625720446,132693753692309,101894713026509950,3607339320709824,360695582016104592,101894712643294176,3606982121816641,7327049179088016,116849120803467072,10821235064552256,367913394059526145,136971664799355841,346304570372536336,447299111471284321,346304575552601089,683668138684322784,389551546834845810,10821235067366208,447262334005695049,389557425711430657,86201032190982,346308485274777655,683668089761961024,389551546834845810,86201032181761,3606982121816215,136913764738885776,346308488152399873,76323428948833,8275299046106271,116849120803467146,3607453426891584,349931099356886064,3606956134479413,7326616988427423,4133034640544256,346308904247312211,43777295674108469,48813559081501248,4133010142706694,7706254516890675,7346589587767465,101894717017893889,3607380084921024,360695598323558544,367909900229541985,349931099356839937,12700253423812705,346304574787691617,43396091988148321,12700253441079072,346304574787691617,7326613038956641,3607453472887968,533945706618470448,346268220972200734,7327010491577856,116634987542544,493138172814485,678147695079072915,4058248571782475,7454192410312752,3606960295393344,3606956180471957,23067872211870864,10859011408138752,3606956134958593,526690915471697045,4659406512694369,526731027646169136,75935791600176,3607380043342992,65037783307134096,46890754826605728,415329767177749350,4133010142886886,43771819931937847,367948610770365600,43771816156303872,4750145870694]
set_option maxHeartbeats 0 in
theorem item_r0_ex3_p3_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true ((J0L_ex3.drop 52).take 32) (decR (unp9 TR_item_r0_ex3_p3)) = true := by decide +kernel
theorem item_r0_ex3_p3 : ((J0L_ex3.drop 52).take 32).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (fun _ hj => (exN_len 1 J0L_g3 (all_len_of_decide (by decide))) _ (List.mem_of_mem_drop (List.mem_of_mem_take hj))) item_r0_ex3_p3_chk

set_option maxHeartbeats 0 in
theorem item_r0_ex3_d4 : (J0L_ex3.drop 84).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by decide +kernel

theorem item_r0_ex3_d3 : (J0L_ex3.drop 52).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 32 (J0L_ex3.drop 52), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex3_p3, ?_⟩
  rw [List.drop_drop]
  rw [show 32 + 52 = 84 from rfl]
  exact item_r0_ex3_d4

theorem item_r0_ex3_d2 : (J0L_ex3.drop 26).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 26 (J0L_ex3.drop 26), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex3_p2, ?_⟩
  rw [List.drop_drop]
  rw [show 26 + 26 = 52 from rfl]
  exact item_r0_ex3_d3

theorem item_r0_ex3_d1 : (J0L_ex3.drop 11).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 15 (J0L_ex3.drop 11), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex3_p1, ?_⟩
  rw [List.drop_drop]
  rw [show 15 + 11 = 26 from rfl]
  exact item_r0_ex3_d2

theorem item_r0_ex3_d0 : (J0L_ex3.drop 0).all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := by
  rw [← List.take_append_drop 11 (J0L_ex3.drop 0), List.all_append, Bool.and_eq_true]
  refine ⟨item_r0_ex3_p0, ?_⟩
  rw [List.drop_drop]
  rw [show 11 + 0 = 11 from rfl]
  exact item_r0_ex3_d1

theorem item_r0_ex3 : J0L_ex3.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true := item_r0_ex3_d0

def TR_item_r0_g4 : List ℕ := [7346194851327148,440085215639877984,11196958850482467,7441691046853418,3606956134480224,389551163694612629,367909908348778464,244399708449798,1820678316808318,534316733555982389,454513011380463742,94680817023325152,3832773518147328,346271747883365427,346268172054675462,3832773538682688,47266494833783859,396771761721977862,3607339316286528,43511354812772981,3832432175462409,455618288074800,526734154855726998,76392268950817,3606956181356701,527105181924163733,7442118609350595,86416900284589153,389551163820687361,3607145451159649,346308484161383477,27282631425200640,7289836290473472,3832902150787776,360695669924588880,3607054910820864,12704211926433843,537660678996329473,86416472467842207,84521535178753,7702340727914547,367950175521481825,367927650746316768,84521582493793,11271720416034867,382376402010685441,11855680149943302,75935746949184,25248648004641943,7328963242801153,69058047831151776,27282631425201312,7289851833497952,12737039000680224,490789222253569,7338961731502130,360695669924575008,76318929616993,3832390419481200,488441376175157,1820684639010960,3832394963494035,396771761721517200,382379529096368928,360737841983423046,45104059717784928,21904694497360224,47266437799674438,396768973247944586,346304574872678208,4057894436788806,47266486680056880,411197196877249542,445796216939745792,47266437799674147,174785122478911274,346304575127476515,492358727153670,4057865562173429,1820678316910654,488444938122288,493920680703030,46890754829255568,346272085880345952,346308484346696646,382348372979727366,713875619179008,4057869381451830,4057893842246261,382374053822251056,43511597562966342,3982745574019584,389555460619371120,411196781304944524,158613782263879777,498617481784632,3607339316281974,174785721825559157,499404141287521,346304574363460662,3607001403812832,3982725058314293,3607412663107632,47266437807452784,537961299010500576,65413507470890782,382379529052302144,488444937693696,3607000894633014,500019709575797,382374049321645110,3607380091109958,47341265019715632,4057890321830976,86476365420309555,346304574363506701,461142078516192,986258512899414,986264798478384,346304574363129982,346304570851497312,1061403297846240,527068041571759152,678148473678151683,86416484740891883,4132989922885646,4133038844833109,25248666101465141,534091299397097766,382374053312643144,346304571400901574,4734143839678272,86416851367130160,3607339320705325,382341222602134521,136913845680935424,367950175521960975,488441412846150,43775733720858672,346304574363068928,46890754784308106,3982795551872160,396771729106655859,382379529094599168,389593425139237446,47266437794370048,21909391054811022,382374053312643078,346306919074487142,493137962242560,527102833777118834,4283279163288867,21758322357052575,7333657989148009,346315529197781283,389555098160758752,65153236015853450,346269370949370435,389555485080556320,94681420655694336,389555582931468865,3607339318940256,47116189072687731,346308484631597568,346269370969778688,346267794175165443,455980916151264,346277271506061360,227889532703232,27164830665765936,43546381616512512,346304574618255366,76447695868416,367918958808364080,76447480933152,683706057549622320,3832773564137874,678110949985499184,3607363740358770,490793636118576,683854781954310192,382341605598168395,396768973696308000,46890754785192842,47416385062582281,3832773562368582,47116189072687728,541534539444097536,270051695576643,43550295231716400,21924291469653504,21904694242556256,526881317141846019,227807280562467,3607453428655257,273965528088917,267703931630646,360732366452349264,94681420658348544,389555582931468865,46890738519151584,382379529098134374,228410912047974,382374053312228697,21869861267900259,76359695603616,346271723421705375,367913431307358720,4283642048352768,382337273191514160,3832797990039360,7338958169601072,346306919116018176,3832798025323200,3607000894200432,346304574363064949,382379529061969804,47266437797024544,3832814334542401,47416409767526451,4133035069641888]
set_option maxHeartbeats 0 in
theorem item_r0_g4_chk : chkJobsTN mm_lit TT ones_lit_r zers_lit_r RR_lit_r true J0L_g4 (decR (unp9 TR_item_r0_g4)) = true := by decide +kernel
theorem item_r0_g4 : J0L_g4.all (sJ mm_lit TT ones_lit_r zers_lit_r RR_lit_r) = true :=
  all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide)) item_r0_g4_chk

set_option maxHeartbeats 0 in
theorem rf : RF mm TT true RR base.toFinset := by
  have rok_0_0 : rok (295200, 3) = true := by decide +kernel
  have rfe_0_0 : RF mm TT true [(295200, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 295200 3 0 262176 33024 ones_lit_0_0 RL_lit_0_0 bz_lit_0_0
      (fun _ he => by simp at he) rok_0_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_0
  have rok_0_1 : rok (304128, 3) = true := by decide +kernel
  have rfe_0_1 : RF mm TT true [(304128, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 304128 3 0 263168 40960 ones_lit_0_1 RL_lit_0_1 bz_lit_0_1
      (fun _ he => by simp at he) rok_0_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_1
  have rok_0_2 : rok (337920, 3) = true := by decide +kernel
  have rfe_0_2 : RF mm TT true [(337920, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 337920 3 0 264192 73728 ones_lit_0_2 RL_lit_0_2 bz_lit_0_2
      (fun _ he => by simp at he) rok_0_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_2
  have rok_0_3 : rok (405504, 3) = true := by decide +kernel
  have rfe_0_3 : RF mm TT true [(405504, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 405504 3 0 266240 139264 ones_lit_0_3 RL_lit_0_3 bz_lit_0_3
      (fun _ he => by simp at he) rok_0_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_3
  have rok_0_4 : rok (294921, 3) = true := by decide +kernel
  have rfe_0_4 : RF mm TT true [(294921, 3)] base.toFinset :=
    rf_entry_lit (([] : List (ℕ × ℕ))) [] 294921 3 0 262145 32776 ones_lit_0_4 RL_lit_0_4 bz_lit_0_4
      (fun _ he => by simp at he) rok_0_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_0_4
  have rf0 : RF mm TT true RL0 base.toFinset := rf_append rfe_0_0 (rf_append rfe_0_1 (rf_append rfe_0_2 (rf_append rfe_0_3 (rfe_0_4))))
  have rok_1_0 : rok (371723, 6) = true := by decide +kernel
  have rfe_1_0 : RF mm TT true [(371723, 6)] base.toFinset :=
    rf_entry_lit (RL0) [304128, 337920, 294921] 371723 6 0 265217 106506 ones_lit_1_0 RL_lit_1_0 bz_lit_1_0
      (rf0) rok_1_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_0
  have rok_1_1 : rok (439712, 6) = true := by decide +kernel
  have rfe_1_1 : RF mm TT true [(439712, 6)] base.toFinset :=
    rf_entry_lit (RL0) [295200, 304128, 405504] 439712 6 0 267296 172416 ones_lit_1_1 RL_lit_1_1 bz_lit_1_1
      (rf0) rok_1_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_1
  have rok_1_2 : rok (14070784, 5) = true := by decide +kernel
  have rfe_1_2 : RF mm TT true [(14070784, 5)] base.toFinset :=
    rf_entry_lit (RL0) [304128, 405504] 14070784 5 0 13898752 172032 ones_lit_1_2 RL_lit_1_2 bz_lit_1_2
      (rf0) rok_1_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_1_2
  have rf1 : RF mm TT true RL1 base.toFinset := rf_append rfe_1_0 (rf_append rfe_1_1 (rfe_1_2))
  have rok_2_0 : rok (14071200, 7) = true := by decide +kernel
  have rfe_2_0 : RF mm TT true [(14071200, 7)] base.toFinset :=
    rf_entry_lit (RL0 ++ RL1) [439712, 14070784] 14071200 7 0 13898784 172416 ones_lit_2_0 RL_lit_2_0 bz_lit_2_0
      (rf_append (rf0) rf1) rok_2_0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      item_e_2_0
  have rf2 : RF mm TT true RL2 base.toFinset := rfe_2_0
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
    exact ⟨(exN_ok 1 J0L_g0 (item_r0_ex0)), item_r0_g1, (exN_ok 1 J0L_g2 (item_r0_ex2)), (exN_ok 1 J0L_g3 (item_r0_ex3)), item_r0_g4⟩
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

theorem lowR : ∀ q < 8 + 1, ¬ Rch mm TT true q (Cl mm xs.toFinset) := by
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
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997985 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123839__k9.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123839__k9.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123839__k9

theorem PEqualNP.Outside.V_meta_123839__k9 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997985 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997985 (5 * i.val + j.val)) C →
  9 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123839__k9.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123839__k9.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
