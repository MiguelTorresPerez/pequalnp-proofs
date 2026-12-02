import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129105__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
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
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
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
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 16927600444109941482
def w1 : Nat := 18229723555195321596
def w2 : Nat := 12297829382473034410
def w3 : Nat := 13599952493558414524
def w4 : Nat := 3038287259199220266
def w5 : Nat := 4340410370284600380
def w6 : Nat := 14757395258967641292
def w7 : Nat := 17361641481138401520
def w8 : Nat := 9838263505978427528
def w9 : Nat := 17216961135462248174
def w10 : Nat := 723401728380766730
def w11 : Nat := 17072280789786094828
def w12 : Nat := 17940362863843014904
def w13 : Nat := 18085043209519168250
def w14 : Nat := 578721382704613384
def w15 : Nat := 13889313184910721216
def w16 : Nat := 12153149036796881064
def w17 : Nat := 15046755950319947984
def w18 : Nat := 11574427654092267680
def w19 : Nat := 9259542123273814144
def w20 : Nat := 18374403900871474942
def w21 : Nat := 1012762419733073422
def w22 : Nat := 144680345676153346
def w23 : Nat := 12587190073825341102
def w24 : Nat := 9982943851654580874
def w25 : Nat := 2459565876494606882
def w26 : Nat := 5787213827046133840
def w27 : Nat := 18374966859414961920
def w28 : Nat := 14178673876263027908
def w29 : Nat := 4919131752989213764
def w30 : Nat := 1080880403494997760
def w31 : Nat := 2464069544842502706
def w32 : Nat := 229687085742687024
def w33 : Nat := 3674993371882992384
def w34 : Nat := 6124988953138320640
def w35 : Nat := 18438018216285503456
def w36 : Nat := 2233819500556328704
def w37 : Nat := 17365582190942810366
def w38 : Nat := 17298590124267859984
def w39 : Nat := 18432388630850633676
def w40 : Nat := 18216212550151634124
def w41 : Nat := 3617008641903833650
def w42 : Nat := 17294086455919964160
def w43 : Nat := 70369817935872250
def w44 : Nat := 3688504376926679856
def w45 : Nat := 3689067335470166834
def w46 : Nat := 14829453952533974476
def w47 : Nat := 15910334356028972236
def w48 : Nat := 3679497040230888208
def w49 : Nat := 13511005043687472
def w50 : Nat := 3472328296227680304
def w51 : Nat := 18062524867779689130
def w52 : Nat := 18422818335611355050
def w53 : Nat := 18225219886847425772
def w54 : Nat := 15982393049595305420
def w55 : Nat := 18442521884633399280
def w56 : Nat := 11596945995831746800
def w57 : Nat := 6147507294877799760
def w58 : Nat := 768438411859724970
def w59 : Nat := 922126094231669964
def w60 : Nat := 67555025218437360
def w61 : Nat := 1148435428713435120
def w62 : Nat := 12295014589755599520
def w63 : Nat := 14754017507706719424
def w64 : Nat := 12320347724212513530
def w65 : Nat := 16204198715729174752
def w66 : Nat := 1157442765409226768
def w67 : Nat := 17149969068787297792
def w68 : Nat := 18441958926089912302
def w69 : Nat := 66992066674950382
def w70 : Nat := 1224997790627664128
def w71 : Nat := 18014673391583296000
def w72 : Nat := 18445336677350834170
def w73 : Nat := 216176080698999552
def w74 : Nat := 13455272147882261178
def w75 : Nat := 3458817291183992832
def w76 : Nat := 18388477864458649392
def w77 : Nat := 12610271374108307200
def w78 : Nat := 3684563667122271010
def w79 : Nat := 17339123139398922400
def w80 : Nat := 1083695196212432650
def w81 : Nat := 13522827173100698538
def w82 : Nat := 9847833801217706154
def w83 : Nat := 17577817561837401072
def w84 : Nat := 12658122850304700330
def w85 : Nat := 10127624197330734220
def w86 : Nat := 868082074056920076
def w87 : Nat := 18420003542893920160
def w88 : Nat := 15914838024376868060
def w89 : Nat := 14770906264011328764
def w90 : Nat := 14703351238792891404
def w91 : Nat := 57421771435671756
def w92 : Nat := 3689292520605548544
def w93 : Nat := 18446462603027742720
def w94 : Nat := 18446687779573189836
def w95 : Nat := 17506321826814554866
def w96 : Nat := 17289037498524041216
def w97 : Nat := 22518341739479120
def w98 : Nat := 14974187289516638208
def w99 : Nat := 17348130476094714048
def w100 : Nat := 18432107379212156928
def w101 : Nat := 1152640029898506240
def w102 : Nat := 18441677528422547456
def w103 : Nat := 18442240478376099840
def w104 : Nat := 18432951804142485504
def w105 : Nat := 17289225145645247146
def w106 : Nat := 18441865175543753386
def w107 : Nat := 14973342864586309632
def w108 : Nat := 18397485201154441040
def w109 : Nat := 14973571339666640844
def w110 : Nat := 14450019894223751304
def w111 : Nat := 15983518966682279376
def w112 : Nat := 17216398176918761196
def w113 : Nat := 14451145811310725260
def w114 : Nat := 13837520998909919240
def w115 : Nat := 14468034567615334600
def w116 : Nat := 17721934948970067440
def w117 : Nat := 14738254668489084040
def w118 : Nat := 13873550345693085832
def w119 : Nat := 13871298511519137920
def w120 : Nat := 56295854348697800
def w121 : Nat := 17866052336102733808
def w122 : Nat := 13892690936171643084
def w123 : Nat := 16928726361196915438
def w124 : Nat := 2495595223277773474
def w125 : Nat := 430663285767538170
def w126 : Nat := 14756269341880667336
def w127 : Nat := 13891565019084669128
def w128 : Nat := 18377781652132396810
def w129 : Nat := 4633148812897828940
def w130 : Nat := 307375364743889988
def w131 : Nat := 3612504973555937826
def w132 : Nat := 18059710075062254240
def w133 : Nat := 382811809571145040
def w134 : Nat := 4921383587163161676
def w135 : Nat := 1151250221430870010
def w136 : Nat := 17296901248637399050
def w137 : Nat := 2814792717434890
def w138 : Nat := 12680641192044179450
def w139 : Nat := 918748342970748096
def w140 : Nat := 14987082344710328316
def w141 : Nat := 13838646915996893196
def w142 : Nat := 6150322087595234650
def w143 : Nat := 18082791375345220338
def w144 : Nat := 4665800408420073664
def w145 : Nat := 4957412933946328268
def w146 : Nat := 17653254006664656124
def w147 : Nat := 21392424652505164
def w148 : Nat := 5497853135693827148
def w149 : Nat := 12695841072718327856
def w150 : Nat := 18431262713763659720
def w151 : Nat := 3490342969619263600
def w152 : Nat := 17341937932116357290
def w153 : Nat := 14469160484702308556
def w154 : Nat := 17364456273855836410
def w155 : Nat := 47851476196393130
def w156 : Nat := 12317532931495078640
def w157 : Nat := 9261793957447762056
def w158 : Nat := 4630896978723881028
def w159 : Nat := 3377751260921868
def w160 : Nat := 18082228416801733360
def w161 : Nat := 5832250510525092080
def w162 : Nat := 6845575888801652480
def w163 : Nat := 17316604797659443280
def w164 : Nat := 12249977906276641280
def w165 : Nat := 12288221703838402696
def w166 : Nat := 18446473641093696010
def w167 : Nat := 17207203339130651716
def w168 : Nat := 12249941106996840584
def w169 : Nat := 12297791853048793224
def w170 : Nat := 17207353456827616460
def w171 : Nat := 6196673855700795914
def w172 : Nat := 18398622860682004994
def w173 : Nat := 18446614928337898122
def w174 : Nat := 6158393224499495426
def w175 : Nat := 6881229795313519114
def w176 : Nat := 17207390840222969548
def w177 : Nat := 187647121205930
def w178 : Nat := 18446648042535757992
def w179 : Nat := 6196671613727866880
def w180 : Nat := 14757432788391882478
def w181 : Nat := 3689345503322124336
def w182 : Nat := 15996656730477922954
def w183 : Nat := 9838265713591618186
def w184 : Nat := 17149967883376323820
def w185 : Nat := 18446650250148948650
def w186 : Nat := 12288345330177079544
def w187 : Nat := 18446612720724707464
def w188 : Nat := 18446727516610621680
def w189 : Nat := 6196672197843419272
def w190 : Nat := 37529424241186
def w191 : Nat := 18446736347063384312
def w192 : Nat := 7378697629483820646
def w193 : Nat := 12297818344407081120
def w194 : Nat := 14902075604643794638
def w195 : Nat := 18413117198488340616
def w196 : Nat := 8608351422359470594
def w197 : Nat := 18374686483949813760
def w198 : Nat := 15996654522864732296
def w199 : Nat := 8608472841084956784
def w200 : Nat := 4928739431623845478
def w201 : Nat := 17216773488341042244
def w202 : Nat := 262705969688302
def w203 : Nat := 3689294728218739202
def w204 : Nat := 48038393173158570
def w205 : Nat := 18432332555757604044
def w206 : Nat := 67253750442421998
def w207 : Nat := 17216945682169913568
def w208 : Nat := 71776119077928960
def w209 : Nat := 264913582878960
def w210 : Nat := 17207388641199713484
def w211 : Nat := 17178530420923721318
def w212 : Nat := 17214135347628532964
def w213 : Nat := 12297264224906291368
def w214 : Nat := 9607678634631714
def w215 : Nat := 18446464810640933378
def w216 : Nat := 2459563668881416224
def w217 : Nat := 15996504405167767552
def w218 : Nat := 9847836000240962218
def w219 : Nat := 14757960416534384334
def w220 : Nat := 18446537661876225092
def w221 : Nat := 18393901841219077188
def w222 : Nat := 13527600178847789232
def w223 : Nat := 13526764584370223288
def w224 : Nat := 227384158637774
def w225 : Nat := 6148895926524396612
def w226 : Nat := 6144110851919201348
def w227 : Nat := 18374910784321932288
def w228 : Nat := 71776995251257548
def w229 : Nat := 12249940522881288192
def w230 : Nat := 47851330167505032
def w231 : Nat := 6148823075289104898
def w232 : Nat := 18374697479066094080
def w233 : Nat := 71776162027601930
def w234 : Nat := 225176545447116
def w235 : Nat := 14757178912874956808
def w236 : Nat := 72003503236566734
def w237 : Nat := 216346092684484
def w238 : Nat := 18374902830042498244
def w239 : Nat := 18432334754780860108
def w240 : Nat := 14767002937602273006
def w241 : Nat := 18432897713324347086
def w242 : Nat := 6158391016886304768
def w243 : Nat := 18446740762289765628
def w244 : Nat := 52982716575792
def w245 : Nat := 11038065953290
def w246 : Nat := 185439508015272
def w247 : Nat := 12297643942965019138
def w248 : Nat := 17216958927849057516
def w249 : Nat := 6196682651793820170
def w250 : Nat := 12250069148561898748
def w251 : Nat := 13527611216913742522
def w252 : Nat := 6196747256691901644
def w253 : Nat := 150117696964744
def w254 : Nat := 14757397466580831950
def w255 : Nat := 1239352121090052144
def w256 : Nat := 14757322407732349578
def w257 : Nat := 6149008514797120170
def w258 : Nat := 14757430580778691820
def w259 : Nat := 17207355655850872524
def w260 : Nat := 12297641735351828480
def w261 : Nat := 18374836017531226112
def w262 : Nat := 12297827174859843752
def w263 : Nat := 47888859591746218
def w264 : Nat := 8574976837812252672
def w265 : Nat := 18444766022225950968
def w266 : Nat := 17216950097396294884
def w267 : Nat := 18432351247455280588
def w268 : Nat := 17216698429492559872
def w269 : Nat := 18446478056320077326
def w270 : Nat := 1296755218007916544
def w271 : Nat := 17149953675624505344
def w272 : Nat := 38430714538526856
def w273 : Nat := 17168922742289089604
def w274 : Nat := 2825787833715210
def w275 : Nat := 18445896337359437052
def w276 : Nat := 3956102967201294
def w277 : Nat := 2459528347070365696
def w278 : Nat := 2449995581255328256
def w279 : Nat := 14757245141270676548
def w280 : Nat := 18374779942438196480
def w281 : Nat := 2449993382232072192
def w282 : Nat := 565157566743042
def w283 : Nat := 14718964544429114436
def w284 : Nat := 13474963602276397056
def w285 : Nat := 18443635707092464884
def w286 : Nat := 18446689987186380494
def w287 : Nat := 4919284078299369166
def w288 : Nat := 18374912983345188352
def w289 : Nat := 18374740360019587328
def w290 : Nat := 17216923606038006988
def w291 : Nat := 14771534145280477194
def w292 : Nat := 9838301035402668714
def w293 : Nat := 3674939495813218816
def w294 : Nat := 15996729581713214668
def w295 : Nat := 2450145844981181098
def w296 : Nat := 723618074473451214
def w297 : Nat := 18446725162968542924
def w298 : Nat := 262559940800204
def w299 : Nat := 278159262022908
def w300 : Nat := 18302625574180355324
def w301 : Nat := 6196859260849072810
def w302 : Nat := 12250016165845322956
def w303 : Nat := 17726156025649689852
def w304 : Nat := 5787302131573760160
def w305 : Nat := 361706383223360010
def w306 : Nat := 3689330050029789730
def w307 : Nat := 71963766199134890
def w308 : Nat := 1085097073538173450
def w309 : Nat := 14757282670694917734
def w310 : Nat := 3674955988487639296
def w311 : Nat := 6148831905741867530
def w312 : Nat := 3675143635608845226
def w313 : Nat := 18374697522015767050
def w314 : Nat := 18374874131071019690
def w315 : Nat := 176609055252640
def w316 : Nat := 12297919894613851388
def w317 : Nat := 18374871201903323136
def w318 : Nat := 12249793188323131904
def w319 : Nat := 47473235606415528
def w320 : Nat := 144126226175363594
def w321 : Nat := 9847824962175008928
def w322 : Nat := 6148933455948637798
def w323 : Nat := 18446725308997431022
def w324 : Nat := 72054278339951868
def w325 : Nat := 12297904441321516782
def w326 : Nat := 12297679264776069666
def w327 : Nat := 12297902233708326124
def w328 : Nat := 9838254675525664896
def w329 : Nat := 12249966911160360960
def w330 : Nat := 17149966869764041728
def w331 : Nat := 4919140583441976396
def w332 : Nat := 3674990073348108288
def w333 : Nat := 1229781834440708112
def w334 : Nat := 8574982335370392832
def w335 : Nat := 8608349214746279936
def w336 : Nat := 868647231623663118
def w337 : Nat := 18441940234392235758
def w338 : Nat := 18084478051952425208
def w339 : Nat := 4919319400110419694
def w340 : Nat := 15453292334606
def w341 : Nat := 18374705175647490304
def w342 : Nat := 18446500132451983906
def w343 : Nat := 2207613190658
def w344 : Nat := 18374929476019608832
def w345 : Nat := 18446731931837002996
def w346 : Nat := 18374761250740519936
def w347 : Nat := 14901848220485156864
def w348 : Nat := 3544614382542585856
def w349 : Nat := 14771525306237779968
def w350 : Nat := 14901859258551110154
def w351 : Nat := 17216886076613765802
def w352 : Nat := 2459715994191571626
def w353 : Nat := 4268016110923352586
def w354 : Nat := 12250053549240676044
def w355 : Nat := 18374401693258284284
def w356 : Nat := 868084281670110734
def w357 : Nat := 6148820867675914240
def w358 : Nat := 12297866911897275596
def w359 : Nat := 1012758004506692106
def w360 : Nat := 144689176128915978
def w361 : Nat := 18085041001905977592
def w362 : Nat := 578723590317804042
def w363 : Nat := 14757170082422194176
def w364 : Nat := 18374873400926579200
def w365 : Nat := 15987159432502824140
def w366 : Nat := 13527593556008217258
def w367 : Nat := 263882790727680
def w368 : Nat := 15042252281972052160
def w369 : Nat := 17348077699536568512
def w370 : Nat := 9857497554945367500
def w371 : Nat := 280375465148160
def w372 : Nat := 18446556061516125440
def w373 : Nat := 15982299591106922700
def w374 : Nat := 17361377598347673840
def w375 : Nat := 9857404096456984780
def w376 : Nat := 12321567108377804800
def w377 : Nat := 12321660566866187520
def w378 : Nat := 5764695485306654720
def w379 : Nat := 18422724877122972330
def w380 : Nat := 67818908009165040
def w381 : Nat := 17307386354731069488
def w382 : Nat := 57646071807790284
def w383 : Nat := 18062436906849446570
def w384 : Nat := 6124895494649937920
def w385 : Nat := 93458488382720
def w386 : Nat := 15982374357897628876
def w387 : Nat := 9857478863247690956
def w388 : Nat := 12250071364765024000
def w389 : Nat := 12297922840961417130
def w390 : Nat := 14757413950665317836
def w391 : Nat := 14757320492176935116
def w392 : Nat := 14757320200119158920
def w393 : Nat := 3689517697150995660
def w394 : Nat := 17293822573129236480
def w395 : Nat := 3675217672255110912
def w396 : Nat := 14699973487531969536
def w397 : Nat := 6076759957906455804
def w398 : Nat := 17361641477096079360
def w399 : Nat := 18446463474919538892
def w400 : Nat := 17361657974048751360
def w401 : Nat := 18446462598732840960
def w402 : Nat := 18158790778715962368
def w403 : Nat := 70932776479359228
def w404 : Nat := 6053114977525496832
def w405 : Nat := 23644980380958972
def w406 : Nat := 18442521884617670400
def w407 : Nat := 1080880407521591040
def w408 : Nat := 18446742978476179200
def w409 : Nat := 280379743338240
def w410 : Nat := 289369523152551164
def w411 : Nat := 18446744069414584320
def w412 : Nat := 18229723550950883328
def w413 : Nat := 6076759956491599872
def w414 : Nat := 1085102592318504960
def w415 : Nat := 14757395255531667456
def w416 : Nat := 6293499005738876928
def w417 : Nat := 278163506396412
def w418 : Nat := 12153140206344118432
def w419 : Nat := 18229710309516177648
def w420 : Nat := 18229710305271742464
def w421 : Nat := 4557361348983324672
def w422 : Nat := 18229445395933298688
def w423 : Nat := 14974412466062085324
def w424 : Nat := 13889366167627297008
def w425 : Nat := 14757451549668016128
def w426 : Nat := 4557377905021157376
def w427 : Nat := 1085086035472220160
def w428 : Nat := 4557417642058579968
def w429 : Nat := 17361376567555522560
def w430 : Nat := 217017207094444032
def w431 : Nat := 17578393774649966592
def w432 : Nat := 3472275313511104512
def w433 : Nat := 3472540227093983472
def w434 : Nat := 17578658688232845552
def w435 : Nat := 18229670572478745804
def w436 : Nat := 868294004923223244
def w437 : Nat := 13889326430589865164

def s0_T : Nat := 1591483802437686806
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1,0],[1],[0,1],[0],[0,1,0]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[3,0,12,2,8,20,9,10,14,4,5,40,24,1,50,6],[11,35,36,53,29,15,16,51,75,76,110,62,87,17,13,71],[57,59,28,30,22,27,83,42,49,101,79,32,33,34,88,63],[114,43,69,120,18,96,72,23,149,7]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3],[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 3 = s0_d_1.length := rfl
def s0_d_2_0 : List (List Nat) := [[w2,w6,w7],[w8,w9,w7],[w10,w11,w7],[w4,w6,w7],[w8,w9,w12],[w2,w0,w1],[w2,w11,w13],[w0,w1],[w2,w6,w12],[w14,w9,w7],[w4,w15,w1],[w5,w2,w6],[w5,w2,w15],[w5,w2,w1],[w9,w13,w1],[w16,w6,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_0 : LevelN true s0_T 2 s0_d_2_0 := levelStep_fast (nl := 3) (nx := s0_x_1) (decHints s0_P 12 [35326962733088]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_d_2_1 : List (List Nat) := [[w10,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2_1 : LevelN true s0_T 2 s0_d_2_1 := levelStep_fast (nl := 3) (nx := s0_x_1) (decHints s0_P 1 [60]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_d_2 : List (List Nat) := (s0_d_2_0 ++ s0_d_2_1)
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := (LevelN_append s0_l_2_0 s0_l_2_1)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 17 = s0_d_2.length := rfl
def s0_d_3_0 : List (List Nat) := [[w10,w18,w6,w7],[w10,w2,w6,w7],[w19,w2,w6,w7],[w8,w2,w6,w12],[w2,w6,w0,w7],[w2,w6,w12],[w14,w2,w6,w7],[w4,w15,w6,w7],[w4,w2,w6,w7],[w4,w6,w7],[w8,w2,w9,w7],[w8,w9,w7],[w10,w2,w6,w13],[w2,w6,w13,w1],[w10,w6,w9,w7],[w16,w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_0 : LevelN true s0_T 3 s0_d_3_0 := levelStep_fast (nl := 17) (nx := s0_x_2) (decHints s0_P 40 [13444805624403605169,8968573723576743360,7758683708630801163,773991093120052097]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3_1 : List (List Nat) := [[w2,w6,w7,w20],[w21,w2,w6,w7],[w22,w2,w6,w7],[w8,w2,w6,w7],[w2,w23,w6,w7],[w24,w2,w6,w7],[w2,w6,w9,w7],[w10,w25,w6,w7],[w10,w26,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3_1 : LevelN true s0_T 3 s0_d_3_1 := levelStep_fast (nl := 17) (nx := s0_x_2) (decHints s0_P 10 [18211214401179298644]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_d_3 : List (List Nat) := (s0_d_3_0 ++ s0_d_3_1)
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := (LevelN_append s0_l_3_0 s0_l_3_1)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 25 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w8,w2,w6,w7],[w2,w6,w9,w7],[w10,w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 25) (nx := s0_x_3) (decHints s0_P 48 [15328734722853161787,13248247995087114704,14664795497324135871,15090767108249570572,2078619219772626103,905650]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
theorem s0_n_4 : 3 = s0_d_4.length := rfl
def s0_d_5 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelN true s0_T 5 s0_d_5 := levelStep_fast (nl := 3) (nx := s0_x_4) (decHints s0_P 12 [9755575166776853169,10]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 6 := lowSearch s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 383374768114632018
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,6,[0,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,6,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,4,6,8],[0,2,3,5,7,9,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,16,64,256]
def s1_QM : List Nat := [1,4,8,32,128,512,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 255 4 8 256 16843009 4294967295 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_6 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T : Nat := 3761688987579986996
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32]
def s2_QM : List Nat := [1,2,8,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w6,w12],[w28,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w6,w7],[w29,w6,w7],[w6,w7,w13],[w10,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 508914523312228112
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(0,[(0,0,1)]),(1,[]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(1,0,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[4,8,9,10],[0,1,2,5,6,7,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,256,512,1024]
def s3_QM : List Nat := [1,2,4,32,64,128,2048,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 10 10 1023 4 10 1024 1074791425 1099511627775 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,4,41,6,10,11,7,17,22,13,9,20,60,65,28,75],[48,5,15,18,19,59,23,27,31,35,37,42,43,64,66,74],[12,14,16,21,67,68,69,29,30,70,33,77,38,39,40,81],[44,45,46,47,78,50,93,32,34,76,36,72,82,49,51,52],[83,94,106,116,110,58,79,80,1,2,3,8,86,91,84,97],[25,26,111,126,54,55,129,57,134,135,63,108,114,133,61,62],[136,101,131,144,145,146,120,143,104,71,73,149,155,115,132,102],[121]]
def s3_d_2 : List (List Nat) := [[w30,w31,w2],[w32,w30,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3_0 : List (List Nat) := [[w9,w13,w1,w27],[w33,w34,w9,w7],[w2,w6,w7,w35],[w36,w2,w6,w7],[w2,w6,w37,w27],[w2,w6,w38,w27],[w30,w2,w1,w39],[w2,w7,w40,w27],[w41,w2,w42,w27],[w30,w41,w2,w27],[w2,w13,w40,w27],[w43,w30,w2,w6],[w44,w2,w7,w27],[w45,w2,w7,w27],[w2,w46,w7,w27],[w2,w47,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3_0 : LevelN true s3_T 3 s3_d_3_0 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [3774680832]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_d_3_1 : List (List Nat) := [[w48,w2,w7,w27],[w49,w30,w2,w6],[w30,w50,w33,w2],[w50,w6,w51,w27],[w44,w2,w7,w52],[w2,w7,w53,w27],[w2,w54,w7,w55],[w30,w2,w54,w7],[w30,w56,w2,w6],[w33,w57,w6,w7],[w7,w51,w40,w27],[w58,w7,w40,w27],[w30,w2,w7,w40],[w2,w7,w40,w55],[w58,w59,w7,w27],[w60,w30,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3_1 : LevelN true s3_T 3 s3_d_3_1 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 0 []) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_d_3_2 : List (List Nat) := [[w61,w2,w6,w7],[w44,w2,w42,w27],[w61,w2,w6,w27],[w62,w63,w7,w27],[w44,w62,w7,w27],[w44,w57,w7,w27],[w30,w44,w2,w27],[w31,w2,w7,w27],[w30,w2,w64,w6],[w60,w61,w2,w6],[w30,w61,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3_2 : LevelN true s3_T 3 s3_d_3_2 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [22852]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_d_3 : List (List Nat) := (s3_d_3_0 ++ (s3_d_3_1 ++ s3_d_3_2))
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := (LevelN_append s3_l_3_0 (LevelN_append s3_l_3_1 s3_l_3_2))
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 43 = s3_d_3.length := rfl
def s3_d_4_0 : List (List Nat) := [[w2,w9,w7,w1,w27],[w33,w2,w9,w7,w27],[w2,w6,w65,w7,w27],[w2,w6,w7,w20,w27],[w21,w2,w6,w7,w27],[w66,w2,w6,w7,w27],[w2,w6,w67,w7,w27],[w2,w6,w7,w27,w68],[w69,w2,w6,w7,w27],[w70,w2,w6,w7,w27],[w50,w2,w7,w1,w27],[w2,w7,w1,w27,w39],[w2,w6,w13,w1,w27],[w50,w2,w6,w13,w27],[w16,w6,w7,w1,w27],[w41,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_0 : LevelN true s3_T 4 s3_d_4_0 := levelStep_fast (nl := 43) (nx := s3_x_3) (decHints s3_P 31 [3943284112146898436,3488603024786462315,3758415443910]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_1 : List (List Nat) := [[w41,w2,w7,w13,w27],[w41,w2,w7,w27],[w2,w6,w42,w13,w27],[w30,w2,w6,w13,w27],[w2,w6,w7,w71,w27],[w2,w6,w7,w27,w72],[w43,w2,w6,w7,w27],[w73,w2,w6,w7,w27],[w2,w74,w6,w7,w27],[w75,w2,w6,w7,w27],[w2,w6,w7,w27,w76],[w49,w2,w6,w7,w27],[w2,w77,w6,w7,w27],[w50,w26,w2,w6,w27],[w50,w33,w2,w7,w27],[w50,w2,w6,w42,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_1 : LevelN true s3_T 4 s3_d_4_1 := levelStep_fast (nl := 43) (nx := s3_x_3) (decHints s3_P 34 [14536124858523826353,14053984842284183992,12936221366008153866,52243]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_2 : List (List Nat) := [[w30,w50,w2,w6,w27],[w33,w2,w7,w27,w39],[w2,w6,w7,w52,w39],[w33,w2,w6,w7,w52],[w78,w2,w6,w7,w27],[w2,w6,w7,w52,w55],[w30,w2,w6,w7,w52],[w2,w6,w79,w7,w27],[w80,w2,w6,w7,w27],[w33,w81,w6,w7,w27],[w2,w81,w6,w7,w27],[w2,w54,w7,w27],[w33,w82,w6,w7,w27],[w2,w6,w7,w83,w27],[w56,w2,w6,w7,w27],[w33,w34,w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_2 : LevelN true s3_T 4 s3_d_4_2 := levelStep_fast (nl := 43) (nx := s3_x_3) (decHints s3_P 27 [12325730543827565515,9705200915763108844,331216]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_3 : List (List Nat) := [[w33,w2,w6,w7,w55],[w30,w33,w2,w6,w7],[w2,w6,w7,w51,w27],[w2,w42,w7,w40,w27],[w2,w7,w40,w27],[w58,w6,w42,w7,w27],[w60,w2,w6,w42,w27],[w60,w2,w6,w7,w27],[w30,w2,w6,w42,w7],[w30,w2,w6,w7,w27],[w2,w6,w42,w7,w55],[w2,w6,w42,w27,w55],[w62,w6,w7,w27,w55],[w44,w2,w6,w7,w27],[w44,w2,w7,w27,w55],[w44,w2,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_3 : LevelN true s3_T 4 s3_d_4_3 := levelStep_fast (nl := 43) (nx := s3_x_3) (decHints s3_P 43 [18157734203625696075,18094088007017607633,15064296787818979389,9037927706105344194,410330995409606609]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4_4 : List (List Nat) := [[w60,w2,w6,w7,w55],[w30,w2,w6,w27,w55],[w2,w64,w6,w7,w27],[w2,w6,w42,w7,w27],[w2,w6,w7,w27,w55],[w60,w30,w2,w6,w7],[w60,w30,w2,w6,w27],[w60,w30,w2,w6],[w2,w84,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4_4 : LevelN true s3_T 4 s3_d_4_4 := levelStep_fast (nl := 43) (nx := s3_x_3) (decHints s3_P 25 [13461838807676612640,3527955440840218369,14001036252175]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_d_4 : List (List Nat) := ((s3_d_4_0 ++ s3_d_4_1) ++ (s3_d_4_2 ++ (s3_d_4_3 ++ s3_d_4_4)))
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := (LevelN_append (LevelN_append s3_l_4_0 s3_l_4_1) (LevelN_append s3_l_4_2 (LevelN_append s3_l_4_3 s3_l_4_4)))
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 73 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := [[w2,w6,w9,w7,w27],[w2,w6,w7,w13,w27],[w50,w2,w6,w7,w27],[w2,w6,w7,w27,w52],[w33,w2,w6,w7,w27],[w2,w6,w42,w7,w27],[w2,w6,w7,w27,w55],[w60,w2,w6,w7,w27],[w30,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 73) (nx := s3_x_4) (decHints s3_P 221 [14056178377036256,10049720681376796948,6988408757466501019,2256850494468242304,18220928354564967606,16046625686369980528,1202792857496321983,17429037184794639633,15551335702821138560,3053411891213752,41088440816694031,5844300111353393436,1085679856622106321,17433682634816031418,3671048397113721584,3181282873503061039,10177058446811872299,10590266259611060015,3394640008109554223,14684777335781994269,1147578714351584436,15330484862151029001,1082231770427212489,11334187802055176433,4554253794125024572,18090760952115097796,19904]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 9 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 9) (nx := s3_x_5) (decHints s3_P 24 [12806839898548998208,10049720681245006864]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 18068717411758045888
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [64,128,2048,4096]
def s4_QM : List Nat := [4,8,16,32,256]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 4 5 32 33825 1048575 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8970181431921507452
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64]
def s5_QM : List Nat := [1,2,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w85,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w8,w6,w7],[w29,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 2256337842295807824
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[4,6,8,9,10,12],[0,1,5,7,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,64,256,512,1024,4096]
def s6_QM : List Nat := [1,2,32,128,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 6 6 64 1090785345 68719476735 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1504]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 17852541331059046336
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [64,512,1024,8192,32768]
def s7_QM : List Nat := [4,16,2048]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8680820740569200760
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64]
def s8_QM : List Nat := [2,4,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2,5]]
def s8_d_1 : List (List Nat) := [[w8,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w8,w2,w7],[w8,w7],[w25,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (decHints s8_P 5 [274960]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 6221254864074593878
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16]
def s9_QM : List Nat := [1,8,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,2,5]]
def s9_d_1 : List (List Nat) := [[w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w2,w6,w1],[w2,w1],[w86,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 3 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 3) (nx := s9_x_2) (decHints s9_P 5 [274960]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6132307414203651354
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[2,0,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,4,[1,2,0],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,8,10,14],[0,5,6,7,9,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,256,1024,16384]
def s10_QM : List Nat := [1,32,64,128,512,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 63 6 6 64 1090785345 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,3,1,6,0,4,5,7,8,9]]
def s10_d_3 : List (List Nat) := [[w2,w6,w7,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [4]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w18,w2,w6,w7,w27],[w2,w6,w7,w13,w27],[w10,w2,w6,w7,w27],[w26,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 12 [35597259707138]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 23 [3315178845602054656,266556416002]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 8536140394893047414
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,32,64]
def s11_QM : List Nat := [1,8,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3]]
def s11_d_1 : List (List Nat) := [[w2,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w2,w6,w13],[w50,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6879353401410871160
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[2,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,6,9,10,12],[1,2,7,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,512,1024,4096]
def s12_QM : List Nat := [2,4,128,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 15 6 4 16 1118481 16777215 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_5 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 14 [2305900047957504480,30]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8391460049216894068
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32,64]
def s13_QM : List Nat := [1,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 3 4 2 4 85 255 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_2 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 3 := lowSearch s13_B s13_l_2 (by decide +kernel)

def s14_T : Nat := 15625477333024561368
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [8,16,128]
def s14_QM : List Nat := [2,4,32]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 3 3 8 73 511 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 3700889464883393372
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[2,1,3],false),(71777214294589695,3,[0,2,1],false),(17361641481138401520,3,[3,1,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2),(1,3,0)]),(1,[(2,0,2),(3,3,1)]),(1,[(0,0,1)]),(0,[(3,0,2)]),(2,[]),(3,[]),(0,[]),(1,[]),(0,[(3,1,2)]),(1,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,8,13],[0,1,5,7,10,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,64,256,8192]
def s15_QM : List Nat := [1,2,32,128,1024,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 127 6 7 128 34630287489 4398046511103 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,5,4,7,0,1,10,11,8,9,12,13,2,3,14,15],[16]]
def s15_d_3 : List (List Nat) := [[w2,w89,w7,w27],[w2,w90,w7,w27],[w60,w2,w89,w27],[w60,w2,w90,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 4 [21588]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w15,w6,w7,w27],[w50,w2,w6,w7,w27],[w2,w6,w7,w27,w39],[w91,w2,w6,w7,w27],[w2,w6,w27,w55],[w60,w2,w6,w7,w27],[w60,w2,w6,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 23 [10986021195171900187,146314865025]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 7 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decHints s15_P 23 [11705161095818786528,23865853026827]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 520152855000642628
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[3,2,4,0],true) := mkSlice (w := 2) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,6,[4,0,1,3],false) := mkSlice (w := 4) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (6148914691236517205,6,[2,3,4,1],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (18374966859414961920,6,[0,4,1,2],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[3,2,4,0],true),(2459565876494606882,4,[2,3,4],false),(17361641481138401520,6,[4,0,1,3],false),(6148914691236517205,6,[2,3,4,1],false),(18374966859414961920,6,[0,4,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,2),(3,1,2)]),(3,[]),(2,[(3,1,2)]),(4,[(3,0,2)]),(2,[(1,0,2)]),(2,[]),(4,[(1,1,2)]),(4,[]),(2,[(2,0,2)]),(4,[(2,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,10,12,15,17,18,20,24,25],[0,4,7,8,11,19,22,23,27,28,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,1024,4096,32768,131072,262144,1048576,16777216,33554432]
def s16_QM : List Nat := [1,16,128,256,2048,524288,4194304,8388608,134217728,268435456,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 12 12 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,3,7,9,0,4,6,10,2,5,12,8,11,13,14]]
def s16_d_5 : List (List Nat) := [[w92,w29,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 5 [31993348]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w29,w6,w7,w27,w93],[w2,w6,w7,w27,w93,w94],[w92,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 1) (nx := s16_x_5) (decHints s16_P 58 [137780188791308561,2514768102199137296,1243521331509791524,738029258126009348,1994756]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 3 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 3) (nx := s16_x_6) (decHints s16_P 17 [3099007737298789089,8111662000]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 6365935209750747224
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [8,16,64]
def s17_QM : List Nat := [1,2,4,32,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w2,w95],[w16,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w8,w2,w7],[w25,w2,w7],[w2,w7,w1],[w86,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [12816]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 4017272166323075008
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s18_B s2_B s2_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,128,512,1024,4096,8192]
def s18_QM : List Nat := [2,4,8,16,2048,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 6 6 63 6 6 64 1090785345 68719476735 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s18_d_3 : List (List Nat) := [[w2,w63,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [4]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w2,w6,w42,w7,w27],[w2,w6,w7,w27,w55],[w60,w2,w6,w7,w27],[w30,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 12 [35597245875458]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 4 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 4) (nx := s18_x_4) (decHints s18_P 15 [8322109356397044448,152]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 2022147088205224976
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,10,11,12],[0,2,3,5,6,8,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,1024,2048,4096]
def s19_QM : List Nat := [1,4,8,32,64,256,512,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 4 10 1024 1074791425 1099511627775 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 1085367854046380112
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,0,4),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(6148820867675914240,4,[1,2,3],false),(3689348814741910323,5,[0,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,2)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(1,[(3,0,2)]),(1,[(1,0,1)]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,20,25,26],[0,2,7,8,9,11,12,14,16,17,19,21,22,28,29,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,1048576,33554432,67108864]
def s20_QM : List Nat := [1,4,128,256,512,2048,4096,16384,65536,131072,524288,2097152,4194304,268435456,536870912,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 8 8 65535 4 16 65536 281479271743489 18446744073709551615 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,7,3,4,9,10,11,12,13,14,15,16,18,22,8,19],[5,6,17,20,21,34,0,2,23,24,25,26,27,28,29,30],[31,32,33,35,36]]
def s20_d_3 : List (List Nat) := [[w26,w96,w7,w27],[w97,w30,w6,w93],[w26,w98,w7,w27],[w26,w99,w27,w93],[w26,w7,w27,w100],[w101,w26,w6,w27],[w7,w76,w52,w93],[w98,w7,w27,w52],[w7,w27,w52,w100],[w7,w27,w52,w102],[w6,w7,w52,w103],[w2,w7,w27,w104],[w98,w105,w7,w27],[w7,w27,w100,w106],[w2,w107,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 15 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w66,w26,w7,w27,w93],[w6,w7,w27,w108,w93],[w97,w6,w7,w27,w93],[w50,w26,w7,w27,w93],[w26,w7,w27,w39,w93],[w26,w6,w42,w27,w93],[w30,w26,w6,w27,w93],[w50,w7,w27,w52,w93],[w7,w27,w52,w39,w93],[w7,w27,w52,w68,w93],[w6,w7,w52,w55,w93],[w30,w6,w7,w52,w93],[w6,w79,w7,w27,w93],[w2,w7,w27,w76,w93],[w49,w2,w7,w27,w93],[w50,w2,w98,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 15) (nx := s20_x_3) (decHints s20_P 21 [840282002081987515,83082949458891]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w2,w98,w7,w27],[w2,w99,w7,w27,w93],[w2,w7,w27,w100,w39],[w2,w7,w27,w100],[w6,w7,w51,w27,w93],[w2,w7,w40,w27,w93],[w101,w2,w6,w7,w27],[w57,w6,w7,w27,w93],[w44,w2,w7,w27,w93],[w2,w6,w7,w27,w103],[w60,w30,w2,w6,w93],[w84,w6,w7,w27,w93],[w2,w109,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 15) (nx := s20_x_3) (decHints s20_P 17 [4157679471197233803,2834872]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ s20_d_4_1)
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 s20_l_4_1)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 29 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w26,w6,w7,w27,w93],[w6,w7,w27,w52,w93],[w50,w2,w7,w27,w93],[w2,w7,w27,w39,w93],[w2,w6,w42,w7,w27,w93],[w2,w6,w7,w27,w55,w93],[w60,w2,w6,w7,w27,w93],[w30,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 29) (nx := s20_x_4) (decHints s20_P 86 [25744357504072539,484056355123691672,12759297941738664368,8298554025607045817,2031335718213858059,13842741447847062579,10136242755529894933,45981702592]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 8 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 8) (nx := s20_x_5) (decHints s20_P 29 [16158919529803616273,12215738979820318228,1504]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 1538002740806423896
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(14757395258967641292,6,[0,2,3],false),(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[]),(0,[(2,1,2)]),(2,[(0,0,2)]),(2,[(1,0,1),(3,3,2)]),(3,[]),(2,[]),(0,[]),(3,[(0,0,1)]),(2,[(1,0,1),(1,3,2)]),(2,[(1,0,2),(2,0,1)]),(3,[(0,0,2)]),(2,[(1,0,1),(1,1,2)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,0,2),(3,1,2)]),(2,[(2,0,1),(0,3,2)]),(2,[(1,0,1)]),(2,[(0,1,2),(1,3,0)]),(2,[(0,1,2),(1,1,2)]),(2,[(1,0,1),(2,1,2)]),(2,[(3,1,2),(2,1,2)]),(2,[(0,0,2),(1,3,1)]),(2,[(0,0,1),(1,3,2)]),(2,[(3,0,1)]),(2,[(1,0,2),(0,3,1)]),(2,[(1,0,2),(2,3,1)]),(2,[(1,1,2),(2,3,0)]),(2,[(1,0,1),(2,3,2)]),(2,[(3,0,1),(2,3,2)]),(2,[(2,0,2),(1,3,1)]),(2,[(2,0,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(1,1,2),(3,0,1)]),(2,[(2,1,2),(1,3,0)]),(2,[(3,1,2)]),(2,[(0,0,1)]),(2,[(1,0,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[2]],[3,4,6,8,10,12],[0,1,2,5,7,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,64,256,1024,4096]
def s21_QM : List Nat := [1,2,4,32,128,512,2048,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 42 42 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[7,3,9,8,18,1,11,25,10,40,14,28,20,42,15,21],[29,37,46,48,32,47,2,44,50,54,56,19,65,67,68,75],[80,23,45,4,90,49,52,61,69,81,51,31,33,34,39,41],[43,94,12,98,105,107,64,70,71,73,76,79,84,86,87,57],[24,89,91,53,96,99,100,92,102,16,59,101,60,109,66,72],[74,78,83,55,159,35,0,6,13,104,77,82,135,119,63,27],[58,93,62,5,17,110,85,22,115,117,123,129,121,130,133,137],[124,143,144,145,147,126,26,149,151,155,148,156,30,120,164,166],[97,103,140,106,139,88,141,161,138,108,181,111,163,36,112,38]]
def s21_d_1 : List (List Nat) := [[w110,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 1 = s21_d_1.length := rfl
def s21_d_2 : List (List Nat) := [[w25,w110,w55],[w62,w110,w55],[w57,w110,w55],[w6,w111,w51],[w112,w51,w55],[w2,w113,w55],[w2,w114,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 1) (nx := s21_x_1) (decHints s21_P 4 [764281560875]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 7 = s21_d_2.length := rfl
def s21_d_3_0 : List (List Nat) := [[w2,w115,w52,w55],[w2,w115,w116,w27],[w26,w2,w117,w55],[w2,w115,w71,w55],[w43,w2,w115,w55],[w2,w118,w7,w52],[w57,w115,w7,w27],[w2,w119,w117,w55],[w120,w2,w115,w55],[w2,w115,w121,w27],[w62,w115,w27,w55],[w57,w115,w27,w55],[w43,w57,w6,w7],[w41,w2,w71,w55],[w122,w123,w7,w52],[w124,w90,w13,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3_0 : LevelN true s21_T 3 s21_d_3_0 := levelStep_fast (nl := 7) (nx := s21_x_2) (decHints s21_P 2 [2997]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_d_3_1 : List (List Nat) := [[w125,w2,w6,w7],[w57,w126,w7,w27],[w2,w127,w27,w55],[w60,w2,w127,w27],[w2,w122,w7,w128],[w129,w2,w27,w55],[w2,w110,w51,w55],[w2,w110,w55],[w6,w9,w51,w55],[w25,w6,w51,w55],[w62,w6,w51,w55],[w57,w6,w51,w55],[w2,w110,w6,w55],[w130,w2,w6,w55],[w131,w2,w51,w55],[w2,w6,w132,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3_1 : LevelN true s21_T 3 s21_d_3_1 := levelStep_fast (nl := 7) (nx := s21_x_2) (decHints s21_P 14 [6736025479720325813,89305547]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_d_3_2 : List (List Nat) := [[w133,w2,w6,w55],[w134,w2,w42,w55],[w2,w126,w42,w55],[w135,w2,w6,w55],[w2,w6,w136,w55],[w137,w57,w6,w42],[w2,w138,w6,w55],[w139,w2,w6,w55],[w61,w2,w140,w55],[w61,w2,w141,w55],[w2,w141,w6,w55],[w2,w141,w55],[w142,w6,w7,w27],[w62,w126,w7,w27],[w2,w122,w143,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3_2 : LevelN true s21_T 3 s21_d_3_2 := levelStep_fast (nl := 7) (nx := s21_x_2) (decHints s21_P 4 [2358021035]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_d_3 : List (List Nat) := (s21_d_3_0 ++ (s21_d_3_1 ++ s21_d_3_2))
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := (LevelN_append s21_l_3_0 (LevelN_append s21_l_3_1 s21_l_3_2))
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 47 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w144,w145,w2,w7,w27],[w145,w2,w7,w146,w27],[w147,w148,w2,w7,w27],[w145,w2,w149,w7,w27],[w2,w115,w7,w27,w52],[w2,w6,w13,w52,w55],[w43,w2,w6,w7,w52],[w2,w6,w7,w108,w52],[w26,w2,w117,w7,w27],[w26,w2,w6,w52,w55],[w43,w34,w2,w6,w7],[w2,w115,w13,w27,w55],[w60,w2,w115,w13,w27],[w2,w115,w7,w71,w27],[w2,w115,w7,w27,w72],[w43,w2,w115,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 47) (nx := s21_x_3) (decHints s21_P 31 [1589536660422727727,14635779295564907264,2273047156175124416,31580]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w97,w2,w117,w7,w27],[w2,w119,w117,w7,w27],[w2,w115,w7,w27,w150],[w120,w2,w115,w7,w27],[w151,w2,w117,w7,w27],[w2,w115,w7,w27,w55],[w2,w115,w27,w55],[w60,w2,w115,w27],[w60,w2,w117,w7,w27],[w57,w6,w7,w13,w27],[w43,w2,w6,w7,w55],[w62,w6,w7,w52,w55],[w57,w6,w7,w52,w55],[w2,w6,w79,w52,w55],[w43,w2,w6,w13,w55],[w2,w122,w7,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 47) (nx := s21_x_3) (decHints s21_P 44 [15829233300781382086,13578619737213549453,15129459106312681487,1126179952110646075,2170730051602989307,14744241]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_2 : List (List Nat) := [[w2,w6,w152,w7,w52],[w64,w6,w7,w27,w52],[w2,w122,w7,w13,w27],[w60,w80,w2,w6,w27],[w2,w6,w79,w27,w72],[w2,w126,w7,w13,w27],[w43,w2,w6,w7,w72],[w57,w6,w7,w27,w72],[w2,w126,w7,w27,w72],[w2,w126,w7,w27],[w97,w80,w2,w6,w27],[w2,w153,w7,w13,w27],[w2,w127,w7,w154,w27],[w2,w127,w7,w27],[w2,w6,w7,w128,w55],[w60,w2,w6,w154,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 47) (nx := s21_x_3) (decHints s21_P 29 [4518012702562990769,3791255798915661583,13987953590158882947,12]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_3 : List (List Nat) := [[w155,w57,w6,w7,w27],[w155,w64,w6,w7,w27],[w155,w2,w90,w7,w27],[w26,w2,w6,w116,w27],[w26,w34,w2,w6,w55],[w2,w156,w6,w7,w55],[w2,w110,w7,w51,w27],[w2,w110,w7,w27],[w2,w6,w51,w55],[w62,w2,w6,w42,w55],[w2,w6,w42,w55,w72],[w137,w2,w6,w42,w55],[w57,w2,w6,w42,w55],[w61,w2,w6,w55],[w134,w2,w7,w27,w55],[w62,w6,w7,w27,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 47) (nx := s21_x_3) (decHints s21_P 54 [890537460747018783,4328289309960555445,18362336615226789340,17419874713555704657,1142878500990361585,1112934671556146624,13776946396771057]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_4 : List (List Nat) := [[w2,w126,w7,w27,w55],[w137,w57,w6,w7,w27],[w157,w2,w122,w7,w27],[w2,w122,w123,w7,w27],[w124,w2,w90,w7,w27],[w158,w2,w122,w7,w27],[w159,w2,w122,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_4 : LevelN true s21_T 4 s21_d_4_4 := levelStep_fast (nl := 47) (nx := s21_x_3) (decHints s21_P 14 [1081130061067776783,17586357614651636510,194]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := ((s21_d_4_0 ++ s21_d_4_1) ++ (s21_d_4_2 ++ (s21_d_4_3 ++ s21_d_4_4)))
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append s21_l_4_0 s21_l_4_1) (LevelN_append s21_l_4_2 (LevelN_append s21_l_4_3 s21_l_4_4)))
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 71 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w145,w2,w7,w27],[w2,w6,w7,w160,w27],[w2,w6,w7,w87],[w161,w2,w6,w27],[w2,w6,w7,w13,w27,w52],[w26,w2,w6,w7,w27,w52],[w2,w115,w7,w13,w27],[w2,w115,w7,w27],[w2,w6,w7,w13,w27,w55],[w2,w6,w7,w52,w55],[w60,w2,w6,w13,w27],[w60,w2,w6,w7,w27,w52],[w2,w6,w79,w7,w27,w52],[w2,w6,w7,w13,w27,w72],[w2,w6,w7,w27,w72],[w43,w2,w6,w7,w13,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 222 [135526709307027936,3946048742012084606,2184511775427649792,1576292931736568290,2518263493946080030,15785786411424553137,5207662576245092295,1151657060732995636,9779663645624763380,18212872607349621055,163239843100554547,12755887122618199852,17357924994046304202,4549441711221321555,17632192875041259798,2083841864716513907,4293047343815674699,11817198189727908448,3181265221955160895,1570699789400602363,3906625299292810251,17366544662561828662,250644696881984]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w43,w2,w6,w7,w27],[w97,w2,w6,w7,w27,w52],[w2,w6,w7,w154,w27],[w155,w2,w6,w7,w27,w55],[w155,w60,w2,w6,w7,w27],[w2,w6,w7,w116,w27],[w26,w34,w2,w6,w7,w27],[w26,w2,w6,w27,w55],[w2,w6,w7,w51,w27],[w2,w6,w42,w55],[w62,w2,w6,w7,w27,w55],[w2,w6,w7,w27,w55,w72],[w137,w2,w6,w7,w27,w55],[w57,w2,w6,w7,w27,w55],[w57,w2,w6,w7,w27],[w2,w64,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 244 [6633803742331994656,5545043596706302134,17443836840716029821,3679195639521337360,7016882130985734925,11241554232820756827,11170914056852757249,15037625133878418447,1225508088612466913,10747809092471568,4968053203751051885,868106341175029244,879696786153922850,76997777124634819,11597069813030984464,12761827079239105295,1306573832465748449,14544954481596387083,2234851184214705406,148935583098905849,13181139985304968015,12731713530256995120,2441155289492550336,1882279939991882782,9748210058133760]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w2,w122,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 71) (nx := s21_x_4) (decHints s21_P 20 [18269984382437686863,6884896754397397343,541670192626]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (s21_d_5_0 ++ (s21_d_5_1 ++ s21_d_5_2))
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append s21_l_5_0 (LevelN_append s21_l_5_1 s21_l_5_2))
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 33 = s21_d_5.length := rfl
def s21_d_6_0 : List (List Nat) := [[w18,w2,w6,w7,w27],[w2,w6,w7,w13,w27],[w155,w2,w6,w7,w27],[w26,w2,w6,w7,w27],[w2,w6,w42,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 33) (nx := s21_x_5) (decHints s21_P 190 [8071794891421856992,16168469248602001888,4629733565070172195,6631462658449080832,4918857443896860226,2382363658389701443,1151657002631565244,12695704387193885428,5039530182069649417,13914356694111689696,8590395799582634748,504722192985038848,16698514744927199239,17366194886031819303,4400947099585282353,3175633750949225009,481]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w2,w6,w7,w27,w55],[w60,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 33) (nx := s21_x_5) (decHints s21_P 106 [1279705163869887145,13672995045468260127,1340288336737930463,1302571168910383529,2516703080576262700,1933401188404945410,13989540215112933905,15123675991457735211,81383725028651300]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 7 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 7) (nx := s21_x_6) (decHints s21_P 16 [13671459314027639267,585340045206895564]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 366227600807631376
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,8,[0,3,2,4],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,8,[0,3,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,9,11,12,16,18,20],[0,1,2,3,5,6,8,13,14,17,19,22,25,28])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,512,2048,4096,65536,262144,1048576]
def s22_QM : List Nat := [1,2,4,8,32,64,256,8192,16384,131072,524288,4194304,33554432,268435456]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 16383 7 14 16384 (ofL [72061992352890881,16778240]) (ofL [1152921504606846975,274877906943]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_8 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [110560]) s22_cfg (LevelN_nil true s22_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 8629028554568398784
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,512,1024,4096,16384]
def s23_QM : List Nat := [2,4,8,16,2048,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 63 6 6 64 1090785345 68719476735 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 3886629569069847808
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,5,[1,2,4,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[8,10,12,20,23,24,29],[0,2,4,7,9,11,13,14,16,25,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [256,1024,4096,1048576,8388608,16777216,536870912]
def s24_QM : List Nat := [1,4,16,128,512,2048,8192,16384,65536,33554432,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 7 11 2048 (ofL [36046397799139329,64]) (ofL [1152921504606846975,131071]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 1239340112361489732
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,7,[0,3,1,4],false) := mkSlice (w := 4) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,7,[0,3,1,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,6,8,10,16,21,28],[0,3,5,12,14,18,23,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,64,256,1024,65536,2097152,268435456]
def s25_QM : List Nat := [1,8,32,4096,16384,262144,8388608,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_7 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [118752]) s25_cfg (LevelN_nil true s25_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 4562216036418469712
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[4,6,8,11,12,13],[0,3,5,7,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,64,256,2048,4096,8192]
def s26_QM : List Nat := [1,8,32,128,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 6 6 64 1090785345 68719476735 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 18435766382111555544
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [8,16,256,512]
def s27_QM : List Nat := [1,2,4,32]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 18444468913568213696
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,3,4,2],false) := mkSlice (w := 2) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,4,[1,2,4,3],false),(1085102592571150095,4,[1,0,3,4],false),(14757395258967641292,4,[0,3,4,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,9,13,14,17,18,20,23,24,27],[1,2,4,5,8,10,12,19])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,512,8192,16384,131072,262144,1048576,8388608,16777216,134217728]
def s28_QM : List Nat := [2,4,16,32,256,1024,4096,524288]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,3]]
def s28_d_5 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 4 [12816]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 1446803456761533460
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [4,16]
def s29_QM : List Nat := [1,8,32,64]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 15 2 4 16 17 255 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3]]
def s29_d_1 : List (List Nat) := [[w9,w13],[w29,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_1 : LevelN true s29_T 1 s29_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 0) rfl rfl (by decide +kernel)
def s29_x_1 := toC16 s29_d_1
theorem s29_n_1 : 2 = s29_d_1.length := rfl
def s29_d_2 : List (List Nat) := [[w2,w6,w13],[w29,w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 2) (nx := s29_x_1) (decHints s29_P 2 [16]) s29_cfg s29_l_1 s29_n_1 rfl (by decide +kernel)
def s29_x_2 := toC16 s29_d_2
theorem s29_n_2 : 2 = s29_d_2.length := rfl
def s29_d_3 : List (List Nat) := [[w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 2) (nx := s29_x_2) (decHints s29_P 4 [12306]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 526929196703811408
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(0,[(2,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[4,6,9,10],[0,1,2,3,5,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,64,512,1024]
def s30_QM : List Nat := [1,2,4,8,32,128,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 12 12 2047 4 11 2048 8594130945 17592186044415 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,3,20,12,13,14,15,16,17,18,19,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s30_d_3 : List (List Nat) := [[w2,w6,w7,w87],[w162,w2,w6,w7],[w2,w6,w154,w27],[w2,w6,w163,w27],[w6,w7,w51,w27],[w58,w6,w7,w27],[w62,w6,w7,w27],[w57,w6,w7,w27],[w60,w30,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [6923]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 9 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w18,w2,w6,w7,w27],[w2,w6,w7,w13,w27],[w10,w2,w6,w7,w27],[w26,w2,w6,w7,w27],[w164,w2,w6,w7,w27],[w2,w6,w7,w27,w52],[w155,w2,w6,w7,w27],[w34,w2,w6,w7,w27],[w2,w6,w42,w7,w27],[w2,w6,w7,w27,w55],[w60,w2,w6,w7,w27],[w30,w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 9) (nx := s30_x_3) (decHints s30_P 42 [5408824257271251728,10044452142471381339,1301542117948496656,32]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 12 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 24 [2164710204891062288,57345763954397185]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 1538565699349910874
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s31_B s0_B s0_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,6,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,3,4,6,8,10,12],[0,2,5,9,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,64,256,1024,4096]
def s31_QM : List Nat := [1,4,32,512,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 31 7 5 32 1108378657 34359738367 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [53216]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 1239411589207246406
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (281470681808895,4,[2,0,1],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (1080880403494997760,6,[0,1,4],false) := mkSlice (w := 8) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (280375465148160,4,[2,0,1],false) := mkSlice (w := 8) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (1095216660735,4,[2,0,1],false) := mkSlice (w := 0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (1085102592571150095,7,[1,3,0,4],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (2459565876494606882,3,[4,3,2],true) := mkSlice (w := 1) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (71777214294589695,6,[1,2,0,4],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (18374966859414961920,7,[0,2,1,4],false) := mkSlice (w := 8) s32_B s1_B s1_L (by decide +kernel)
def s32_Z : List SliceD := [(17294086455919964160,4,[0,1,4],false),(67555025218437360,4,[0,1,4],false),(4222189076152335,4,[1,0,4],false),(281470681808895,4,[2,0,1],false),(1080880403494997760,6,[0,1,4],false),(217020518514230019,4,[3,0,4],false),(280375465148160,4,[2,0,1],false),(1095216660735,4,[2,0,1],false),(17361641481138401520,6,[0,3,1,4],false),(1085102592571150095,7,[1,3,0,4],false),(2459565876494606882,3,[4,3,2],true),(3674993371882992384,4,[2,0,4],false),(71777214294589695,6,[1,2,0,4],false),(18374966859414961920,7,[0,2,1,4],false)]
set_option maxRecDepth 16384 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,0,2)]),(1,[(0,0,1),(1,3,2)]),(0,[(1,0,1),(1,0,2)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[]),(2,[(1,1,2)]),(3,[]),(1,[(2,0,2),(3,3,1)]),(3,[(2,0,2),(3,3,1)]),(3,[(3,0,1)]),(4,[(1,0,2),(0,0,2)]),(0,[(3,0,2)]),(3,[(2,0,2)]),(4,[(0,0,1),(1,0,1)]),(5,[(3,0,2),(3,3,1)]),(4,[(0,0,1),(1,3,2)]),(6,[(2,0,2),(3,3,1)]),(7,[(2,0,2),(3,3,1)]),(5,[(0,0,2)]),(8,[(1,2,3),(0,4,0)]),(4,[(2,0,2),(1,0,2)]),(9,[(0,1,3),(1,2,3)]),(10,[]),(5,[(0,0,1)]),(11,[]),(5,[(3,0,2)]),(4,[(3,0,2)]),(1,[(2,0,2)]),(4,[(0,0,2),(1,3,1)]),(7,[(0,0,1),(1,3,2)]),(12,[]),(7,[(3,0,1)]),(9,[]),(4,[(1,1,2),(3,0,1)]),(4,[(1,0,2),(1,1,2)]),(12,[(0,1,2),(1,4,0)]),(2,[(2,1,2)]),(8,[(2,0,3),(1,4,2)]),(12,[(3,0,1),(0,4,2)]),(4,[(1,1,2),(2,3,0)]),(4,[(1,1,2),(1,0,1)]),(8,[(3,0,2),(1,1,2)]),(4,[(1,0,1),(2,3,2)]),(8,[(3,2,3),(2,2,3)]),(9,[(0,1,3)]),(4,[(1,0,1),(1,3,2)]),(6,[(3,0,1)]),(4,[(0,0,1),(2,3,2)]),(4,[(1,0,2),(2,0,1)]),(8,[(1,1,2),(0,4,3)]),(8,[(1,1,2),(3,4,3)]),(8,[(2,0,1),(0,4,3)]),(3,[(0,0,1)]),(11,[(3,0,1)]),(8,[(1,2,3),(2,4,0)]),(4,[(1,1,2),(0,3,0)]),(7,[(1,0,2)]),(4,[(1,0,1),(2,0,2)]),(4,[(1,0,1),(1,0,2)]),(7,[(2,0,2)]),(4,[(2,0,2),(1,3,1)]),(4,[(3,1,2)]),(4,[(3,1,2),(1,0,2)]),(4,[(3,1,2),(3,3,0)]),(7,[(0,0,1)]),(3,[(1,0,2)]),(7,[]),(0,[(1,0,2)]),(6,[(0,0,1),(1,3,2)]),(8,[(2,0,3),(3,4,2)]),(8,[(0,0,2),(1,4,3)]),(13,[]),(8,[(1,0,3),(3,1,3)]),(5,[(3,0,1)]),(12,[(0,0,2),(1,4,3)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(11,[(1,0,2)]),(13,[(0,0,2),(2,4,3)]),(5,[]),(8,[(2,0,2)]),(8,[(3,0,2)]),(13,[(2,0,1),(2,0,3)]),(12,[(3,0,2)]),(12,[(2,0,2)]),(13,[(2,0,3),(2,0,2)]),(9,[(3,0,2),(0,4,3)]),(13,[(2,0,2),(2,4,3)]),(9,[(0,1,3),(2,0,2)]),(4,[(1,0,1),(3,3,2)]),(4,[(1,0,1),(0,3,2)]),(12,[(1,0,2)]),(8,[(0,0,2)]),(9,[(3,0,2),(1,0,2)]),(4,[(2,0,1),(1,0,1)]),(4,[(2,0,1),(1,3,2)]),(12,[(0,0,2)]),(4,[(2,0,1),(3,3,2)]),(4,[(2,0,1),(2,0,2)]),(4,[(2,0,1),(2,3,2)]),(4,[(2,0,1),(0,3,2)]),(9,[(0,1,3),(1,0,2)]),(13,[(1,1,3),(1,0,2)]),(8,[(1,0,2)]),(9,[(0,1,2),(1,0,2)]),(8,[(3,2,3)]),(9,[(1,2,3),(2,4,0)]),(8,[(1,2,3)]),(8,[(3,1,3)]),(8,[(3,0,3)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(4,[(1,0,2),(2,3,1)]),(13,[(2,0,1),(1,0,2)]),(12,[(0,1,2)]),(13,[(2,0,1),(1,0,3)]),(9,[(0,1,3),(3,2,3)]),(13,[(2,0,1),(2,2,3)]),(13,[(2,0,1),(1,2,3)]),(13,[(1,1,2),(1,0,2)]),(4,[(3,0,2),(1,3,1)]),(4,[(3,0,2),(2,0,2)]),(4,[(3,0,2),(1,1,2)]),(13,[(1,1,2),(2,0,3)]),(4,[(2,0,2)]),(13,[(1,1,2),(1,0,3)]),(6,[]),(4,[(0,0,2),(2,0,2)]),(4,[(2,0,2),(3,3,1)]),(13,[(3,0,2),(1,4,3)]),(4,[(2,1,2),(3,3,0)]),(4,[(0,1,2),(3,3,0)]),(4,[(1,1,2),(3,1,2)]),(8,[(2,0,1)]),(8,[(1,1,2)]),(12,[(3,0,1)]),(8,[(0,0,3)]),(8,[(2,0,3)]),(9,[(1,0,2)]),(13,[(1,0,2),(2,4,1)]),(9,[(1,0,2),(0,4,1)]),(13,[(2,0,1),(2,4,2)]),(4,[(2,0,1)]),(13,[(2,0,1),(2,0,2)]),(9,[(3,0,2),(0,1,2)]),(13,[(1,1,3),(2,0,2)]),(9,[(0,1,3),(3,0,2)]),(13,[(1,0,2)]),(13,[(2,0,1),(1,4,2)]),(13,[(2,0,1),(1,4,3)]),(9,[(1,2,3)]),(9,[(0,2,3)]),(8,[(1,0,3)]),(9,[(2,2,3)]),(9,[(3,1,3)]),(9,[(0,1,2),(1,4,0)]),(9,[(0,1,2),(1,2,3)]),(13,[(2,0,3)]),(13,[(1,0,3)]),(9,[(0,1,2),(2,2,3)]),(9,[(0,1,2),(1,0,3)]),(13,[(1,2,3)]),(13,[(0,0,3),(1,1,2)]),(13,[(1,0,3),(1,1,3)]),(4,[(1,0,2)]),(13,[(1,1,3),(2,0,3)]),(9,[(0,1,3),(2,2,3)]),(13,[(1,1,2),(0,4,0)]),(9,[(3,0,1),(3,4,2)]),(13,[(1,2,3),(1,1,3)]),(4,[(1,1,2)]),(9,[(0,1,3),(1,0,3)]),(13,[(1,1,3),(0,4,0)]),(9,[(0,1,3),(3,4,2)]),(9,[(0,1,3),(1,4,0)]),(9,[(3,0,2)]),(8,[]),(13,[(2,0,2)]),(13,[(2,0,1)]),(9,[(0,1,2)]),(13,[(1,1,2)]),(9,[(3,0,1)]),(9,[(1,0,3)]),(13,[(1,1,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,6,9,14,16,17,20,21,24,28],[0,3,4,5,7,8,11,12,13,15,18,19,22,23,25,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,64,512,16384,65536,131072,1048576,2097152,16777216,268435456]
def s32_QM : List Nat := [1,8,16,32,128,256,2048,4096,8192,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 185 185 524287 11 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,536870911]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[5,25,23,67,21,7,31,33,32,80,72,19,77,43,78,35],[10,11,49,45,3,62,27,34,46,22,28,57,58,16,79,88],[66,84,61,56,83,92,65,81,1,108,12,29,97,104,177,158],[76,85,20,4,60,138,118,159,48,59,117,153,86,13,93,24],[38,162,53,82,100,6,195,223,40,41,63,64,75,96,125,154],[188,71,185,186,55,315,187,190,191,193,196,221,222,236,238,244],[54,302,304,311,139,152,8,192,194,199,201,203,218,224,225,235],[237,250,256,266,267,285,293,294,301,303,305,322,87,99,109,116],[124,151,189,197,198,200,202,205,212,219,227,230,231,234,249,252],[258,272,290,295,296,297,300,306,308,310,312,313,319,323,106,110],[126,204,213,217,220,228,229,232,239,242,245,246,247,248,262,263],[273,276,282,286,287,291,307,309,314,317,321,112,130,137,171,206],[208,209,214,226,240,241,243,251,47,254,257,260,268,274,279,288],[289,316,89,101,325,326,102,103,434,503,18,207,210,211,215,216],[233,253,259,261,264,269,270,275,281,283,292,298,299,318,320,324],[91,328,331,119,461,462,9,15,30,255,265,271,278,280,284,327],[329,330,345,346,352,358,361,364,368,369,377]]
def s32_d_2_0 : List (List Nat) := [[w29,w165,w166],[w6,w167,w166],[w168,w6,w166],[w169,w170,w166],[w171,w169,w6],[w169,w6,w172],[w165,w6,w173],[w174,w165,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_2_0 : LevelN true s32_T 2 s32_d_2_0 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 4 [15383729799391]) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_d_2_1 : List (List Nat) := [[w175,w165,w6],[w176,w173,w94],[w177,w176,w178],[w179,w16,w180],[w181,w6,w182],[w183,w6,w182],[w164,w180,w178],[w6,w184,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_2_1 : LevelN true s32_T 2 s32_d_2_1 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 3 [3791708124]) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_d_2_2 : List (List Nat) := [[w186,w6,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_2_2 : LevelN true s32_T 2 s32_d_2_2 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 1) rfl rfl (by decide +kernel)
def s32_d_2 : List (List Nat) := (s32_d_2_0 ++ (s32_d_2_1 ++ s32_d_2_2))
theorem s32_l_2 : LevelN true s32_T 2 s32_d_2 := (LevelN_append s32_l_2_0 (LevelN_append s32_l_2_1 s32_l_2_2))
def s32_x_2 := toC16 s32_d_2
theorem s32_n_2 : 17 = s32_d_2.length := rfl
def s32_d_3_0 : List (List Nat) := [[w164,w6,w166,w187],[w10,w179,w6,w187],[w177,w176,w7,w187],[w2,w176,w187,w188],[w164,w6,w187,w173],[w169,w6,w27,w173],[w10,w189,w6,w187],[w190,w176,w7,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_0 : LevelN true s32_T 3 s32_d_3_0 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 2 [56540]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_1 : List (List Nat) := [[w2,w176,w187,w191],[w192,w193,w27,w93],[w2,w194,w195,w93],[w196,w2,w6,w197],[w2,w6,w195,w166],[w10,w6,w198,w93],[w177,w6,w198,w7],[w2,w6,w198,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_1 : LevelN true s32_T 3 s32_d_3_1 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [973979]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_2 : List (List Nat) := [[w179,w199,w2,w6],[w200,w2,w7,w93],[w6,w201,w27,w166],[w202,w203,w2,w27],[w204,w6,w9,w166],[w2,w9,w205,w166],[w206,w2,w6,w166],[w179,w2,w6,w207]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_2 : LevelN true s32_T 3 s32_d_3_2 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [36251]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_3 : List (List Nat) := [[w208,w6,w207,w185],[w209,w9,w205,w185],[w2,w210,w207,w93],[w204,w6,w207,w93],[w2,w207,w205,w93],[w204,w211,w7,w93],[w204,w6,w212,w93],[w213,w9,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_3 : LevelN true s32_T 3 s32_d_3_3 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [22012623375]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_4 : List (List Nat) := [[w214,w2,w194,w93],[w204,w25,w194,w93],[w214,w2,w6,w215],[w204,w25,w6,w215],[w25,w167,w7,w93],[w216,w2,w6,w217],[w214,w2,w6,w166],[w204,w25,w6,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_4 : LevelN true s32_T 3 s32_d_3_4 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 4 [41770758043]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_5 : List (List Nat) := [[w216,w179,w2,w6],[w208,w216,w6,w185],[w216,w6,w27,w173],[w216,w218,w6,w93],[w216,w2,w210,w93],[w204,w216,w6,w93],[w214,w213,w6,w93],[w214,w2,w219,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_5 : LevelN true s32_T 3 s32_d_3_5 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 4 [948046532507]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_6 : List (List Nat) := [[w204,w25,w219,w93],[w164,w6,w166,w220],[w203,w29,w164,w93],[w2,w6,w221,w166],[w29,w2,w205,w166],[w10,w29,w165,w93],[w179,w2,w222,w6],[w2,w222,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_6 : LevelN true s32_T 3 s32_d_3_6 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 2 [7468831]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_7 : List (List Nat) := [[w2,w223,w205,w93],[w224,w179,w2,w6],[w169,w194,w39,w93],[w203,w225,w27,w93],[w165,w6,w194,w93],[w165,w2,w194,w93],[w165,w194,w205,w93],[w226,w194,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_7 : LevelN true s32_T 3 s32_d_3_7 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 0 []) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_8 : List (List Nat) := [[w177,w6,w176,w166],[w2,w176,w166,w94],[w203,w2,w176,w93],[w164,w169,w6,w166],[w33,w169,w6,w166],[w169,w6,w197,w166],[w208,w169,w6,w166],[w225,w6,w197,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_8 : LevelN true s32_T 3 s32_d_3_8 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [186583071]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_9 : List (List Nat) := [[w155,w169,w6,w166],[w169,w6,w227,w166],[w228,w169,w6,w166],[w229,w169,w6,w166],[w230,w169,w6,w166],[w231,w169,w6,w27],[w169,w6,w39,w166],[w169,w6,w232,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_9 : LevelN true s32_T 3 s32_d_3_9 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 5 [2740119819056415]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_10 : List (List Nat) := [[w233,w169,w6,w166],[w225,w6,w227,w166],[w234,w203,w2,w197],[w2,w235,w205,w166],[w236,w2,w6,w166],[w237,w203,w2,w197],[w2,w6,w238,w166],[w203,w2,w205,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_10 : LevelN true s32_T 3 s32_d_3_10 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [112572943]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_11 : List (List Nat) := [[w203,w2,w239,w93],[w203,w2,w205,w93],[w165,w6,w93,w166],[w2,w6,w240,w166],[w165,w2,w6,w166],[w165,w6,w205,w166],[w165,w6,w166],[w226,w6,w205,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_11 : LevelN true s32_T 3 s32_d_3_11 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 8 [3445806905039126464,2492]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_12 : List (List Nat) := [[w10,w6,w167,w93],[w10,w179,w169,w6],[w10,w169,w170,w93],[w165,w6,w241,w93],[w10,w165,w6,w187],[w10,w242,w165,w6],[w176,w185,w94,w243],[w244,w176,w185,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_12 : LevelN true s32_T 3 s32_d_3_12 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 10 [2295800051743718191,36271802154445]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_13 : List (List Nat) := [[w2,w167,w1,w93],[w177,w16,w176,w93],[w190,w167,w7,w93],[w245,w6,w167,w93],[w177,w167,w1,w93],[w246,w177,w176,w93],[w2,w176,w93,w178],[w247,w2,w176,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_13 : LevelN true s32_T 3 s32_d_3_13 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 10 [3437085511239203631,12753279011655746043]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_14 : List (List Nat) := [[w2,w176,w248,w93],[w183,w6,w176,w93],[w179,w2,w180,w1],[w177,w249,w2,w6],[w177,w179,w16,w6],[w179,w2,w6,w178],[w250,w2,w6,w94],[w179,w2,w6,w248]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_14 : LevelN true s32_T 3 s32_d_3_14 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 3 [754056991]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_15 : List (List Nat) := [[w181,w179,w251,w6],[w181,w179,w183,w6],[w179,w183,w2,w6],[w179,w183,w6],[w252,w6,w185,w243],[w16,w164,w180,w93],[w177,w164,w6,w178],[w253,w164,w254,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_15 : LevelN true s32_T 3 s32_d_3_15 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 17 [1122799007580049307,1008295735042489338,12896919425316233184,220]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_16 : List (List Nat) := [[w246,w164,w180,w93],[w255,w183,w6,w93],[w183,w164,w6,w173],[w2,w256,w27,w94],[w208,w6,w248,w185],[w209,w165,w6,w185],[w2,w180,w27,w178],[w257,w2,w258,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_16 : LevelN true s32_T 3 s32_d_3_16 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 12 [1228917329176492847,11237319237989957535,58101]) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
def s32_d_3_17 : List (List Nat) := [[w247,w2,w259,w93],[w204,w247,w6,w93],[w204,w6,w248,w93],[w2,w248,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3_17 : LevelN true s32_T 3 s32_d_3_17 := levelStep_fast (nl := 17) (nx := s32_x_2) (decHints s32_P 0 []) s32_cfg s32_l_2 s32_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_3 : List (List Nat) := ((((s32_d_3_0 ++ s32_d_3_1) ++ (s32_d_3_2 ++ s32_d_3_3)) ++ ((s32_d_3_4 ++ s32_d_3_5) ++ (s32_d_3_6 ++ (s32_d_3_7 ++ s32_d_3_8)))) ++ (((s32_d_3_9 ++ s32_d_3_10) ++ (s32_d_3_11 ++ s32_d_3_12)) ++ ((s32_d_3_13 ++ s32_d_3_14) ++ (s32_d_3_15 ++ (s32_d_3_16 ++ s32_d_3_17)))))
set_option maxRecDepth 16384 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_3_0 s32_l_3_1) (LevelN_append s32_l_3_2 s32_l_3_3)) (LevelN_append (LevelN_append s32_l_3_4 s32_l_3_5) (LevelN_append s32_l_3_6 (LevelN_append s32_l_3_7 s32_l_3_8)))) (LevelN_append (LevelN_append (LevelN_append s32_l_3_9 s32_l_3_10) (LevelN_append s32_l_3_11 s32_l_3_12)) (LevelN_append (LevelN_append s32_l_3_13 s32_l_3_14) (LevelN_append s32_l_3_15 (LevelN_append s32_l_3_16 s32_l_3_17)))))
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_3 : 140 = s32_d_3.length := by decide +kernel
def s32_d_4_0 : List (List Nat) := [[w2,w6,w27,w166,w187],[w10,w164,w6,w93,w187],[w10,w260,w6,w27,w187],[w10,w2,w6,w197,w187],[w2,w176,w7,w93,w187],[w179,w2,w6,w7,w187],[w177,w164,w6,w7,w187],[w164,w2,w6,w187,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 28 [15874563197639898911,2246679103605356575,15857317160126730747,949126036255]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w2,w180,w7,w27,w187],[w2,w6,w197,w187,w188],[w193,w2,w6,w27,w187],[w2,w6,w261,w187,w188],[w2,w6,w197,w187,w191],[w204,w2,w6,w7,w187],[w2,w6,w27,w187,w173],[w10,w164,w6,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 16 [13555682020782189612,14041340133266071792,13758701]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_2 : List (List Nat) := [[w10,w169,w6,w27,w187],[w10,w2,w6,w261,w187],[w2,w176,w7,w187],[w189,w2,w6,w7,w187],[w190,w164,w6,w7,w187],[w164,w2,w6,w187,w191],[w262,w2,w6,w27,w187],[w2,w6,w261,w187,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_2 : LevelN true s32_T 4 s32_d_4_2 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 21 [17447750490397613835,13978278177558896578,789242353533693]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_3 : List (List Nat) := [[w263,w2,w6,w7,w187],[w192,w2,w27,w93,w188],[w192,w2,w7,w197,w93],[w8,w193,w9,w27,w93],[w2,w9,w7,w195,w93],[w204,w8,w9,w7,w93],[w8,w260,w194,w27,w93],[w8,w2,w194,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_3 : LevelN true s32_T 4 s32_d_4_3 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 3 [47510125871]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_4 : List (List Nat) := [[w196,w2,w6,w27,w93],[w8,w164,w6,w93,w166],[w8,w260,w6,w27,w166],[w8,w2,w6,w197,w166],[w10,w179,w8,w6,w93],[w10,w2,w6,w195,w93],[w177,w8,w176,w7,w93],[w8,w2,w176,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_4 : LevelN true s32_T 4 s32_d_4_4 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 24 [11199183004253507359,17995180966614337615,18426962002774073236,335793]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_5 : List (List Nat) := [[w2,w6,w198,w7,w93],[w177,w179,w8,w6,w7],[w179,w8,w2,w6,w188],[w199,w164,w2,w6,w93],[w264,w199,w2,w6,w93],[w199,w2,w6,w197,w93],[w8,w2,w248,w27,w93],[w2,w6,w195,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_5 : LevelN true s32_T 4 s32_d_4_5 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 17 [18316029021728733519,15344601456576497060,318448]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_6 : List (List Nat) := [[w2,w6,w195,w265,w93],[w8,w2,w240,w7,w93],[w25,w201,w7,w27,w93],[w214,w2,w9,w7,w93],[w204,w25,w9,w7,w93],[w177,w6,w9,w27,w166],[w203,w2,w9,w27,w93],[w202,w2,w6,w27,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_6 : LevelN true s32_T 4 s32_d_4_6 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 8 [7417541799473802063]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_7 : List (List Nat) := [[w2,w6,w9,w197,w166],[w10,w6,w201,w27,w93],[w204,w10,w6,w9,w93],[w10,w2,w9,w205,w93],[w206,w10,w2,w6,w93],[w202,w179,w2,w6,w7],[w179,w2,w6,w9,w188],[w164,w2,w6,w207,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_7 : LevelN true s32_T 4 s32_d_4_7 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 15 [17928899432775482447,400539643555072964,1423]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_8 : List (List Nat) := [[w6,w207,w27,w93,w185],[w9,w7,w205,w93,w185],[w245,w6,w201,w27,w93],[w21,w6,w201,w27,w93],[w177,w6,w266,w27,w93],[w177,w9,w7,w267,w93],[w177,w6,w207,w27,w93],[w177,w9,w7,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_8 : LevelN true s32_T 4 s32_d_4_8 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 7 [1495606849001103]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_9 : List (List Nat) := [[w202,w92,w2,w1,w27],[w204,w6,w9,w1,w93],[w2,w9,w1,w205,w93],[w206,w2,w6,w1,w93],[w33,w2,w6,w207,w93],[w2,w6,w268,w27,w269],[w202,w2,w6,w27,w269],[w204,w21,w6,w9,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_9 : LevelN true s32_T 4 s32_d_4_9 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 5 [607317412619]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_10 : List (List Nat) := [[w21,w2,w9,w205,w93],[w206,w21,w2,w6,w93],[w202,w270,w2,w6,w7],[w2,w6,w67,w207,w93],[w183,w6,w9,w27,w93],[w2,w6,w271,w207,w93],[w2,w6,w207,w197,w93],[w204,w6,w9,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_10 : LevelN true s32_T 4 s32_d_4_10 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 7 [15345020660685142448]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_11 : List (List Nat) := [[w2,w9,w205,w93,w188],[w206,w2,w6,w93,w188],[w272,w204,w9,w7,w93],[w214,w204,w9,w7,w93],[w6,w273,w9,w7,w93],[w274,w204,w6,w9,w93],[w165,w6,w9,w7,w93],[w165,w2,w9,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_11 : LevelN true s32_T 4 s32_d_4_11 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 11 [5709149077681501941,3036264668]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_12 : List (List Nat) := [[w165,w9,w7,w205,w93],[w226,w9,w7,w205,w93],[w2,w9,w205,w275,w93],[w276,w206,w2,w6,w93],[w177,w25,w194,w27,w93],[w25,w2,w194,w197,w93],[w277,w2,w6,w27,w215],[w190,w2,w6,w27,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_12 : LevelN true s32_T 4 s32_d_4_12 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 9 [1439022410437249777,2000]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_13 : List (List Nat) := [[w177,w25,w6,w27,w215],[w25,w2,w6,w197,w215],[w214,w22,w2,w6,w93],[w204,w22,w25,w6,w93],[w190,w2,w176,w7,w93],[w177,w25,w176,w7,w93],[w25,w2,w176,w93,w188],[w190,w2,w6,w217,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_13 : LevelN true s32_T 4 s32_d_4_13 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 17 [5730542150717075707,3436298331938034686,0]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_14 : List (List Nat) := [[w177,w25,w6,w217,w7],[w25,w2,w6,w217,w188],[w278,w216,w2,w6,w93],[w190,w262,w6,w27,w93],[w190,w2,w254,w27,w93],[w190,w2,w6,w27,w166],[w190,w179,w2,w6,w7],[w25,w29,w193,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_14 : LevelN true s32_T 4 s32_d_4_14 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 12 [11174257589849759967,231928365569295]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_15 : List (List Nat) := [[w214,w29,w2,w7,w93],[w177,w25,w6,w27,w166],[w25,w2,w6,w197,w166],[w214,w10,w2,w6,w93],[w204,w10,w25,w6,w93],[w25,w179,w2,w6,w188],[w216,w164,w2,w6,w93],[w216,w6,w27,w93,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_15 : LevelN true s32_T 4 s32_d_4_15 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 16 [9726000857172970319,17991937626878508047,2298453811]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_16 : List (List Nat) := [[w245,w25,w279,w27,w93],[w25,w279,w7,w280,w93],[w177,w216,w6,w27,w93],[w177,w25,w254,w27,w93],[w214,w2,w6,w1,w93],[w204,w25,w6,w1,w93],[w216,w33,w2,w6,w93],[w25,w183,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_16 : LevelN true s32_T 4 s32_d_4_16 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 1 [155]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_17 : List (List Nat) := [[w25,w2,w248,w27,w93],[w216,w183,w6,w27,w93],[w216,w2,w248,w27,w93],[w281,w216,w2,w6,w93],[w216,w2,w6,w197,w93],[w214,w2,w6,w93,w188],[w204,w25,w6,w93,w188],[w25,w165,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_17 : LevelN true s32_T 4 s32_d_4_17 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 13 [18117883379403692813,43635167020227346]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_18 : List (List Nat) := [[w25,w2,w240,w7,w93],[w214,w165,w6,w7,w93],[w214,w2,w240,w7,w93],[w282,w214,w2,w6,w93],[w204,w25,w240,w7,w93],[w204,w25,w283,w7,w93],[w274,w204,w25,w6,w93],[w2,w6,w27,w166,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_18 : LevelN true s32_T 4 s32_d_4_18 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 11 [8717207803601706907,10680928061300959]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_19 : List (List Nat) := [[w10,w164,w6,w93,w220],[w179,w2,w6,w7,w220],[w29,w164,w6,w93,w166],[w29,w260,w6,w27,w166],[w203,w29,w2,w27,w93],[w29,w2,w6,w197,w166],[w10,w29,w179,w6,w93],[w10,w2,w6,w221,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_19 : LevelN true s32_T 4 s32_d_4_19 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 16 [17599941062880719455,6050814947917532419,587009933]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_20 : List (List Nat) := [[w10,w29,w2,w205,w93],[w177,w29,w179,w6,w7],[w29,w179,w2,w6,w188],[w164,w2,w222,w6,w93],[w2,w284,w222,w6,w93],[w2,w222,w6,w197,w93],[w2,w6,w221,w93,w188],[w29,w2,w205,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_20 : LevelN true s32_T 4 s32_d_4_20 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 13 [15955981707922112015,10324941169265465080,9]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_21 : List (List Nat) := [[w2,w6,w221,w285,w93],[w29,w165,w2,w7,w93],[w29,w2,w205,w275,w93],[w179,w2,w6,w194,w93],[w177,w164,w6,w194,w93],[w164,w2,w6,w93,w286],[w224,w164,w2,w6,w93],[w287,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_21 : LevelN true s32_T 4 s32_d_4_21 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 11 [3163492533327049462,15135812]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_22 : List (List Nat) := [[w33,w2,w6,w93,w286],[w224,w33,w2,w6,w93],[w169,w6,w194,w27,w93],[w224,w2,w6,w27,w94],[w224,w92,w2,w6,w27],[w224,w2,w6,w27,w286],[w225,w6,w27,w93,w286],[w203,w2,w27,w93,w286]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_22 : LevelN true s32_T 4 s32_d_4_22 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 7 [4824533310994626804,794847]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_23 : List (List Nat) := [[w2,w6,w197,w93,w286],[w2,w6,w288,w93,w286],[w224,w2,w6,w289,w93],[w224,w2,w6,w197,w93],[w204,w2,w6,w194,w93],[w2,w6,w194,w205,w93],[w2,w194,w205,w93],[w2,w6,w176,w93,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_23 : LevelN true s32_T 4 s32_d_4_23 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 16 [8004014122081135499,6864188999620036607,24638350323]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_24 : List (List Nat) := [[w177,w164,w2,w6,w166],[w177,w164,w6,w166],[w164,w2,w6,w166,w94],[w203,w164,w2,w6,w93],[w2,w6,w290,w27,w166],[w177,w2,w6,w197,w166],[w2,w6,w180,w27,w166],[w177,w2,w6,w280,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_24 : LevelN true s32_T 4 s32_d_4_24 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 18 [450317032448023360,12743207636620080223,23301]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_25 : List (List Nat) := [[w177,w33,w2,w6,w166],[w177,w2,w6,w232,w166],[w82,w2,w6,w93,w166],[w2,w6,w291,w93,w166],[w33,w2,w6,w166,w94],[w33,w203,w2,w6,w93],[w169,w6,w27,w93,w166],[w225,w6,w27,w93,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_25 : LevelN true s32_T 4 s32_d_4_25 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 15 [7705667474390990976,127492613209743]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_26 : List (List Nat) := [[w203,w2,w27,w93,w94],[w2,w6,w197,w166,w94],[w169,w2,w6,w27,w166],[w169,w6,w27,w166,w94],[w169,w6,w27,w166],[w225,w6,w27,w166,w94],[w2,w235,w27,w166,w94],[w203,w2,w27,w166,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_26 : LevelN true s32_T 4 s32_d_4_26 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 18 [17939067700465169455,18167392187908289887,9078124005704367927,2111]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_27 : List (List Nat) := [[w2,w6,w232,w166,w94],[w2,w6,w227,w166,w94],[w234,w203,w2,w27,w93],[w234,w2,w6,w197,w166],[w292,w2,w6,w27,w166],[w2,w235,w6,w197,w166],[w2,w6,w197,w166,w286],[w2,w6,w232,w93,w286]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_27 : LevelN true s32_T 4 s32_d_4_27 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 19 [340373082833095087,17303689550844397887,5132339112729]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_28 : List (List Nat) := [[w237,w203,w2,w27,w93],[w237,w2,w6,w197,w166],[w203,w2,w6,w197,w166],[w203,w2,w6,w232,w93],[w293,w203,w2,w6,w93],[w203,w2,w6,w197,w93],[w204,w2,w6,w93,w166],[w2,w6,w205,w93,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_28 : LevelN true s32_T 4 s32_d_4_28 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 21 [17523751391373097903,3678866397917327205,6614366071216351728,56135049715547]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_29 : List (List Nat) := [[w204,w2,w6,w166],[w2,w6,w205,w166],[w2,w6,w239,w93,w166],[w177,w10,w6,w176,w93],[w10,w2,w176,w93,w94],[w10,w2,w6,w294,w93],[w177,w10,w179,w2,w6],[w10,w179,w2,w6,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_29 : LevelN true s32_T 4 s32_d_4_29 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 36 [17704829772673482496,16092474790073483204,202592660834022673,3521571976501991920,17537012391847755587,515127648355]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_30 : List (List Nat) := [[w10,w252,w2,w6,w93],[w10,w164,w169,w6,w93],[w10,w295,w2,w6,w93],[w10,w295,w6,w93],[w10,w33,w169,w6,w93],[w169,w6,w27,w93,w286],[w2,w6,w227,w93,w286],[w10,w169,w6,w227,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_30 : LevelN true s32_T 4 s32_d_4_30 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 18 [1106602368725632500,17775502900985811703,5906854857617]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_31 : List (List Nat) := [[w10,w229,w169,w6,w93],[w10,w169,w6,w197,w93],[w10,w225,w6,w227,w93],[w10,w225,w6,w197,w93],[w296,w2,w6,w197,w93],[w10,w2,w6,w240,w93],[w2,w6,w205,w241,w93],[w10,w165,w2,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_31 : LevelN true s32_T 4 s32_d_4_31 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 17 [17923701444220854156,5421479078714163176,896123751303152]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_32 : List (List Nat) := [[w10,w165,w6,w205,w93],[w10,w165,w6,w93],[w10,w226,w6,w205,w93],[w176,w1,w93,w185],[w176,w7,w185,w94],[w2,w6,w167,w7,w93],[w177,w2,w176,w1,w93],[w253,w177,w176,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_32 : LevelN true s32_T 4 s32_d_4_32 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 50 [13313150239133237067,4178407031574034873,2880192303839776411,2459460317450187471,17307089594121921109,17312107031588107994,764499131253]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_33 : List (List Nat) := [[w190,w177,w176,w7,w93],[w177,w6,w167,w7,w93],[w245,w177,w6,w176,w93],[w177,w6,w176,w1,w93],[w177,w176,w1,w93],[w2,w176,w1,w93,w94],[w16,w2,w176,w93],[w2,w176,w1,w93,w297]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_33 : LevelN true s32_T 4 s32_d_4_33 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 32 [17724754707550777269,18104220891203238835,4679276089469762499,3314894671716937728,1887]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_34 : List (List Nat) := [[w298,w2,w176,w1,w93],[w299,w2,w176,w93],[w169,w2,w176,w7,w93],[w298,w2,w176,w7,w94],[w2,w176,w93,w94,w243],[w193,w2,w6,w176,w93],[w181,w2,w6,w176,w93],[w2,w6,w294,w1,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_34 : LevelN true s32_T 4 s32_d_4_34 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 14 [9155831288133186575,823122988809]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_35 : List (List Nat) := [[w2,w6,w294,w300,w93],[w177,w301,w2,w6,w7],[w179,w2,w6,w180,w7],[w245,w177,w179,w2,w6],[w177,w179,w2,w6,w1],[w179,w16,w2,w6,w93],[w179,w2,w6,w1,w94],[w302,w2,w6,w7,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_35 : LevelN true s32_T 4 s32_d_4_35 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 14 [1132074884229296655,15273447816063622135,0]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_36 : List (List Nat) := [[w179,w169,w2,w6,w7],[w179,w2,w6,w94,w243],[w179,w193,w2,w6],[w181,w179,w2,w6],[w245,w177,w164,w6,w185],[w252,w6,w7,w185,w94],[w164,w6,w185,w94,w243],[w164,w2,w180,w1,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_36 : LevelN true s32_T 4 s32_d_4_36 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 34 [16649732097790932976,17442196110942859264,60230696240627507,9194094788104806927,1176885932505564]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_37 : List (List Nat) := [[w177,w16,w164,w6,w93],[w245,w253,w164,w6,w93],[w177,w164,w180,w1,w93],[w190,w164,w279,w7,w93],[w245,w164,w279,w6,w93],[w177,w164,w279,w1,w93],[w177,w164,w6,w254,w93],[w246,w177,w164,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_37 : LevelN true s32_T 4 s32_d_4_37 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 27 [17641716154932027357,3405216128451855605,5719426514486932219,215437436355316]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_38 : List (List Nat) := [[w164,w2,w6,w93,w178],[w252,w2,w6,w1,w93],[w164,w247,w2,w6,w93],[w252,w2,w6,w93,w243],[w252,w2,w6,w303,w93],[w164,w2,w6,w248,w93],[w255,w181,w2,w6,w93],[w181,w164,w251,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_38 : LevelN true s32_T 4 s32_d_4_38 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 15 [17924491410114017375,12742918289827192775,62457]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_39 : List (List Nat) := [[w181,w183,w164,w6,w93],[w183,w164,w2,w6,w93],[w183,w164,w6,w93],[w304,w257,w2,w6,w27],[w305,w257,w2,w6,w27],[w260,w2,w6,w27,w178],[w177,w193,w6,w27,w185],[w247,w6,w27,w93,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_39 : LevelN true s32_T 4 s32_d_4_39 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 20 [13257576891675410331,864584770602512415,7722755088271220379]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_40 : List (List Nat) := [[w299,w2,w6,w197,w185],[w209,w169,w6,w27,w185],[w193,w6,w27,w185,w94],[w181,w2,w27,w185,w94],[w244,w169,w6,w27,w185],[w262,w6,w27,w185,w94],[w306,w2,w7,w205,w93],[w6,w248,w27,w93,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_40 : LevelN true s32_T 4 s32_d_4_40 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 14 [18002751843307208779,17672370421187088321,950235]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_41 : List (List Nat) := [[w2,w256,w6,w27,w93],[w307,w308,w2,w6,w93],[w165,w6,w7,w93,w185],[w2,w309,w7,w27,w93],[w253,w2,w254,w27,w93],[w2,w180,w1,w280,w93],[w2,w180,w7,w267,w93],[w246,w2,w180,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_41 : LevelN true s32_T 4 s32_d_4_41 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 13 [1007032526518747039,8026555781630795620,1777]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_42 : List (List Nat) := [[w33,w2,w180,w1,w93],[w16,w2,w180,w27,w93],[w310,w2,w180,w1,w93],[w299,w2,w180,w27,w93],[w2,w180,w1,w197,w93],[w2,w180,w7,w205,w93],[w2,w279,w1,w280,w93],[w2,w279,w7,w267,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_42 : LevelN true s32_T 4 s32_d_4_42 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 5 [9585534375668]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_43 : List (List Nat) := [[w177,w6,w248,w27,w93],[w177,w311,w2,w6,w27],[w245,w257,w2,w6,w27],[w245,w312,w2,w6,w93],[w177,w2,w6,w313,w93],[w245,w2,w6,w314,w93],[w246,w2,w6,w280,w93],[w177,w165,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_43 : LevelN true s32_T 4 s32_d_4_43 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 14 [13093573577641640159,98659631216822]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_44 : List (List Nat) := [[w315,w257,w2,w6,w27],[w177,w247,w6,w27,w93],[w177,w2,w6,w27,w178],[w2,w316,w6,w27,w94],[w2,w6,w197,w93,w178],[w2,w6,w317,w93,w178],[w204,w16,w2,w6,w93],[w318,w247,w2,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_44 : LevelN true s32_T 4 s32_d_4_44 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 10 [1006606383127245759,9197491703183826324,15]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_45 : List (List Nat) := [[w247,w2,w6,w197,w93],[w299,w204,w2,w6,w93],[w2,w6,w240,w1,w93],[w319,w204,w2,w6,w93],[w165,w2,w6,w1,w93],[w82,w193,w2,w6,w93],[w320,w295,w2,w6,w93],[w320,w295,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_45 : LevelN true s32_T 4 s32_d_4_45 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 17 [5711424078204907743,1151638347425629632,6277986996983]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_46 : List (List Nat) := [[w321,w193,w2,w6,w93],[w33,w2,w6,w248,w93],[w33,w183,w2,w6,w93],[w322,w6,w7,w27,w93],[w263,w169,w6,w7,w93],[w169,w2,w170,w7,w93],[w204,w169,w6,w7,w93],[w262,w6,w27,w93,w323]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_46 : LevelN true s32_T 4 s32_d_4_46 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 8 [18351906772249850064,145]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_47 : List (List Nat) := [[w263,w225,w6,w7,w93],[w204,w225,w6,w7,w93],[w324,w2,w6,w93,w94],[w204,w325,w6,w7,w93],[w204,w326,w6,w7,w93],[w2,w327,w6,w27,w93],[w328,w2,w248,w27,w93],[w329,w2,w6,w248,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_47 : LevelN true s32_T 4 s32_d_4_47 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 5 [2022061408050623]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_48 : List (List Nat) := [[w2,w6,w330,w248,w93],[w2,w6,w248,w197,w93],[w216,w329,w2,w6,w93],[w331,w193,w2,w39,w93],[w193,w2,w6,w210,w93],[w193,w2,w210,w93],[w204,w193,w2,w6,w93],[w204,w193,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_48 : LevelN true s32_T 4 s32_d_4_48 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 21 [18117870650943237901,13893833597964324147,26782938187997435]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_49 : List (List Nat) := [[w193,w2,w6,w205,w93],[w216,w332,w2,w6,w93],[w333,w183,w6,w27,w93],[w332,w183,w2,w6,w93],[w334,w183,w2,w6,w93],[w183,w2,w6,w27,w173],[w335,w183,w2,w6,w27],[w183,w2,w6,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_49 : LevelN true s32_T 4 s32_d_4_49 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 15 [11214237648244655295,5737482545674910223,39915]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_50 : List (List Nat) := [[w181,w218,w2,w6,w93],[w204,w181,w2,w6,w93],[w181,w2,w6,w205,w93],[w181,w2,w205,w93],[w2,w6,w240,w93,w188],[w165,w2,w6,w93,w188],[w274,w2,w6,w240,w93],[w336,w2,w6,w240,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_50 : LevelN true s32_T 4 s32_d_4_50 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 10 [11221656470982445679,1663]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_51 : List (List Nat) := [[w214,w2,w283,w7,w93],[w274,w214,w2,w6,w93],[w204,w2,w6,w219,w93],[w165,w6,w7,w337,w93],[w165,w2,w6,w275,w93],[w165,w2,w6,w338,w93],[w165,w2,w6,w7,w187],[w242,w165,w2,w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_51 : LevelN true s32_T 4 s32_d_4_51 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 18 [16094453774646574191,17996314412176750368,9345787641617]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_52 : List (List Nat) := [[w214,w2,w6,w275,w93],[w213,w2,w6,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4_52 : LevelN true s32_T 4 s32_d_4_52 := levelStep_fast (nl := 140) (nx := s32_x_3) (decHints s32_P 4 [6180008075587935]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_4 : List (List Nat) := (((((s32_d_4_0 ++ (s32_d_4_1 ++ s32_d_4_2)) ++ (s32_d_4_3 ++ (s32_d_4_4 ++ s32_d_4_5))) ++ ((s32_d_4_6 ++ (s32_d_4_7 ++ s32_d_4_8)) ++ ((s32_d_4_9 ++ s32_d_4_10) ++ (s32_d_4_11 ++ s32_d_4_12)))) ++ (((s32_d_4_13 ++ (s32_d_4_14 ++ s32_d_4_15)) ++ (s32_d_4_16 ++ (s32_d_4_17 ++ s32_d_4_18))) ++ ((s32_d_4_19 ++ (s32_d_4_20 ++ s32_d_4_21)) ++ ((s32_d_4_22 ++ s32_d_4_23) ++ (s32_d_4_24 ++ s32_d_4_25))))) ++ ((((s32_d_4_26 ++ (s32_d_4_27 ++ s32_d_4_28)) ++ (s32_d_4_29 ++ (s32_d_4_30 ++ s32_d_4_31))) ++ ((s32_d_4_32 ++ (s32_d_4_33 ++ s32_d_4_34)) ++ ((s32_d_4_35 ++ s32_d_4_36) ++ (s32_d_4_37 ++ s32_d_4_38)))) ++ (((s32_d_4_39 ++ (s32_d_4_40 ++ s32_d_4_41)) ++ ((s32_d_4_42 ++ s32_d_4_43) ++ (s32_d_4_44 ++ s32_d_4_45))) ++ ((s32_d_4_46 ++ (s32_d_4_47 ++ s32_d_4_48)) ++ ((s32_d_4_49 ++ s32_d_4_50) ++ (s32_d_4_51 ++ s32_d_4_52))))))
set_option maxRecDepth 16384 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_4_0 (LevelN_append s32_l_4_1 s32_l_4_2)) (LevelN_append s32_l_4_3 (LevelN_append s32_l_4_4 s32_l_4_5))) (LevelN_append (LevelN_append s32_l_4_6 (LevelN_append s32_l_4_7 s32_l_4_8)) (LevelN_append (LevelN_append s32_l_4_9 s32_l_4_10) (LevelN_append s32_l_4_11 s32_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s32_l_4_13 (LevelN_append s32_l_4_14 s32_l_4_15)) (LevelN_append s32_l_4_16 (LevelN_append s32_l_4_17 s32_l_4_18))) (LevelN_append (LevelN_append s32_l_4_19 (LevelN_append s32_l_4_20 s32_l_4_21)) (LevelN_append (LevelN_append s32_l_4_22 s32_l_4_23) (LevelN_append s32_l_4_24 s32_l_4_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_4_26 (LevelN_append s32_l_4_27 s32_l_4_28)) (LevelN_append s32_l_4_29 (LevelN_append s32_l_4_30 s32_l_4_31))) (LevelN_append (LevelN_append s32_l_4_32 (LevelN_append s32_l_4_33 s32_l_4_34)) (LevelN_append (LevelN_append s32_l_4_35 s32_l_4_36) (LevelN_append s32_l_4_37 s32_l_4_38)))) (LevelN_append (LevelN_append (LevelN_append s32_l_4_39 (LevelN_append s32_l_4_40 s32_l_4_41)) (LevelN_append (LevelN_append s32_l_4_42 s32_l_4_43) (LevelN_append s32_l_4_44 s32_l_4_45))) (LevelN_append (LevelN_append s32_l_4_46 (LevelN_append s32_l_4_47 s32_l_4_48)) (LevelN_append (LevelN_append s32_l_4_49 s32_l_4_50) (LevelN_append s32_l_4_51 s32_l_4_52))))))
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 418 = s32_d_4.length := by decide +kernel
def s32_d_5_0 : List (List Nat) := [[w10,w2,w6,w27,w93,w187],[w164,w2,w6,w7,w93,w187],[w260,w2,w6,w7,w27,w187],[w177,w2,w6,w7,w27,w187],[w2,w6,w27,w93,w187,w188],[w2,w6,w27,w187,w188],[w2,w6,w27,w93,w187,w191],[w2,w6,w7,w197,w93,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 73 [3107345139650131743,17374734478785978252,14048083977168467649,12822049339645837356,15129581201602428447,17560580585695661359,1025462139492445378,8120772071538216735,852014910371186767,3938480]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w2,w6,w7,w197,w187],[w2,w6,w7,w261,w93,w187],[w10,w2,w6,w27,w187],[w164,w2,w6,w7,w187],[w169,w2,w6,w7,w27,w187],[w190,w2,w6,w7,w27,w187],[w2,w6,w27,w187,w191],[w2,w6,w7,w261,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 102 [2168851634101095185,17433781652700573983,7059686035454734347,3216975046088195631,1237562979901190108,1616530518306656543,2039895678706893505,17370929902742423793,5697600406553501682,7057333220826919868,3198104140732316460,10309297338934430475,1228173114175594006]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_2 : List (List Nat) := [[w10,w335,w2,w6,w27],[w192,w2,w7,w27,w93],[w8,w2,w9,w27,w93,w188],[w8,w2,w9,w7,w197,w93],[w8,w2,w194,w27,w93],[w8,w2,w6,w27,w93,w166],[w10,w8,w164,w6,w93],[w10,w8,w260,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_2 : LevelN true s32_T 5 s32_d_5_2 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 86 [9883249831232342920,1346454994717053481,10921078406100873647,17454529533293165004,18354545558263226186,3006556323122855814,12772098158967954203,9363701785520020265,12695381934162979407,11219021711732830390]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_3 : List (List Nat) := [[w10,w8,w2,w6,w197,w93],[w8,w2,w176,w7,w93],[w179,w8,w2,w6,w7,w93],[w177,w8,w164,w6,w7,w93],[w8,w164,w2,w6,w93,w188],[w8,w2,w290,w7,w27,w93],[w8,w2,w180,w7,w27,w93],[w199,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_3 : LevelN true s32_T 5 s32_d_5_3 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 77 [5904239974006059147,1224980666689624923,4593937848046188367,18136062027672587762,12953466301636081089,10358557453874958153,17455854231443407288,1512680957378665460,8122025580644270111,64896702331503]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_4 : List (List Nat) := [[w8,w193,w2,w6,w27,w93],[w8,w2,w6,w197,w93,w188],[w2,w6,w7,w195,w93],[w204,w8,w2,w6,w7,w93],[w177,w25,w9,w7,w27,w93],[w25,w2,w9,w27,w93,w188],[w25,w2,w9,w7,w197,w93],[w2,w6,w9,w27,w93,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_4 : LevelN true s32_T 5 s32_d_5_4 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 58 [17392827754061960432,15926399940282838996,1497659283893983087,1270222280036382305,6435432834065714282,3410335629333231503,12173432759921989363]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_5 : List (List Nat) := [[w177,w10,w6,w9,w27,w93],[w202,w10,w2,w6,w27,w93],[w10,w2,w6,w9,w197,w93],[w179,w2,w6,w9,w7,w93],[w177,w164,w6,w9,w7,w93],[w202,w164,w2,w6,w7,w93],[w164,w2,w6,w9,w93,w188],[w339,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_5 : LevelN true s32_T 5 s32_d_5_5 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 40 [17982596282542390895,13794248786672521081,4805761949533712722,1725918829378560507,1778844287]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_6 : List (List Nat) := [[w6,w9,w27,w93,w185,w188],[w6,w9,w7,w197,w93,w185],[w2,w6,w201,w7,w27,w93],[w177,w6,w201,w7,w27,w93],[w6,w201,w9,w7,w27,w93],[w245,w177,w6,w9,w27,w93],[w177,w6,w9,w7,w280,w93],[w177,w6,w9,w1,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_6 : LevelN true s32_T 5 s32_d_5_6 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 29 [14903913374415188915,17566565667089368049,17926845701731671875,1078507279336]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_7 : List (List Nat) := [[w177,w33,w6,w9,w7,w93],[w177,w21,w6,w9,w27,w93],[w177,w6,w67,w9,w7,w93],[w177,w6,w9,w27,w93,w188],[w177,w6,w9,w7,w197,w93],[w92,w2,w9,w1,w27,w93],[w202,w2,w6,w1,w27,w93],[w2,w6,w9,w1,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_7 : LevelN true s32_T 5 s32_d_5_7 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 31 [13780928890419482865,12867543587712401118,862703486502762746,174824688907615]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_8 : List (List Nat) := [[w202,w33,w2,w6,w7,w93],[w33,w2,w6,w9,w93,w188],[w169,w6,w9,w7,w27,w93],[w202,w2,w6,w7,w27,w94],[w292,w6,w9,w7,w27,w93],[w202,w92,w2,w6,w7,w27],[w2,w6,w9,w27,w93,w269],[w21,w2,w6,w268,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_8 : LevelN true s32_T 5 s32_d_5_8 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 27 [15062481484301485595,17545983524018385783,1135069279813053255]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_9 : List (List Nat) := [[w202,w21,w2,w6,w27,w93],[w21,w2,w6,w9,w197,w93],[w270,w2,w6,w9,w7,w93],[w202,w2,w6,w67,w7,w93],[w2,w6,w67,w9,w93,w188],[w2,w6,w27,w93,w323,w188],[w2,w6,w7,w197,w93,w323],[w340,w202,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_9 : LevelN true s32_T 5 s32_d_5_9 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 38 [18156736385463155824,5811066230348153840,5277972659013011775,9183596701330440607,4036]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_10 : List (List Nat) := [[w202,w2,w6,w7,w341,w93],[w202,w2,w6,w27,w93,w188],[w202,w2,w6,w7,w197,w93],[w193,w2,w6,w9,w27,w93],[w181,w2,w6,w9,w27,w93],[w2,w6,w207,w9,w27,w93],[w2,w6,w207,w27,w93],[w2,w6,w9,w197,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_10 : LevelN true s32_T 5 s32_d_5_10 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 46 [9294779317127258155,265735444932267343,13774241892807602347,17707895284605859317,6625023163413278602,3098704322747692639]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_11 : List (List Nat) := [[w204,w2,w6,w9,w7,w93],[w204,w6,w9,w7,w93],[w2,w6,w9,w7,w205,w93],[w2,w9,w7,w205,w93],[w206,w2,w6,w9,w7,w93],[w206,w2,w6,w7,w93],[w25,w2,w194,w27,w93],[w25,w2,w6,w27,w93,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_11 : LevelN true s32_T 5 s32_d_5_11 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 98 [13326649648769061423,14200376761064926980,13962671033863314673,4175137873249802993,17423103559886501807,9161163520840314848,7696581261141173239,6340522827197063926,7387014677901987343,17794490290412407932,13784762664792223,9197461094519594786,5330431417722932728,8104793732987]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_12 : List (List Nat) := [[w22,w277,w2,w6,w27,w93],[w190,w22,w2,w6,w27,w93],[w177,w22,w25,w6,w27,w93],[w22,w25,w2,w6,w197,w93],[w25,w2,w176,w7,w93],[w25,w2,w6,w217,w7,w93],[w190,w278,w2,w6,w7,w93],[w177,w278,w25,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_12 : LevelN true s32_T 5 s32_d_5_12 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 68 [5834368304937431163,6483564540105191676,12101301908888325115,4548637832970575791,9654661117006646779,17654780002214826207,17328558000065343893,18041354072411955123,195364]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_13 : List (List Nat) := [[w278,w25,w2,w6,w93,w188],[w25,w292,w6,w7,w27,w93],[w25,w2,w290,w7,w27,w93],[w2,w6,w27,w93,w342,w188],[w2,w6,w7,w197,w93,w342],[w25,w169,w6,w7,w27,w93],[w25,w2,w180,w7,w27,w93],[w190,w169,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_13 : LevelN true s32_T 5 s32_d_5_13 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 28 [8318179232572634036,626597414159118861,35310064157316940]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_14 : List (List Nat) := [[w190,w2,w180,w7,w27,w93],[w343,w190,w2,w6,w27,w93],[w190,w2,w6,w7,w344,w93],[w190,w10,w2,w6,w27,w93],[w190,w164,w2,w6,w7,w93],[w190,w2,w6,w1,w27,w93],[w190,w33,w2,w6,w7,w93],[w190,w2,w6,w27,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_14 : LevelN true s32_T 5 s32_d_5_14 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 39 [9028025378118521079,5244171325119907087,14043344311146930928,123421365125239]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_15 : List (List Nat) := [[w190,w2,w6,w7,w197,w93],[w25,w29,w260,w7,w27,w93],[w25,w29,w2,w27,w93,w188],[w25,w29,w2,w7,w197,w93],[w25,w2,w6,w27,w93,w166],[w177,w10,w25,w6,w27,w93],[w10,w25,w2,w6,w197,w93],[w25,w179,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_15 : LevelN true s32_T 5 s32_d_5_15 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 36 [17811484687607132299,6879167271027031850,10018475049685137404,8911638319502719103,252852211503291]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_16 : List (List Nat) := [[w177,w25,w164,w6,w7,w93],[w25,w164,w2,w6,w93,w188],[w25,w6,w27,w93,w185,w188],[w25,w6,w7,w197,w93,w185],[w177,w25,w180,w7,w27,w93],[w177,w25,w279,w7,w27,w93],[w245,w177,w25,w6,w27,w93],[w177,w25,w6,w7,w280,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_16 : LevelN true s32_T 5 s32_d_5_16 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 35 [4666840799828187057,8932313604999284783,9155940136034301877,4037187645114130941,23935]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_17 : List (List Nat) := [[w177,w25,w6,w1,w27,w93],[w177,w25,w33,w6,w7,w93],[w177,w25,w6,w27,w93,w188],[w177,w25,w6,w7,w197,w93],[w25,w2,w6,w1,w197,w93],[w25,w33,w2,w6,w93,w188],[w216,w25,w2,w6,w27,w93],[w216,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_17 : LevelN true s32_T 5 s32_d_5_17 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 48 [4268023699438504721,16712867792719028723,13764038498803957515,139699042333489139,9437144169747370607,17397275592926558367,565145]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_18 : List (List Nat) := [[w25,w193,w2,w6,w27,w93],[w25,w181,w2,w6,w27,w93],[w25,w2,w6,w197,w93,w188],[w214,w25,w2,w6,w7,w93],[w214,w2,w6,w7,w93],[w204,w25,w2,w6,w7,w93],[w204,w25,w6,w7,w93],[w25,w2,w6,w7,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_18 : LevelN true s32_T 5 s32_d_5_18 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 70 [1510728942048248143,11095355813827422976,2519147629187386608,8970036615609579791,17578164706061711631,18059312453519800591,2663104042631580816,18321170861248638079,17460205427429072676,2662981037281203706,118699038391823]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_19 : List (List Nat) := [[w10,w2,w6,w27,w93,w220],[w164,w2,w6,w7,w93,w220],[w2,w6,w27,w93,w220,w188],[w2,w6,w27,w93,w220,w345],[w2,w6,w7,w197,w93,w220],[w2,w6,w7,w346,w93,w220],[w29,w2,w6,w27,w93,w166],[w10,w29,w164,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_19 : LevelN true s32_T 5 s32_d_5_19 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 56 [10516276623336034783,1521650491636965184,12713872581304795202,15816731909622378520,2160800184961146360,2159707094160367445,2400945933862997301,503014021330]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_20 : List (List Nat) := [[w10,w29,w260,w6,w27,w93],[w10,w29,w2,w6,w197,w93],[w29,w179,w2,w6,w7,w93],[w177,w29,w164,w6,w7,w93],[w29,w164,w2,w6,w93,w188],[w2,w222,w6,w27,w93],[w29,w193,w2,w6,w27,w93],[w29,w2,w6,w197,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_20 : LevelN true s32_T 5 s32_d_5_20 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 55 [18131366647897907147,17856646114420155677,16126073402329597392,14473649262779234129,14203773550049841073,4306881535427695071,17560581079773077248,16101195960914011421,916992582103359313]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_21 : List (List Nat) := [[w2,w6,w7,w221,w93],[w204,w29,w2,w6,w7,w93],[w29,w2,w7,w205,w93],[w164,w2,w6,w194,w93],[w260,w2,w6,w194,w27,w93],[w177,w2,w6,w194,w27,w93],[w33,w2,w6,w194,w93],[w2,w6,w194,w27,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_21 : LevelN true s32_T 5 s32_d_5_21 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 90 [17753495843377187601,14600880350290449949,2067681030707147770,4550357423684801821,3102058545470119423,1004779777277423618,14916016652467575702,3100835954579348986,2160108252174922671,4734010187460911190,3126025520932441856,47282687639055]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_22 : List (List Nat) := [[w92,w2,w6,w194,w27,w93],[w2,w6,w347,w194,w27,w93],[w2,w6,w194,w27,w93,w286],[w2,w6,w27,w93,w286],[w224,w2,w6,w194,w27,w93],[w224,w2,w6,w27,w93],[w348,w2,w6,w194,w27,w93],[w2,w6,w194,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_22 : LevelN true s32_T 5 s32_d_5_22 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 69 [3106530886660325595,14928041203369177643,18284440624563977658,18284280085187977148,197703044792264477,8205324326892626399,12877869273584115187,16129112087126744562,13294427078708606065,7430358866407131320,8205537569689509360,216836]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_23 : List (List Nat) := [[w164,w2,w6,w93,w166],[w260,w2,w6,w27,w166],[w177,w2,w6,w27,w93,w166],[w177,w2,w6,w27,w166],[w33,w2,w6,w93,w166],[w2,w6,w27,w93,w166,w94],[w2,w6,w27,w166,w94],[w234,w2,w6,w27,w93,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_23 : LevelN true s32_T 5 s32_d_5_23 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 134 [15632094559871295296,16109322576041210175,14955172191354862193,10192172932059831802,16133288524879954011,8071694664524858449,2159115718428149896,17428939482664939511,4946955653743402802,17312542712747914372,9358204812228835357,9620215752284036996,17834781192203664335,13439268607481120797,2158556219165225988,17739635080537694136,17878716033876617245,5411389382293754335,5405445774876679664,1286287828840667]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_24 : List (List Nat) := [[w92,w2,w6,w27,w166],[w2,w235,w6,w27,w93,w166],[w2,w6,w27,w93,w166,w286],[w237,w2,w6,w27,w93,w166],[w203,w2,w6,w27,w93,w166],[w203,w2,w6,w27,w93],[w2,w6,w197,w93,w166],[w2,w6,w197,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_24 : LevelN true s32_T 5 s32_d_5_24 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 116 [409833839835815416,17910551770719194616,13118421729494415600,9358457387406557663,15819208115257072888,11033253657838653248,656946038343111135,2160480835786898895,15842802260929208265,18261815113029620191,16075332772815656221,2159900292825346416,2157249570383454009,13309753670060694521,16116164207602966008,6561342098064651409,18054815388743447792,117620385336385463,740929109167851,18055458092391764447,14210349341]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_25 : List (List Nat) := [[w2,w6,w232,w93,w166],[w10,w2,w6,w176,w93],[w10,w179,w2,w6,w93],[w10,w164,w6,w93,w185],[w177,w10,w164,w2,w6,w93],[w177,w10,w164,w6,w93],[w10,w164,w2,w6,w93,w94],[w10,w2,w6,w290,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_25 : LevelN true s32_T 5 s32_d_5_25 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 137 [261735754367891520,14492012481351881183,2317946447422927328,16112786691879464960,17295126448734585456,3967090733427612189,1034420563839574495,211675464444386460,6591613945763025375,3155818833021280735,188063226917139896,13269752810464086468,4968071114269508673,9976000458092011999,2158834480856047096,9952380827139231671,194404779531312624,4401683853791]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_26 : List (List Nat) := [[w10,w2,w6,w197,w93,w185],[w10,w2,w6,w180,w27,w93],[w177,w10,w2,w6,w280,w93],[w177,w10,w33,w2,w6,w93],[w177,w10,w2,w6,w197,w93],[w10,w82,w2,w6,w93],[w10,w2,w6,w349,w93],[w10,w33,w2,w6,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_26 : LevelN true s32_T 5 s32_d_5_26 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 69 [16125988455336115691,409970362009276273,5731683850433614580,159611637780127220,2717276532296090079,409927643913980034,14564066956209511259,6349494956967549852,3288155064152034255]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_27 : List (List Nat) := [[w2,w6,w350,w27,w93],[w10,w6,w351,w27,w93],[w10,w352,w6,w27,w93],[w2,w6,w27,w93,w94,w286],[w10,w169,w2,w6,w27,w93],[w10,w169,w6,w27,w93,w94],[w10,w169,w6,w27,w93],[w10,w225,w6,w27,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_27 : LevelN true s32_T 5 s32_d_5_27 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 94 [12684556094773704583,9842784664106407349,2920752632878708146,17734610878845377417,14977839992397750091,2158002725166450444,11664261590897822890,10122052032707819486,2159431883587286999,1953990319854968696,15707889056839839628,14492572734585954188,56090107384]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_28 : List (List Nat) := [[w10,w225,w6,w27,w93],[w10,w2,w6,w197,w93,w94],[w10,w2,w6,w227,w93,w94],[w296,w2,w6,w27,w93],[w234,w10,w2,w6,w197,w93],[w353,w2,w6,w27,w93],[w10,w292,w2,w6,w27,w93],[w204,w10,w2,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_28 : LevelN true s32_T 5 s32_d_5_28 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 80 [2963236742148072155,18050954870029147934,2160554306684186860,2157419793108557609,2202861365835035707,13764603408855445983,10043273302728318456,13094454500125576591,18163950765864709,16086958318957277663,117621326330463601,6278109706480]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_29 : List (List Nat) := [[w10,w2,w6,w205,w93],[w6,w176,w7,w93,w185],[w177,w2,w6,w176,w7,w93],[w177,w6,w176,w7,w93],[w2,w6,w176,w1,w93],[w2,w176,w1,w93],[w2,w6,w176,w7,w93,w94],[w2,w176,w7,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_29 : LevelN true s32_T 5 s32_d_5_29 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 166 [33528466538169520,11664052683610239455,16108001442392109058,13483211446751721905,12817223801164946176,2464554342782263004,4544725961602703957,4593935691336774331,18424752898976980044,3178962726477040669,16082653255498325788,3682849777247175873,17438572936168588117,1639836999873481757,2914074428912196620,17441348475565310251,170043869971335965,908634179063712798,17780738135255020000,2161181548632936928,13555257899757810266,6225493987259923263,76808517678326003]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_30 : List (List Nat) := [[w234,w2,w176,w7,w93],[w2,w6,w176,w7,w93,w297],[w298,w2,w6,w176,w7,w93],[w2,w6,w176,w93,w188],[w2,w6,w294,w7,w93],[w177,w179,w2,w6,w7],[w179,w2,w6,w1,w93],[w179,w2,w6,w7,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_30 : LevelN true s32_T 5 s32_d_5_30 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 125 [3615844116514025761,17681505473296282963,13285376994257640477,17428986633197138753,17848821039121169437,15122839431165220621,1004814949024206320,16092859904826893975,15122817553642288081,8133374451235311620,12037547660777496058,2157701090752344287,13865771744469474317,2157430226884097477,2158601934276156541,15122957935110578061,6176420771991118841,201270500335088]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_31 : List (List Nat) := [[w179,w2,w6,w188],[w177,w164,w6,w7,w185],[w164,w6,w1,w93,w185],[w164,w6,w7,w185,w94],[w308,w164,w6,w93,w185],[w164,w2,w6,w180,w7,w93],[w245,w177,w164,w2,w6,w93],[w177,w164,w2,w6,w1,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_31 : LevelN true s32_T 5 s32_d_5_31 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 110 [2161269427856673253,14780240997205799093,2536165256644010580,6639092130172904514,17447156896497843036,17519903991594627668,16079173597564955933,6593908155835793361,2158960522748373083,14968909908884267837,13677959065608663551,12816967527273979649,13424907578580479]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_32 : List (List Nat) := [[w253,w177,w164,w6,w7,w93],[w177,w164,w6,w180,w7,w93],[w190,w177,w164,w6,w7,w93],[w177,w164,w279,w6,w7,w93],[w245,w177,w164,w6,w93],[w177,w164,w6,w1,w93],[w16,w164,w2,w6,w93],[w164,w2,w6,w1,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_32 : LevelN true s32_T 5 s32_d_5_32 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 107 [17501515079251983156,4891436212549323805,2657650773436151035,6781845864837136863,10354979379159741212,18046450990340104671,16081824260513986609,13275518756280202721,17709309438931089541,18126458496401489437,6637730539337635570,18105698639259958267,292626352289021964,15122806107050811613,16099275692656501286,289372952911087569]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_33 : List (List Nat) := [[w299,w164,w2,w6,w93],[w252,w2,w6,w7,w93,w94],[w252,w2,w6,w7,w93],[w164,w169,w2,w6,w7,w93],[w164,w2,w6,w93,w94,w243],[w354,w2,w6,w7,w93],[w164,w193,w2,w6,w93],[w181,w164,w2,w6,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_33 : LevelN true s32_T 5 s32_d_5_33 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 108 [296039236380853263,3027914378468608,16097361246101965916,17679633570590490321,11664271316723162653,18042331669731341113,11664063592321235997,18222090804881497082,2442827057191583005,13793125637593895730,16069051406854594058,16072163738337345249,2242213111128063969,295830471608299999,2157803793251688363,2006477]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_34 : List (List Nat) := [[w2,w6,w290,w1,w27,w93],[w2,w6,w290,w355,w27,w93],[w257,w2,w6,w7,w27],[w16,w260,w2,w6,w27,w93],[w177,w2,w6,w27,w185,w188],[w177,w2,w6,w7,w197,w185],[w245,w177,w2,w6,w27,w185],[w177,w2,w6,w7,w280,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_34 : LevelN true s32_T 5 s32_d_5_34 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 42 [16139782919643230221,2467815225498137841,15926683072507092515,5665346822938244930,370672787204]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_35 : List (List Nat) := [[w299,w2,w6,w27,w93,w185],[w2,w6,w1,w197,w93,w185],[w169,w6,w7,w27,w93,w185],[w306,w2,w7,w27,w93,w94],[w2,w6,w27,w185,w94,w188],[w2,w6,w7,w197,w185,w94],[w169,w6,w7,w27,w185,w94],[w2,w6,w27,w185,w94,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_35 : LevelN true s32_T 5 s32_d_5_35 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 38 [17428662328638370271,5692754377481936137,17428704573302890293,12778034601115120571,2161677105612321566,41575545181256687]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_36 : List (List Nat) := [[w2,w6,w7,w227,w185,w94],[w306,w2,w6,w27,w93,w188],[w306,w2,w6,w7,w197,w93],[w193,w2,w6,w27,w93,w185],[w193,w6,w27,w93,w185],[w181,w2,w6,w27,w93,w185],[w308,w2,w6,w197,w93,w185],[w204,w2,w6,w7,w93,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_36 : LevelN true s32_T 5 s32_d_5_36 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 58 [5503551622732663571,11487393730927784415,13616052943553496766,17428856252916502123,13577152340476099531,18001172345262571167,6596625199138852637,4695914578655]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_37 : List (List Nat) := [[w2,w6,w7,w205,w93,w185],[w307,w2,w6,w7,w93,w185],[w177,w326,w6,w7,w27,w93],[w253,w2,w180,w7,w27,w93],[w245,w253,w2,w6,w27,w93],[w253,w2,w6,w7,w280,w93],[w245,w2,w6,w180,w27,w93],[w2,w6,w180,w7,w280,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_37 : LevelN true s32_T 5 s32_d_5_37 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 44 [13831081212727129663,206959262642013364,5629307068186833266,3323082713146076656,8205289488362982464,11549202927829512271,6]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_38 : List (List Nat) := [[w177,w2,w180,w1,w27,w93],[w2,w6,w180,w1,w27,w93],[w2,w180,w1,w27,w93],[w33,w2,w6,w180,w7,w93],[w2,w180,w7,w27,w93,w94],[w234,w2,w180,w7,w27,w93],[w356,w2,w6,w180,w27,w93],[w310,w2,w6,w180,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_38 : LevelN true s32_T 5 s32_d_5_38 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 47 [6930467827333737969,544986097084407282,13898635463926931204,3312335201517421095,14772615744226398128,1031595913638704807,14628500448053497799,7]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_39 : List (List Nat) := [[w2,w6,w180,w27,w93,w188],[w2,w6,w180,w7,w197,w93],[w177,w169,w6,w7,w27,w93],[w190,w2,w279,w7,w27,w93],[w245,w190,w2,w6,w27,w93],[w190,w2,w6,w7,w280,w93],[w245,w2,w279,w6,w27,w93],[w2,w279,w6,w7,w280,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_39 : LevelN true s32_T 5 s32_d_5_39 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 42 [3313808057643844879,206945506280115168,15273682029412355572,1006488272220182063,9164902078110693476,5312772237050893]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_40 : List (List Nat) := [[w177,w2,w279,w1,w27,w93],[w177,w193,w2,w6,w27,w93],[w177,w193,w6,w27,w93],[w177,w2,w6,w254,w27,w93],[w245,w177,w2,w6,w280,w93],[w245,w177,w357,w2,w6,w27],[w245,w177,w33,w2,w6,w93],[w245,w177,w2,w6,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_40 : LevelN true s32_T 5 s32_d_5_40 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 62 [18375494716295678844,9286347941520829981,18140640994326800880,16121938822855355369,13871332850983104640,5566255822801957115,5179666933173127111,2390837130782700732,9358405601460412348,3312133142780915185,25721073050967889]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_41 : List (List Nat) := [[w177,w2,w6,w1,w280,w93],[w177,w2,w6,w7,w267,w93],[w177,w257,w2,w6,w7,w27],[w246,w177,w2,w6,w27,w93],[w177,w16,w2,w6,w27,w93],[w177,w33,w2,w6,w1,w93],[w177,w299,w2,w6,w27,w93],[w177,w2,w6,w1,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_41 : LevelN true s32_T 5 s32_d_5_41 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 56 [509715930502529759,10443868286741247428,10461290269401216160,1359809972115018463,15927965442100092746,3310158431133307615,16275922389212924832,863284516199723025,11614203296478146032,6653769430008520460]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_42 : List (List Nat) := [[w177,w312,w2,w6,w7,w93],[w177,w82,w2,w6,w7,w93],[w177,w225,w6,w7,w27,w93],[w177,w325,w6,w7,w27,w93],[w177,w181,w2,w6,w27,w93],[w177,w2,w6,w7,w314,w93],[w177,w2,w6,w7,w205,w93],[w2,w358,w6,w7,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_42 : LevelN true s32_T 5 s32_d_5_42 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 34 [15949027570408230390,771368125361098992,16094283068362840607,17815986128764476930,229677]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_43 : List (List Nat) := [[w357,w2,w6,w27,w94,w243],[w2,w6,w27,w93,w178],[w16,w2,w6,w197,w93],[w169,w2,w6,w1,w27,w93],[w2,w6,w1,w197,w93,w94],[w2,w6,w1,w227,w93,w94],[w292,w2,w6,w1,w27,w93],[w247,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_43 : LevelN true s32_T 5 s32_d_5_43 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 78 [11393537096998982367,3170728948643520300,2174342715522988441,13308137657793909471,3310161170034192392,15078274767507164145,13241791270726860983,17848522546148869120,17343555694097269293,16109127323803958813,252446848306485778]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_44 : List (List Nat) := [[w299,w2,w6,w197,w93],[w204,w2,w6,w1,w93],[w2,w6,w1,w205,w93],[w82,w2,w6,w93,w188],[w295,w2,w6,w7,w93],[w295,w6,w7,w93],[w33,w169,w2,w6,w7,w93],[w33,w2,w6,w93,w94,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_44 : LevelN true s32_T 5 s32_d_5_44 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 121 [17308732740021182219,14551657208903368756,16068901677398950069,3521537981458936610,13902944045284848052,12788800323456091589,13835141514904395520,298097327737603525,2512792241690722736,16103512536897531910,1004832021998859392,11664317846803758920,1233525326745567163,13813807655739842901,6044145558606720511,269549532197668478,67870011]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_45 : List (List Nat) := [[w33,w193,w2,w6,w93],[w33,w181,w2,w6,w93],[w359,w6,w351,w27,w93],[w360,w352,w6,w27,w93],[w169,w6,w7,w27,w93,w323],[w169,w2,w6,w27,w93,w243],[w169,w2,w6,w7,w227,w93],[w169,w2,w6,w361,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_45 : LevelN true s32_T 5 s32_d_5_45 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 77 [481993109577805296,4733687425689192207,1083872427964939452,11331531699317053170,2921017050720344379,9883299573161220955,4322338384428096347,801062005267488015,35292123162813151]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_46 : List (List Nat) := [[w229,w169,w2,w6,w7,w93],[w169,w2,w6,w27,w93,w188],[w169,w2,w6,w7,w197,w93],[w2,w6,w27,w93,w323,w243],[w2,w6,w7,w227,w93,w323],[w190,w225,w6,w7,w27,w93],[w190,w2,w6,w27,w93,w243],[w190,w2,w6,w7,w227,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_46 : LevelN true s32_T 5 s32_d_5_46 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 40 [11321484464016731642,199286146974480576,16130188782160870909,5405656284159409954,18181305610491786432,15050835619952]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_47 : List (List Nat) := [[w225,w2,w6,w27,w93,w243],[w225,w2,w6,w7,w227,w93],[w225,w2,w6,w27,w93,w188],[w225,w2,w6,w7,w197,w93],[w193,w2,w6,w27,w93,w94],[w181,w2,w6,w27,w93,w94],[w181,w2,w27,w93,w94],[w262,w2,w6,w27,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_47 : LevelN true s32_T 5 s32_d_5_47 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 60 [16097189638585237756,10517787511318508465,3665731213757839536,5434450508816626866,12322890616148123504,16703840602611613,1125283209492357021,10643049909518672114,13110034452646328139,2240]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_48 : List (List Nat) := [[w2,w6,w197,w93,w94,w243],[w2,w6,w227,w93,w94,w243],[w204,w2,w6,w7,w93,w94],[w263,w2,w6,w7,w93,w94],[w2,w325,w6,w27,w93,w188],[w2,w325,w6,w7,w197,w93],[w326,w2,w6,w27,w93,w188],[w326,w2,w6,w7,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_48 : LevelN true s32_T 5 s32_d_5_48 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 42 [11352179600159650319,16075866898592123900,16090135788597935906,7728336321356102946,7728224654221061616,91456845252784]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_49 : List (List Nat) := [[w234,w193,w2,w6,w27,w93],[w234,w181,w2,w27,w93],[w234,w204,w2,w6,w7,w93],[w362,w292,w2,w6,w27,w93],[w328,w193,w2,w6,w27,w93],[w193,w2,w6,w248,w27,w93],[w2,w6,w248,w27,w93],[w216,w193,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_49 : LevelN true s32_T 5 s32_d_5_49 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 70 [16085657231105077983,13390250462266244960,4840794291541319923,14236405897588191967,13576952909405325327,3310831216553833183,1116635381870955907,3310148883151986160,2512760158932782865,5408140553281854458,17775761540242398987,592624934694]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_50 : List (List Nat) := [[w331,w193,w2,w6,w27,w93],[w329,w193,w2,w6,w93],[w193,w2,w6,w197,w93],[w216,w181,w2,w6,w27,w93],[w181,w2,w251,w6,w27,w93],[w333,w181,w2,w6,w27,w93],[w181,w183,w2,w6,w27,w93],[w183,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_50 : LevelN true s32_T 5 s32_d_5_50 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 93 [16070726672654035725,16128285201105024640,53231717547118130,13577152979394900703,7710331861932638396,16073121528476830528,5680038673444930,2607003984279556943,5740683188842395807,16070236838900186305,1083872308670362434,5893722149352383,5671794307677155359,3395137698639856351,18419611433658605467,17889106626236915705,1]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_51 : List (List Nat) := [[w332,w181,w2,w6,w93],[w181,w2,w6,w197,w93],[w204,w2,w6,w93,w188],[w2,w6,w205,w93,w188],[w272,w204,w2,w6,w7,w93],[w204,w2,w6,w240,w7,w93],[w2,w6,w240,w7,w93],[w214,w204,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_51 : LevelN true s32_T 5 s32_d_5_51 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 122 [17834499755256777392,3310782202168506381,17987268734572232772,628450106045137965,14136219462042010335,16092827049427865344,7345375408904863042,301161677342463183,11310085701416906752,16501544038059360991,6180115100497473537,5710683401267202816,18393509553883623257,7336124031908500509,3312326385889834950,3311641417867885618,1526148248528321748,7143154383119]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_52 : List (List Nat) := [[w204,w2,w283,w6,w7,w93],[w274,w204,w2,w6,w93],[w165,w2,w6,w7,w205,w93],[w165,w2,w6,w7,w93],[w2,w6,w7,w205,w337,w93],[w214,w2,w6,w7,w205,w93],[w226,w2,w6,w7,w205,w93],[w2,w6,w205,w275,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5_52 : LevelN true s32_T 5 s32_d_5_52 := levelStep_fast (nl := 418) (nx := s32_x_4) (decHints s32_P 104 [1027347800965439356,16084339933398893572,117621326330463058,6582896159818440478,916020024712229327,5971662184029049163,5507049970749893876,14290729922404443677,3239641939432365912,17994346036774826911,3471706529640188701,4818724410896159455,14177414555351513294,13335041046314157242,18136522880765440108,5971585286761734122,17332118490389491193,2525939172487497741,184758495]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_5 : List (List Nat) := (((((s32_d_5_0 ++ (s32_d_5_1 ++ s32_d_5_2)) ++ (s32_d_5_3 ++ (s32_d_5_4 ++ s32_d_5_5))) ++ ((s32_d_5_6 ++ (s32_d_5_7 ++ s32_d_5_8)) ++ ((s32_d_5_9 ++ s32_d_5_10) ++ (s32_d_5_11 ++ s32_d_5_12)))) ++ (((s32_d_5_13 ++ (s32_d_5_14 ++ s32_d_5_15)) ++ (s32_d_5_16 ++ (s32_d_5_17 ++ s32_d_5_18))) ++ ((s32_d_5_19 ++ (s32_d_5_20 ++ s32_d_5_21)) ++ ((s32_d_5_22 ++ s32_d_5_23) ++ (s32_d_5_24 ++ s32_d_5_25))))) ++ ((((s32_d_5_26 ++ (s32_d_5_27 ++ s32_d_5_28)) ++ (s32_d_5_29 ++ (s32_d_5_30 ++ s32_d_5_31))) ++ ((s32_d_5_32 ++ (s32_d_5_33 ++ s32_d_5_34)) ++ ((s32_d_5_35 ++ s32_d_5_36) ++ (s32_d_5_37 ++ s32_d_5_38)))) ++ (((s32_d_5_39 ++ (s32_d_5_40 ++ s32_d_5_41)) ++ ((s32_d_5_42 ++ s32_d_5_43) ++ (s32_d_5_44 ++ s32_d_5_45))) ++ ((s32_d_5_46 ++ (s32_d_5_47 ++ s32_d_5_48)) ++ ((s32_d_5_49 ++ s32_d_5_50) ++ (s32_d_5_51 ++ s32_d_5_52))))))
set_option maxRecDepth 16384 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_5_0 (LevelN_append s32_l_5_1 s32_l_5_2)) (LevelN_append s32_l_5_3 (LevelN_append s32_l_5_4 s32_l_5_5))) (LevelN_append (LevelN_append s32_l_5_6 (LevelN_append s32_l_5_7 s32_l_5_8)) (LevelN_append (LevelN_append s32_l_5_9 s32_l_5_10) (LevelN_append s32_l_5_11 s32_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append s32_l_5_13 (LevelN_append s32_l_5_14 s32_l_5_15)) (LevelN_append s32_l_5_16 (LevelN_append s32_l_5_17 s32_l_5_18))) (LevelN_append (LevelN_append s32_l_5_19 (LevelN_append s32_l_5_20 s32_l_5_21)) (LevelN_append (LevelN_append s32_l_5_22 s32_l_5_23) (LevelN_append s32_l_5_24 s32_l_5_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_5_26 (LevelN_append s32_l_5_27 s32_l_5_28)) (LevelN_append s32_l_5_29 (LevelN_append s32_l_5_30 s32_l_5_31))) (LevelN_append (LevelN_append s32_l_5_32 (LevelN_append s32_l_5_33 s32_l_5_34)) (LevelN_append (LevelN_append s32_l_5_35 s32_l_5_36) (LevelN_append s32_l_5_37 s32_l_5_38)))) (LevelN_append (LevelN_append (LevelN_append s32_l_5_39 (LevelN_append s32_l_5_40 s32_l_5_41)) (LevelN_append (LevelN_append s32_l_5_42 s32_l_5_43) (LevelN_append s32_l_5_44 s32_l_5_45))) (LevelN_append (LevelN_append s32_l_5_46 (LevelN_append s32_l_5_47 s32_l_5_48)) (LevelN_append (LevelN_append s32_l_5_49 s32_l_5_50) (LevelN_append s32_l_5_51 s32_l_5_52))))))
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 424 = s32_d_5.length := by decide +kernel
def s32_d_6_0 : List (List Nat) := [[w2,w6,w7,w27,w93,w187],[w2,w6,w7,w27,w187],[w335,w2,w6,w7,w27],[w8,w2,w9,w7,w27,w93],[w10,w8,w2,w6,w27,w93],[w8,w164,w2,w6,w7,w93],[w8,w260,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 240 [17488024368555437073,5435316799144510033,3173843630342015761,3391336718654179086,1903453842807316988,13479007792074200010,2976642198988070672,3173879894655381473,12817559214061056300,12889672759466734384,287688388846262672,2490810096044798482,1083000267684250609,1136306994596067075,1124995219034419443,17807118579906922760,17992612317719206320,3416254724313821706,7860682843950326117,2270360745509126164,15109314876071424287,11180663336312959201,1445504783360139439,12822710672046636172,10321156379929311475,5]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_1 : List (List Nat) := [[w177,w8,w2,w6,w7,w27,w93],[w8,w2,w6,w27,w93,w188],[w8,w2,w6,w7,w197,w93],[w25,w2,w9,w7,w27,w93],[w10,w2,w6,w9,w27,w93],[w164,w2,w6,w9,w7,w93],[w260,w2,w6,w9,w7,w27,w93],[w6,w9,w7,w27,w93,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 243 [14055465141216265020,17533062300616946131,1964607630916467668,13555681993449014196,1097470950094615475,4284876956194786035,17559885821168908399,13231319248607591216,5700737491910262808,2170667887208026590,2119208267969656145,13884948456009701743,2382934660191687619,16505113394053918510,15649774697930685455,1122119979743417042,4612216860076810904,16137796631843085378,12398881104444174960,13182636540660099695,17452574593863770732,14335460506793800453,12909839576954841901,2387226862185228214,1378997445478654701,15158886405355024659,35450158]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_2 : List (List Nat) := [[w177,w2,w6,w9,w7,w27,w93],[w177,w6,w9,w7,w27,w93],[w2,w6,w9,w1,w27,w93],[w33,w2,w6,w9,w7,w93],[w2,w6,w9,w7,w27,w93,w94],[w92,w2,w6,w9,w7,w27,w93],[w21,w2,w6,w9,w27,w93],[w2,w6,w67,w9,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 246 [2018451297146156095,1244028421545587519,15488375200609989167,2025662089759096530,2031628725836171919,1233131916231652124,17443016597088833810,9731701212564890008,8071242694145282347,2413683934756945922,12876091410077972781,2382875488141356130,10453537157953427153,4554088253204070836,12964820856810828438,14029508116261134132,12886984205026665146,1384569571417176770,12876593081216788723,2990664107648008050,14050105067089850146,17508010131177606655,15184661441857773397,2460877184079897110,1005061908120349483,12623764728913600728,14159352]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_3 : List (List Nat) := [[w2,w6,w268,w9,w7,w27,w93],[w2,w6,w7,w27,w93,w323],[w202,w2,w6,w9,w7,w27,w93],[w202,w2,w6,w7,w27,w93],[w2,w6,w9,w27,w93,w188],[w2,w6,w9,w7,w197,w93],[w22,w25,w2,w6,w27,w93],[w278,w25,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_3 : LevelN true s32_T 6 s32_d_6_3 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 275 [13775293186684166593,15790424252851909621,9057723060345221666,7092523445766260699,15182498294450207338,3101290808790926002,12805079318815380514,12295590524989933426,430251182936977343,6860656456664818219,4551894519070583028,14551516385736061872,1368182592389707183,39119177073818783,4053019706501941748,17496487644928072623,8010544508571524965,17652878088211271446,17464724036998114476,14626459208897228022,10055335079829733292,16117370057704625648,10661286225722918161,3110784435448576709,17554799116943850363,18158551983717993516,8643211363097640898,4391623916366930578,7787124698298417375,3081057086129087474,17453612403794173819,17448245825273729943,260104025]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_4 : List (List Nat) := [[w277,w25,w2,w6,w7,w27,w93],[w2,w6,w7,w27,w93,w342],[w190,w25,w2,w6,w7,w27,w93],[w190,w2,w6,w7,w27,w93],[w25,w29,w2,w7,w27,w93],[w10,w25,w2,w6,w27,w93],[w25,w164,w2,w6,w7,w93],[w25,w260,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_4 : LevelN true s32_T 6 s32_d_6_4 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 237 [8893619483071438668,2446073115698721103,17509217906605563682,17491377437360135969,17302953403813601274,14565198004716969907,14392598103863849764,17447592121962828022,17327477485257854101,7357750025573040139,2651845806391239154,17811705691758355186,2959345377956806544,17493653458369192210,8894733285563169207,18216149681225316279,2594111671525559495,2491099222462958020,7784768790480479730,4804252085818735206,13237156766979989531,2447126846572013255,1008101675723006482,2788617634274087705,8893619480697966835,11359]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_5 : List (List Nat) := [[w25,w6,w7,w27,w93,w185],[w177,w25,w2,w6,w7,w27,w93],[w177,w25,w6,w7,w27,w93],[w25,w2,w6,w1,w27,w93],[w25,w33,w2,w6,w7,w93],[w25,w2,w6,w7,w27,w93,w94],[w25,w92,w2,w6,w7,w27,w93],[w25,w2,w6,w27,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_5 : LevelN true s32_T 6 s32_d_6_5 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 262 [3637636603174174418,2238608043760820786,1115528998012041146,14734397403041975329,5693380215881100411,3535662230797280754,17397164503375800305,2662120164914609936,1220773677378436783,356082497118745123,1301840410651718255,4701760691248330619,13335476419503898651,8897978107857456272,8909921894497111057,144595239827216042,8867884999332799296,1175196034235722875,12912465814585190897,7817065959200535757,3608288176831734651,12763618524808377842,17582151886789866419,3976672917604018445,13600884895243879631,10439299903090791155,10439287160844558834,10439198761246566898,33147374786]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_6 : List (List Nat) := [[w25,w2,w6,w7,w197,w93],[w2,w6,w7,w27,w93,w220],[w10,w29,w2,w6,w27,w93],[w29,w164,w2,w6,w7,w93],[w29,w260,w2,w6,w7,w27,w93],[w177,w29,w2,w6,w7,w27,w93],[w29,w2,w6,w27,w93,w188],[w29,w2,w6,w7,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_6 : LevelN true s32_T 6 s32_d_6_6 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 274 [10032065019312665041,7811049947980951691,4564068497546297823,1004819470441903099,7846429396520415033,16112178244848927199,17852003305025041296,1521646102602529037,2655834199456633311,2157571989811859217,17328004483442047285,7666905435501188381,14669061268495276282,15672798634263509451,17870446720366874514,2159707548407108893,3426387824079327877,4742761086927727893,3541269603378331649,1275959015432637387,16080192490114175506,4896556102863363153,13176608985261191823,13263043483050952188,13569872567930570460,12978041175385295347,12948758452942123011,4315888769149108227,16085684818703777595,17562295950662238033,12813226863003122560,7860623630784266264,5899529036569338335,15622839711954965781,2159143393037786614,13231466817577184566,3260]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_7 : List (List Nat) := [[w2,w6,w194,w27,w93],[w2,w6,w27,w93,w166],[w10,w164,w2,w6,w93],[w10,w260,w2,w6,w27,w93],[w10,w2,w6,w27,w93,w185],[w177,w10,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_7 : LevelN true s32_T 6 s32_d_6_7 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 273 [8732360514294760697,12877024845123205423,12462117805473992178,16069606054235414018,3101801021758740321,14770507016084254763,1108413162748469727,5257267428198628815,5678765703365653055,7274001552902786548,17826646209368125919,17313685106007206756,17830278033713944349,2160164178113365789,18262624010258665399,584904391165798173,4720299103754338308,16068873629828439872,43960737507181665,12620073377177174495,5196576212358472224,9358348531459785183,13166000864532826151,2159521043576135158,13369078290938628135,6411920846580563973,13319669161711863759,1109275356239410613,9358274357454646192,5731877433306465524,4970146459248304676,2245547734201286688,2159936682461523972,2158521961995263912,15770144937312649400,12484528411961138682,2159974657898705727,9358370633540213864,2631409148]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_8 : List (List Nat) := [[w10,w357,w2,w6,w27,w93],[w10,w33,w2,w6,w93],[w10,w2,w363,w6,w27,w93],[w10,w2,w6,w27,w93,w94],[w234,w10,w2,w6,w27,w93],[w10,w92,w2,w6,w27,w93],[w10,w2,w6,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_8 : LevelN true s32_T 6 s32_d_6_8 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 283 [9542898773841118319,14175934708248970351,9852611727500249161,1963012765617011586,392340031343288064,16081802039868383070,9856160712020369281,6980299810264879583,6980465107601055631,2159514031239628943,5315403197888301113,13094366103460347912,16135531625733993653,18356932581517031025,2161376991244142877,10511218040457707384,9880320020791762422,10993447079723504095,2157378129815898808,10420161619077120185,2516300158857359,669282335697938729,2157382073113427856,17913500440857710471,16797855100012714269,8013869456309321856,10345295570776608643,13261346473964320959,13094383629340158849,2160004735824881845,17651453148545540087,12684984225134082095,17295438309485977077,16116445682579020317,203469512621457]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_9 : List (List Nat) := [[w2,w6,w176,w7,w93],[w179,w2,w6,w7,w93],[w164,w2,w6,w7,w93,w185],[w164,w6,w7,w93,w185],[w177,w164,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_9 : LevelN true s32_T 6 s32_d_6_9 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 252 [11858223122687859441,16069064532201415346,11664087868018700929,2157271940262927859,10439109742048440410,2157657557800443676,12258223358822495130,13592390353104380383,6172797204701974002,8010485807030575583,17297125207053432314,6190793566847711261,17679931130957918395,16508821797209443101,4819620347639964737,9358437204620054751,2460015694812689220,145242953125859859,3693852375358059085,17802161649679652148,1005467863682190836,4747413258617435097,1005478717054727219,5579290667344060377,4569779168684169898,8871510840828813085,3833585688126497792,503118743977713491,724503439098008031,3776301271649214459,11592136926626160434,816]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_10 : List (List Nat) := [[w177,w164,w6,w7,w93],[w164,w2,w6,w1,w93],[w164,w2,w6,w7,w93,w94],[w234,w164,w2,w6,w7,w93],[w164,w2,w6,w93,w188],[w2,w6,w290,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_10 : LevelN true s32_T 6 s32_d_6_10 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 259 [17992407536659729997,17639225332384901917,17531864499986565645,3761407983623589337,16139569776253162307,3755492606773018289,6493610120981787459,2458861903637029343,2157800494715756289,1946376502936461115,2157752038912548624,2159372526381477916,7160918980250907530,1005360306095780707,3696080849364705050,17348392625033757151,17312738202900044301,1225455878119906333,2387301502497452822,6985394463015256497,15371095186215255485,121603594588861221,16092171060816518640,18266342766105461169,2163911309561943325,17301432022239936995,17355945812395982712,11249414501563598877,12402340657888431373,7683381096845725696,365931779251]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_11 : List (List Nat) := [[w260,w2,w6,w7,w27,w185],[w260,w2,w6,w1,w27,w93],[w177,w2,w6,w7,w27,w93,w185],[w177,w2,w6,w7,w27,w185],[w2,w6,w1,w27,w93,w185],[w33,w2,w6,w7,w93,w185],[w2,w6,w7,w27,w93,w185,w94],[w2,w6,w7,w27,w185,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_11 : LevelN true s32_T 6 s32_d_6_11 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 266 [13555256764356833859,12840724845223111458,1535459652503549622,720227642491359,122824519890569996,1004516639764249522,11592102073730122298,16963753971831861443,13811771068800778255,5747120074711581514,17591695833680630239,2468575283900531929,6265547079397015794,18356305648008570223,15122807113418678870,2157225252487766193,1970030185072127789,1600560468691461455,2466762184657605142,2323887250013757746,17380021110819726544,18357996674072136989,4849027383604275968,16089991799800909233,2869319779912823985,5418711138156890914,11321474084888190450,18944587]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_12 : List (List Nat) := [[w92,w2,w6,w7,w27,w185],[w306,w2,w6,w7,w27,w93],[w2,w6,w27,w93,w185,w188],[w308,w2,w6,w27,w93,w185],[w2,w6,w7,w197,w93,w185],[w2,w6,w7,w364,w93,w185],[w253,w177,w2,w6,w7,w27,w93],[w177,w2,w6,w180,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_12 : LevelN true s32_T 6 s32_d_6_12 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 271 [17447566537869435699,17361995859397653232,8930905444517494543,2810281863719042099,2428779537839565414,1007348222996373374,17703394009043558326,11237381888374158241,15122807159586241459,2158150070163144957,18073472225049293661,5336190807501299456,16082834347350048816,8603281283298047136,68375625798254832,17879897364827797071,16322293555823532829,288799514615946741,7634268955923767076,5828184950461030379,18352962188628115285,1476922761199033885,13312277569985040863,6147691796392249534,14780298028326773215,3616991054012822542,2323956423668740578,15267729729871168848,17343729530553971786,11177361300176789021,9087692034188567007,16082862789858811772,926701976418993]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_13 : List (List Nat) := [[w2,w6,w180,w7,w27,w93],[w190,w177,w2,w6,w7,w27,w93],[w177,w2,w279,w6,w7,w27,w93],[w245,w177,w2,w6,w27,w93],[w177,w2,w6,w7,w280,w93],[w177,w357,w2,w6,w7,w27],[w177,w2,w6,w1,w27,w93],[w177,w33,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_13 : LevelN true s32_T 6 s32_d_6_13 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 271 [16103969786190754735,6866901449601579649,16702691993019358714,17158149301915753968,8964134674728253308,3160149688684772010,14394333301191941617,18041177436564954611,16090340151025159965,17428675246577100529,17518034009339850932,17428706579081977643,13771439152315593801,16084357519041688031,17861803192450843761,4836658325487574813,17298321899265061343,15789049076297854770,10300260096700613407,3598379263350141727,17428805342294302515,16069722268540804598,17513687486637805041,6006537323644436438,206940239312407885,16092819635809759729,1004904406419714818,3761533792338173863,17411743830182666782,3440220128726195741,10426962194366143990,17589728975241874128,17868470600159203373,17676500023331062495,874274836695739165,207074736481849156,1802248427120111095,16428253888957014801,4616174083186635249,17677835813529730258,3619910996114558888,3518104612339]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_14 : List (List Nat) := [[w177,w2,w6,w7,w27,w93,w94],[w177,w234,w2,w6,w7,w27,w93],[w177,w2,w6,w27,w93,w188],[w177,w2,w6,w7,w197,w93],[w2,w6,w365,w7,w27,w93],[w357,w2,w6,w1,w27,w93],[w357,w2,w6,w7,w27,w94],[w16,w2,w6,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_14 : LevelN true s32_T 6 s32_d_6_14 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 273 [14173755930509697503,16086609323923656115,1495955681519155970,16085679806869332447,12890222069326674946,11591988051179412979,537117748068883270,17524393405238477855,12618509160308501005,11592174464786358189,11592042639471390006,17434545703125079110,50511156574733,8023936574880407435,6185727037586492415,17871091830409745621,4333111961460898317,3612483052042877915,4227233493320476467,6265163710161269606,10426396106358985249,17483802785825377200,13546261482755043910,1491637452002488866,3738605754007891505,1005348412340756275,51522499366617271,10426416838730583005,15995411418352357561,16081441533099827165,13333909501327189250,1008191540032303248,138]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_15 : List (List Nat) := [[w33,w2,w6,w1,w93],[w2,w6,w1,w27,w93,w94],[w92,w2,w6,w1,w27,w93],[w299,w2,w6,w27,w93],[w2,w6,w1,w197,w93],[w82,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_15 : LevelN true s32_T 6 s32_d_6_15 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 245 [10389266542171788000,121638983714259424,873134042174587361,13020578265296663073,10429985652422225428,5849595875102212217,1232600930530287361,3960652844496790028,12996333018250129408,1207931793759645953,17343662383504732450,835711697172368182,824359989874339321,11027908151213413840,17347881557697622027,6727534273108057373,3310314001208676363,11093068563925196177,725888084831559425,10042042203965087580,16094739215876554766,40864414267348242,1890563061173521904,18290210249980841985,17455352380131416589,17356096777665880109,10586555269421]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_16 : List (List Nat) := [[w2,w6,w349,w7,w93],[w33,w2,w6,w7,w93,w94],[w33,w2,w6,w93,w188],[w2,w6,w351,w7,w27,w93],[w6,w351,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_16 : LevelN true s32_T 6 s32_d_6_16 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 187 [1359907948124328417,5890569632403364702,5886679771179735614,13020245058063361301,17987841620033474900,3332434007377971485,9815358339887841,870003066715249556,4556303639211475376,81872942446389750,2462891615995509534,16110107092062372272,12762694336788869777,3963203370040261394,6139308901875194470,12908125332647727073,3678066582851818256,348182885131]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_17 : List (List Nat) := [[w352,w2,w6,w7,w27,w93],[w352,w6,w7,w27,w93],[w169,w2,w6,w7,w27,w93,w94],[w169,w2,w6,w7,w27,w93],[w2,w6,w7,w27,w93,w94,w323],[w190,w2,w6,w7,w27,w93,w94],[w225,w2,w6,w7,w27,w93,w94],[w225,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_17 : LevelN true s32_T 6 s32_d_6_17 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 226 [9138665975135249,16227853977337357879,3509308924074986385,1536626740807524657,3533991097830804254,12912013851358015969,5419166005237977904,3312346808425771569,2512881470402027346,17855421481716414663,10533347201478853165,13913958371530689126,16108404740581227811,14177858813225911697,3310778073947954984,11686277064621329473,17461069251852033932,18358006596805545245,16090312485979804205,10807990620367666657,3312696533735842527,17924664390400625667,1382040086398535965,14689384152636980495,12260618014887984179,17447625629561087530,16078459326163972753,16127657665430956802,13694002]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_18 : List (List Nat) := [[w2,w6,w27,w93,w94,w188],[w2,w6,w27,w93,w94,w243],[w2,w6,w7,w197,w93,w94],[w2,w6,w7,w227,w93,w94],[w2,w325,w6,w7,w27,w93],[w326,w2,w6,w7,w27,w93],[w234,w2,w6,w27,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_18 : LevelN true s32_T 6 s32_d_6_18 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 275 [2512786292612926963,3665704894216484858,12914973203160235717,3314304297598774330,13447993954376111475,8409543997845987121,10330164593932894444,7074575653031190003,17380200143222743775,4252011522306114349,7146632905879206668,256585529413525484,10320279750446822111,13022699916638473923,3311739047258414964,5186777738476904371,1005730841901268799,17333033702096506826,5803954706152723245,17562101153822740821,17808041316003595053,16078745604311732781,5634338854509540882,10320267585608609867,1308645449381139715,538487686701264370,15810848159328006146,3312911195226373419,538487686692606435,2264020480197554178,16275764010687648962,1171744727916027411,4319846992452968251,3724480963921956891,3311785610615718839,16407512721518530324,818869334676801776,11]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_19 : List (List Nat) := [[w234,w2,w6,w7,w197,w93],[w2,w366,w6,w7,w27,w93],[w292,w2,w6,w7,w27,w93],[w193,w2,w6,w27,w93],[w181,w2,w6,w27,w93],[w2,w6,w197,w93,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_19 : LevelN true s32_T 6 s32_d_6_19 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 252 [10039935539670625777,5863956201363013633,1230400650317258507,3617289773302829397,9138233117719603,2455846179400476215,14649220285930484530,17757698015978024991,1239874326115297793,3745057482292459183,2265642610086576627,4818570149180408304,9524540653546253813,7756374969540277951,7744554993945993067,5899536229711936455,15712485939592945423,2161114155356912576,11592101664285384623,5993723486032299709,485054910614815455,17780145555689758571,16137573934842237997,66060114039013458,18063721757054315435,14992108827849014124,12324624859692604921,17740487327235305486,16071854220507837229,7345722473759552082,16516157725413799871,5971585218442878722,208613837021138516,3904606431]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_d_6_20 : List (List Nat) := [[w204,w2,w6,w7,w93],[w2,w6,w7,w205,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6_20 : LevelN true s32_T 6 s32_d_6_20 := levelStep_fast (nl := 424) (nx := s32_x_5) (decHints s32_P 110 [3311925695137838694,5971724856101887861,6099331779404029769,6339220706253741562,2161518776021807775,4657248684697580582,3310221956701347669,18100775449874350241,1005487088232379437,1175966615434368490,16069118408304845279,18181840614901199265,16128549143669888301,13110029032175394642,8043674447885033220,3310228554931721574,5971497195598203654,5863961962010768564,10]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_d_6 : List (List Nat) := ((((s32_d_6_0 ++ s32_d_6_1) ++ (s32_d_6_2 ++ (s32_d_6_3 ++ s32_d_6_4))) ++ ((s32_d_6_5 ++ s32_d_6_6) ++ (s32_d_6_7 ++ (s32_d_6_8 ++ s32_d_6_9)))) ++ (((s32_d_6_10 ++ s32_d_6_11) ++ (s32_d_6_12 ++ (s32_d_6_13 ++ s32_d_6_14))) ++ ((s32_d_6_15 ++ (s32_d_6_16 ++ s32_d_6_17)) ++ (s32_d_6_18 ++ (s32_d_6_19 ++ s32_d_6_20)))))
set_option maxRecDepth 16384 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s32_l_6_0 s32_l_6_1) (LevelN_append s32_l_6_2 (LevelN_append s32_l_6_3 s32_l_6_4))) (LevelN_append (LevelN_append s32_l_6_5 s32_l_6_6) (LevelN_append s32_l_6_7 (LevelN_append s32_l_6_8 s32_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s32_l_6_10 s32_l_6_11) (LevelN_append s32_l_6_12 (LevelN_append s32_l_6_13 s32_l_6_14))) (LevelN_append (LevelN_append s32_l_6_15 (LevelN_append s32_l_6_16 s32_l_6_17)) (LevelN_append s32_l_6_18 (LevelN_append s32_l_6_19 s32_l_6_20)))))
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 145 = s32_d_6.length := by decide +kernel
def s32_d_7_0 : List (List Nat) := [[w8,w2,w6,w7,w27,w93],[w2,w6,w9,w7,w27,w93],[w25,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 145) (nx := s32_x_6) (decHints s32_P 262 [4395820129186799377,4371328129935282433,1738233264870920666,10426643829379691294,13975180604433560335,1351909821683678268,2102637677206314302,856232650113629244,1423651835437986041,3398861037534007793,13281023130881675993,3398334995206369970,1083975469137634558,12435268366182306491,17367000302230757163,204765551573397862,791163673078173485,12441837244820106086,2499245964479650038,15649775423742730931,10439110479731686082,1006476656223850772,12956989154906633995,16103649294391667831,9723892473394799280,17415685914723938623,3444352162882630038,12745041239011149744,9868300632128026306,796565052805924786,12031023024852401004,6902943434767709937,13578191025159927729,184917931719]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_1 : List (List Nat) := [[w29,w2,w6,w7,w27,w93],[w10,w2,w6,w27,w93],[w164,w2,w6,w7,w93],[w260,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 145) (nx := s32_x_6) (decHints s32_P 253 [4395820872222977809,13448253604866673409,1231082561080487340,1117167358288277011,2070728113201554936,12759202580150759277,14640664575759576348,7890581198281903918,4397614526361288047,12174306078254500239,6846314894127780816,17310444959212400386,16112754116428836792,17536779392175948720,16112764305837690723,10348821897271747504,17416615009656488446,18356445300161268493,553663148943445875,12937417446149644059,15217745664146636545,3708346176668381492,7738964781166506960,18239502845263632058,17359739850847948692,4571399274234080184,18428627380670274291,13794771310266510242,5995253396526546486,5682027]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_2 : List (List Nat) := [[w2,w6,w7,w27,w93,w185],[w177,w2,w6,w7,w27,w93],[w357,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_2 : LevelN true s32_T 7 s32_d_7_2 := levelStep_fast (nl := 145) (nx := s32_x_6) (decHints s32_P 273 [17748663188811820834,16050774007295774464,17553609742528836604,71692260684152707,14793434514738704799,17519230952330165460,16958289082770920037,5758742659559280308,9128797507230886710,15305479845512675343,15728347937774619980,4125101012938499180,18279878837377552179,297087225581502436,15304594119979627551,17888128656930917028,3746765800647675283,5723809327845996687,1030555025708912461,2252824505170280243,5567808270088767476,16444224754381485268,9173045324969624050,12623938108318305610,13491944162510058303,12302632878406877136,18239054244562582203,2214429336805510843,13525430907231793891,15218723015119256573,13546048949411896255,1357624590]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_3 : List (List Nat) := [[w2,w6,w1,w27,w93],[w33,w2,w6,w7,w93],[w2,w363,w6,w7,w27,w93],[w2,w6,w7,w27,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_3 : LevelN true s32_T 7 s32_d_7_3 := levelStep_fast (nl := 145) (nx := s32_x_6) (decHints s32_P 250 [14990336075825657073,6561165977741886419,8609544965755763696,17408083934952944048,4412687409834881445,1004777824943342015,3417786449153680987,7714087482067795734,12941087684632346368,4546015346154888961,7714087505825477406,1981333555938005264,12804436457850543455,13194158301834517297,1979080364059250705,1612600523010191798,3535710652816538289,16263938731501793761,12744988051687010640,717778006315028167,14968543909289872203,3451442315127900656,15560059741892733176,1707109772431453259,1238804628782845771,13411697898907415347,7633861354364538356,1085023891572083517,1108154571111000054,11868780496104374118,17933839]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7_4 : List (List Nat) := [[w234,w2,w6,w7,w27,w93],[w92,w2,w6,w7,w27,w93],[w2,w6,w27,w93,w188],[w2,w6,w7,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7_4 : LevelN true s32_T 7 s32_d_7_4 := levelStep_fast (nl := 145) (nx := s32_x_6) (decHints s32_P 262 [1950406020188008721,15426923362446741873,6985389103344626203,17369086274183410145,16228051805269769610,2007428088274426836,5698695996049939723,3689133310438349776,15004507055232070847,1613884571951762099,14191153662440154394,4231902122748874847,12768609151042169617,3538335185612377082,3524824386602349329,15347739015748329131,16076473221896139103,11474388307475105968,13308382206001139721,275836655837327105,12689820971573694525,12744905486865468913,15491379375092234104,7403669747471949451,13501663638515050485,18338471205322252520,13028683423298401540,11182312]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_d_7 : List (List Nat) := ((s32_d_7_0 ++ s32_d_7_1) ++ (s32_d_7_2 ++ (s32_d_7_3 ++ s32_d_7_4)))
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append (LevelN_append s32_l_7_0 s32_l_7_1) (LevelN_append s32_l_7_2 (LevelN_append s32_l_7_3 s32_l_7_4)))
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 18 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 18) (nx := s32_x_7) (decHints s32_P 39 [17430991021768046367,14050420629063051124,16895107833468747295,11888992383172342258,2209947622845903847]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 1517736233240892688
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide +kernel)
def s33_PM : List Nat := [16,256,1024]
def s33_QM : List Nat := [1,4,32,64,512,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 63 3 6 64 4161 262143 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_3 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 1530965488429896960
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s34_B s33_B s33_L (by decide +kernel)
def s34_Z : List SliceD := [(17361641481138401520,4,[1,0,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[8,10,12,16,17,24,26,28],[0,9,14,25])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [256,1024,4096,65536,131072,16777216,67108864,268435456]
def s34_QM : List Nat := [1,512,16384,33554432]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 8 4 16 286331153 4294967295 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 537959978392565696
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,8,[1,2,3,4],false) := mkSlice (w := 1) s35_B s21_B s21_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,8,[1,2,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[6,7,9,10,12,17,18,20,22,24],[1,2,3,4,11,19,23,28])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [64,128,512,1024,4096,131072,262144,1048576,4194304,16777216]
def s35_QM : List Nat := [2,4,8,16,2048,524288,8388608,268435456]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_8 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [102368]) s35_cfg (LevelN_nil true s35_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 1243012464019247424
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s36_B s29_B s29_L (by decide +kernel)
def s36_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[6,8,12],[0,2,4,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [64,256,4096]
def s36_QM : List Nat := [1,4,16,128,512,1024,8192,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 255 3 8 256 65793 16777215 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [2016]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 366322090088165376
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s37_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s37_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (3674993371882992384,4,[0,4,2],false) := mkSlice (w := 8) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s37_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s37_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s37_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (18374966859414961920,6,[0,1,4,2],false) := mkSlice (w := 8) s37_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (17361641481138401520,7,[0,1,4,3],false) := mkSlice (w := 4) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(14699973487531969536,4,[0,2,4],false),(1229782938247303441,4,[2,3,4],false),(3674993371882992384,4,[0,4,2],false),(6148914691236517205,6,[1,2,3,4],false),(3472328296227680304,4,[0,4,3],false),(4919131752989213764,4,[2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(18374966859414961920,6,[0,1,4,2],false),(17361641481138401520,7,[0,1,4,3],false)]
set_option maxRecDepth 16384 in
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,2,3),(1,0,2)]),(2,[(3,0,1)]),(4,[(3,0,1)]),(3,[]),(5,[(2,1,2)]),(6,[]),(7,[]),(3,[(2,2,3)]),(7,[(3,0,2)]),(3,[(1,2,3)]),(7,[(0,0,2)]),(5,[]),(4,[]),(8,[(0,2,3),(1,4,1)]),(8,[(3,0,1),(3,0,2)]),(8,[(3,0,3),(1,4,1)]),(8,[(3,0,3),(3,4,1)]),(8,[(1,0,2),(3,4,3)]),(7,[(1,0,2)]),(8,[(0,2,3),(1,4,0)]),(8,[(3,0,2),(0,4,3)]),(8,[]),(8,[(3,0,2),(3,4,3)]),(8,[(3,0,3),(3,4,2)]),(7,[(2,0,2)]),(8,[(3,0,3),(1,4,2)]),(5,[(1,1,2)]),(3,[(0,2,3)]),(8,[(1,0,2),(0,4,3)]),(3,[(3,2,3)]),(8,[(3,0,2),(3,0,3)]),(8,[(3,0,3),(3,2,3)]),(8,[(3,0,2),(1,0,2)]),(8,[(1,0,2),(0,4,1)]),(8,[(1,0,2),(2,4,1)]),(8,[(0,2,3),(1,0,2)]),(8,[(1,0,2),(3,2,3)]),(8,[(3,0,2),(0,2,3)]),(8,[(3,0,2),(3,2,3)]),(8,[(3,1,3),(3,2,3)]),(8,[(0,1,2),(3,4,3)]),(8,[(1,1,2),(0,1,2)]),(8,[(1,1,2),(2,4,0)]),(8,[(0,2,3),(3,2,3)]),(8,[(3,2,3),(1,4,0)]),(8,[(1,0,1)]),(8,[(3,0,1)]),(8,[(3,0,3)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(8,[(0,1,3)]),(8,[(3,1,3)]),(8,[(0,1,2)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(8,[(0,2,3)]),(8,[(3,2,3)])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[12,13,14,18,20,24,26],[0,2,4,5,6,8,9,10,15,17,19,21,22,25,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [4096,8192,16384,262144,1048576,16777216,67108864]
def s37_QM : List Nat := [1,4,16,32,64,256,512,1024,32768,131072,524288,2097152,4194304,33554432,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 60 60 524287 7 19 524288 (ofL [144115462954287105,18014432869285888]) (ofL [1152921504606846975,1152921504606846975,8191]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[1,8,0,6,9,14,2,24,11,5,10,4,7,21,20,15],[22,37,30,52,16,23,50,51,18,19,48,12,34,36,76,80],[17,49,58,59,60,61,75,90,25,26,27,31,35,63,66,67],[68,13,70,77,81,33,62,69,79,82,101,102,106,40,41,46],[47,64,65,71,72,73,74,78,83,84,28,86,89,32,96,98],[112,38,39,123,44,54,55,56,57,91,92,93,94,95,99,100],[103,43,45,3,85,97,104,105,107,108,109,115,116,119,122,131],[134,135,140,53,87,88,110,111,113,114,117,118,120,121,124,125],[126,127,42,128,129,130,132,133,29,136,137,138,139]]
def s37_d_3 : List (List Nat) := [[w367,w2,w368,w93],[w367,w2,w369,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 2 = s37_d_3.length := rfl
def s37_d_4_0 : List (List Nat) := [[w370,w2,w7,w27,w93],[w371,w2,w54,w7,w372],[w2,w373,w7,w27,w93],[w371,w34,w357,w54,w7],[w367,w2,w54,w7,w93],[w2,w54,w374,w7,w93],[w371,w2,w368,w7,w93],[w357,w375,w376,w7,w27],[w371,w34,w357,w375,w7],[w2,w377,w6,w7,w27],[w367,w34,w357,w6,w7],[w34,w357,w6,w374,w7],[w371,w378,w357,w6,w7],[w371,w357,w56,w6,w7],[w371,w34,w357,w15,w7],[w371,w50,w34,w357,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4_0 : LevelN true s37_T 4 s37_d_4_0 := levelStep_fast (nl := 2) (nx := s37_x_3) (decHints s37_P 6 [10263586]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_d_4_1 : List (List Nat) := [[w371,w357,w6,w7,w364],[w371,w357,w6,w7,w379],[w357,w7,w27,w379,w205],[w367,w2,w7,w205,w93],[w2,w374,w7,w205,w93],[w371,w2,w369,w7,w93],[w380,w2,w381,w27,w93],[w382,w7,w383,w27,w93],[w382,w380,w2,w42,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4_1 : LevelN true s37_T 4 s37_d_4_1 := levelStep_fast (nl := 2) (nx := s37_x_3) (decHints s37_P 3 [437420]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_d_4 : List (List Nat) := (s37_d_4_0 ++ s37_d_4_1)
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := (LevelN_append s37_l_4_0 s37_l_4_1)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 25 = s37_d_4.length := rfl
def s37_d_5_0 : List (List Nat) := [[w384,w2,w54,w7,w27,w93],[w2,w54,w7,w27,w93,w372],[w385,w2,w54,w7,w27,w93],[w2,w376,w54,w7,w27,w93],[w34,w357,w54,w7,w27,w93],[w371,w34,w2,w54,w7,w93],[w371,w2,w54,w7,w93],[w384,w375,w2,w7,w27,w93],[w375,w2,w7,w27,w93,w372],[w385,w375,w2,w7,w27,w93],[w375,w2,w376,w7,w27,w93],[w34,w357,w375,w7,w27,w93],[w371,w34,w375,w2,w7,w93],[w357,w375,w7,w27,w93],[w384,w2,w6,w7,w27,w372],[w384,w2,w376,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 50 [14997034942975192988,3396401271109692418,52286226719146744,10376395935047295053,273887296779686368]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w384,w6,w7,w27,w379,w93],[w384,w2,w386,w7,w27,w93],[w384,w387,w2,w7,w27,w93],[w384,w388,w2,w6,w7,w93],[w371,w384,w2,w6,w7,w93],[w385,w2,w6,w7,w27,w372],[w34,w357,w6,w7,w27,w372],[w371,w34,w2,w6,w7,w372],[w357,w6,w7,w27,w93,w372],[w385,w2,w376,w6,w7,w27],[w385,w389,w6,w7,w27,w93],[w385,w2,w390,w7,w27,w93],[w385,w2,w391,w7,w27,w93],[w385,w2,w6,w7,w364,w93],[w385,w357,w6,w7,w27,w93],[w34,w357,w376,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 24 [11865915344087489283,237850964005008333]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_2 : List (List Nat) := [[w371,w34,w2,w376,w6,w7],[w371,w2,w376,w6,w7,w93],[w34,w357,w388,w6,w7,w93],[w371,w34,w357,w6,w7,w93],[w371,w34,w357,w6,w7],[w371,w34,w389,w6,w7,w93],[w357,w392,w7,w27,w93,w185],[w357,w392,w7,w27,w93],[w306,w357,w7,w27,w93,w185],[w357,w6,w7,w197,w27,w185],[w371,w357,w6,w7,w27,w185],[w357,w6,w7,w364,w27,w93],[w2,w392,w7,w197,w27,w185],[w371,w2,w392,w7,w27,w185],[w2,w392,w7,w364,w27,w93],[w385,w2,w392,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_2 : LevelN true s37_T 5 s37_d_5_2 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 45 [17858268712284506244,1126173751225697408,11028068506252905419,12953408818432183051,548450384]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_3 : List (List Nat) := [[w306,w2,w7,w197,w27,w185],[w371,w306,w2,w7,w27,w185],[w306,w2,w7,w364,w27,w93],[w385,w306,w2,w7,w27,w93],[w371,w2,w6,w7,w197,w185],[w2,w7,w197,w27,w205,w185],[w382,w2,w7,w197,w27,w185],[w389,w6,w7,w27,w93,w185],[w371,w2,w6,w7,w364,w93],[w371,w389,w6,w7,w27,w185],[w371,w2,w6,w7,w364,w185],[w357,w6,w7,w27,w379,w93],[w371,w384,w357,w2,w6,w7],[w357,w388,w2,w6,w7,w197],[w388,w2,w6,w7,w197,w93],[w371,w357,w2,w6,w7,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_3 : LevelN true s37_T 5 s37_d_5_3 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 21 [4340397687606195749,13317622502118996179,1]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_4 : List (List Nat) := [[w357,w6,w7,w197,w27,w379],[w357,w2,w7,w197,w27,w205],[w382,w357,w2,w7,w197,w27],[w385,w371,w357,w6,w7,w27],[w393,w2,w7,w27,w93],[w2,w7,w27,w379,w205,w93],[w382,w2,w7,w27,w379,w93],[w371,w2,w6,w7,w379,w93],[w384,w2,w7,w27,w205,w93],[w382,w384,w2,w7,w27,w93],[w371,w2,w7,w197,w205,w93],[w371,w2,w7,w205,w93],[w2,w381,w7,w197,w27,w93],[w382,w2,w394,w7,w27,w93],[w382,w380,w2,w7,w27,w93],[w382,w2,w42,w7,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_4 : LevelN true s37_T 5 s37_d_5_4 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 45 [811300751030148111,124084014424148796,2494179571986652437,17504664974941482385,60391237344]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_5 : List (List Nat) := [[w371,w382,w2,w7,w197,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5_5 : LevelN true s37_T 5 s37_d_5_5 := levelStep_fast (nl := 25) (nx := s37_x_4) (decHints s37_P 2 [34]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := ((s37_d_5_0 ++ (s37_d_5_1 ++ s37_d_5_2)) ++ (s37_d_5_3 ++ (s37_d_5_4 ++ s37_d_5_5)))
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append (LevelN_append s37_l_5_0 (LevelN_append s37_l_5_1 s37_l_5_2)) (LevelN_append s37_l_5_3 (LevelN_append s37_l_5_4 s37_l_5_5)))
def s37_x_5 := toC16 s37_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_5 : 81 = s37_d_5.length := by decide +kernel
def s37_d_6_0 : List (List Nat) := [[w29,w357,w6,w7,w27,w93],[w34,w2,w54,w7,w27,w93],[w2,w54,w7,w27,w93],[w34,w375,w2,w7,w27,w93],[w375,w2,w7,w27,w93],[w384,w34,w2,w6,w7,w27,w93],[w384,w2,w6,w7,w27,w93],[w34,w2,w6,w7,w27,w93,w372],[w2,w6,w7,w27,w93,w372],[w385,w34,w2,w6,w7,w27,w93],[w385,w2,w6,w7,w27,w93],[w34,w2,w376,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_0 : LevelN true s37_T 6 s37_d_6_0 := levelStep_fast (nl := 81) (nx := s37_x_5) (decHints s37_P 264 [5766020417004306769,6629392131536662545,138960815574944542,1103982254333020610,2168218387981938102,16274624789684047952,4403994790390324009,6723029951527916066,1081429059792043469,12889339519361773240,11597859904425165326,12853943964358815414,14684847835986272947,12322060722099783091,2210120338058881911,17144251264857195720,14114546080319082307,18432969327427470144,17866060986554781908,13390244253604497392,17955743746322268810,12685020643112978433,14559184374843291507,15043064756119516092,17531984774489163730,241]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_1 : List (List Nat) := [[w2,w376,w6,w7,w27,w93],[w34,w357,w6,w7,w27,w93],[w371,w34,w2,w6,w7,w93],[w357,w6,w7,w27,w93,w185],[w2,w392,w7,w27,w93,w185],[w2,w392,w7,w27,w93],[w306,w2,w7,w27,w93,w185],[w306,w2,w7,w27,w93],[w2,w6,w7,w197,w27,w93,w185],[w2,w6,w7,w197,w27,w185]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_1 : LevelN true s37_T 6 s37_d_6_1 := levelStep_fast (nl := 81) (nx := s37_x_5) (decHints s37_P 231 [17005891405909803843,13561220235986726007,5206212908247084203,12511264201509897420,5251756602451375021,10003028781464490740,3720851952197217709,4738281741405336771,2025653302492335902,3434733793607225164,5895725260075708914,4475807204090584837,17293879521760514045,5971821498082652225,18171939804727665345,229404296566994448,10574986478471883822,17317150180203456812,17509484483836048706,1636742905454340927,7720582641846603870,2739874254184428002,7058864639638315004,18316054978700366837,4764804716903992929,4]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_2 : List (List Nat) := [[w371,w2,w6,w7,w27,w93,w185],[w371,w2,w6,w7,w27,w185],[w2,w6,w7,w364,w27,w93,w185],[w2,w6,w7,w364,w27,w93],[w385,w2,w6,w7,w27,w93,w185],[w384,w357,w2,w6,w7,w27,w93],[w357,w388,w2,w6,w7,w27,w93],[w388,w2,w6,w7,w27,w93],[w357,w2,w6,w7,w197,w27,w93],[w357,w2,w6,w7,w197,w27],[w371,w357,w2,w6,w7,w27,w93],[w371,w357,w2,w6,w7,w27],[w371,w33,w2,w6,w7,w93],[w395,w2,w6,w7,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_2 : LevelN true s37_T 6 s37_d_6_2 := levelStep_fast (nl := 81) (nx := s37_x_5) (decHints s37_P 288 [2244482508962082879,17677665648350851765,11760098380309012337,17415902579701845898,12988468373351247810,5711456804279374578,8875375737789608624,8129279905395715963,4842560447570827021,18213696008673640235,370408060197027794,14715755055015625247,1225888958021447555,9458749704528952768,9457520580414524874,13822431208975582123,9458477498623979607,17519274888722009924,5715647511369593652,9808700221844442964,18014664794313638668,17677583959896545409,1511521692268302128,17917715220637201540,7507766352224128817,17820504178453848578,7089266568880079988,17726769429391743771,2945391567111841378,7131840276473458464,9]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_3 : List (List Nat) := [[w2,w363,w7,w27,w93,w94],[w225,w6,w7,w27,w93],[w234,w92,w2,w7,w27,w93],[w2,w6,w7,w197,w27,w379,w93],[w2,w6,w7,w27,w379,w93],[w384,w2,w6,w7,w197,w27,w93],[w2,w7,w197,w27,w205,w93],[w2,w7,w27,w205,w93],[w382,w2,w7,w197,w27,w93],[w382,w2,w7,w27,w93],[w371,w2,w6,w7,w197,w93],[w371,w2,w389,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_3 : LevelN true s37_T 6 s37_d_6_3 := levelStep_fast (nl := 81) (nx := s37_x_5) (decHints s37_P 248 [1161410967046722272,1304107828583395585,17365973751046680080,10893959177276350834,12682282721328928559,5404621141438435876,4586064439156131762,14605933035023248180,6561762641635964851,4551788692505999118,12954273646622552900,5717688427547178231,17481604765716567035,2683897026367976019,3004532422799663589,2441266124585283870,1310071823419195166,5716473376880502000,2479019807338422175,2315418341913083746,7359527629116034562,4680382569275242827,9364425412604871492,8355935788411712527,3400252509041672434,35513496570]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6_4 : List (List Nat) := [[w2,w389,w6,w7,w27,w93],[w385,w371,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6_4 : LevelN true s37_T 6 s37_d_6_4 := levelStep_fast (nl := 81) (nx := s37_x_5) (decHints s37_P 40 [17907736676142161723,14199699339631200771,9587971137447047997,2304739057185656603,413600]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_d_6 : List (List Nat) := ((s37_d_6_0 ++ s37_d_6_1) ++ (s37_d_6_2 ++ (s37_d_6_3 ++ s37_d_6_4)))
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := (LevelN_append (LevelN_append s37_l_6_0 s37_l_6_1) (LevelN_append s37_l_6_2 (LevelN_append s37_l_6_3 s37_l_6_4)))
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 50 = s37_d_6.length := rfl
def s37_d_7_0 : List (List Nat) := [[w2,w6,w9,w7,w27,w93],[w29,w2,w6,w7,w27,w93],[w34,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_0 : LevelN true s37_T 7 s37_d_7_0 := levelStep_fast (nl := 50) (nx := s37_x_6) (decHints s37_P 170 [3323570549169525731,1231478447991184914,12758716505044292626,504405233055442927,5764713360725666823,1155681154560643072,1154346888842079248,4838596899200199788,17306490230767624195,3727779256605784928,1116274083269275891,12727442903478276344,12979409666478645291,338035934123204171]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_1 : List (List Nat) := [[w2,w6,w7,w27,w93,w185],[w357,w2,w6,w7,w27,w93],[w2,w396,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_1 : LevelN true s37_T 7 s37_d_7_1 := levelStep_fast (nl := 50) (nx := s37_x_6) (decHints s37_P 212 [417440323610873827,13836553756252376245,14690109702214342867,4308760926182128587,13598403346342595531,13623368169397449660,13245120875531854066,5934065257669442,4578906784124406667,6787240902466503641,3691279535777702812,362738805415031740,10053662438815978757,14725798312264043356,2459853814809726495,16149418844193103907,2599740759833986113,4486168039315743264,4548152110219399201,8130150296]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_2 : List (List Nat) := [[w33,w2,w6,w7,w27,w93],[w2,w363,w6,w7,w27,w93],[w2,w6,w7,w27,w93,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_2 : LevelN true s37_T 7 s37_d_7_2 := levelStep_fast (nl := 50) (nx := s37_x_6) (decHints s37_P 202 [1662132020589977905,16240280839873709591,7012192936763871330,2252329096166064609,4697006204820332106,2471914421760294960,4900480108775635168,1157426277346836546,14057350953446175,2277448560095131153,16307622567603480219,1373900334007604481,1230149123099471637,13975200441329128223,1665240154987690271,90372438950291217,1]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_3 : List (List Nat) := [[w234,w2,w6,w7,w27,w93],[w92,w2,w6,w7,w27,w93],[w2,w6,w7,w197,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_3 : LevelN true s37_T 7 s37_d_7_3 := levelStep_fast (nl := 50) (nx := s37_x_6) (decHints s37_P 193 [337893615037767728,16145422329693086752,171458603466490404,7359527634467688449,1247832611684137291,4688759521990140209,5787158596983791937,3322846276471816674,2242279276250365458,13124159888673600701,4824251542196827575,11334569732102673275,7476646617951489147,3437073783008063776,6592280457853681964,8943664819118524359,1222133635371203675,68]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7_4 : List (List Nat) := [[w371,w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_7_4 : LevelN true s37_T 7 s37_d_7_4 := levelStep_fast (nl := 50) (nx := s37_x_6) (decHints s37_P 70 [7180953527630245690,2049640069976891680,7072373529610078407,18364184987819614666,14006912135824800464,16468610927691771464,3332961974446311617]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_d_7 : List (List Nat) := ((s37_d_7_0 ++ s37_d_7_1) ++ (s37_d_7_2 ++ (s37_d_7_3 ++ s37_d_7_4)))
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := (LevelN_append (LevelN_append s37_l_7_0 s37_l_7_1) (LevelN_append s37_l_7_2 (LevelN_append s37_l_7_3 s37_l_7_4)))
def s37_x_7 := toC16 s37_d_7
theorem s37_n_7 : 13 = s37_d_7.length := rfl
def s37_d_8 : List (List Nat) := [[w2,w6,w7,w27,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_8 : LevelN true s37_T 8 s37_d_8 := levelStep_fast (nl := 13) (nx := s37_x_7) (decHints s37_P 32 [4310863431464663491,4414777727591183149,17618354315893497165,1168]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 9 := lowSearch s37_B s37_l_8 (by decide +kernel)

def s38_T : Nat := 6850079557149548304
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[4,8,9,12,14],[0,5,6,13,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [16,256,512,4096,16384]
def s38_QM : List Nat := [1,32,64,8192,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 31 5 5 32 1082401 33554431 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w2,w6,w7,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def stop_T : Nat := 506426517632594172
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,2,10),(4,3,19),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829379609722880,7,[1,3,2,4],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374686483949813760,7,[0,1,2,5],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,2,5],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,4,5,1],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (187647121205930,5,[3,5,1,2],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,5,4,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14355442858917939,6,[0,4,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14106333703424951235,7,[3,0,1,5,4],false) := mkEqSlice (src := 1) (dst := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3674993371882992384,6,[0,4,5,2],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681743360,4,[3,1,2],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914689804861440,6,[2,3,1,4],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (65535,3,[3,1,2],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (47851476196393130,8,[4,5,1,2],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12297829382473034410,9,[4,3,1,5,2],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1085102592571150095,6,[3,0,4,1,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,2,3,1,5],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,5,[3,0,1,4],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,5,2,0,3],true) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (868082074056920076,4,[5,4,0,3],true) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (93823560602965,5,[3,5,1,2],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,2,3,0,4],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4294967295,5,[3,0,4,1,2],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14757395255531667456,4,[4,0,3,2],true) := mkSlice (w := 34) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (71777214294589695,9,[0,4,5,2,1],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18374966859414961920,9,[1,0,4,5,2],false) := mkSlice (w := 8) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757170082422194176,4,[5,2,3,0],true) := mkSlice (w := 18) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4222189076152335,5,[0,4,5,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,3,1,5],false) := mkSlice (w := 16) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829379609722880,7,[1,3,2,4],false),(18374686483949813760,7,[0,1,2,5],false),(3689292520605548544,4,[0,2,5],false),(5787213827046133840,4,[3,4,5,1],true),(187647121205930,5,[3,5,1,2],false),(6148914691236517205,8,[3,1,5,4,2],false),(14355442858917939,6,[0,4,5,2],false),(14106333703424951235,7,[3,0,1,5,4],false),(3674993371882992384,6,[0,4,5,2],false),(281470681743360,4,[3,1,2],false),(6148914689804861440,6,[2,3,1,4],false),(65535,3,[3,1,2],false),(47851476196393130,8,[4,5,1,2],false),(12297829382473034410,9,[4,3,1,5,2],false),(1085102592571150095,6,[3,0,4,1,5],false),(18446462603027742720,8,[0,2,3,1,5],false),(1085102592318504960,5,[3,0,1,4],false),(14757395258967641292,6,[4,5,2,0,3],true),(868082074056920076,4,[5,4,0,3],true),(93823560602965,5,[3,5,1,2],false),(18446744069414584320,9,[1,2,3,0,4],false),(4294967295,5,[3,0,4,1,2],false),(14757395255531667456,4,[4,0,3,2],true),(71777214294589695,9,[0,4,5,2,1],false),(18374966859414961920,9,[1,0,4,5,2],false),(14757170082422194176,4,[5,2,3,0],true),(4222189076152335,5,[0,4,5,1],false),(1085086035472220160,4,[0,3,1,5],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(2,4,3)]),(1,[(1,1,2),(2,4,0)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,2),(2,4,3)]),(2,[(3,0,1)]),(3,[]),(4,[]),(5,[(1,1,4),(0,1,4)]),(6,[(0,0,1),(3,4,3)]),(5,[(0,2,4),(1,1,4)]),(7,[(0,1,2),(3,5,4)]),(8,[(0,0,3),(3,4,1)]),(9,[]),(10,[(1,0,2)]),(11,[]),(8,[(0,0,3)]),(12,[(1,2,3),(2,4,0)]),(12,[(0,0,2),(1,4,3)]),(8,[(0,0,1)]),(13,[]),(13,[(0,2,4),(3,5,0)]),(14,[(0,1,2)]),(15,[(0,1,3)]),(13,[(0,2,4),(1,2,4)]),(7,[(0,1,4)]),(16,[(0,1,3)]),(5,[]),(17,[(0,0,3)]),(5,[(1,1,4)]),(13,[(3,2,4),(1,2,4)]),(14,[(0,1,3)]),(7,[(0,1,2)]),(12,[(1,2,3),(0,2,3)]),(7,[(0,2,4)]),(1,[(0,1,2),(1,1,2)]),(15,[(1,1,3),(0,5,0)]),(17,[(2,0,3)]),(5,[(3,1,4)]),(5,[(2,1,4)]),(12,[(2,0,2),(2,4,3)]),(1,[(1,1,2),(0,4,0)]),(18,[]),(0,[(1,0,2)]),(5,[(2,2,4),(3,1,4)]),(12,[(2,1,3),(1,2,3)]),(17,[(2,1,2)]),(17,[]),(19,[]),(12,[(1,2,3),(0,0,1)]),(15,[(3,1,3),(2,1,3)]),(20,[(3,0,4)]),(20,[]),(21,[]),(22,[]),(1,[(0,1,2),(3,4,3)]),(2,[]),(0,[(3,2,3),(3,4,0)]),(23,[(2,1,3)]),(5,[(0,1,4)]),(13,[(0,2,4)]),(13,[(3,2,4)]),(23,[(0,0,1)]),(24,[(0,1,2)]),(15,[]),(20,[(0,3,4)]),(20,[(0,3,4),(0,0,1)]),(23,[(0,0,1),(1,3,4)]),(24,[(0,1,2),(1,0,4)]),(15,[(1,1,3)]),(20,[(0,3,4),(1,0,1)]),(20,[(0,3,4),(2,0,1)]),(13,[(2,2,4)]),(15,[(3,1,3)]),(24,[(0,1,2),(3,0,4)]),(23,[(0,0,1),(2,3,4)]),(15,[(2,1,3)]),(20,[(0,3,4),(3,0,1)]),(23,[]),(24,[]),(20,[(0,0,1),(3,5,4)]),(8,[]),(14,[]),(7,[]),(23,[(0,3,4),(1,3,4)]),(15,[(0,1,3),(1,1,3)]),(16,[]),(8,[(2,1,3)]),(23,[(1,3,4),(0,5,0)]),(24,[(1,0,4),(0,5,1)]),(23,[(2,3,4),(1,3,4)]),(23,[(0,1,3)]),(24,[(0,2,4)]),(20,[(1,0,1),(3,1,4)]),(23,[(2,1,3),(1,3,4)]),(24,[(2,2,4),(1,0,4)]),(25,[]),(8,[(0,1,3)]),(20,[(1,0,1),(0,5,4)]),(23,[(1,3,4),(0,5,1)]),(24,[(1,0,4),(0,5,2)]),(20,[(1,0,1),(3,5,4)]),(0,[(2,0,2),(3,4,3)]),(20,[(2,0,1),(3,5,4)]),(20,[(3,1,4),(2,0,1)]),(24,[(3,0,4),(3,5,2)]),(23,[(2,3,4),(3,5,1)]),(20,[(3,0,1),(3,5,4)]),(23,[(2,1,3),(2,3,4)]),(24,[(2,2,4),(3,0,4)]),(13,[(0,0,2),(1,5,4)]),(20,[(0,0,4),(1,5,1)]),(23,[(2,1,4),(1,5,3)]),(24,[(3,0,2),(1,5,4)]),(20,[(3,0,4),(1,5,1)]),(8,[(1,1,3)]),(24,[(3,0,2),(3,5,4)]),(23,[(2,1,4),(3,5,3)]),(23,[(0,1,3),(1,5,4)]),(20,[(0,1,4),(1,5,0)]),(26,[]),(23,[(2,1,3),(0,1,3)]),(24,[(2,2,4),(0,2,4)]),(23,[(2,1,3),(1,5,4)]),(20,[(3,1,4),(1,5,0)]),(1,[(3,1,2)]),(27,[]),(20,[(0,0,1)]),(13,[(1,2,4)]),(23,[(1,3,4)]),(24,[(1,0,4)]),(20,[(1,0,1)]),(20,[(2,0,1)]),(24,[(3,0,4)]),(23,[(2,3,4)]),(20,[(3,0,1)]),(20,[(0,0,4)]),(24,[(3,0,2)]),(23,[(2,1,4)]),(20,[(0,1,4)]),(20,[(3,1,4)]),(24,[(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,12,18,20,22,28,34,35,36,45,48,50,57,58],[0,1,10,11,14,15,16,19,21,23,25,26,30,32,38,39,41,42,43,47,51,52,54,59,60,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,64,128,4096,262144,1048576,4194304,268435456,17179869184,34359738368,68719476736,35184372088832,281474976710656,1125899906842624,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,2,1024,2048,16384,32768,65536,524288,2097152,8388608,33554432,67108864,1073741824,4294967296,274877906944,549755813888,2199023255552,4398046511104,8796093022208,140737488355328,2251799813685248,4503599627370496,18014398509481984,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 141 141 134217727 19 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,64]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8589934591]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,18,5,63,80,21,22,46,27,85,81,19,41,26,25,68],[1,77,75,51,7,78,58,23,47,72,60,28,15,57,86,16],[0,61,66,8,37,69,20,38,59,64,70,73,74,90,65,145],[35,50,67,71,76,97,141,142,39,62,147,149,29,111,143,144],[146,24,36,96,148,3,150,82,92,110,130,9,98,117,139,4],[151,153,154,156,11,12,42,123,152,34,105,113,134,135,155,157],[158,13,14,53,94,116,122,126,127,131,138,171,161,30,52,56],[79,91,120,159,160,162,40,84,89,95,99,102,103,104,112,114],[115,124,128,129,132,133,136,137,2,10,17,31,32,33,43,44],[45,48,49,54,55,83,87,88,93,100,101,106,107,108,109,118],[119,121,125,163,164,165,166,167,168,169,170,172,173,174,140]]
def stop_d_3 : List (List Nat) := [[w397,w6,w398,w399],[w397,w6,w400,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w397,w6,w398,w402,w401],[w403,w397,w6,w398,w401],[w404,w397,w6,w398,w401],[w405,w397,w6,w398,w401],[w397,w396,w6,w398,w401],[w91,w397,w6,w398,w401],[w397,w6,w398,w406,w401],[w407,w397,w6,w398,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 1 [189]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w397,w6,w398,w401,w408],[w409,w397,w6,w398,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 1 [205]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 10 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w410,w6,w1,w27,w93,w411],[w397,w6,w398,w402,w93,w411],[w403,w397,w6,w398,w93,w411],[w397,w6,w398,w1,w27,w401],[w397,w6,w7,w412,w27,w401],[w397,w6,w7,w402,w401,w411],[w413,w397,w6,w7,w27,w401],[w397,w6,w398,w7,w27,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 7 [25822429167078845]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w404,w397,w6,w398,w93,w411],[w405,w397,w6,w398,w93,w411],[w397,w396,w6,w398,w93,w411],[w91,w397,w6,w398,w93,w411],[w397,w6,w398,w406,w93,w411],[w407,w397,w6,w398,w93,w411],[w397,w6,w398,w27,w401,w93],[w397,w6,w398,w27,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 16 [10448303922220167951,1102608896459078991,194545099800533]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w414,w397,w396,w6,w93,w411],[w91,w414,w397,w6,w93,w411],[w404,w397,w6,w7,w401,w411],[w397,w396,w6,w7,w401,w411],[w397,w415,w6,w7,w27,w401],[w409,w397,w6,w7,w401,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 10) (nx := stop_x_4) (decHints stop_P 5 [49808011178406671]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 22 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w397,w6,w398,w1,w27,w93,w411],[w397,w6,w7,w412,w27,w93,w411],[w397,w6,w7,w1,w27,w401,w411],[w413,w397,w6,w7,w27,w93,w411],[w397,w6,w398,w7,w27,w93,w411],[w397,w6,w398,w27,w93,w411],[w414,w397,w6,w27,w93,w411],[w397,w6,w7,w27,w401,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 22) (nx := stop_x_5) (decHints stop_P 61 [347441555286511037,13822211693667742735,17302707664792035577,2292883201769607072,6665879142143259126,6652648082786075228,6598888152020565852,14251675503243411775,130386490805]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w416,w15,w7,w1,w27,w93,w411],[w416,w6,w398,w1,w27,w93,w411],[w414,w416,w6,w1,w27,w93,w411],[w16,w6,w398,w1,w27,w401,w93],[w16,w6,w7,w412,w27,w401,w93],[w417,w16,w6,w7,w27,w93,w411],[w418,w6,w398,w419,w27,w93,w411],[w418,w6,w7,w420,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 22) (nx := stop_x_5) (decHints stop_P 12 [2823584317795597903,269319147375644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 16 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w421,w260,w6,w7,w27,w411],[w260,w15,w7,w1,w27,w93,w411],[w397,w6,w7,w1,w27,w93,w411],[w397,w6,w7,w27,w93,w411],[w50,w260,w7,w1,w27,w93,w411],[w16,w15,w7,w1,w27,w93,w411],[w2,w15,w7,w422,w1,w27,w93,w411],[w416,w6,w7,w1,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 16) (nx := stop_x_6) (decHints stop_P 238 [1614068642976893713,1513299504323026974,17699697395154214958,12765934296514027937,2441339065864075705,2462232711816000433,3157630829734298315,14004828924520220866,2361490457265098020,13025057239090735544,2598307762518314021,13314976464683713116,10126564268058381445,2670437928355439810,14466908650529083996,5917267638567094468,1229251960370147809,1124538383749751377,1581574934325621376,13596615706137041692,2277585336158455248,16649698356441841913,15496694981545032896,18104349517356858845,17811457137822863216,1895440289]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w16,w6,w398,w1,w27,w93,w411],[w414,w16,w6,w1,w27,w93,w411],[w16,w6,w7,w412,w27,w93,w411],[w16,w6,w7,w1,w27,w401,w93,w411],[w86,w2,w423,w7,w27,w93,w411],[w418,w6,w7,w419,w27,w93,w411],[w2,w424,w6,w425,w7,w27,w93,w411],[w92,w426,w2,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 16) (nx := stop_x_6) (decHints stop_P 152 [18090680383266889499,12844024183528627969,15129215958921651169,2243287266285988639,6865159520555835936,3443894491660693029,9639986213832061687,14177932355987015799,17450804061282812353,18239328378514251617,6763042280291647333,9695820432668191,3096235331384818,16148813820883747356,986853588196274929,7865737775787485215,9651930037020193599,871610719]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w427,w428,w2,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 16) (nx := stop_x_6) (decHints stop_P 8 [14245799607468246000,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 17 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w260,w15,w6,w7,w27,w93,w411],[w260,w6,w7,w1,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 171 [71700437689641915,15090471304553216988,1238827576827440414,1242182890462190550,16221470108509266381,13950757516689685861,14031440463920900528,3526532000771744432,17055343724216300559,9303540800274090416,1260182695357429837,12831173226215774232,14610429440933645092,16057533812632373191,12394527068422630446,13942207863403233964,2183027882912218135]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w86,w260,w6,w7,w27,w93,w411],[w50,w260,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 184 [1995396661618938545,1639852455957893313,2216312049671279377,14042538240499257852,1098346982099439852,14050156283470872086,11284942405788623151,13479568686741834181,15050697824533288645,5799287458467595969,9807102479893805981,13951054100072143953,1856525081794034121,941565777676422529,5823459437953161233,15696088393963779451,13391366884252781840,129479603]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w421,w2,w6,w7,w27,w93,w411],[w2,w15,w7,w1,w27,w93,w411],[w427,w2,w15,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 246 [3151406741531143100,7365133614527690257,76960362316633776,13599768335224965888,7770605378061134785,1446008703883852846,450663708216071697,1590163467468251622,1854552172954468673,14639428124601064229,14671544295032033691,4688042477910465483,4257049736043806964,2676586377559217073,14119626113116664869,10464980235595264658,13528195130611153723,10093002610021858215,2478670855007361381,11124795068674451386,461148112227024026]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w16,w6,w7,w1,w27,w93,w411],[w50,w2,w7,w1,w27,w93,w411],[w2,w6,w429,w7,w1,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 266 [12837988595001920667,14533337758659820732,11172475822416703680,14445326750283734028,9351755992859626617,2027958817404340252,2428004187181359538,2025541620714490639,15524712160029962695,14351599234130605861,17421262309384569284,5931539045646556625,12275199651320925364,8237687605151770021,15136864502186832418,17454581129397014772,5931894188779041296,8246781580553824850,13352398071227724434,11226237554828854195,12689738234148412363,1969570252695540916,1260140500901120795,6565099931882365564,3255288454513472091,10390650647532477275,604987]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w427,w2,w6,w7,w1,w27,w93,w411],[w2,w6,w7,w422,w1,w27,w93,w411],[w2,w6,w7,w422,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 244 [2468291970130977435,13912237381180862736,986900811512695591,17472596716333171202,17632193265919406037,2967690881788551888,11180517092425347074,14691864284077542975,15513575834962999259,12847512026449713023,5425621135217135380,15765636449522751427,17579158322281521018,15541212922931727143,12685235731085264058,17633861649698917122,17874505653473707904,21111169777097489,3479878467837198576,5404339299857538832,12324857303892938752,16189605789810165424,5417273660066697713]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w430,w2,w6,w7,w27,w93,w411],[w2,w6,w7,w431,w27,w93,w411],[w86,w2,w6,w429,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 225 [3098488641223131824,12684019923907444779,12961477834889169594,2481571222030158600,13292499509341554552,16150385568264641313,1153235989592128977,1156020684472890080,3463602439092014593,4702040654469140801,12683281417209032752,12683528254818811918,300626415299350,4702040586789105803,5412030543868665345,123204366957747019,1092702529352601651,1969778500208344762,10093003184803617626,3368325946076625442]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w86,w427,w2,w6,w7,w27,w93,w411],[w432,w2,w6,w7,w27,w93,w411],[w50,w2,w6,w98,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 215 [2306406110316404993,2536406389122802274,2265893225232503296,3364905876814107174,13996100135232154127,13045523725965992899,30212403241167616,1889717070441387,23046384531320837,9761683403836866053,5790039605935575520,10643053882968980304,11780145017908142560,6854463216648403998,13387417905142266624,18061712795715484111,15383024297496153952,11914619416279634193,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w2,w6,w98,w7,w27,w93,w411],[w427,w50,w2,w6,w7,w27,w93,w411],[w2,w6,w7,w419,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 263 [16144000244361900768,13904758309404028959,32175268594400379,3472293427058573435,482073222526470064,18031463406832225086,17429100544268558577,18130483168493214193,1233277641591725307,2458968229943006493,3183101251426167402,4335413362102502192,8887772104585320178,17488040440506745242,3958857771737164657,165225831461884427,4835936024503914754,1445678231164371451,17295144182634254612,7732134300739309536,3797414123942910641,10079329413217783552,5404672776509382898,1200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w433,w2,w6,w7,w27,w93,w411],[w92,w2,w6,w7,w434,w27,w93,w411],[w2,w6,w7,w434,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 274 [12984207169918010037,1923436511788923740,11889561529556055211,365919203694578491,8863092519178864032,4689396275849739017,6057715417340803857,1194497593959274416,16175526541410779515,1080971345337913010,17293858793108550898,17515370330452062210,1232629563633442625,2319102488538722525,3107677442154700832,3364189930965180592,3655545721112866848,17442285291132152594,4969516515367520052,1058909007107522567,1993729804680765872,1950127577708802731,12682966179905216559,1058604305752198846]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w92,w2,w424,w6,w7,w27,w93,w411],[w2,w424,w6,w7,w27,w93,w411],[w2,w6,w429,w7,w435,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 212 [16148506414052127456,733984416049652210,3681237360977132294,15111321802842943489,6936093317398655414,15783800278052156718,16577221422139592816,5882654852542345363,1615572588588086528,13309697362057639478,2279659443952526995,4268165490860351998,16589945690250697305,12805106061740293009,1954087593306316301,4268005188283003423,9552947882689712,12682220024248897680,1973691205324821201,634375439152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w2,w6,w7,w435,w27,w93,w411],[w436,w2,w6,w429,w7,w27,w93,w411],[w427,w2,w6,w429,w7,w27,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 244 [13198767219007324167,986489576312277762,652376189050749019,2447548070632683690,21251393077346847,1096850274033179015,339089531862366748,8483295619609762458,14834061238905771,13020039063686104823,5405639360151428868,4518433460892094944,4291986527320651791,6126304729193384251,4251427852474912539,10416826539689553979,11386000406119768299,6124989915127435269,8031028329877599522,361751665973105078,12950423044947772677,147]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w427,w2,w6,w423,w7,w27,w93,w411],[w2,w6,w423,w7,w27,w93,w411],[w427,w2,w437,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 17) (nx := stop_x_7) (decHints stop_P 218 [270351222880585696,6776825659294485295,17848669123521490722,10589570550779882674,54599119435673644,3134699041267413115,16903551842365616,8205799373031866491,9225755260392437624,4013705313286291579,12355532697793691576,17798286971454797995,4340374345428285633,1982412526284639023,3403808656993225759,8880023175828276168,630803453081534736,28743464900640518,3702739227831153462,7366829208321496006,26208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 34 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w260,w6,w7,w27,w93,w411],[w2,w15,w6,w7,w27,w93,w411],[w2,w6,w7,w1,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 34) (nx := stop_x_8) (decHints stop_P 252 [14825038718641618475,16387733859015389967,2228189115315252929,13524841759559303651,14677439829670673858,14681114376325155773,14829154881310149565,12990866349587549117,7212147201725786911,5238120936813445907,1243350019452718127,11822305348730052884,1496026117498207590,892793283908801558,921844614959926475,12876003251337105195,14631292542018318524,12739891470040550668,69599433734271180,17858979583743819703,8848100423449738372,13479129088161237204,12442584848782193844,15471755121904385807,7745254212329003703,8212090390201892127,17837540465032888079,8970462911193251056,5200211283837]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w86,w2,w6,w7,w27,w93,w411],[w50,w2,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 34) (nx := stop_x_8) (decHints stop_P 196 [4696071384361128625,12329362003489408220,4698085853643413169,14739470343885392892,14470378726741302465,18216090232968524028,4689403963525664204,17586912923035495185,18229694930092813185,16353128885303463471,18089828494592441596,14145013685833956107,985069599694696925,13055837148510363051,15073452568094145335,18081865846899726521,1100005270989241152,4744910599893610972,15047044901970082683,15073443771859050960,15047037429597837785,8907410959288619217]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w2,w363,w6,w7,w27,w93,w411],[w92,w2,w6,w7,w27,w93,w411],[w2,w6,w429,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 34) (nx := stop_x_8) (decHints stop_P 272 [1441445530626097841,987382337095184603,17600529088201830619,4858005973431136646,1446270419602195475,4905568151460189204,1449650977582756881,12685233532054922004,17340821671764833074,13497084333319221105,3942545575016860346,7885111392139137076,3477019764178224900,14192096367545998142,15512440985354981188,15123965427647894605,12685990180523662669,12743790612980960002,17582212216570043149,1127358980096421846,16369850111105860091,15469921066492228337,217284848697150130,3291902185474596655,2177958400531247834,8106383661]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w427,w2,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 34) (nx := stop_x_8) (decHints stop_P 86 [9169376123279835824,230601121065867248,4555024656748981355,2272920045035319344,986529170242351603,15049637646047559724,9159807156330910207,18235023158864130755,3599188658325695537,2174145925039062287,483]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 9 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w6,w7,w27,w93,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 9) (nx := stop_x_9) (decHints stop_P 33 [17514443279674748427,3823392991354768704,3715735665710251987,10031968172399702031,3]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17940317556076957443
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 10) (p3 := 58) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129105__k13

theorem PEqualNP.Outside.V_meta_129105__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940317556076957443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940317556076957443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129105__k13.upper, PEqualNP.Outside.V_meta_129105__k13.lower⟩
