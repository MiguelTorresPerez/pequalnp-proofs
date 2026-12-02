import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128893__k13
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
def w0 : Nat := 11574427654092267680
def w1 : Nat := 13889313184910721216
def w2 : Nat := 3472328296227680304
def w3 : Nat := 5787213827046133840
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17361641481138401520
def w6 : Nat := 12297829382473034410
def w7 : Nat := 5497853135693827148
def w8 : Nat := 9838263505978427528
def w9 : Nat := 4919131752989213764
def w10 : Nat := 5832250510525092080
def w11 : Nat := 18374966859414961920
def w12 : Nat := 14766965554206919918
def w13 : Nat := 12249977906276641280
def w14 : Nat := 47851476196393130
def w15 : Nat := 3674993371882992384
def w16 : Nat := 17216961135462248174
def w17 : Nat := 18085043209519168250
def w18 : Nat := 723401728380766730
def w19 : Nat := 18229723555195321596
def w20 : Nat := 17506321826814554866
def w21 : Nat := 12153149036796881064
def w22 : Nat := 2459565876494606882
def w23 : Nat := 868082074056920076
def w24 : Nat := 18429010879589711808
def w25 : Nat := 4539697694678990592
def w26 : Nat := 18158790778715962368
def w27 : Nat := 70932776479359228
def w28 : Nat := 17365019232399323388
def w29 : Nat := 17307597460963651632
def w30 : Nat := 14754017507706719424
def w31 : Nat := 3688504376926679856
def w32 : Nat := 14699973487531969536
def w33 : Nat := 18432388630850633676
def w34 : Nat := 57421771435671756
def w35 : Nat := 17294086455919964160
def w36 : Nat := 18442521884633399280
def w37 : Nat := 67555025218437360
def w38 : Nat := 1080880403494997760
def w39 : Nat := 18446462603027742720
def w40 : Nat := 16204198715729174752
def w41 : Nat := 18374967890207113200
def w42 : Nat := 18374967821487636448
def w43 : Nat := 247252677353696
def w44 : Nat := 17361376567555522560
def w45 : Nat := 264913582878960
def w46 : Nat := 18374686483949813760
def w47 : Nat := 71776119077928960
def w48 : Nat := 63051356870541536
def w49 : Nat := 16203951463051821056
def w50 : Nat := 18446742978492890880
def w51 : Nat := 17361394228461047824
def w52 : Nat := 262705969688302
def w53 : Nat := 18374967881617178606
def w54 : Nat := 18374705175647490304
def w55 : Nat := 1013009672410427118
def w56 : Nat := 17216713882784894478
def w57 : Nat := 17149970090989514478
def w58 : Nat := 18446515585744318512
def w59 : Nat := 17361553176610775200
def w60 : Nat := 12297917687000660730
def w61 : Nat := 18374702976624234240
def w62 : Nat := 52982716575792
def w63 : Nat := 67818908009165040
def w64 : Nat := 18432332555757604044
def w65 : Nat := 18446650250148948650
def w66 : Nat := 18374873400926579200
def w67 : Nat := 71776849222369450
def w68 : Nat := 11574515958619894000
def w69 : Nat := 18229670572478745804
def w70 : Nat := 48038393173158570
def w71 : Nat := 18442505391958978800
def w72 : Nat := 12321754755499010730
def w73 : Nat := 18422818335611355050
def w74 : Nat := 3689292520605548544
def w75 : Nat := 280375465148160
def w76 : Nat := 4971692514797879296
def w77 : Nat := 13474975696904305408
def w78 : Nat := 6196671613727866880
def w79 : Nat := 18422537230001766400
def w80 : Nat := 6124988953138320640
def w81 : Nat := 6124900992208078080
def w82 : Nat := 12297904441321516782
def w83 : Nat := 17197558131071778816
def w84 : Nat := 17197820544983690922
def w85 : Nat := 12250052673067347456
def w86 : Nat := 18422730374681112490
def w87 : Nat := 12610271374108307200
def w88 : Nat := 4957412933946328268
def w89 : Nat := 18446649520004508160
def w90 : Nat := 14738254668489084040
def w91 : Nat := 281105609588650
def w92 : Nat := 225176545447116
def w93 : Nat := 12297641735351828480
def w94 : Nat := 14757245141270676548
def w95 : Nat := 18374967589559402410
def w96 : Nat := 18374779942438196480
def w97 : Nat := 14703351238792891404
def w98 : Nat := 868294004923223244
def w99 : Nat := 12297828652328593920
def w100 : Nat := 6148914326164296960
def w101 : Nat := 14757394382794312704
def w102 : Nat := 187647121205930
def w103 : Nat := 6148820867675914240
def w104 : Nat := 14757170082422194176
def w105 : Nat := 11719107999768421026
def w106 : Nat := 2497847057451721386
def w107 : Nat := 18226345803934399728
def w108 : Nat := 278107722415344
def w109 : Nat := 3526372316402430192
def w110 : Nat := 264965122486524
def w111 : Nat := 768438411859724970
def w112 : Nat := 922126094231669964
def w113 : Nat := 1148435428713435120
def w114 : Nat := 12295014589755599520
def w115 : Nat := 1081145317077876720
def w116 : Nat := 18442256971050520320
def w117 : Nat := 17361377598347673840
def w118 : Nat := 17361640450346250240
def w119 : Nat := 2459707163738808994
def w120 : Nat := 12297653460612549290
def w121 : Nat := 14757184152735059148
def w122 : Nat := 12249978593471408800
def w123 : Nat := 14699974312165690560
def w124 : Nat := 18446475848706886668
def w125 : Nat := 18216212550151634124
def w126 : Nat := 18446726485818470400
def w127 : Nat := 263882790727680
def w128 : Nat := 281406257299440
def w129 : Nat := 18446463633819894000
def w130 : Nat := 18446479095702163200
def w131 : Nat := 16492674420480
def w132 : Nat := 17365598692207165440
def w133 : Nat := 18446727516610621680
def w134 : Nat := 18374950366740541440
def w135 : Nat := 211930866303168
def w136 : Nat := 14757183328101338124
def w137 : Nat := 1030792151280
def w138 : Nat := 1085102528146640640
def w139 : Nat := 17361657973812822000
def w140 : Nat := 67554823086588096
def w141 : Nat := 71776995234545664
def w142 : Nat := 71776999512787968
def w143 : Nat := 4222189326831360
def w144 : Nat := 57421774844906496
def w145 : Nat := 71776123339407360
def w146 : Nat := 11596945997173944560
def w147 : Nat := 18446687779573189836
def w148 : Nat := 18446744069414584320
def w149 : Nat := 6849777172929776652
def w150 : Nat := 18446687775278235648
def w151 : Nat := 12321717519558626508
def w152 : Nat := 6849795864627448844
def w153 : Nat := 17361641478438277120
def w154 : Nat := 18446687776704316416
def w155 : Nat := 17361644789858062592
def w156 : Nat := 1085099283851480268
def w157 : Nat := 6192544042765538560
def w158 : Nat := 12317532995903859200
def w159 : Nat := 18446742978476179200
def w160 : Nat := 67555029245030640
def w161 : Nat := 71776999529499852
def w162 : Nat := 17361641481122672640
def w163 : Nat := 18446687779556477952
def w164 : Nat := 18379189031579618316
def w165 : Nat := 17361644792542458624
def w166 : Nat := 18379132956486601740
def w167 : Nat := 11596963589359988976
def w168 : Nat := 17361606087907758080
def w169 : Nat := 18442521678459240192
def w170 : Nat := 1080933184079724288
def w171 : Nat := 67607805803163888
def w172 : Nat := 17361641274964242432
def w173 : Nat := 67555093669540080
def w174 : Nat := 71777214277877760
def w175 : Nat := 18374967950353367040
def w176 : Nat := 18446744073692839680
def w177 : Nat := 71777218556133120
def w178 : Nat := 18374966855136706560
def w179 : Nat := 14757395255531667456
def w180 : Nat := 18446462598732840960
def w181 : Nat := 12321755120565660330
def w182 : Nat := 18374910784338644172
def w183 : Nat := 1085099281151364108
def w184 : Nat := 18374967074196750540
def w185 : Nat := 67554823086600432
def w186 : Nat := 71776999512801024
def w187 : Nat := 57421774858276044
def w188 : Nat := 71776123356119040
def w189 : Nat := 18446743854649507584
def w190 : Nat := 18374910780060401868
def w191 : Nat := 71833074605817600
def w192 : Nat := 57421774656159936
def w193 : Nat := 71776123103477760
def w194 : Nat := 14771750479343910912
def w195 : Nat := 18446463474906169344
def w196 : Nat := 18446686903399861452
def w197 : Nat := 57646071794420940
def w198 : Nat := 1095216725760
def w199 : Nat := 18374686479688335360
def w200 : Nat := 868926511922286348
def w201 : Nat := 14757170958595574784
def w202 : Nat := 225395588792268
def w203 : Nat := 14355443711226624
def w204 : Nat := 18226345803733856508
def w205 : Nat := 18446686903399809228
def w206 : Nat := 57646075216973004
def w207 : Nat := 17361641545562910960
def w208 : Nat := 12307399679125028608
def w209 : Nat := 12249977907702726400
def w210 : Nat := 13892690936170856640
def w211 : Nat := 9857404096456984780
def w212 : Nat := 12321567108377804800
def w213 : Nat := 6125176963905617920
def w214 : Nat := 11596769044521349360
def w215 : Nat := 17221708679502299136
def w216 : Nat := 12682009886452583628
def w217 : Nat := 5764695485306654720
def w218 : Nat := 6849777174271970316
def w219 : Nat := 11596945995831746800
def w220 : Nat := 6124988951712235520
def w221 : Nat := 18446744070840669440
def w222 : Nat := 1426085120
def w223 : Nat := 18446687778147109068
def w224 : Nat := 12176793292788203520
def w225 : Nat := 12321755117702348800
def w226 : Nat := 18229723550950883328
def w227 : Nat := 11596957052672409600
def w228 : Nat := 17361658034195005440
def w229 : Nat := 12321717515263672320
def w230 : Nat := 6125000011253022720
def w231 : Nat := 70932776462843904
def w232 : Nat := 18374966919561216000
def w233 : Nat := 18301782245926524160
def w234 : Nat := 18445899635877805824
def w235 : Nat := 6704836251368816640
def w236 : Nat := 18378344606396841984
def w237 : Nat := 67555089627217920
def w238 : Nat := 17721946005810730240
def w239 : Nat := 18442521949042179840
def w240 : Nat := 54044024204488944
def w241 : Nat := 18389322297992282112
def w242 : Nat := 14771750479360622592
def w243 : Nat := 4278255360
def w244 : Nat := 6125026554150912000
def w245 : Nat := 18446556058647287040
def w246 : Nat := 1152654100211371212
def w247 : Nat := 1085099285193673932
def w248 : Nat := 17361641477096079360
def w249 : Nat := 18446687775530880012
def w250 : Nat := 4042322160
def w251 : Nat := 18374967074180038656
def w252 : Nat := 18446687775294947532
def w253 : Nat := 18446706468401992960
def w254 : Nat := 6124970260014563328
def w255 : Nat := 18693123757312
def w256 : Nat := 17361588494379515904
def w257 : Nat := 52986758885616
def w258 : Nat := 18374910780043689984
def w259 : Nat := 56079371271936
def w260 : Nat := 6125139361466941440
def w261 : Nat := 18374967735588290508
def w262 : Nat := 18374967731310034944
def w263 : Nat := 15982430649738876160
def w264 : Nat := 18432388849880596224
def w265 : Nat := 15042252279811952640
def w266 : Nat := 15982393047300199680
def w267 : Nat := 17348130476082130944
def w268 : Nat := 18432388630837264128
def w269 : Nat := 12321473641299487486
def w270 : Nat := 18375811292951740416
def w271 : Nat := 70932780707282172
def w272 : Nat := 6126114870225294596
def w273 : Nat := 18378344606649290508
def w274 : Nat := 18378344610675883788
def w275 : Nat := 12252229740450589192
def w276 : Nat := 12249977906287782570
def w277 : Nat := 71777218320199920
def w278 : Nat := 18378344606598958092
def w279 : Nat := 18446742978492825600
def w280 : Nat := 18446686903383149568
def w281 : Nat := 72057589742960640
def w282 : Nat := 18389322302270537472
def w283 : Nat := 57646071794420736
def w284 : Nat := 72057589743025920
def w285 : Nat := 14714328930387545088
def w286 : Nat := 1084258154755919628
def w287 : Nat := 6148914691230946560
def w288 : Nat := 1084258158795096012
def w289 : Nat := 18432388626811457292
def w290 : Nat := 72056494526365440
def w291 : Nat := 14699973487545339084
def w292 : Nat := 18432388626559008768
def w293 : Nat := 12316969972951591662
def w294 : Nat := 57420898684947660
def w295 : Nat := 67553998452879600
def w296 : Nat := 6124989318210540800
def w297 : Nat := 18374967954631622400
def w298 : Nat := 18446463698244403200
def w299 : Nat := 17361588498421825728
def w300 : Nat := 4294954188
def w301 : Nat := 18374910784321932288
def w302 : Nat := 1152654099942998016
def w303 : Nat := 17365810670586495180
def w304 : Nat := 1080880407521591040
def w305 : Nat := 71833289370894336
def w306 : Nat := 71776999277838540
def w307 : Nat := 18374966855388368640
def w308 : Nat := 18374910784337673456
def w309 : Nat := 71776999277850876
def w310 : Nat := 12321755047556786926
def w311 : Nat := 71776995251257548
def w312 : Nat := 12321755047551216298
def w313 : Nat := 18446744069431296204
def w314 : Nat := 12297829382478605038
def w315 : Nat := 16711884
def w316 : Nat := 18442521897266639088
def w317 : Nat := 18442521884381737200
def w318 : Nat := 18442465603130278080
def w319 : Nat := 4222176442911756
def w320 : Nat := 57421771422302208
def w321 : Nat := 9857404096452528264
def w322 : Nat := 12321717518126975112
def w323 : Nat := 71776119061217280
def w324 : Nat := 18374914078830235392
def w325 : Nat := 18442518585846853872
def w326 : Nat := 6148914618216502528
def w327 : Nat := 54044230362919152
def w328 : Nat := 18389322078948950016
def w329 : Nat := 14757451549668016128
def w330 : Nat := 18374967731310087372
def w331 : Nat := 57421990465634304
def w332 : Nat := 9857441698891213482
def w333 : Nat := 6144129543612421376
def w334 : Nat := 18432107379198787584
def w335 : Nat := 6148914689804861440
def w336 : Nat := 17361658038237327600
def w337 : Nat := 281470681743360
def w338 : Nat := 14754017508313854192
def w339 : Nat := 4222193117491440
def w340 : Nat := 4222189075169280
def w341 : Nat := 1095216722160
def w342 : Nat := 1099258982640
def w343 : Nat := 18442520853589524480
def w344 : Nat := 18442521880339415040
def w345 : Nat := 18446742974197923840
def w346 : Nat := 14771750483638865100
def w347 : Nat := 18446463479201123532
def w348 : Nat := 18389041704342847488
def w349 : Nat := 14771750701823216844
def w350 : Nat := 1095216660480
def w351 : Nat := 264978007388400
def w352 : Nat := 14771750702678867916
def w353 : Nat := 14699973484122734796
def w354 : Nat := 57421775700557568
def w355 : Nat := 1099494915840
def w356 : Nat := 17361652540679191290
def w357 : Nat := 12321754755493440170
def w358 : Nat := 12316969972947135146
def w359 : Nat := 18374686483966525440
def w360 : Nat := 14714328930400914636
def w361 : Nat := 18374967953216678570
def w362 : Nat := 23925738092625920
def w363 : Nat := 18446744072277895850
def w364 : Nat := 18446537369818448896
def w365 : Nat := 9857478863247690956
def w366 : Nat := 15042252281972052160
def w367 : Nat := 940140767623253260
def w368 : Nat := 15982393045874114560
def w369 : Nat := 18446556061516103680
def w370 : Nat := 9857404097597852876
def w371 : Nat := 14757395256672535552
def w372 : Nat := 281470681765120
def w373 : Nat := 1085102592402392320
def w374 : Nat := 18446674533894045888
def w375 : Nat := 12176793295623334140
def w376 : Nat := 6704836252929907980
def w377 : Nat := 18446686903399861248
def w378 : Nat := 57646071807790284
def w379 : Nat := 12321717518132545740
def w380 : Nat := 6125139362893061580
def w381 : Nat := 3435973836
def w382 : Nat := 18446462603027795148
def w383 : Nat := 14757395255531719884
def w384 : Nat := 6125176965331703040
def w385 : Nat := 13889313185719185648
def w386 : Nat := 14757395258765525184
def w387 : Nat := 281470681805040
def w388 : Nat := 14757395258954271744
def w389 : Nat := 281470681808640
def w390 : Nat := 1085102592570167040
def w391 : Nat := 18158790778732477692
def w392 : Nat := 18432388629994982604
def w393 : Nat := 936481537074662412
def w394 : Nat := 57646071794368512
def w395 : Nat := 14699749187173272780
def w396 : Nat := 72056494543077120
def w397 : Nat := 18374967954631557120
def w398 : Nat := 18446462603011031040
def w399 : Nat := 14771750701809847296
def w400 : Nat := 18432332555744182272
def w401 : Nat := 14699973488404319232
def w402 : Nat := 18374966859431673600
def w403 : Nat := 6144129543616877892
def w404 : Nat := 18446742974197989120
def w405 : Nat := 57421775713927116
def w406 : Nat := 14699974360282693632
def w407 : Nat := 57421775717204172
def w408 : Nat := 14771750698387243008
def w409 : Nat := 17361657969770561280
def w410 : Nat := 280379507408880
def w411 : Nat := 17294086662078394416
def w412 : Nat := 6124989245196096836
def w413 : Nat := 72001514649944064
def w414 : Nat := 72001514649996492
def w415 : Nat := 14757394382780943360
def w416 : Nat := 280379743338240
def w417 : Nat := 12321755120570116846
def w418 : Nat := 6124988953142777156
def w419 : Nat := 14699973487545338880
def w420 : Nat := 57421771422302412
def w421 : Nat := 14699973488387620608
def w422 : Nat := 6147507294877799760
def w423 : Nat := 17365863670213570800
def w424 : Nat := 12321755120570903290
def w425 : Nat := 1084258154705587212
def w426 : Nat := 188012193426090
def w427 : Nat := 12297829747545254570
def w428 : Nat := 12299236778831424170
def w429 : Nat := 4899991162510656512
def w430 : Nat := 15982393049595305420
def w431 : Nat := 93458488382720
def w432 : Nat := 17721934948970067440
def w433 : Nat := 18446744072850558156
def w434 : Nat := 18446744073456906480
def w435 : Nat := 1085102592318504960
def w436 : Nat := 1081144286285725440
def w437 : Nat := 14700029562624999168
def w438 : Nat := 18374966858559310848
def w439 : Nat := 71777214291247308
def w440 : Nat := 18374966859428331468
def w441 : Nat := 18374966855136771840
def w442 : Nat := 71777214293606640

def s0_T : Nat := 6944656592455360608
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [32,64]
def s0_QM : List Nat := [2,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w5],[w2,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [4896]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w7,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w4,w5],[w9,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [2,4,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 15897949268072258720
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (12297829382473034410,3,[3,1,2],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,3,[3,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[5,7,10,11,12,14,15],[1,2,3,4,6,8,13])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [32,128,1024,2048,4096,16384,32768]
def s3_QM : List Nat := [2,4,8,16,64,256,8192]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 127 7 7 128 4432676798593 562949953421311 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,4,5,2,3,6]]
def s3_d_3 : List (List Nat) := [[w10,w6,w4,w11],[w6,w12,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w13,w6,w4,w5,w11],[w14,w6,w4,w5,w11],[w15,w6,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 8 [1140851489]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 3 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 13 [16241915754624979424,1]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 1446803456761533460
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16]
def s4_QM : List Nat := [1,8,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w16,w17],[w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w6,w4,w17],[w9,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12306]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 17795682518166861558
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16,128]
def s5_QM : List Nat := [1,8]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 4 2 4 85 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3]]
def s5_d_1 : List (List Nat) := [[w18,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w6,w5,w19],[w18,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 8391460049216894068
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 4 2 4 85 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 13696781363038174740
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,0,2],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,2,0],false),(1085102592571150095,3,[0,3,1],false),(17361641481138401520,3,[3,0,1],true),(3689348814741910323,3,[0,3,2],false),(14757395258967641292,3,[3,0,2],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(2,0,2),(1,1,2)]),(0,[(3,0,1),(3,0,2)]),(2,[]),(0,[(1,0,2)]),(1,[(1,1,2)]),(3,[]),(4,[]),(5,[]),(0,[(3,0,1)]),(1,[(2,0,2)]),(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[2,4,9,10,12,15],[0,1,3,7,8,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,16,512,1024,4096,32768]
def s7_QM : List Nat := [1,2,8,128,256,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 13 13 63 6 6 64 1090785345 68719476735 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[7,8,3,6,11,14,13,15,0,1,2,4,5,9,10,16],[12]]
def s7_d_3 : List (List Nat) := [[w6,w16,w17,w11],[w9,w6,w17,w11],[w9,w3,w6,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 3 [2712]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w6,w4,w17,w11],[w9,w6,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 16 [8430756314120659542,15147]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 2 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 2) (nx := s7_x_4) (decHints s7_P 28 [6576577301709854480,226060694494183908]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 6365935209750747224
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64]
def s8_QM : List Nat := [1,2,4,32,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w6,w20],[w21,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w8,w6,w5],[w22,w6,w5],[w6,w5,w19],[w23,w6,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w6,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4328025282327886864
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2),(0,3,0)]),(1,[]),(0,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,10,11,13],[0,1,2,3,5,6,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,1024,2048,8192]
def s9_QM : List Nat := [1,2,4,8,32,64,128,256,512,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 12 12 2047 4 11 2048 8594130945 17592186044415 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[2,3,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s9_d_3 : List (List Nat) := [[w6,w4,w5,w24],[w25,w6,w4,w5],[w6,w4,w5,w26],[w27,w6,w4,w5],[w23,w2,w6,w11],[w6,w4,w28,w11],[w6,w4,w29,w11],[w6,w30,w5,w11],[w31,w6,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [6923]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 9 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w6,w1,w4,w5,w11],[w6,w4,w5,w19,w11],[w23,w6,w4,w5,w11],[w2,w6,w4,w5,w11],[w6,w32,w4,w5,w11],[w6,w4,w5,w11,w33],[w34,w6,w4,w5,w11],[w15,w6,w4,w5,w11],[w6,w4,w35,w5,w11],[w6,w4,w5,w11,w36],[w37,w6,w4,w5,w11],[w38,w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (decHints s9_P 42 [1161948565484946192,6561827700540980011,10020510996285319952,155]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 12 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 12) (nx := s9_x_4) (decHints s9_P 22 [7296677324525670880,14000431208562]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 18401988869502336864
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[5,6,9,10,12],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,64,512,1024,4096]
def s10_QM : List Nat := [2,4,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 5 4 16 69905 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2016]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18427884962502737852
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,3,4,5,7,8,9,14],[0,1,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128,256,512,16384]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 8 3 8 2396745 16777215 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2016]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 18378874386302034144
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,6,[2,3,0,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[5,6,13,14,17,18,24,29,30],[1,4,8,9,12,16,21,22])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,8192,16384,131072,262144,16777216,536870912,1073741824]
def s12_QM : List Nat := [2,16,256,512,4096,65536,2097152,4194304]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [122848]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 18378733099057832032
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14355442858917939,4,[2,4,0],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (17361641481138401520,6,[4,0,1,3],false) := mkSlice (w := 4) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (23925738098196565,4,[2,4,1],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (11574427654092267680,3,[3,4,1],true) := mkSlice (w := 5) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (67555025218437360,4,[4,0,1],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (3472328296227680304,3,[4,3,0],false) := mkSlice (w := 4) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(14355442858917939,4,[2,4,0],false),(4919131752989213764,4,[3,2,4],false),(2459565876494606882,4,[3,2,4],false),(280375465148160,4,[0,1,2],false),(6148914691236517205,6,[2,3,1,4],false),(3689348814741910323,6,[2,3,0,4],false),(17361641481138401520,6,[4,0,1,3],false),(17294086455919964160,4,[0,1,4],false),(23925738098196565,4,[2,4,1],false),(11574427654092267680,3,[3,4,1],true),(67555025218437360,4,[4,0,1],false),(1095216660735,4,[0,1,2],false),(3472328296227680304,3,[4,3,0],false)]
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,2)]),(3,[(3,0,2)]),(4,[]),(1,[(0,0,2)]),(5,[]),(6,[]),(1,[(3,1,2)]),(3,[(0,0,2)]),(7,[]),(6,[(0,0,3),(3,4,2)]),(6,[(2,0,3),(1,4,1)]),(7,[(2,0,3)]),(8,[]),(2,[(0,0,2)]),(9,[]),(10,[]),(7,[(1,1,2)]),(11,[]),(6,[(0,0,3)]),(5,[(2,0,3)]),(6,[(3,1,3),(0,1,3)]),(5,[(0,1,3)]),(7,[(0,0,3)]),(5,[(3,1,3)]),(12,[]),(6,[(3,1,3)]),(2,[]),(7,[(3,0,2)]),(6,[(1,0,3)]),(13,[]),(3,[]),(5,[(0,0,3)]),(6,[(2,0,3)]),(5,[(2,0,3),(1,4,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[5,6,13,14,17,18,19,24,25,26,28,29,30,31],[1,2,3,7,8,9,10,12,15,16,20,21,22,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,8192,16384,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s13_QM : List Nat := [2,4,8,128,256,512,1024,4096,32768,65536,1048576,2097152,4194304,8388608]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 36 36 16383 14 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,65535]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,0,1,14,7,10,6,25,3,2,13,27,32,16,23,19],[28,5,9,22,24,8,15,36,21,12,17,18,67,37,39,40],[41,45,47,48,26,33,34,38,42,43,44,46,49,51,52,53],[54,57,29,63,64,50,20,56,30,60,61,62,65,66,68,35],[69,55,58,59,31,96,72,73,11,101,99,102,100,103,94,95],[97,88,104,86,107,108,90,70,71,74,113,87,91]]
def s13_d_4 : List (List Nat) := [[w6,w4,w40,w41,w39],[w6,w4,w40,w42,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5_0 : List (List Nat) := [[w43,w6,w4,w5,w11,w39],[w37,w6,w4,w40,w11,w39],[w6,w4,w40,w44,w11,w39],[w45,w6,w4,w40,w11,w39],[w6,w4,w40,w5,w46,w39],[w47,w6,w4,w40,w5,w39],[w48,w6,w4,w40,w11,w39],[w6,w4,w49,w40,w11,w39],[w43,w6,w4,w40,w11,w39],[w6,w4,w40,w46,w39],[w6,w4,w40,w11,w39,w50],[w47,w6,w4,w40,w11,w39],[w47,w6,w4,w40,w39],[w6,w4,w51,w5,w11,w39],[w52,w6,w4,w5,w53,w39],[w52,w6,w4,w5,w54,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 26 [14454732623996031521,12332088223701788338,2737]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w52,w6,w4,w5,w46,w39],[w52,w6,w4,w5,w46],[w52,w47,w6,w4,w5,w39],[w55,w6,w4,w5,w11,w39],[w6,w4,w56,w5,w11,w39],[w6,w4,w16,w5,w41,w39],[w6,w4,w57,w5,w11,w39],[w47,w6,w4,w57,w5,w39],[w6,w4,w5,w46,w39,w58],[w47,w6,w4,w5,w39,w58],[w45,w6,w4,w59,w11,w39],[w6,w4,w59,w5,w46,w39],[w47,w6,w4,w59,w5,w39],[w6,w60,w4,w5,w41,w39],[w6,w60,w4,w5,w61,w39],[w62,w6,w4,w5,w41,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 29 [17443926434011589512,4231890155360052432,537177017]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w62,w6,w4,w5,w61,w39],[w63,w6,w64,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 11 [135703932211964907,94]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ (s13_d_5_1 ++ s13_d_5_2))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 (LevelN_append s13_l_5_1 s13_l_5_2))
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 34 = s13_d_5.length := rfl
def s13_d_6_0 : List (List Nat) := [[w6,w4,w40,w5,w11,w39],[w6,w4,w40,w11,w39],[w52,w6,w4,w5,w11,w39],[w37,w6,w4,w16,w5,w11,w39],[w6,w4,w16,w44,w5,w11,w39],[w45,w6,w4,w16,w5,w11,w39],[w6,w4,w16,w5,w46,w39],[w6,w4,w16,w5,w11,w39,w50],[w47,w6,w4,w16,w5,w11,w39],[w47,w6,w4,w16,w5,w39],[w6,w4,w5,w11,w39,w58]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 282 [10995648873192048198,894822968396419720,6650704201771674412,9842784766780805608,14967354411981572489,15476268000050333373,12999154634081158832,9377287247988118876,9321795151962282270,330605357072917681,9857135514233102584,4262853120309226957,12842994150403673739,3946498743941118755,12684300535717278587,3517999749365225399,8138428153920491932,9298692440792934343,9730995329253409009,12161346320921753464,7522618521679858344,5024220435407427000,6076619774491968989,1805681846549413357,153]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w2,w6,w4,w5,w46,w39],[w47,w2,w6,w4,w5,w39],[w45,w6,w4,w5,w11,w39,w65],[w6,w4,w59,w5,w11,w39],[w6,w4,w5,w46,w39,w65],[w47,w6,w4,w5,w39,w65],[w6,w4,w5,w66,w39],[w67,w6,w4,w5,w39],[w68,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 221 [2345121083134016315,4085365998729744386,1373794848097837963,63255421609259187,9875843817657666045,12919507983147608838,13958918890582991281,16759182959934446474,10160401913918656801,266240399066758045,12937997835126410030,4259850247648342071,828856327030208571,2441991009193208280,2451614077700661282,8080020701667401248,2178025886802370862,20710849947513312,17453546200236304]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w6,w5,w69,w11,w39],[w45,w6,w60,w4,w5,w11,w39],[w62,w45,w6,w4,w5,w11,w39],[w45,w6,w4,w5,w41,w39],[w6,w4,w5,w41,w39],[w45,w6,w4,w5,w61,w39],[w6,w4,w5,w61,w39],[w45,w6,w4,w5,w46,w39],[w45,w47,w6,w4,w5,w39],[w6,w5,w11,w64,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 205 [11050529472986715577,1085638598605135963,17423241123383086914,16951828338084941616,12295453403948109583,16951820433886980611,135423144396460522,3130301912505770270,2526257647779443215,3479877218844359168,4479308364775596035,153208300400456368,3683948460252471344,13527608987758343095,3459667076294352904,835711818153015738,10572669204461496992,2440989344008364075,51005022238]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w63,w6,w4,w11,w39],[w47,w6,w4,w5,w46],[w6,w5,w46,w64,w39],[w70,w4,w5,w46,w39],[w6,w4,w46,w71,w39],[w63,w6,w4,w46,w39],[w47,w6,w4,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 146 [230249842400697899,3473084691508108832,10018167280660373536,4468102160787409698,4468340156632596963,2170824013380452834,12690645800630363104,2172710834229358083,2536228120289719264,2173884230591427552,3098509678776877538,8710050671725912560,2208418281344721182]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w6,w4,w5,w46,w39],[w47,w6,w72,w4,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 58 [13249655194952344203,3472328090214998840,9326975819787499281,8334527629393688375,119]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := ((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ (s13_d_6_3 ++ s13_d_6_4)))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) (LevelN_append s13_l_6_2 (LevelN_append s13_l_6_3 s13_l_6_4)))
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 39 = s13_d_6.length := rfl
def s13_d_7_0 : List (List Nat) := [[w6,w4,w16,w5,w11,w39],[w2,w6,w4,w5,w11,w39],[w6,w4,w5,w11,w73,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 39) (nx := s13_x_6) (decHints s13_P 185 [12963078463474131684,12962585881784641121,1970374087819347013,2454938444363224347,13889673873485168667,3372565054310075427,6082423084435467516,15397967797236670948,16520405973577980816,4991186550320673569,2556960355450241838,7356173961940330691,1445959143463806560,1230911161765060651,1229533344902290997,272]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w15,w6,w4,w5,w11,w39],[w6,w4,w5,w11,w39,w65],[w74,w6,w4,w5,w11,w39],[w6,w4,w35,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 39) (nx := s13_x_6) (decHints s13_P 248 [5990422223832396386,155868968522134099,3099058334317747776,3796835979224212489,1974437079484156720,459488521365861094,584063531748131256,3098523940818106440,12806083040933699504,15110187240774619217,6946351426557870340,5787125797223399856,10728700281291289072,5640110802250873115,7148166014803395648,3110582377931466019,1374475649690055728,3688502954786168867,3544653132273177394]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w37,w6,w4,w5,w11,w39],[w6,w4,w44,w5,w11,w39],[w45,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 39) (nx := s13_x_6) (decHints s13_P 191 [1246111806906478945,2310645749318489409,2163050400990767932,7949224841061470693,854211459018719568,16501295001224878854,4669394643264221953,5787934980804247616,23935152662188800,1968620279728636675,6589036434312382171,17084421895116313788,14822847211124902675,15009146580867206581,2235108353986858417,15001015734851931078,10301496]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w6,w4,w5,w46,w11,w39],[w6,w4,w5,w46,w39],[w6,w4,w5,w11,w39,w50],[w75,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 39) (nx := s13_x_6) (decHints s13_P 247 [17305932601767473634,2306125721147302001,76281934928617952,4468133849326420996,1312009906532929619,207447070771130384,12948477695288676608,1097631405724267449,2340791750868783109,12682895145148818191,637734392655757817,1288912121063600576,16364697933621354526,6562889334882573841,1247797612172423649,2305948631503425040,6004178188001886304,3687073847313494752,76599892092457003,135389670764778286]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w47,w6,w4,w5,w11,w39],[w47,w6,w4,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 39) (nx := s13_x_6) (decHints s13_P 115 [1250615408144265575,14340271765434995009,13940630375281134463,16216075823939088505,4192309262753511874,16282485044130421306,2018485716999336305,8083814480685595663,1364793824987776829,2849636363]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ (s13_d_7_3 ++ s13_d_7_4)))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 (LevelN_append s13_l_7_3 s13_l_7_4)))
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 16 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 16) (nx := s13_x_7) (decHints s13_P 42 [1111481243769531572,5031695359732501606,18185189895600657468,3291319391891576517]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 18446669311213812736
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[10,11,12,13,15,18,19,20,24],[2,3,4,8,9,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1024,2048,4096,8192,32768,262144,524288,1048576,16777216]
def s14_QM : List Nat := [4,8,16,256,512,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 9 6 64 285942833483841 18014398509481983 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [4064]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 13547034390470638592
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[10,11,12,13,15],[2,4,7,8,9,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1024,2048,4096,8192,32768]
def s15_QM : List Nat := [4,16,128,256,512,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 5 6 64 17043521 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 6341165033837320192
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[11,12,14],[3,4,6,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2048,4096,16384]
def s16_QM : List Nat := [8,16,64,256,512,1024,8192,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 3 8 256 65793 16777215 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2016]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 4994568197816468816
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,6,8,10,14],[0,2,5,9,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,64,256,1024,16384]
def s17_QM : List Nat := [1,4,32,512,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 5 6 64 17043521 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 6100147686926193664
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3689348814741910323,5,[0,4,3,2],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,4,1,2],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,4,3,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (6124988953138320640,4,[4,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(3689292520605548544,4,[0,3,2],false),(14757395258967641292,6,[2,0,3,4],false),(17361641481138401520,6,[1,0,3,4],false),(3689348814741910323,5,[0,4,3,2],false),(18374966859414961920,5,[0,4,1,2],false),(93823560602965,4,[1,2,3],false),(280375465148160,4,[0,1,2],false),(1085102592571150095,5,[0,4,3,1],false),(13889313184910721216,4,[0,3,4],false),(6124988953138320640,4,[4,1,2],false),(1085086035472220160,4,[0,3,1],false),(868082074056920076,4,[0,4,3],false)]
set_option maxRecDepth 16384 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2),(3,4,3)]),(1,[(1,1,2),(0,4,3)]),(1,[(2,1,2),(3,1,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[]),(7,[]),(8,[]),(1,[(0,1,2)]),(1,[(2,1,2)]),(9,[]),(10,[]),(11,[]),(2,[(0,1,2),(3,4,3)]),(1,[(1,1,2)]),(2,[(1,1,2),(0,4,3)]),(2,[(2,1,2),(3,1,2)]),(1,[(3,1,2)]),(4,[(3,1,2)]),(1,[(3,2,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(2,[(3,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[1]],[10,12,19,21,23,26,28,30],[2,3,4,5,8,11,13,14,17,18,20,22,24,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1024,4096,524288,2097152,8388608,67108864,268435456,1073741824]
def s18_QM : List Nat := [4,8,16,32,256,2048,8192,16384,131072,262144,1048576,4194304,16777216,134217728,536870912,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 32 32 65535 8 16 65536 (ofL [281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,255]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,7,5,9,6,15,4,11,10,14,8,18,13,12,16,21],[1,2,3,35,46,37,23,42,34,38,33,48,39,40,41,36],[43,44,45,22,27,47,49,50,55,31,17,19,20,59,60,61],[24,25,66,26,72,28,73,74,29,78,79,53,81,30,56,57],[58,85,82,32,51,52,62,63,64,65]]
def s18_d_5 : List (List Nat) := [[w76,w6,w77,w4,w5,w11],[w78,w6,w1,w4,w5,w11],[w6,w1,w4,w5,w11,w79],[w14,w80,w1,w4,w5,w39],[w81,w6,w4,w5,w11,w39],[w80,w82,w4,w5,w11,w39],[w80,w6,w4,w5,w61,w39],[w6,w4,w83,w84,w5,w11],[w85,w6,w4,w5,w11,w39],[w6,w4,w5,w11,w86,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 18 [725101695518595840,112614192]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 10 = s18_d_5.length := rfl
def s18_d_6_0 : List (List Nat) := [[w7,w6,w5,w11,w39],[w6,w87,w4,w5,w11,w39],[w88,w6,w5,w11,w39],[w6,w4,w5,w11,w89],[w78,w6,w4,w5,w11],[w13,w6,w1,w4,w5,w11,w39],[w6,w1,w4,w5,w11,w73,w39],[w6,w90,w5,w11,w39],[w6,w4,w5,w11,w79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 10) (nx := s18_x_5) (decHints s18_P 152 [9764331886980074978,10980257662809605895,365610047107183257,2704562794435562240,16257433805596778974,12889686970741095941,13815039639452259765,8223192189445193669,13197555439728206631,16437736090027590432,7716319957262409217,12742580767377842539,2181626143008123718,1505]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w91,w6,w4,w5,w11],[w14,w80,w4,w5,w39],[w14,w6,w1,w4,w5,w11,w39],[w80,w6,w1,w4,w5,w11,w39],[w92,w80,w6,w4,w5,w11,w39],[w92,w93,w6,w4,w5,w11],[w6,w94,w5,w11,w39],[w6,w4,w5,w95,w39],[w6,w4,w5,w96,w39],[w6,w4,w84,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 10) (nx := s18_x_5) (decHints s18_P 156 [6774561820252327904,13370650421435109861,12814914338832684983,10027108568935791383,13380918296025985563,2162027000255005722,405632676149594629,136689232040038882,16554670577439317505,18304284054380216577,10529991120979617024,2453090365325124137,72553589934417536,46]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w6,w97,w5,w11,w39],[w98,w6,w5,w11,w39],[w6,w82,w4,w5,w11,w39],[w6,w4,w5,w61,w11,w39],[w92,w47,w6,w4,w5,w11],[w99,w4,w5,w11,w39],[w100,w4,w5,w11,w39],[w6,w101,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 10) (nx := s18_x_5) (decHints s18_P 176 [11394634952893497826,8709435977223927928,8104359599714460039,120208858438361200,11188116330079531520,4328240864254165761,14128724600136897,2164655150059776104,1382913774865879306,3316304288509136901,6773745896403615233,9079791065419235813,6476772207583187426,98586654]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2))
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 27 = s18_d_6.length := rfl
def s18_d_7_0 : List (List Nat) := [[w8,w6,w4,w5,w11,w39],[w9,w6,w4,w5,w11,w39],[w13,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_0 : LevelN true s18_T 7 s18_d_7_0 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 187 [15574118652132401635,2459002956606087714,135454435665133104,506540153119105822,2748922156843998727,2450558793204113960,4268136167467328258,3615882656092295569,16172549928821842723,2383296126166113809,1501969585749983707,1495495249588511121,15184651271784180523,10570277159747424949,6166852]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_1 : List (List Nat) := [[w6,w4,w5,w11,w73,w39],[w14,w6,w4,w5,w11,w39],[w80,w6,w4,w5,w11,w39],[w93,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_1 : LevelN true s18_T 7 s18_d_7_1 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 276 [4689392428909637809,4663143981635422532,12845122778189313035,15313052421604848688,4891377682946213447,1423212266959147284,1592042341545390654,12758980323413399574,1971483845518561713,1950534844252691341,5419152601505468900,661493230320784019,1265953038140510473,13171358864046821700,8956275048551070148,11822258919870581067,7025932289324474385,77019764120191329,14992764638963044369,11892229809558390026,117094766008603045]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_2 : List (List Nat) := [[w6,w4,w5,w11,w39,w65],[w102,w6,w4,w5,w11,w39],[w103,w6,w4,w5,w11,w39],[w6,w1,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_2 : LevelN true s18_T 7 s18_d_7_2 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 199 [3161548791482290656,434647949716234288,3314981382571034112,16189349957800559105,883234175162123873,1360190531228701152,2729202127738920160,1261396442046542129,7930857640087851329,721998502283968794,720875014616063498,2189280630967247377,2176982309840677803,8224261361801261602,528171051213539]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_3 : List (List Nat) := [[w6,w32,w4,w5,w11,w39],[w34,w6,w4,w5,w11,w39],[w6,w104,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_3 : LevelN true s18_T 7 s18_d_7_3 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 190 [8727468318776934946,2459848433385903031,153687683195479590,12818127666962178531,2441074626314662835,2765740351382759714,2459002931134693926,3593905803529170480,506448746841518638,2513890478011850247,16299144839821137777,2468574017958061665,8463727312530432930,81074849552]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_4 : List (List Nat) := [[w92,w6,w4,w5,w11,w39],[w6,w4,w5,w46,w11,w39],[w6,w4,w5,w11,w39,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_4 : LevelN true s18_T 7 s18_d_7_4 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 178 [2459848382261293602,3535081771096352294,16184538214102954318,8463721868039429681,1157721709851182928,2328397222799999742,1734414310390702129,281588060788758,1518240913019896081,220396049997763605,364513178694912302,9430625710885765635,16159021428444782832,122899]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7_5 : List (List Nat) := [[w75,w6,w4,w5,w11,w39],[w47,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7_5 : LevelN true s18_T 7 s18_d_7_5 := levelStep_fast (nl := 27) (nx := s18_x_6) (decHints s18_P 113 [2319406722361368576,5858621266921021440,16149448533146157393,9304490917213638726,76579954090926433,12734785222147639521,14261863025799641867,288231550572560670]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_d_7 : List (List Nat) := ((s18_d_7_0 ++ (s18_d_7_1 ++ s18_d_7_2)) ++ (s18_d_7_3 ++ (s18_d_7_4 ++ s18_d_7_5)))
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := (LevelN_append (LevelN_append s18_l_7_0 (LevelN_append s18_l_7_1 s18_l_7_2)) (LevelN_append s18_l_7_3 (LevelN_append s18_l_7_4 s18_l_7_5)))
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 19 = s18_d_7.length := rfl
def s18_d_8 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 19) (nx := s18_x_7) (decHints s18_P 40 [13407047388656515087,12953128571910801597,4157803455640778300,7930677381827619599,3434876076]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 17583447147272270852
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[2,10,12,14],[0,3,6,8,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,1024,4096,16384]
def s19_QM : List Nat := [1,8,64,256,512]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 4 5 32 33825 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 6138499958182008112
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,256,4096]
def s20_QM : List Nat := [1,64,512,8192]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 17566558390967661512
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,6,9,12,15],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,512,4096,32768]
def s21_QM : List Nat := [2,4,16,2048]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 5 4 16 69905 1048575 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1504]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 17872807838624577544
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,2048,8192,16384]
def s22_QM : List Nat := [2,4,128,256]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 18326552424675081812
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,512]
def s23_QM : List Nat := [1,2,8,256]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 3 4 16 273 4095 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 18298140133673667968
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (12297829382473034410,6,[3,4,1,2],false) := mkSlice (w := 1) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14757395258967641292,5,[0,2,4,3],false) := mkSlice (w := 2) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (187647121205930,4,[2,3,1],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (18374966859414961920,4,[4,1,0,2],true) := mkSlice (w := 8) s24_B s20_B s20_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false),(12297829382473034410,6,[3,4,1,2],false),(14757395258967641292,5,[0,2,4,3],false),(3674993371882992384,3,[4,2,0],true),(225176545447116,4,[2,0,3],false),(187647121205930,4,[2,3,1],false),(4919131752989213764,3,[2,4,3],false),(1229782938247303441,3,[2,4,3],false),(18374966859414961920,4,[4,1,0,2],true)]
set_option maxRecDepth 16384 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,3)]),(2,[(0,0,1)]),(3,[]),(4,[(0,0,1)]),(4,[]),(5,[]),(1,[(0,0,2)]),(2,[(2,0,3)]),(4,[(2,1,2)]),(2,[]),(1,[]),(6,[]),(7,[]),(1,[(0,0,3),(1,4,2)]),(1,[(0,0,3),(3,4,2)]),(1,[(1,0,3),(2,4,1)]),(1,[(2,0,3),(1,4,1)]),(8,[]),(1,[(0,2,3)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(1,[(3,1,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[7,8,10,11,21,22,24,26,27,28,29,31],[0,1,3,5,6,9,12,13,15,16,17,18,19,25])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,256,1024,2048,2097152,4194304,16777216,67108864,134217728,268435456,536870912,2147483648]
def s24_QM : List Nat := [1,2,8,32,64,512,4096,8192,32768,65536,131072,262144,524288,33554432]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 26 26 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[6,10,0,11,5,18,12,3,25,17,33,37,44,22,26,29],[34,38,46,47,49,21,7,27,28,31,35,36,39,48,50,70],[30,32,40,41,42,43,45,52,53,54,19,64,1,2,8,13],[51,55,20,23,58,59,60,66,67,68,69,73,74,4,9,14],[15,16,56,57,24,61,62,63,65,71,72,75,76,77,78,79],[80,81,82,83,84]]
def s24_d_4_0 : List (List Nat) := [[w45,w105,w4,w5,w11],[w38,w106,w4,w5,w39],[w45,w106,w4,w5,w11],[w45,w6,w4,w107,w11],[w108,w6,w4,w5,w11],[w45,w109,w6,w4,w11],[w110,w6,w4,w5,w11],[w111,w38,w4,w5,w39],[w111,w4,w5,w36,w39],[w111,w4,w44,w5,w11],[w45,w111,w4,w5,w11],[w112,w38,w6,w5,w39],[w112,w6,w44,w5,w11],[w45,w112,w6,w5,w11],[w113,w6,w4,w5,w39],[w114,w4,w44,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w45,w114,w4,w5,w11],[w6,w30,w44,w5,w11],[w45,w6,w30,w5,w11],[w115,w6,w4,w5,w11],[w6,w4,w5,w11,w116],[w37,w38,w6,w4,w44],[w38,w6,w4,w117,w39],[w45,w6,w4,w118,w11],[w45,w6,w4,w117,w11],[w45,w119,w4,w5,w11],[w45,w120,w4,w5,w11],[w45,w6,w121,w5,w11],[w45,w122,w4,w5,w11],[w45,w6,w123,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (s24_d_4_0 ++ s24_d_4_1)
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append s24_l_4_0 s24_l_4_1)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 30 = s24_d_4.length := rfl
def s24_d_5_0 : List (List Nat) := [[w45,w6,w1,w4,w5,w11],[w105,w4,w5,w11,w39],[w6,w4,w5,w11,w124],[w45,w23,w6,w4,w5,w11],[w106,w4,w5,w11,w39],[w6,w4,w5,w107,w11,w39],[w109,w6,w4,w5,w11,w39],[w38,w6,w32,w4,w5,w39],[w45,w6,w32,w4,w5,w11],[w6,w4,w5,w28,w11,w39],[w6,w4,w29,w5,w11,w39],[w34,w38,w6,w4,w5,w39],[w45,w34,w6,w4,w5,w11],[w111,w4,w35,w5,w11,w39],[w111,w4,w5,w11,w39],[w6,w35,w5,w125,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 30) (nx := s24_x_4) (decHints s24_P 62 [4260671523237208530,15184866574034272322,12887948620613276275,13023760083865132036,13144403550339820558,2628772494245]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w112,w6,w35,w5,w11,w39],[w112,w6,w5,w11,w39],[w38,w6,w4,w35,w5,w39],[w6,w4,w5,w11,w39,w126],[w127,w6,w4,w5,w11,w39],[w6,w4,w35,w5,w36,w39],[w6,w4,w35,w44,w5,w11],[w45,w6,w4,w35,w5,w11],[w114,w4,w5,w11,w39],[w6,w30,w5,w11,w39],[w6,w4,w44,w5,w11,w36],[w45,w6,w4,w5,w11,w36],[w75,w6,w4,w5,w36,w39],[w128,w6,w4,w5,w11,w39],[w128,w6,w4,w5,w11],[w6,w4,w5,w11,w39,w129]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 30) (nx := s24_x_4) (decHints s24_P 51 [14317144847135101169,12717168855524358705,11280504537699347279,8916083553131539554,1705823575322780]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w37,w38,w6,w4,w5,w39],[w37,w6,w4,w44,w5,w11],[w45,w37,w6,w4,w5,w11],[w38,w6,w4,w5,w11,w130],[w6,w4,w5,w11,w39,w130],[w6,w4,w5,w11,w130],[w131,w6,w4,w5,w11,w39],[w38,w6,w4,w5,w132,w11],[w38,w6,w4,w44,w5,w11],[w45,w38,w6,w4,w5,w11],[w38,w6,w4,w5,w39,w50],[w75,w38,w6,w4,w5,w39],[w45,w6,w4,w5,w11,w133],[w6,w4,w5,w134,w11,w39],[w6,w4,w5,w61,w11,w39],[w45,w6,w4,w5,w11,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 30) (nx := s24_x_4) (decHints s24_P 20 [13238770950386453372,171082283748296]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := [[w45,w75,w6,w4,w5,w11],[w135,w45,w6,w4,w5,w11],[w45,w6,w136,w4,w5,w11],[w127,w45,w6,w4,w5,w11],[w45,w6,w4,w5,w11,w41],[w137,w45,w6,w4,w5,w11],[w45,w6,w4,w5,w61,w11],[w6,w4,w118,w5,w11,w39],[w138,w6,w4,w5,w11,w39],[w6,w4,w5,w139,w11,w39],[w6,w4,w117,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 30) (nx := s24_x_4) (decHints s24_P 30 [14109149588171539397,11074353778184711438,16152265984]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := ((s24_d_5_0 ++ s24_d_5_1) ++ (s24_d_5_2 ++ s24_d_5_3))
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append s24_l_5_0 s24_l_5_1) (LevelN_append s24_l_5_2 s24_l_5_3))
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 59 = s24_d_5.length := rfl
def s24_d_6_0 : List (List Nat) := [[w6,w1,w4,w5,w11,w39],[w23,w6,w4,w5,w11,w39],[w6,w32,w4,w5,w11,w39],[w34,w6,w4,w5,w11,w39],[w6,w4,w35,w5,w11,w39],[w6,w4,w5,w11,w36,w39],[w37,w6,w4,w5,w11,w39],[w38,w6,w4,w5,w11,w39],[w6,w4,w44,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 59) (nx := s24_x_5) (decHints s24_P 269 [2675438491298415612,2466636831459918855,8237665440828826419,2441268894406390816,2547959537573606465,4616590040843336561,2716980373129073156,4616484492022021427,815451845657170436,13962912236972979892,13065413780556223031,13958160135118127793,3833624747779652018,6390978549956892469,426809926049147733,1235731568345404752,10445823912055253842,1235731686085729621,1130678448980866386,12734524066389618908,18307096054758481233,15907492202813973512,3290]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w6,w4,w5,w11,w39,w133],[w45,w6,w4,w5,w11,w39],[w45,w6,w4,w5,w11],[w6,w4,w5,w11,w39,w50],[w75,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 59) (nx := s24_x_5) (decHints s24_P 142 [21392184468058112,229829542520676592,346512556141068564,17298044714185933918,80858093562396688,9822900677090877184,12986982781040461888,15978169612444654404,1085038842457632768,5899803503376032240,17354655778305475376,1220754689071841425,80]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := (s24_d_6_0 ++ s24_d_6_1)
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append s24_l_6_0 s24_l_6_1)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 14 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 14) (nx := s24_x_6) (decHints s24_P 28 [5412677812935987171,13092147523508846849,1952867987663]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 18384468564026507456
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,5,[0,4,3,1],false) := mkSlice (w := 4) s25_B s21_B s21_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,5,[0,4,3,1],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[6,7,14,17,21,26,28,30,31],[2,3,4,10,12,16,18,19,20,22,23])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,128,16384,131072,2097152,67108864,268435456,1073741824,2147483648]
def s25_QM : List Nat := [4,8,16,1024,4096,65536,262144,524288,1048576,4194304,8388608]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2047 9 11 2048 (ofL [36046397799139329,268566592]) (ofL [1152921504606846975,549755813887]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2528]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 1441173871326663680
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[10,12],[2,4,8,11,13,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1024,4096]
def s26_QM : List Nat := [4,16,256,2048,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 2 6 64 65 4095 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w6,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2784]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def stop_T : Nat := 12318377203132852736
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,12,28),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4222189076152335,4,[1,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214277877760,4,[2,1,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757170082422194176,6,[5,0,2,3],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592318504960,6,[3,1,4,0],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,3,5,2],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3472328296227680304,6,[5,0,4,3],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (723401728380766730,5,[1,4,5,3],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829379609722880,5,[2,1,4,3],false) := mkSlice (w := 33) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641481138401520,7,[1,4,5,0,3],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (264913582878960,6,[5,0,1,3],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17298308644996116495,9,[1,4,5,0,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,1,4,5,3],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131752989213764,6,[4,3,5,2],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71777214294589695,5,[2,1,4,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,1,4,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476196393130,5,[2,1,4,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (868082074056920076,4,[4,5,3,0],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (23925738098196565,5,[2,1,4,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,2,1,3],true) := mkSlice (w := 48) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689292520605548544,5,[2,3,0,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (225176545447116,5,[2,3,0,5],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (217020518514230019,4,[4,5,3,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16557098929935,4,[1,5,3,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,2,4,3],true) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,1,4,0],false) := mkSlice (w := 36) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14757395256390660915,8,[4,2,3,1,0],false) := mkEqSlice (src := 1) (dst := 5) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (18446462598732906495,8,[1,2,3,4,0],false) := mkEqSlice (src := 4) (dst := 5) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1229782938247303441,5,[3,2,5,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374687579166474495,6,[2,5,1,0,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (361700864190383365,5,[3,1,4,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6148914689804861440,5,[3,2,1,4],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
def stop_Z : List SliceD := [(4222189076152335,4,[1,4,5],false),(71777214277877760,4,[2,1,4],false),(14757170082422194176,6,[5,0,2,3],false),(1085102592318504960,6,[3,1,4,0],false),(6148820867675914240,6,[1,3,5,2],false),(3472328296227680304,6,[5,0,4,3],false),(723401728380766730,5,[1,4,5,3],false),(12297829379609722880,5,[2,1,4,3],false),(17361641481138401520,7,[1,4,5,0,3],false),(264913582878960,6,[5,0,1,3],false),(17298308644996116495,9,[1,4,5,0,2],false),(12297829382473034410,6,[2,1,4,5,3],false),(4919131752989213764,6,[4,3,5,2],false),(71777214294589695,5,[2,1,4,5],false),(6148914691236517205,9,[3,1,4,5,2],false),(47851476196393130,5,[2,1,4,5],false),(868082074056920076,4,[4,5,3,0],false),(23925738098196565,5,[2,1,4,5],false),(18446462598732840960,4,[0,2,1,3],true),(3689292520605548544,5,[2,3,0,5],false),(225176545447116,5,[2,3,0,5],false),(217020518514230019,4,[4,5,3,0],false),(16557098929935,4,[1,5,3,0],false),(14757395255531667456,4,[0,2,4,3],true),(17361641477096079360,4,[3,1,4,0],false),(14757395256390660915,8,[4,2,3,1,0],false),(18446462598732906495,8,[1,2,3,4,0],false),(1229782938247303441,5,[3,2,5,4],false),(1085086035472220160,4,[1,5,3,0],false),(18374687579166474495,6,[2,5,1,0,3],false),(361700864190383365,5,[3,1,4,5],false),(6148914689804861440,5,[3,2,1,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[(0,0,3),(3,4,2)]),(3,[(0,1,2),(1,1,2)]),(3,[(2,0,3)]),(3,[(3,0,1),(3,0,2)]),(3,[(1,0,2),(1,0,1)]),(4,[(2,0,1)]),(5,[(3,1,3)]),(6,[(0,1,2)]),(7,[]),(8,[(3,3,4)]),(9,[(3,1,3)]),(6,[(3,1,2)]),(4,[(1,0,1)]),(9,[(2,2,3),(0,1,3)]),(4,[(2,1,3)]),(2,[(3,1,3)]),(5,[(3,1,3),(0,0,2)]),(9,[(3,1,3),(0,0,2)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(10,[(3,3,4)]),(11,[]),(12,[(1,1,2)]),(12,[(3,1,2)]),(3,[(0,0,3)]),(3,[(2,0,3),(3,0,2)]),(2,[(0,1,3)]),(9,[(0,1,3)]),(3,[(2,0,3),(1,0,2)]),(4,[(0,0,2)]),(9,[(0,0,2),(0,1,3)]),(13,[]),(5,[(0,1,3)]),(14,[]),(15,[(0,2,3)]),(13,[(3,0,1)]),(3,[(1,0,1)]),(3,[(2,0,3),(1,0,1)]),(16,[]),(15,[(3,0,1)]),(0,[]),(17,[]),(1,[(3,0,2)]),(3,[(3,0,2)]),(8,[(2,2,4),(3,5,3)]),(8,[(2,2,4),(1,5,3)]),(17,[(0,2,3)]),(18,[]),(2,[(1,0,3)]),(3,[(0,0,2)]),(2,[(2,0,3)]),(19,[(2,1,2)]),(2,[(1,0,3),(2,4,1)]),(2,[(2,0,3),(1,4,1)]),(20,[(2,1,2)]),(5,[(0,0,3),(3,4,2)]),(21,[]),(3,[(3,0,1)]),(22,[]),(5,[(2,0,3)]),(9,[(1,0,3),(2,4,1)]),(19,[]),(9,[(2,2,3)]),(20,[]),(9,[(0,0,3)]),(9,[(0,0,3),(3,4,2)]),(9,[(1,0,3),(0,4,2)]),(9,[(2,0,3),(1,4,1)]),(3,[(3,0,1),(2,0,3)]),(3,[(3,0,1),(1,0,2)]),(12,[(0,1,2),(3,4,3)]),(2,[(0,0,3)]),(4,[(2,1,2),(3,1,2)]),(23,[]),(3,[(1,1,2)]),(5,[(0,0,3)]),(4,[(1,1,2),(0,4,3)]),(24,[]),(10,[]),(9,[(2,2,3),(1,4,1)]),(2,[(0,0,3),(1,4,2)]),(3,[(1,0,2)]),(15,[(3,2,3)]),(9,[(2,0,2)]),(5,[(0,0,3),(1,4,2)]),(25,[(3,2,3),(2,2,3)]),(26,[(2,2,3),(3,2,3)]),(7,[(3,0,2)]),(27,[]),(6,[]),(1,[(3,0,1)]),(6,[(0,0,2)]),(14,[(3,0,2),(1,0,1)]),(14,[(2,1,4),(2,0,4)]),(14,[(1,1,2),(2,0,4)]),(14,[(0,1,2),(2,0,3)]),(14,[(2,1,2),(2,0,3)]),(10,[(2,2,4),(3,3,4)]),(14,[(0,1,2),(0,0,3)]),(14,[(2,1,2),(0,0,3)]),(14,[(2,2,4),(3,5,3)]),(14,[(0,1,2),(3,0,3)]),(10,[(3,3,4),(0,0,1)]),(14,[(0,1,2),(1,0,3)]),(14,[(0,1,3),(1,1,2)]),(10,[(3,3,4),(1,0,1)]),(14,[(2,1,2),(3,0,3)]),(10,[(2,0,1),(3,3,4)]),(14,[(2,1,2),(1,0,3)]),(14,[(3,1,3),(3,5,4)]),(12,[(0,1,2)]),(8,[(0,2,4)]),(9,[(1,0,3)]),(3,[]),(14,[(1,1,4)]),(14,[(2,1,4),(1,5,0)]),(9,[]),(2,[(2,2,3)]),(8,[(3,2,4)]),(10,[(1,0,4)]),(28,[]),(5,[(1,0,3)]),(9,[(2,0,3)]),(9,[(0,0,3),(1,4,2)]),(3,[(2,0,1)]),(15,[]),(10,[(0,0,4),(1,5,1)]),(29,[]),(3,[(0,0,2),(3,4,1)]),(2,[]),(10,[(0,1,4),(3,5,0)]),(12,[]),(17,[(0,1,3)]),(17,[(3,2,3)]),(4,[]),(15,[(3,1,3)]),(3,[(2,0,2)]),(3,[(0,0,1)]),(9,[(0,0,2)]),(9,[(0,2,3)]),(6,[(2,2,3)]),(10,[(3,0,2),(1,5,4)]),(9,[(3,0,3)]),(12,[(0,2,3)]),(2,[(0,0,2)]),(14,[(0,3,4),(3,0,3)]),(12,[(3,2,3)]),(2,[(3,0,2)]),(14,[(3,3,4),(3,0,3)]),(5,[(3,0,3)]),(25,[]),(9,[(3,0,2)]),(5,[]),(7,[(2,2,3)]),(10,[(2,0,4),(1,0,1)]),(5,[(3,0,2)]),(5,[(1,0,3),(2,4,1)]),(5,[(1,0,3),(0,4,2)]),(14,[(1,0,3),(0,5,2)]),(5,[(2,0,3),(1,4,1)]),(14,[(0,2,3),(1,5,0)]),(14,[(2,2,3),(1,5,0)]),(2,[(1,0,2)]),(10,[(0,0,1),(1,0,1)]),(2,[(3,0,3)]),(3,[(0,1,2)]),(4,[(1,1,2)]),(4,[(0,1,3)]),(10,[(1,0,1),(0,5,2)]),(10,[(1,0,1),(2,5,4)]),(30,[]),(31,[]),(26,[]),(10,[(2,0,1),(1,5,4)]),(3,[(3,1,2)]),(3,[(2,1,2)]),(4,[(0,1,2),(3,4,3)]),(12,[(1,1,2),(0,4,3)]),(14,[(0,1,3)]),(4,[(3,1,2)]),(5,[(2,0,2)]),(10,[(2,2,4),(0,2,4)]),(15,[(3,0,3)]),(14,[(3,0,2),(0,5,3)]),(7,[(2,1,3)]),(25,[(0,2,3)]),(14,[(2,0,1)]),(14,[(0,0,2)]),(14,[(3,0,1)]),(14,[(2,0,4)]),(14,[(3,0,4)]),(14,[(2,0,3)]),(14,[(0,0,3)]),(14,[(2,1,4)]),(14,[(1,0,1)]),(14,[(1,0,4)]),(14,[(2,3,4)]),(14,[(3,0,3)]),(14,[(1,0,3)]),(14,[(0,2,4),(3,5,1)]),(14,[(2,1,4),(0,0,4)]),(14,[(2,1,4),(3,3,4)]),(14,[(2,1,4),(3,0,3)]),(14,[(0,0,2),(3,5,1)]),(14,[(3,0,1),(0,0,2)]),(10,[(0,0,4)]),(14,[(0,3,4)]),(14,[(3,0,2),(3,5,3)]),(14,[(3,0,1),(3,0,2)]),(10,[(2,0,4)]),(14,[(2,0,2),(0,2,3)]),(14,[(3,0,1),(0,2,3)]),(14,[(2,0,1),(3,5,3)]),(10,[(3,1,4)]),(14,[(3,0,3),(1,0,2)]),(10,[(0,0,1)]),(10,[(1,0,1)]),(10,[(2,0,1)]),(14,[(0,1,3),(1,5,0)]),(14,[(3,0,3),(0,1,3)]),(14,[(0,1,3),(0,2,3)]),(14,[(2,1,3),(0,2,3)]),(14,[(2,2,3),(3,5,1)]),(14,[(3,2,3),(3,0,3)]),(10,[(0,2,4)]),(14,[(3,3,4),(1,0,4)]),(14,[(1,0,4),(0,5,3)]),(10,[(2,2,4)]),(14,[(1,3,4),(0,5,1)]),(14,[(1,3,4),(2,5,0)]),(14,[(0,0,3),(3,5,1)]),(14,[(0,0,3),(3,5,4)]),(14,[(1,0,3),(0,5,1)]),(14,[(1,0,3),(2,5,4)]),(14,[(2,0,3),(3,0,3)]),(26,[(0,2,3)]),(14,[(3,0,3),(1,5,4)]),(14,[(3,0,3),(2,5,4)]),(14,[(0,1,4)]),(14,[(0,0,1)]),(14,[(2,0,2)]),(14,[(0,1,2)]),(14,[(2,1,3)]),(14,[(0,0,4)]),(14,[(1,3,4)]),(14,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[1,2,3,2,1]],[11,13,14,15,25,27,28,30,31,34,35,38,39,41,43,45,47,48,49,52,53,54,55,57,59,63],[0,2,3,5,6,7,10,12,16,17,19,20,21,23,24,26,33,36,37,40,42,44,46,50,51,56,58,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2048,8192,16384,32768,33554432,134217728,268435456,1073741824,2147483648,17179869184,34359738368,274877906944,549755813888,2199023255552,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,9223372036854775808]
def stop_QM : List Nat := [1,4,8,32,64,128,1024,4096,65536,131072,524288,1048576,2097152,8388608,16777216,67108864,8589934592,68719476736,137438953472,1099511627776,4398046511104,17592186044416,70368744177664,1125899906842624,2251799813685248,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 248 248 536870911 26 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,32]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,8,17,43,12,11,115,131,10,1,23,24,31,33,25,118],[61,49,35,21,38,154,91,80,59,22,63,40,73,18,53,77],[7,45,56,52,20,50,39,136,83,99,66,127,55,30,148,42],[145,34,64,101,114,19,27,9,75,2,124,138,67,113,106,133],[123,108,140,41,79,180,36,190,48,51,126,76,69,98,197,5],[144,47,195,37,151,181,110,116,0,198,122,199,28,65,82,103],[139,146,167,117,16,44,57,102,121,135,194,141,92,147,196,276],[111,129,161,170,62,90,153,72,280,294,304,248,260,261,54,58],[279,285,303,105,134,264,265,268,281,74,287,289,291,302,305,317],[326,119,130,173,200,215,242,259,266,267,278,282,299,306,312,313],[314,315,316,327,107,157,420,422,469,249,250,258,262,269,272,274],[275,277,283,292,295,296,297,298,301,309,310,322,412,325,328,330],[421,424,361,120,381,150,479,549,208,209,214,220,251,255,257,263],[271,273,288,293,385,386,86,311,318,405,319,321,410,406,331,333],[89,97,100,346,347,350,359,149,417,169,515,530,562,571,203,231],[252,253,270,70,71,286,290,307,308,404,320,324,332,334,323,339],[340,341,342,343,351,353,360,362,376,379,393]]
def stop_d_4 : List (List Nat) := [[w140,w141,w6,w104,w11],[w142,w6,w104,w5,w11],[w143,w144,w145,w6,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 3 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w80,w146,w104,w11,w147,w148],[w80,w149,w4,w11,w39,w148],[w80,w146,w4,w11,w39,w150],[w80,w151,w104,w5,w11,w148],[w80,w152,w4,w11,w39,w148],[w80,w104,w153,w11,w147,w148],[w80,w104,w5,w11,w154,w148],[w80,w4,w155,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w156,w80,w4,w11,w39,w148],[w80,w4,w153,w11,w39,w150],[w157,w4,w5,w11,w39,w148],[w158,w4,w5,w11,w39,w148],[w34,w80,w5,w147,w159,w148],[w160,w80,w104,w11,w147,w148],[w161,w80,w104,w5,w11,w148],[w80,w104,w162,w11,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [40223]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w80,w104,w5,w11,w163,w148],[w80,w4,w11,w164,w39,w148],[w80,w4,w165,w11,w39,w148],[w80,w4,w11,w166,w39,w148],[w160,w80,w4,w11,w39,w150],[w80,w4,w162,w11,w39,w150],[w80,w167,w4,w11,w39,w150],[w80,w4,w168,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w80,w4,w5,w169,w39,w150],[w170,w80,w4,w5,w39,w150],[w171,w80,w4,w11,w39,w150],[w80,w4,w172,w11,w39,w150],[w173,w174,w6,w4,w11,w39],[w6,w4,w5,w11,w175,w163],[w160,w161,w6,w104,w11,w148],[w160,w174,w6,w104,w11,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w161,w174,w6,w104,w5,w11],[w140,w161,w6,w104,w11,w148],[w141,w161,w6,w104,w5,w11],[w161,w6,w104,w5,w11,w176],[w177,w6,w104,w5,w11,w147],[w6,w104,w5,w178,w11,w163],[w161,w6,w179,w5,w11,w180],[w181,w179,w5,w11,w180,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 9 [16133862467879063533,15135488]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w6,w179,w5,w182,w11,w180],[w174,w6,w4,w11,w164,w39],[w6,w4,w11,w164,w39,w176],[w177,w183,w6,w4,w11,w39],[w6,w4,w5,w11,w184,w39],[w185,w141,w6,w4,w11,w39],[w160,w141,w6,w4,w11,w39],[w186,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w187,w6,w11,w166,w39,w148],[w187,w160,w6,w11,w39,w150],[w187,w188,w6,w5,w11,w150],[w174,w6,w4,w11,w166,w39],[w160,w6,w4,w182,w11,w39],[w160,w6,w4,w11,w39,w189],[w140,w141,w6,w4,w11,w39],[w142,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [15134799]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w6,w4,w5,w190,w11,w39],[w171,w6,w4,w182,w11,w39],[w187,w171,w6,w11,w39,w150],[w171,w141,w6,w4,w11,w39],[w171,w6,w4,w11,w39,w189],[w191,w6,w4,w5,w11,w39],[w192,w193,w174,w6,w5,w11],[w187,w188,w6,w194,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w187,w160,w6,w11,w39,w195],[w187,w188,w141,w6,w5,w11],[w160,w174,w6,w4,w11,w196],[w197,w160,w174,w6,w11,w39],[w144,w145,w6,w4,w5,w11],[w143,w144,w177,w6,w11,w39],[w144,w145,w177,w6,w5,w11],[w144,w145,w6,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 5 [10580371046255]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w198,w144,w177,w6,w5,w11],[w144,w6,w5,w199,w11,w39],[w177,w200,w6,w4,w11,w39],[w177,w6,w201,w5,w11,w39],[w202,w177,w6,w4,w5,w11],[w198,w203,w177,w6,w5,w11],[w198,w143,w177,w6,w4,w11],[w177,w6,w4,w204,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [6600815408159]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w177,w6,w4,w5,w11,w205],[w206,w177,w6,w5,w11,w39],[w177,w6,w4,w207,w11,w39],[w177,w6,w4,w5,w11,w196],[w197,w177,w6,w5,w11,w39],[w144,w145,w174,w6,w5,w11],[w174,w6,w208,w4,w5,w39],[w197,w174,w209,w6,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [2457]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w174,w209,w6,w210,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 89 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w80,w211,w212,w5,w11,w147,w148],[w80,w213,w214,w4,w11,w39,w148],[w80,w213,w4,w5,w11,w147,w148],[w34,w80,w212,w5,w11,w147,w148],[w80,w211,w5,w11,w180,w147,w148],[w80,w4,w215,w5,w11,w39,w148],[w80,w216,w4,w5,w11,w39,w148],[w217,w80,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 20 [14991911487651238236,1860548500289093855,154097869]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w80,w218,w4,w5,w11,w39,w148],[w80,w219,w4,w5,w11,w39,w150],[w80,w146,w104,w4,w11,w39,w148],[w80,w146,w4,w11,w39,w147,w148],[w92,w80,w146,w4,w11,w39,w148],[w220,w80,w104,w5,w11,w147,w148],[w80,w151,w4,w5,w11,w39,w148],[w183,w220,w80,w4,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 31 [5757553077818371109,11468909371898001136,13917631316771491857,1065]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w220,w80,w4,w5,w11,w39,w150],[w80,w104,w5,w11,w147,w148,w221],[w80,w104,w4,w153,w11,w39,w148],[w183,w80,w4,w11,w39,w148,w221],[w80,w4,w153,w11,w39,w147,w148],[w80,w4,w5,w11,w39,w150,w221],[w80,w4,w5,w11,w39,w154,w148],[w92,w80,w4,w153,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 36 [13772336250452126764,1341886593105977110,260927431998435906,17225690975347274284,132352]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w222,w80,w104,w5,w11,w147,w148],[w80,w4,w5,w11,w39,w223,w148],[w222,w183,w80,w4,w11,w39,w148],[w222,w80,w4,w5,w11,w39,w150],[w80,w224,w4,w5,w11,w39,w148],[w80,w225,w4,w5,w226,w11,w39],[w80,w227,w4,w5,w11,w39,w148],[w80,w225,w4,w5,w228,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 9 [66250766992706322]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w80,w225,w104,w5,w11,w147,w148],[w80,w229,w4,w5,w11,w39,w148],[w183,w80,w225,w4,w11,w39,w148],[w80,w225,w4,w5,w11,w39,w150],[w80,w230,w4,w5,w11,w39,w148],[w231,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w232,w39,w148],[w80,w4,w5,w233,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 13 [22522417846966817]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w80,w4,w5,w11,w234,w39,w148],[w174,w80,w4,w5,w226,w11,w39],[w80,w235,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w236,w39,w148],[w237,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w238,w11,w39,w148],[w80,w4,w5,w11,w239,w39,w148],[w174,w80,w4,w5,w228,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 19 [9151889397394616379,13407461345064845392,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w80,w4,w5,w11,w175,w147,w148],[w240,w80,w4,w11,w241,w39,w148],[w34,w47,w80,w5,w11,w147,w148],[w34,w80,w5,w11,w180,w147,w148],[w80,w4,w242,w5,w11,w39,w148],[w34,w80,w4,w5,w39,w159,w148],[w80,w104,w5,w178,w11,w147,w148],[w80,w104,w5,w11,w147,w148,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 31 [15127838740608302353,1509991547086639865,11466511100294787346,2772756]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w243,w80,w104,w5,w11,w147,w148],[w174,w80,w104,w5,w11,w147,w148],[w160,w80,w104,w4,w11,w39,w148],[w80,w244,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w245,w147,w148],[w80,w4,w5,w11,w147,w159,w148],[w80,w179,w5,w11,w180,w147,w148],[w80,w179,w5,w11,w180,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 41 [15065672229656267538,10461036543958972556,2315633617779294617,718443008]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w246,w80,w4,w5,w11,w39,w148],[w80,w4,w35,w5,w11,w39,w150],[w183,w80,w4,w178,w11,w39,w148],[w183,w80,w4,w11,w39,w148,w176],[w243,w183,w80,w4,w11,w39,w148],[w174,w183,w80,w4,w11,w39,w148],[w247,w80,w4,w5,w11,w39,w148],[w80,w4,w248,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 20 [1422397872256955637,99861216145986]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w80,w4,w5,w11,w39,w249,w148],[w250,w80,w4,w5,w11,w39,w150],[w141,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w251,w39,w148],[w160,w80,w4,w11,w39,w147,w148],[w161,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w178,w11,w39,w150],[w80,w4,w5,w11,w39,w150,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 30 [17460427100372667173,17492756653937791172,15186840680735616452,42]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w80,w4,w5,w11,w39,w163,w148],[w80,w4,w5,w11,w39,w252,w148],[w243,w80,w4,w5,w11,w39,w150],[w174,w80,w4,w5,w11,w39,w150],[w80,w4,w5,w11,w39,w253,w148],[w80,w4,w5,w11,w39,w189,w148],[w254,w80,w4,w5,w11,w39,w150],[w80,w4,w5,w11,w39,w150,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 33 [360323919608023631,13775433884859302834,12478447564203305415,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w255,w80,w4,w5,w11,w39,w150],[w80,w229,w4,w5,w11,w39,w150],[w37,w80,w4,w5,w11,w39,w150],[w80,w4,w256,w5,w11,w39,w150],[w257,w80,w4,w5,w11,w39,w150],[w80,w4,w5,w258,w11,w39,w150],[w80,w4,w5,w11,w39,w150,w189],[w259,w80,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 25 [3182587173650096011,9163747904222524287,12478445365172612388,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w141,w80,w4,w5,w11,w39,w150],[w80,w260,w4,w5,w11,w39,w148],[w80,w4,w5,w261,w39,w148,w176],[w243,w80,w4,w5,w261,w39,w148],[w80,w4,w5,w11,w262,w39,w148],[w80,w4,w263,w5,w11,w39,w148],[w80,w4,w5,w11,w264,w39,w148],[w92,w160,w80,w4,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 22 [292824222354397707,25417723984]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w80,w4,w265,w266,w11,w39,w148],[w80,w4,w267,w11,w268,w39,w148],[w269,w4,w5,w11,w270,w39,w148],[w174,w6,w4,w5,w11,w232,w39],[w27,w181,w4,w5,w11,w39,w148],[w174,w181,w4,w5,w226,w11,w39],[w271,w174,w6,w4,w5,w11,w39],[w231,w181,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 15 [7876931870033734992,2825]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w272,w4,w5,w11,w236,w39,w148],[w6,w4,w11,w273,w39,w148],[w250,w174,w6,w4,w11,w274,w39],[w181,w4,w5,w11,w274,w39,w148],[w174,w13,w4,w5,w274,w39,w148],[w174,w6,w4,w5,w11,w236,w39],[w275,w4,w5,w11,w236,w39,w148],[w13,w4,w5,w11,w236,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 24 [14684470505482541839,6256863343424421584,3110633502174140475]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w237,w13,w4,w5,w11,w39,w148],[w13,w4,w5,w11,w239,w39,w148],[w174,w181,w4,w5,w228,w11,w39],[w174,w276,w4,w5,w228,w11,w39],[w174,w13,w4,w5,w228,w11,w39],[w174,w277,w23,w6,w4,w11,w39],[w250,w237,w174,w6,w4,w11,w39],[w6,w4,w5,w11,w278,w279,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 16 [17487646162607856735,15162568800997419938,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w174,w6,w4,w5,w11,w278,w39],[w237,w181,w4,w5,w11,w39,w148],[w237,w276,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w280,w148],[w281,w6,w4,w5,w11,w241,w39],[w174,w6,w32,w5,w282,w39,w148],[w283,w284,w6,w5,w11,w39,w148],[w174,w6,w285,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 20 [11032519439347224048,8893320277460581647,658139303439]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w286,w287,w4,w11,w39,w148],[w286,w181,w4,w11,w39,w148],[w174,w288,w6,w4,w5,w11,w39],[w174,w6,w4,w5,w11,w289,w39],[w174,w290,w6,w4,w5,w11,w148],[w174,w6,w291,w5,w11,w292,w39],[w293,w4,w5,w11,w175,w39,w148],[w293,w4,w5,w11,w39,w159,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 24 [13563492911220636683,14778783839166903661,142718761230204]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w34,w6,w5,w11,w175,w147,w148],[w294,w6,w5,w11,w175,w147,w148],[w6,w179,w5,w11,w175,w147,w148],[w240,w6,w11,w241,w39,w147,w148],[w6,w4,w5,w11,w175,w147,w176],[w174,w6,w4,w5,w11,w175,w147],[w240,w6,w16,w11,w241,w39,w148],[w240,w13,w4,w11,w241,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 22 [13623746152652611345,13672325674566529469,1925097602860671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w75,w295,w6,w4,w11,w175,w148],[w240,w174,w6,w4,w11,w241,w39],[w187,w6,w5,w11,w175,w39,w148],[w296,w4,w5,w11,w175,w39,w148],[w174,w6,w4,w5,w175,w297,w39],[w174,w6,w4,w5,w11,w175,w298],[w34,w47,w6,w299,w11,w148],[w300,w34,w47,w6,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 53 [10661105663564889533,12836461596340064205,2269007245226099199,4754991262876169668,4752457741767801614,10791229173077794043,38345]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w34,w160,w6,w11,w39,w147,w148],[w34,w161,w6,w5,w11,w39,w148],[w34,w287,w5,w11,w39,w147,w148],[w34,w6,w5,w11,w39,w163,w148],[w34,w181,w5,w11,w39,w147,w148],[w34,w6,w5,w182,w11,w39,w148],[w34,w6,w5,w11,w147,w159,w148],[w13,w4,w242,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 25 [13348438059047967740,18284159148718161341,1509023949909991186,669965556159]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w160,w6,w104,w178,w11,w147,w148],[w160,w6,w104,w11,w147,w148],[w161,w6,w104,w5,w178,w11,w148],[w161,w6,w104,w5,w11,w148],[w174,w6,w104,w5,w178,w11,w147],[w6,w104,w5,w178,w11,w147,w176],[w287,w104,w5,w11,w147,w148],[w6,w104,w5,w11,w163,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 84 [16196439552633589457,13893287979869258737,2360103148641451743,1140535914426076956,10017959471431687201,17370133146892337035,4563538215125851152,5746907548329446909,10660952239776951574,11885809441937863503,1007333249580272395,7740469963015744324,7713376868182016223]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w243,w174,w6,w104,w5,w11,w147],[w174,w181,w104,w5,w11,w147,w148],[w181,w104,w5,w11,w147,w148],[w160,w174,w6,w104,w4,w11,w39],[w160,w13,w104,w4,w11,w39,w148],[w177,w6,w104,w4,w5,w11,w39],[w243,w174,w13,w104,w4,w5,w39],[w6,w179,w5,w301,w11,w180,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 27 [17424742637939462623,2241967919798754577,5701059174338900433,13680217114397361141,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w6,w179,w5,w301,w11,w180],[w161,w6,w179,w5,w11,w39,w148],[w6,w179,w5,w178,w11,w180,w147],[w181,w179,w5,w11,w39,w147,w148],[w6,w179,w5,w182,w11,w39,w148],[w174,w6,w179,w5,w11,w180,w147],[w302,w6,w4,w5,w11,w39,w150],[w6,w4,w178,w11,w164,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 45 [2306388062501411720,3080199352447264434,5692866227332980524,11466656474331091983,1688638690429959]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w6,w4,w11,w164,w39,w148],[w174,w183,w6,w4,w178,w11,w39],[w183,w6,w4,w178,w11,w39,w176],[w6,w4,w165,w11,w39,w148],[w183,w287,w4,w11,w39,w148],[w243,w174,w183,w6,w4,w11,w39],[w174,w183,w181,w4,w11,w39,w148],[w183,w181,w4,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 17 [429255918294989887,15408501254692142015,95458841007606]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w6,w4,w5,w303,w11,w39,w148],[w304,w6,w4,w5,w11,w39,w150],[w174,w247,w6,w4,w5,w11,w39],[w305,w6,w4,w248,w5,w11,w39],[w141,w6,w4,w248,w5,w11,w39],[w6,w4,w248,w5,w182,w11,w39],[w6,w4,w248,w5,w11,w39,w189],[w306,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 16 [13427780654898031660,50367592865480727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w6,w4,w5,w307,w11,w39,w150],[w174,w6,w4,w5,w11,w39,w249],[w6,w4,w5,w308,w11,w39,w148],[w250,w305,w6,w4,w5,w11,w39],[w309,w6,w4,w5,w11,w39,w148],[w250,w141,w6,w4,w5,w11,w39],[w250,w6,w4,w5,w182,w11,w39],[w141,w310,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 10 [816278993340533804]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w310,w4,w5,w11,w251,w39,w148],[w311,w312,w4,w5,w11,w39,w148],[w141,w6,w4,w5,w11,w39,w313],[w141,w6,w4,w5,w11,w251,w39],[w141,w312,w4,w5,w11,w39,w148],[w141,w6,w4,w5,w178,w11,w39],[w243,w141,w6,w4,w5,w11,w39],[w311,w314,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 19 [1980360959286370108,4550808943599089791,30218019379198]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w315,w6,w4,w5,w11,w251,w39],[w185,w311,w6,w4,w11,w39,w148],[w187,w6,w5,w11,w251,w39,w148],[w6,w4,w11,w251,w316,w39,w148],[w185,w6,w4,w11,w251,w39,w148],[w6,w4,w5,w11,w251,w39,w176],[w174,w6,w4,w5,w11,w251,w39],[w160,w311,w6,w4,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 26 [14118936548301670527,621424023305272753,14119035468062898559]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w311,w287,w4,w5,w11,w39,w148],[w311,w181,w4,w5,w11,w39,w148],[w187,w160,w6,w11,w39,w147,w148],[w187,w188,w6,w5,w11,w147,w148],[w187,w161,w6,w5,w11,w39,w148],[w187,w6,w5,w178,w11,w39,w150],[w161,w6,w4,w11,w317,w39,w148],[w6,w4,w178,w11,w318,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 37 [9213234656063896091,14407313458839926778,9163765526618502175,3391474698574153723,1127153683]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w6,w4,w178,w11,w317,w39,w150],[w6,w4,w178,w11,w166,w39,w148],[w160,w161,w6,w4,w11,w39,w148],[w160,w174,w6,w4,w11,w39,w147],[w160,w6,w4,w178,w11,w39,w150],[w6,w4,w11,w166,w39,w148],[w160,w6,w4,w11,w39,w150],[w161,w174,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 41 [911962170674973740,4592885475271376597,2440920149148000014,12249469375205889276,7998954100450279180,17297833415660258289,211]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w140,w161,w6,w4,w11,w39,w148],[w319,w161,w6,w4,w11,w39,w148],[w141,w161,w6,w4,w5,w11,w39],[w161,w6,w4,w5,w11,w39,w176],[w6,w4,w5,w182,w178,w11,w39],[w177,w6,w4,w5,w11,w39,w147],[w6,w4,w5,w178,w11,w39,w163],[w6,w4,w5,w178,w11,w39,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 29 [17586790672776289717,8426242540855955344,18392547980602111871,5693102223503966493,159373303]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w287,w4,w5,w11,w39,w150],[w174,w6,w4,w5,w11,w39,w252],[w243,w6,w4,w5,w182,w11,w39],[w320,w181,w5,w11,w39,w147,w148],[w141,w181,w4,w5,w11,w39,w148],[w174,w181,w4,w5,w11,w39,w150],[w321,w181,w5,w11,w39,w147,w148],[w322,w181,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 16 [17346163713382805938,14776865747201736465,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w181,w4,w5,w11,w39,w150,w148],[w181,w4,w5,w11,w39,w150],[w320,w323,w6,w5,w11,w147,w148],[w320,w6,w5,w182,w11,w39,w148],[w6,w4,w5,w258,w182,w11,w39],[w312,w4,w5,w11,w39,w150,w148],[w170,w6,w4,w5,w11,w39,w150],[w6,w4,w256,w5,w11,w39,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 13 [6862100730730189339,11922254851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w141,w6,w4,w256,w5,w11,w39],[w6,w4,w5,w324,w11,w39,w150],[w257,w141,w6,w4,w5,w11,w39],[w187,w6,w5,w258,w11,w39,w150],[w6,w4,w258,w11,w325,w39,w150],[w171,w6,w4,w258,w11,w39,w150],[w171,w6,w4,w11,w39,w150],[w141,w6,w4,w5,w258,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 30 [14009340187956658732,13889887249139246834,9358459302203017938,14699115074702789627,52210]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w6,w4,w5,w258,w11,w39,w189],[w326,w4,w5,w11,w39,w150],[w259,w141,w6,w4,w5,w11,w39],[w141,w312,w4,w5,w11,w39,w150],[w312,w4,w5,w11,w39,w150],[w160,w6,w4,w11,w261,w39,w148],[w287,w4,w5,w11,w261,w39,w148],[w6,w4,w5,w11,w262,w39,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 15 [13713434415641132479,2181899704541617]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w181,w4,w5,w11,w261,w39,w148],[w174,w6,w4,w5,w11,w262,w39],[w327,w6,w4,w11,w328,w39,w148],[w181,w4,w329,w5,w11,w39,w148],[w160,w6,w4,w11,w330,w39,w148],[w92,w160,w188,w6,w4,w11,w148],[w92,w160,w174,w6,w4,w11,w39],[w92,w177,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 9 [854490811797581933]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w331,w181,w4,w5,w11,w39,w148],[w332,w181,w4,w5,w11,w39,w148],[w333,w4,w5,w11,w334,w39,w148],[w13,w4,w267,w11,w268,w39,w148],[w187,w6,w5,w11,w39,w159,w148],[w174,w6,w4,w5,w178,w268,w39],[w6,w4,w5,w178,w268,w279,w148],[w187,w6,w5,w178,w39,w159,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 15 [12750700819404098315,298227963326939]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w174,w335,w6,w4,w5,w268,w39],[w187,w174,w6,w5,w11,w180,w39],[w181,w179,w4,w5,w11,w180,w39],[w173,w6,w4,w178,w11,w39,w148],[w173,w6,w4,w11,w39,w148],[w174,w6,w4,w336,w178,w11,w39],[w181,w4,w336,w11,w39,w148],[w296,w4,w44,w5,w11,w297,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 28 [14827203291543483331,17123523816680408063,2114110443558526189,296586706973]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w296,w4,w5,w178,w297,w39,w148],[w174,w296,w4,w5,w297,w39,w148],[w174,w6,w4,w5,w178,w297,w39],[w187,w6,w5,w178,w297,w39,w148],[w6,w4,w178,w297,w317,w39,w148],[w174,w6,w291,w5,w282,w39,w148],[w337,w187,w188,w6,w5,w11,w148],[w6,w338,w4,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 14 [2238562531997936802,6128822051431976116]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w174,w277,w6,w4,w11,w36,w39],[w339,w174,w6,w4,w11,w39],[w340,w174,w277,w6,w4,w11,w39],[w192,w174,w277,w6,w5,w11,w39],[w341,w174,w277,w6,w4,w5,w11],[w342,w174,w6,w4,w5,w11,w39],[w6,w4,w11,w343,w317,w279,w148],[w6,w4,w11,w344,w317,w279,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 15 [15922473940108183952,3119722460]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w6,w4,w11,w317,w345,w279,w148],[w187,w188,w6,w346,w5,w11,w148],[w187,w160,w6,w11,w39,w347,w148],[w187,w6,w5,w178,w11,w39,w195],[w187,w160,w6,w11,w348,w39,w148],[w187,w188,w6,w5,w11,w175,w148],[w187,w188,w161,w6,w5,w11,w148],[w320,w160,w174,w6,w4,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 24 [13025570974455513588,16084310084492923133,2238557429068710033,11185550875452969204]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w160,w174,w6,w4,w349,w11,w39],[w350,w160,w174,w6,w4,w11,w39],[w160,w174,w6,w291,w4,w11,w39],[w174,w6,w4,w207,w178,w11,w39],[w174,w6,w4,w5,w178,w11,w196],[w197,w174,w6,w5,w178,w11,w39],[w174,w6,w210,w5,w178,w11,w39],[w351,w174,w6,w4,w5,w178,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 18 [17002618478845166655,13071400416106857461,56413]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w144,w177,w6,w4,w5,w11,w39],[w144,w177,w6,w5,w11,w39],[w177,w6,w4,w352,w5,w11,w39],[w198,w177,w6,w4,w5,w11,w39],[w198,w177,w6,w4,w5,w11],[w177,w6,w353,w4,w5,w11,w39],[w143,w177,w6,w4,w11,w39],[w320,w177,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 43 [13382253738458566879,18158408049912399357,14922941862426284207,18155919197463711216,18280585435581104783,5039530877285625990,254899089898967519]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w177,w6,w4,w349,w5,w11,w39],[w350,w177,w6,w4,w5,w11,w39],[w177,w6,w291,w4,w5,w11,w39],[w144,w174,w177,w6,w5,w11,w39],[w198,w174,w177,w6,w4,w5,w11],[w143,w174,w177,w6,w4,w11,w39],[w354,w174,w6,w4,w5,w11,w39],[w355,w174,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 24 [15823776569379557176,10378995083886826671,144]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w243,w174,w6,w4,w207,w11,w39],[w243,w174,w6,w4,w5,w11,w196],[w243,w197,w174,w6,w5,w11,w39],[w181,w4,w207,w11,w39,w148],[w181,w4,w356,w11,w39,w148],[w320,w357,w4,w5,w11,w39,w148],[w358,w4,w5,w359,w11,w39,w148],[w174,w6,w360,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 24 [7895319854971024527,15120111870592274901,43087321198427345]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w174,w6,w4,w5,w11,w361,w39],[w320,w174,w209,w6,w4,w5,w39],[w197,w6,w181,w5,w11,w39,w148],[w362,w197,w6,w5,w11,w39,w148],[w197,w174,w6,w5,w11,w39,w363],[w174,w209,w6,w291,w4,w5,w39],[w197,w174,w335,w6,w5,w11,w39],[w6,w181,w210,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 10 [4569181439793835248,15998458]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w362,w6,w210,w5,w11,w39,w148],[w174,w335,w6,w210,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 89) (nx := stop_x_5) (decHints stop_P 3 [1373611001]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))))) ++ ((((stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29))) ++ ((stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))) ++ (((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))) ++ ((stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)) ++ (stop_d_6_45 ++ (stop_d_6_46 ++ stop_d_6_47))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29))) (LevelN_append (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))) (LevelN_append (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)) (LevelN_append stop_l_6_45 (LevelN_append stop_l_6_46 stop_l_6_47))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 378 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w80,w4,w5,w11,w364,w148],[w80,w365,w5,w11,w39,w148],[w80,w4,w366,w11,w39,w148],[w367,w80,w4,w11,w39,w148],[w80,w4,w368,w5,w11,w39,w148],[w80,w211,w212,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 150 [4473739278124194321,9359146407805099538,1290877515143176542,2454994091572988670,135691811193560577,2174640627984179550,829209755166594528,1242917716679058541,17383755962590827582,10957276070201606017,10580378269128368264,12759454573455245858,1303167747896910402,82912292]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w80,w213,w4,w5,w11,w39,w148],[w80,w211,w5,w11,w39,w147,w148],[w34,w80,w212,w4,w5,w11,w39,w148],[w80,w211,w4,w5,w11,w180,w39,w148],[w23,w217,w80,w4,w11,w39,w148],[w217,w80,w4,w5,w11,w39,w147,w148],[w80,w219,w4,w5,w11,w39,w147,w148],[w80,w4,w5,w11,w369,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 176 [4616789438232035456,9523743405099119957,9554547022048191488,1272835283943625284,1230734900585573906,1234748752827325362,2442373733910980031,17373182221738787393,397934227234060077,1535820199162303931,13474841506338053888,2324427014626428959,2317652868253814256,11479693050389857313,2200538789031963139,6809972732216876587]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w80,w370,w5,w11,w39,w148],[w80,w146,w4,w11,w39,w148],[w220,w80,w104,w4,w5,w11,w39,w148],[w220,w80,w4,w5,w11,w39,w147,w148],[w92,w220,w80,w4,w5,w11,w39,w148],[w80,w104,w4,w5,w11,w39,w148,w221],[w80,w4,w5,w11,w39,w147,w148,w221],[w92,w80,w4,w5,w11,w39,w148,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 115 [12731642468172998113,16873649293848642018,17329603064902594049,16335084606962356165,1234445970535296513,6850294232019300479,17304221198756096460,5697381285111680841,17445624580428407281,5757271726223409621,81073310254703644,2479705167808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w80,w371,w5,w11,w39,w148],[w372,w80,w4,w5,w11,w148],[w80,w4,w153,w11,w39,w148],[w373,w80,w4,w11,w39,w148],[w222,w80,w104,w4,w5,w11,w39,w148],[w222,w80,w4,w5,w11,w39,w147,w148],[w222,w92,w80,w4,w5,w11,w39,w148],[w80,w225,w4,w5,w19,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 134 [1576293445622694369,16293607699505864798,2162264511692807681,137603888308947336,6854080472722016286,11376259981899711741,13971833918933295134,1536271464463658078,16167379366585141278,17366493753979706945,11457724974801059706,558452398019852278,29264967697486113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w23,w80,w225,w4,w5,w11,w39,w148],[w80,w225,w104,w4,w5,w11,w39,w148],[w80,w225,w4,w5,w11,w39,w147,w148],[w92,w80,w225,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w374,w148],[w98,w80,w5,w11,w39,w148],[w80,w375,w4,w5,w11,w39,w148],[w27,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 145 [367375353576813957,15344399573784363451,9297539623516633128,2242230837557991361,16222273584111210941,16239419377022258692,13627612500783603201,2181958933338277595,5871071330129376,17430192064912119121,15479229632382697539,6824464928610129620,5587047321651060293,365408900461]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w80,w4,w5,w226,w11,w39,w148],[w174,w80,w4,w5,w19,w11,w39,w148],[w80,w376,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w274,w39,w148],[w80,w4,w5,w228,w11,w39,w148],[w23,w80,w4,w35,w11,w39,w148],[w250,w23,w80,w4,w11,w39,w148],[w174,w23,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 210 [7489606075469722874,11469329393663467605,4638431990493439223,1535734041371013296,13475069486110694321,13771523554731550187,6177553669327548427,7885043654440001467,6349816121682235733,6111918968277035861,5830241701446229573,5694480877404981754,208578467733716501,6133342733968077493,9363071954443343856,5854704648477234261,9362985528057660421,379802997350946112,16110867909947977147,11736099540780932754,1233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w80,w4,w5,w11,w377,w148],[w378,w80,w5,w11,w39,w148],[w286,w80,w4,w11,w39,w148],[w80,w4,w5,w11,w292,w39,w148],[w80,w4,w5,w11,w175,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 153 [16335085873933455889,6778531046642302481,12713627792623972834,2182523014126387426,17429217523242638891,17383755962592856961,17430142306678292353,2962877345875181441,2450682485970866329,1157513409452714242,5262748161730028697,379714862949996953,11043391453626868447,4712623507785]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w34,w80,w5,w11,w39,w147,w148],[w34,w47,w80,w4,w5,w11,w39,w148],[w34,w80,w4,w5,w11,w180,w39,w148],[w80,w104,w5,w11,w147,w148],[w80,w104,w4,w5,w178,w11,w39,w148],[w80,w104,w4,w5,w11,w39,w148,w176],[w243,w80,w104,w4,w5,w11,w39,w148],[w174,w80,w104,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 133 [2396444008874438833,3105779968201338353,2503015272971112722,3405039734788026129,3442985624617022497,1653142275638877969,1953240702899705849,4555385865449366125,3319766530942721565,17579606694854549010,1323796748971156319,1679596375822836335,17577833029316251122,231678810191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w80,w379,w4,w5,w11,w39,w148],[w80,w179,w5,w11,w39,w147,w148],[w80,w4,w35,w5,w11,w39,w147,w148],[w80,w4,w299,w11,w39,w148],[w183,w80,w4,w11,w39,w148],[w80,w4,w248,w5,w11,w39,w147,w148],[w250,w80,w4,w5,w11,w39,w147,w148],[w311,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 196 [6125251812852347362,59941050117138352,17468672345214155967,3323554128978274093,3310726276864676372,2462518983531768154,3958699540635320352,16193556822652024065,843336568694100465,18303774655352283518,3451303248653329410,5328290991413337616,17430230251254316639,1305556118792466262,2376199717265736737,12632615988978910241,16957718444156787456,1962707422820766754,123406]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w80,w4,w5,w178,w11,w39,w147,w148],[w80,w4,w5,w11,w39,w147,w148,w176],[w243,w80,w4,w5,w11,w39,w147,w148],[w174,w80,w4,w5,w11,w39,w147,w148],[w80,w4,w5,w11,w39,w150,w148],[w80,w4,w5,w11,w39,w150],[w300,w80,w4,w5,w11,w39],[w80,w380,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 177 [12980903550230093586,1679626080289878562,17331806579501461250,4746514749030793272,2381001842217776121,17608796777050312484,18252985727898988602,2595207528789999524,3173615860980928542,9724783462412758827,3024134233422230671,14924402368905686060,1521636483561430514,2504654361733823970,17429542285598838558,2173076840790871916,16760288813380562912,16311478072515894787,5773071708260000146,5899506761329638149,18333705]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w80,w4,w5,w11,w261,w39,w148],[w80,w4,w329,w5,w11,w39,w148],[w92,w80,w4,w5,w178,w11,w39,w148],[w92,w80,w4,w5,w11,w39,w148,w176],[w243,w92,w80,w4,w5,w11,w39,w148],[w92,w174,w80,w4,w5,w11,w39,w148],[w80,w4,w266,w5,w11,w39,w148],[w80,w4,w5,w11,w268,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 179 [6824608670448053531,2470698881892029931,15356705714899066356,4908959676088038346,1347643567203766306,17370994093745651968,1115766888088945308,1187826883506336278,1954417210432270098,72348455683588370,16075632554783347073,8868004404038467681,7884992132862722596,18027338730818278113,6824619938589774225,4766103055701184849,8194]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w80,w179,w4,w5,w11,w180,w39,w148],[w80,w179,w4,w5,w11,w180,w39],[w381,w80,w4,w5,w11,w180,w39],[w80,w4,w5,w11,w382,w148],[w80,w383,w5,w11,w39,w148],[w80,w384,w4,w5,w11,w39,w148],[w80,w4,w336,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 188 [13294643138439299361,2954410138331021745,2954399606301142050,9910311726646042624,1734167507609987368,1251439844958265361,16149382560238030354,16472058436684734498,6773946956774465025,6125214428505348136,306253590210684848,16251284528631325248,6553270090058112593,16505702397282463488,4612991070180941387]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w80,w385,w4,w11,w39,w148],[w80,w4,w5,w11,w297,w39,w148],[w80,w386,w5,w11,w39,w148],[w387,w80,w4,w5,w11,w148],[w80,w4,w5,w11,w279,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 147 [1366068232903070176,2387225703150911970,1953323732384489952,6824619342167089705,145409940906975933,9808367067722679360,2163382716360302153,2181396015157150437,2166759316272337377,135422800807100901,2657882314826442014,2171265800539613982,530094177001961]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w187,w80,w5,w11,w39,w148],[w160,w80,w4,w11,w39,w148],[w80,w388,w5,w11,w39,w148],[w389,w80,w4,w5,w11,w148],[w390,w80,w4,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 110 [6785691093283401697,12889458448919298537,15195036225852863202,2162487446739820041,1576293445622694369,16293607699505864798,2162264511692807681,14262018219649665416,2188413818413932238,136401572326612716,17005594272218865950,480]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w27,w269,w4,w5,w11,w39,w148],[w269,w4,w5,w11,w39,w148],[w231,w6,w4,w5,w11,w39,w148],[w27,w6,w4,w5,w11,w270,w39,w148],[w6,w4,w5,w11,w232,w39,w148],[w27,w6,w4,w5,w178,w11,w39,w148],[w27,w174,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w234,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 187 [17430124979226872685,1248999933250340932,6149588455583208724,16545681756764890235,11839817315265289801,14635780359514176426,4968633950274571093,17704692153152650012,3293344090826941981,1908303287640906577,7783663767648776722,7052474633693281616,13560583962975321411,12983232390995086725,2161115251489656915,12733848365129468742,11169133554568952743,14671544150869614624,11212715073667423413,1342521892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w174,w6,w4,w5,w226,w11,w39],[w271,w6,w4,w5,w178,w11,w39,w148],[w271,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w5,w19,w178,w11,w39],[w174,w181,w4,w5,w19,w11,w39,w148],[w181,w4,w5,w19,w11,w39,w148],[w231,w174,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w5,w391,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 126 [14654367194087252447,12682241259969183797,5779122146222540211,2161659435360930844,126119809756330854,4635611743892016561,17421283255999771682,3915424540127009824,17959119118245716447,24447347571316253,17562133100940492859,2162767768847992349,4304031476042382213,13721]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w6,w4,w5,w391,w11,w39,w148],[w272,w4,w5,w11,w274,w39,w148],[w272,w4,w5,w11,w39,w148],[w250,w6,w4,w11,w274,w39,w148],[w6,w4,w5,w178,w11,w274,w39,w148],[w174,w6,w4,w5,w11,w274,w39,w148],[w6,w4,w5,w11,w236,w274,w39,w148],[w6,w4,w5,w11,w236,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 188 [72404196181654139,4766157509937116619,7891140893150725459,873224168754206075,14450871558267257829,16463934658865077776,2182527961505537697,9291464482978939368,14183195698535337627,17993381021252391104,7347778156517606604,7052443195579079505,2158731676966290171,964297866589256646,13381626468249788895,16112508310396084473,13599929394122850145,17996331071280683808,11212644323953692704,14132943663400702032,1456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w237,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w239,w39,w148],[w174,w6,w4,w5,w228,w11,w39],[w23,w6,w4,w307,w11,w39,w148],[w250,w174,w23,w6,w4,w11,w39],[w6,w4,w5,w178,w11,w278,w39,w148],[w6,w4,w5,w11,w278,w39,w148],[w23,w6,w5,w178,w11,w392,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 252 [1709044726338887547,2291167094516789538,6619431619951113935,15878385550637522908,16099416337690733915,8910293863929999729,7826500728055828730,13663178780383693725,15476284903090056381,8205365029571575881,14291429582748196338,17908101315904785246,6943149528581097245,13836061879588357558,1084255358338171120,13526121410120679672,14015474784358334971,6216235188574228431,8205391459732950869,16094599489134746469,13605125990011629810,14534734293233554869,18192042158053265204,13437418908906749391,187779803893251239,887350936744280764,5808406710355036592,13067673853219543888,1004893931018427189,215]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w23,w6,w4,w5,w178,w11,w279,w148],[w174,w23,w6,w4,w5,w178,w11,w39],[w174,w393,w6,w4,w5,w11,w39,w148],[w393,w6,w4,w5,w11,w39,w148],[w237,w174,w6,w4,w5,w11,w39,w148],[w174,w23,w181,w4,w5,w11,w39,w148],[w23,w181,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w377,w148,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 154 [14971023113954910012,12084012762395374925,917807833773377466,1123988263139429552,9092194551715091903,16130868738654826975,17345964906484201073,12302448783951593491,7060344453658771643,12817264288278077945,1292848653882715403,3687088000576001008,12912056196414944027,14610429399437875910,580391227726975226,14317905507957544625,3081134990083666154,924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w174,w6,w4,w5,w11,w377,w148],[w378,w6,w5,w11,w39,w148,w176],[w378,w174,w6,w5,w11,w39,w148],[w394,w281,w6,w4,w5,w11,w39,w148],[w281,w6,w395,w4,w5,w11,w39,w148],[w174,w281,w6,w4,w5,w11,w39,w148],[w34,w281,w6,w4,w5,w11,w39,w148],[w281,w6,w179,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 153 [13984058999398021403,7202218267972932136,6565741049937103906,14466466570712091788,3132077052343422744,15047472165955580715,11318813460733684176,15309410196232804817,1711705805586317897,12760308926488221122,3653179284245411317,10123004783149561267,1370107095323033889,1353083190061879810,1184321]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w396,w6,w4,w5,w11,w148],[w6,w32,w5,w11,w292,w39,w148],[w6,w4,w5,w11,w397,w148],[w6,w32,w5,w11,w282,w39,w148],[w337,w174,w6,w4,w5,w46,w11,w148],[w6,w32,w4,w5,w11,w175,w39,w148],[w284,w6,w4,w5,w11,w39,w148],[w6,w32,w4,w5,w11,w398,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 268 [5423542804915368731,1977680234324902946,3581121583108961092,3635093685110338331,14127543766034461748,14535848018366417300,14536428571623322827,13218673278063809739,16355134021478085153,2003006497723658011,8246779507230120893,13640229805370798706,7791921472879807444,17586350649710001597,17658499849639663952,18281534923212972624,4760754478483710544,3426114488518238060,1653629669367480862,2193780215740314927,17006734332148223009,12970441697391561172,1089376397789704882,1124084679936303358,13623186321068787677,941046511418993910,3421839602199843568,21237]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w174,w6,w4,w399,w5,w11,w39,w148],[w350,w174,w6,w4,w5,w46,w11,w148],[w6,w4,w5,w11,w400,w39,w148],[w6,w32,w4,w5,w11,w39,w159,w148],[w6,w401,w4,w5,w11,w39,w148],[w6,w32,w4,w5,w11,w402,w39,w148],[w174,w403,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w404,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 217 [11470092107642526617,12433502447898981087,18135146497320917499,12748218277619843244,1472952785541858575,11153963889465492033,1189196026549571339,39434648029740303,2284486104034844592,4394259861798403857,283797126146489339,9910471303678958075,14451155226023038992,1006698272631800359,4912708257686501608,1989763222512147245,3300062298718870476,3253695091670413892,3261402371029478695,15194317503813337812,573406658]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w286,w6,w4,w178,w11,w39,w148],[w286,w6,w4,w11,w39,w148,w176],[w243,w286,w6,w4,w11,w39,w148],[w174,w286,w6,w4,w11,w39,w148],[w288,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w248,w5,w11,w33,w39],[w6,w4,w5,w11,w289,w39,w148],[w250,w174,w6,w4,w5,w11,w33,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 258 [1105510017500814108,2270078885511797592,13985945213254861304,9291526486110089665,1124663510106115908,6473253048647663800,798246264266267549,11176457289598999390,4255509676030632225,11212602711093138587,1205196750052765893,12734407480592412962,13051240371265338313,816758699040242105,795794886333018431,14415813654817215009,1025435277522744241,12284583386830868315,24027973799780475,15408455897506267153,1124601340053144788,9286180477506480569,8906217071831588622,5529362181591508922,14624264119935377469,4418129849505070268,12754486313029192437,17304327587269975545,1601556974614557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w160,w6,w4,w11,w33,w39,w148],[w405,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w178,w11,w292,w39,w148],[w287,w4,w5,w11,w33,w39,w148],[w6,w4,w5,w11,w292,w39,w176],[w181,w4,w5,w11,w33,w39,w148],[w174,w6,w291,w5,w11,w33,w39,w148],[w174,w6,w4,w5,w11,w292,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 237 [17350593219350543548,14788927493098910584,14902625790984436493,931414910838782923,77541590743842971,1154426870512333059,3110636111463064577,3716016019990497567,12948463700029486274,11579064889212866313,16191297230360898829,12685233534488229106,12920558006547902649,9912669826523903664,795893520824643768,12682711743897275324,13243324921979865529,7895139560780997369,10644701628857356397,17310433649746590617,2106309392543464289,17500771628056840507,149958651474213070,2737441892678459]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w174,w6,w4,w5,w11,w292,w39],[w34,w72,w4,w5,w11,w39,w148],[w174,w293,w4,w5,w11,w39,w148],[w293,w4,w5,w11,w180,w39,w148],[w34,w6,w4,w5,w11,w175,w39,w148],[w6,w406,w4,w5,w11,w175,w39,w148],[w294,w6,w4,w5,w11,w175,w39,w148],[w6,w4,w5,w11,w175,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 215 [13887330495372606361,11041484317277715246,13381236526327503752,12295435772279916739,15297833189728375087,17443218394333740,16301944063592350658,15069635382031188931,13274291902822011164,12108359171627847362,14779925701039589544,8970105588754951377,1780753498018162818,2157545878239875295,14394783307600343432,2023395132472357137,13438613418111082447,1279453431341533368,5409327286594052047,13535226439104740849,2160744718355591720,10035265215768923096,12422077]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w6,w179,w4,w5,w11,w175,w39,w148],[w240,w6,w4,w11,w241,w39,w148],[w6,w4,w5,w178,w11,w175,w39,w148],[w6,w4,w5,w11,w175,w297,w39,w148],[w75,w6,w4,w5,w11,w175,w148],[w6,w4,w5,w11,w175,w39,w176],[w174,w6,w4,w5,w11,w175,w39,w148],[w174,w6,w4,w5,w11,w175,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 195 [119378311662739777,12387183713486351212,14122404697755058655,12330204980590914509,12330206705896779947,1004744582528437680,17420235829886709187,15315370283754596637,7826474528329107647,5100524954498888331,10035354491468680075,13649492977695681644,16353169007824312715,11365130495757405743,488299558525168748,30518859660705949,2264392988474146351,12700882589421684421,14322410451193846600,17610336021198064022,18250008426100096489,12699571493938233823,18315977020135622342,16608482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w34,w6,w299,w11,w39,w148],[w34,w47,w6,w5,w11,w147,w148],[w34,w6,w5,w178,w11,w39,w147,w148],[w34,w6,w5,w11,w39,w147,w148,w176],[w243,w34,w6,w5,w11,w39,w147,w148],[w34,w174,w6,w5,w11,w39,w147,w148],[w34,w6,w5,w11,w180,w147,w148],[w300,w34,w6,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 255 [1495108610192029121,18157128042879791028,15039138417528913841,13097066627399202244,6639926452328379840,17708818002011336977,6639927473026816810,14966064393961607489,2454844964375232437,17430558392933244029,14250144982728727751,2158384267953291829,15193888529571437945,6934973731916865319,15116629007504706337,4022308390651812647,279041902900892146,13659944484011186423,4689393058998894013,1654443959050263803,6655435539628514396,6664585076159713759,15851330228431248418,8001590713361579259,13097131983583949290,12953971781717573821,809559674686780367,10790824582263343964,13989801030131130891,34091413547001285]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w34,w160,w6,w4,w11,w39,w148],[w34,w188,w6,w4,w5,w11,w148],[w34,w287,w4,w5,w11,w39,w148],[w34,w6,w4,w5,w11,w398,w148],[w34,w181,w4,w5,w11,w39,w148],[w34,w174,w6,w349,w5,w11,w39,w148],[w6,w4,w242,w5,w11,w39,w148],[w34,w6,w4,w5,w11,w39,w159,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 241 [14824668054945856944,5547570447407694563,14063381763117079296,3696570515928773424,12912052186796046292,3421746969238647608,3710259932650265563,3402407685939604267,2364723003955786482,795739721621844906,15780854522852063551,810012083179551503,18283979591621735179,18415464653935140816,4903592959341027280,12685994099917440960,15057741208745914621,11366443172307631228,2236478323451428866,17424938366825161206,13802390652569258257,4294591201007975320,8870295780074135026,4666325147410474938,162433129658011712,3030350261465754912,16072515667295868076,537369124497]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w407,w6,w4,w5,w11,w39,w148],[w34,w6,w4,w5,w11,w402,w39,w148],[w174,w6,w4,w408,w5,w11,w39,w148],[w6,w4,w408,w248,w5,w11,w39],[w250,w6,w4,w408,w5,w11,w39],[w6,w4,w5,w409,w11,w39,w148],[w75,w174,w6,w4,w248,w5,w11,w39],[w410,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 179 [142707820733377147,13907137713643061333,13898618287643271089,9351680447390925251,1842563304116166879,2999132764411122435,67823742824002850,13767359458784116495,5336201573979714517,1124066454894870287,1106478501574276543,8910283968886862079,71126080090675610,2327442588739571613,17298217742259717378,1306461339057524480,153206760688893104,223132402656594]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w250,w75,w174,w6,w4,w5,w11,w39],[w174,w284,w6,w4,w5,w11,w39,w148],[w75,w323,w174,w6,w4,w5,w11,w148],[w75,w174,w6,w4,w5,w11,w180,w148],[w75,w6,w4,w5,w11,w159,w148],[w6,w104,w5,w178,w11,w147,w148],[w6,w104,w5,w11,w147,w148,w176],[w243,w6,w104,w5,w11,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 199 [6573225592475729423,3416870734979334203,1111021976331286942,3255368034377781501,12753366870345449956,12804339284014549867,2448863246794928568,10024164068379333148,11664054890435190012,13310888670345157360,4187776674628051496,13506131916305447791,800245502622873784,15766098901055769371,7717699373803100873,15472627452138496289,17396022936624559801,7714115766912445272,7754108607488565727,7719775253380766747,2494021585536641809,2256865536955345820,7754162771661032949,14318789756800769131,2505]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w174,w6,w104,w5,w11,w147,w148],[w160,w6,w104,w4,w178,w11,w39,w148],[w160,w6,w104,w4,w11,w39,w148],[w174,w6,w104,w4,w5,w178,w11,w39],[w6,w104,w4,w5,w178,w11,w39,w176],[w287,w104,w4,w5,w11,w39,w148],[w243,w174,w6,w104,w4,w5,w11,w39],[w174,w181,w104,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 132 [4299281726907211547,1308509071549864763,4261033117677719899,6573913183985646447,4290904855471164507,7739707244523772731,17640269873721457467,17080923995125910045,8055283855227961280,13889316741890105042,931641485895323663,11664242709238773551,3817603456385898747,10444043209059439610,795792702795090191,13578189097422293311,7565662406838186166,43380102193553179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w181,w104,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w147,w159,w148],[w6,w179,w5,w301,w11,w39,w148],[w6,w179,w5,w178,w11,w39,w147,w148],[w174,w6,w179,w5,w11,w39,w147,w148],[w6,w179,w5,w11,w180,w147,w148],[w6,w179,w5,w11,w180,w147],[w246,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 276 [436599672864088351,4292246131697645087,2157738457139584827,12459200263967415722,16797857906068732687,14040753293686649156,1086688121182150090,12424141939725826765,12406762093885181803,13338423064915008557,10732341476766749951,17370695070589844475,2157709446012928148,14830672094965129210,1953984380259016479,2391679347409990111,17319680106678069007,2169478244002192157,2431860310017826116,12880329135105966354,17419819864737362630,13165624658825521949,12545656378592703009,16341341107111705759,12804333737876836274,14614954980885524927,1946159886411942610,12816993496165231899,12284442580474769952,13065159994872447099,545430994824380,899888747145768716,8335073036]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w311,w6,w4,w35,w5,w11,w39,w148],[w6,w4,w35,w5,w11,w39,w150],[w183,w6,w4,w178,w11,w39,w148],[w183,w6,w4,w11,w39,w148,w176],[w243,w183,w6,w4,w11,w39,w148],[w174,w183,w6,w4,w11,w39,w148],[w304,w6,w4,w5,w11,w39,w147,w148],[w247,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 243 [12617937122411869133,3180320271839052222,2498701937460961474,17493865375705271469,8138232258913635459,1105829281920839877,8037670910386965586,5316132212366754325,4295059604775248523,7753824128913289695,2159117397650748829,12732151894574566331,12811366510349103281,16625796546275971606,14027626678189470640,13387444352264722105,13165185306408854033,13668951996503620032,4317577591731739478,2454938657266577887,10059667127046026929,2158266233713810267,3756326160378588059,17910539874059018018,12701285347350289437,256969899158918406,1035071475265093649,17349511800763571615,12967603907448212624,27858391277631759]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w6,w4,w248,w5,w301,w11,w39,w148],[w311,w6,w4,w248,w5,w11,w39,w148],[w174,w6,w4,w248,w5,w11,w39,w147],[w6,w4,w248,w5,w11,w39,w150],[w6,w4,w5,w307,w11,w39,w147,w148],[w6,w4,w5,w11,w39,w249,w148],[w250,w6,w4,w5,w301,w11,w39,w148],[w250,w311,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 162 [13969886013050384457,17316499966625799555,16075549371035307037,3178961187171595457,18010429073692669360,4425683495050138156,3435433005672840972,2676648293367333414,16093251208855208645,935643697404311233,8943570668274905164,13437610937784475121,12738166839670816167,3200744134560908982,17778980834531044140,5964210927179963421,284343242272602914,2160808362575463753,2158635825763315916,250076]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w250,w174,w6,w4,w5,w11,w39,w147],[w250,w6,w4,w5,w11,w39,w150],[w305,w6,w4,w5,w11,w39,w148],[w311,w310,w4,w5,w11,w39,w148],[w310,w4,w5,w11,w39,w148],[w311,w6,w4,w411,w5,w11,w39,w148],[w141,w311,w6,w4,w5,w11,w39,w148],[w141,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 162 [17014033976397667824,12957931131153112061,9508987596966077121,17778753560465497963,8139081844835305997,13970002677859248908,1064258132881614781,3110733023658830850,3727887524322818875,1517146627871808283,10358806076061733087,9125385820194020856,2200538789115456123,16293603312686447565,9064440521032556161,2157419598798851759,4268600950557457404,8897771092896243579,1444366626564281409,4253917822667841345,18262057035229159227,27933]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w311,w6,w4,w5,w11,w39,w148,w313],[w315,w311,w6,w4,w5,w11,w39,w148],[w311,w6,w4,w5,w11,w251,w39,w148],[w6,w4,w5,w11,w251,w39,w148],[w311,w6,w4,w5,w178,w11,w39,w148],[w311,w6,w4,w5,w11,w39,w148,w176],[w243,w311,w6,w4,w5,w11,w39,w148],[w311,w174,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 115 [17562288880904698312,13406644205889748253,832354422956216891,2158299402294317535,15176319269755587469,2027085726666782903,6616314862839340529,15122841396900077040,4989410218844429821,8042458631373971268,9787088314978962189,12732239353642610699,9059568937654427121,13865771753491968637,18361702362833224633,991632925]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w187,w6,w5,w178,w11,w39,w147,w148],[w6,w4,w178,w11,w317,w39,w147,w148],[w160,w6,w4,w178,w11,w39,w147,w148],[w160,w6,w4,w11,w39,w147,w148],[w161,w6,w4,w5,w178,w11,w39,w148],[w161,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w5,w178,w11,w39,w147],[w6,w4,w5,w178,w11,w39,w147,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 179 [17565390614829146050,16090831451439971869,3670662124998079969,9087691073076277044,11393526611981496847,16135564163683573516,16275919021995211859,13838437819821727227,14971088732861238272,903286120330284336,17081029625079771117,17302751647401907167,17352035246084570653,219550533623602945,5628920919825261071,13466290024856330719,13449929789010165240,2157578006846905847,2450051789424492559,2158377271061462512,2952312621940882223,10024055224508944156,2025245411521044959,17428703225182891915,8005354100407279091,17779681344646749693,141177284919008029,17428718480821788144,7282165]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w6,w4,w5,w178,w11,w39,w150,w148],[w6,w4,w5,w178,w11,w39,w150],[w287,w4,w5,w11,w39,w147,w148],[w6,w4,w5,w11,w39,w150,w176],[w6,w4,w5,w11,w39,w163,w148],[w6,w4,w5,w11,w39,w252,w148],[w243,w174,w6,w4,w5,w11,w39,w147],[w243,w6,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 269 [2933830312897281970,1984710208080032690,16081259305099037579,17933860571442034145,3237558154084420739,16092451232990207083,4311899923437809914,12020625235544371679,1941245086780488203,12733560575228865291,833429861110383094,12732592305894896095,13165904878390615536,12731676904891741872,1948680998288393968,3438131941665106699,14429369430404280876,7726826145952482994,3081215510853938093,13437518302830881692,13887854263075467488,290112787495656954,481887336615293108,4466100440233587973,483839951060906577,2453244000481579115,13437496769655211696,3009120678096945319,155867872326967147,18010421601457086571,472848252348099869,2504487143984706015,15615863108491719362,7730703366476190250,446943]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w174,w181,w4,w5,w11,w39,w147,w148],[w181,w4,w5,w11,w39,w147,w148],[w320,w174,w6,w5,w11,w39,w147,w148],[w141,w174,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w5,w182,w11,w39,w148],[w6,w4,w5,w182,w11,w39,w148],[w174,w6,w4,w5,w11,w39,w150,w148],[w174,w6,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 193 [15380882600102851343,694081643162312177,17230192590460989919,17428681549644131643,12794510014672419759,12816996306125713875,17310433649122988979,7007022538322557793,16085557086076769209,206884305244380451,4464683316238367489,4332513366383910768,17776754660757974843,11085315525656440093,2159701918872747951,11072023246413708111,4273827072826227515,5787190714982830559,14132298843826799071,12971175400529924376,17803819545303989000,10151744658055581469,13310584565068202719,3311198997575330614,3180152781809597200,2498665922654120972,12626839027702250413,7367667222659]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w6,w4,w5,w258,w11,w39,w150,w148],[w6,w4,w5,w11,w39,w189,w148],[w141,w6,w4,w5,w11,w39,w150,w148],[w6,w4,w256,w5,w11,w39,w150],[w257,w6,w4,w5,w11,w39,w150],[w6,w4,w5,w258,w11,w39,w150],[w6,w4,w5,w11,w39,w150,w189],[w259,w6,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 244 [12949835884169265074,12083359786893784755,145997599422724731,6248123657109680306,9159748468866466271,2358410668839800427,13308617397794532098,17430568511645071032,12896915341658172492,15421133318916195286,3202335109577597690,17493870681527356460,12957931141127434285,9508987596966077121,14036262270124875627,12738166826737660882,11542152684564037862,2505918440919501595,13889940934867730972,15000910676694674930,2934897554611897055,207008330508656418,207002215207793599,1948680998019199167,12880597160039226123,13187347990415421366,7722665299970273478,7726785438428296975,3081215510853938093,2462373455712709532,12505206490349202220,13166501779731098914,7015414]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w141,w6,w4,w5,w11,w39,w150],[w412,w4,w5,w11,w39,w148],[w6,w4,w5,w178,w11,w261,w39,w148],[w6,w4,w5,w11,w261,w39,w148,w176],[w243,w6,w4,w5,w11,w261,w39,w148],[w174,w6,w4,w5,w11,w261,w39,w148],[w6,w4,w5,w11,w262,w39,w148],[w413,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 159 [4269744446428602139,3173960362669841211,16117576768045124652,4268151435553193730,13763809290256646879,8908427612148927478,10186722215005656554,12645027780151415080,1004889937165385912,8970044628433498618,13263909602528524466,12723000966463864849,2027085726675705336,17317683078599166994,17803537537035159869,8954320382579740973,17028130126105836318,3133516064258703376,35039457130001195]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w6,w4,w5,w11,w264,w39,w148],[w6,w4,w329,w5,w178,w11,w39,w148],[w174,w6,w4,w329,w5,w11,w39,w148],[w6,w4,w5,w178,w11,w330,w39,w148],[w92,w160,w6,w4,w178,w11,w39,w148],[w92,w160,w6,w4,w11,w39,w148],[w92,w188,w6,w4,w5,w178,w11,w148],[w92,w174,w6,w4,w5,w178,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 126 [15743361299842248459,13456949965168292013,4340161440676363740,19141037228154333,16087945576753937444,4916553865999163568,1359889402062691644,4529516075078683420,1360035607968272081,17094781084637273870,15042238179454088173,1008559944775888910,15042250168816226091,13696254724079015118,16090006304001144776,60446154002]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w92,w6,w4,w5,w178,w11,w39,w176],[w92,w287,w4,w5,w11,w39,w148],[w243,w92,w174,w6,w4,w5,w11,w39],[w174,w414,w6,w4,w5,w11,w39,w148],[w331,w174,w6,w4,w5,w11,w39,w148],[w92,w174,w181,w4,w5,w11,w39,w148],[w92,w181,w4,w5,w11,w39,w148],[w333,w4,w5,w11,w268,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 121 [7747874647725682911,16082472539594749626,7710280257235236370,10439120706380035793,17378811410690127550,4288653334834388559,2106279647109177309,2097960483479084953,7057214222628020138,12950414644139853343,15120623926443508179,4259688304995147030,833690474735672635,15987002550048095085,15987020133290810833,13298529176287060703,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w333,w4,w5,w11,w39,w148],[w6,w4,w267,w11,w268,w39,w148],[w6,w4,w5,w178,w11,w268,w39,w148],[w6,w4,w5,w178,w268,w39,w148],[w174,w6,w4,w5,w11,w268,w39,w148],[w174,w6,w4,w5,w268,w39,w148],[w6,w415,w4,w5,w11,w39,w159,w148],[w6,w179,w4,w5,w11,w39,w159,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 189 [18308797676849182433,15951328577204195082,15253937871810387883,13537202407469616637,3389434658255125692,2002917376116330253,17436865594218189137,9861081840461143839,2373567499145101579,15928264214032599327,5483609445480914252,5529501480825190833,7074584504887450523,835699600067240927,17009486354898821137,13677881784581001051,15968577869939736853,14684024928829562203,13383514767815988667,10655415497170735333,4545344900344990412,7772386885561262320,767561761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w416,w6,w179,w4,w5,w11,w39,w148],[w416,w174,w6,w4,w5,w39,w148],[w6,w179,w5,w178,w11,w392,w39,w148],[w6,w179,w4,w5,w178,w11,w279,w148],[w187,w6,w5,w178,w11,w180,w39,w148],[w187,w6,w5,w11,w180,w39,w148],[w174,w6,w179,w4,w5,w178,w11,w39],[w6,w179,w4,w5,w178,w11,w180,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 101 [10380250899113689265,13025425124901467209,2512766434235576857,1221158144239190582,17370378338019816411,18091453620676432429,12750729530309356558,4589466061208882958,13623337131579810527,12746259729766034941,17743214115553022207,3182670490253802045,44326]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w181,w179,w4,w5,w11,w39,w148],[w174,w6,w179,w349,w5,w11,w39,w148],[w174,w6,w179,w4,w5,w11,w180,w39],[w417,w4,w5,w11,w39,w148],[w418,w4,w5,w11,w39,w148],[w6,w419,w4,w5,w11,w402,w39,w148],[w420,w6,w4,w5,w11,w402,w39,w148],[w6,w4,w336,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 146 [17431549637831469224,11024815947069070609,3311183667039285727,3314044255646355618,16085640856364784546,12682272485855372721,2174640890056810151,8908128527784482272,137885380448748010,11592126405391063390,1971153562752329667,13916617741275690415,17663387260391305748,10017626448898219808,2512802966791566336,902713837165]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w174,w6,w4,w336,w11,w39,w148],[w296,w4,w5,w11,w297,w39,w148],[w296,w4,w5,w11,w39,w148],[w6,w4,w5,w178,w11,w297,w39,w148],[w6,w4,w5,w178,w297,w39,w148],[w174,w6,w4,w5,w11,w297,w39,w148],[w174,w6,w4,w5,w297,w39,w148],[w174,w6,w421,w4,w5,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 202 [6556716450197417755,13066544653769226799,3426063036356640773,6584363104333112058,12804218764305509878,14813461590618738167,4975899395220175167,1004640125292769826,17907316930998600261,12296998426801730195,15833761186943724155,10801916837225180092,7793979200485099737,3665801454288420399,2056793927247771824,13388581412303811295,10079890228009247272,11069043052734430464,486880844882769979,2489500134751703293,3312995158215074783,10133651990729690131,14407823814685474188,1124138201565424630,53616831]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w337,w187,w6,w5,w178,w11,w39,w148],[w337,w6,w4,w178,w11,w317,w39,w148],[w337,w188,w6,w4,w5,w178,w11,w148],[w337,w174,w6,w4,w5,w178,w11,w39],[w337,w181,w4,w5,w11,w39,w148],[w337,w174,w6,w4,w5,w359,w11,w148],[w174,w422,w4,w5,w11,w39,w148],[w250,w174,w6,w4,w11,w36,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 152 [16083412626041527116,16085973221902529330,1095556544056276530,17323955729729273330,3946432317904372786,2512787334201471426,2128698904990973293,1018621664618691387,2127960727321962782,7802697461148483613,14522397460659151839,6823335357358980814,945562269524225004,17726182560125955052,17705392175724856109,2276945988219927309,25892400855241213]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w6,w4,w5,w11,w36,w279,w148],[w181,w4,w5,w11,w36,w39,w148],[w174,w6,w4,w5,w11,w344,w39],[w174,w181,w4,w248,w5,w11,w39],[w174,w6,w4,w349,w248,w5,w11,w39],[w350,w174,w6,w4,w248,w5,w11,w39],[w174,w6,w4,w248,w423,w11,w39],[w424,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 169 [1959555254180326195,15216858033097134579,15865387488906915634,12726542332938567458,16999681239329775282,10416826193154389823,16168470039183356384,6320217138528631185,6943149532055692726,9430695988203946086,9286241633175638144,11096143828600169470,6585869838831444053,2167838589044994783,136369258979041765,16473694511060608286,24065]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w174,w277,w6,w4,w5,w11,w39],[w250,w174,w6,w4,w349,w5,w11,w39],[w250,w350,w174,w6,w4,w5,w11,w39],[w250,w340,w174,w6,w4,w11,w39],[w187,w6,w5,w11,w392,w39,w148],[w6,w4,w11,w392,w317,w39,w148],[w160,w6,w4,w11,w392,w39,w148],[w187,w6,w5,w11,w279,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 225 [9799844002764593408,11758324709563691711,7610013405239178752,16347897885975998943,412800152464481039,3311996401582791788,34636774104948643,10379002556381666907,14683077064525033657,2466701708469940779,3538726230178867996,2034567223491506481,9093527074707804492,5536909611773144652,4635718050034719643,13530414190022554415,3106984223610354633,15046196380445758251,3675792423046983886,14533126652513275603,3733400320768949299,3332579894057222972,13178443163862512427,14106152113213260751,67049757552179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w6,w4,w5,w11,w317,w279,w148],[w6,w4,w11,w317,w279,w148],[w160,w6,w4,w11,w279,w148],[w425,w6,w5,w178,w11,w392,w39,w148],[w174,w6,w4,w5,w11,w279,w148],[w6,w4,w5,w178,w11,w345,w279,w148],[w187,w160,w6,w4,w11,w39,w148],[w187,w188,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 233 [14826724298499207651,15870177370780323791,3255314313308331260,16419048016490275548,18210865720373490354,3439047176783372284,16113372797440145907,15921119684377693746,3674319096643583196,3304566650257462061,2174636284615406291,15191454267756163811,15865387485731040818,15979671785418468659,11190526211316892370,1987094114758352673,16347448459084833737,3653185330382791664,3299100939301801411,10159104800944480251,14829562066254179804,14974150863637119795,2176590734592684036,5489357932873329451,1386463055894254559,1279516287230558603,4779779951554831]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w187,w188,w6,w4,w5,w11,w148],[w187,w6,w5,w178,w11,w39,w347,w148],[w187,w6,w5,w178,w11,w348,w39,w148],[w187,w6,w5,w178,w11,w241,w39,w148],[w187,w160,w6,w11,w39,w148],[w187,w188,w6,w5,w11,w148],[w187,w174,w6,w5,w11,w39,w148],[w160,w174,w6,w4,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 237 [4085671635047497204,12894711506797874131,4818588800892517821,3398857752623124721,12894337565826420987,5486282320177722399,12961144553387339249,3759930514874317883,14106333155450518747,13669776929540076481,13025495735389257653,13997996110912533709,16418801371270360564,3687108604923669941,17370136213754622643,12894336870211609645,18099718666966855951,1221007642210283329,16073615484350751518,6787684620749911362,1433007747113219103,13346761888485454171,17565095242879054101,12924023830995481360,6944657121571894077,3702064860748603488,16106048707385856825,2035046492186473411,3802128337949869023,11664145131760724782,9889339713792122363,483]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w320,w174,w6,w4,w5,w178,w11,w39],[w174,w6,w4,w349,w5,w178,w11,w39],[w350,w174,w6,w4,w5,w178,w11,w39],[w174,w6,w291,w4,w5,w178,w11,w39],[w174,w6,w4,w5,w423,w178,w11,w39],[w340,w174,w6,w4,w5,w178,w11,w39],[w177,w6,w4,w5,w11,w39],[w174,w177,w6,w4,w5,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 142 [2829068829697194767,15471041144593859295,14136220424114150399,16442067900094202847,3312612890093667295,4072220262949130228,17461263987326866143,6941504972892658749,14114111907494551398,3831996776164638202,9260390378198291167,6954546472503390982,17722192136577868550,434041052293230893,16110388073103105590,3311223108012996434,4463581660432457893,16107208995861880621,15361204411493645138,4346782181930459136,2832683]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w243,w320,w174,w6,w4,w5,w11,w39],[w243,w174,w6,w4,w349,w5,w11,w39],[w243,w350,w174,w6,w4,w5,w11,w39],[w243,w174,w6,w291,w4,w5,w11,w39],[w320,w181,w4,w5,w11,w39,w148],[w350,w181,w4,w5,w11,w39,w148],[w340,w181,w4,w5,w11,w39,w148],[w321,w181,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 135 [17986031612768178911,9895217575417709869,11120196268490894835,10428432164846658271,1295193844118593289,13768042220024175901,11057458526381771768,2106342249067313437,2117240905820926416,2132781604934327552,17987673719344803101,681155921843298573,7057456596595908352,12295866985713799312,2097852732119169968,14779023674270843167,38408135649499597]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w426,w181,w4,w5,w11,w39,w148],[w174,w358,w4,w5,w11,w39,w148],[w320,w6,w181,w4,w5,w11,w39,w148],[w362,w320,w6,w4,w5,w11,w39,w148],[w320,w174,w6,w349,w5,w11,w39,w148],[w320,w6,w349,w5,w11,w39,w148],[w320,w323,w6,w4,w5,w11,w39,w148],[w320,w6,w4,w5,w359,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 134 [13482934868181637661,12258393615817269983,15119105848236408840,8901822749820427484,16107349543629337521,10020340043471900627,13297072480545467435,13204460708834818723,2574391824359862547,12797523965192397535,818453425895617461,1241686835952557147,18248009630587370555,12949365014712135903,3035257021390839571,315]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w320,w174,w6,w16,w5,w11,w39,w148],[w320,w174,w6,w4,w5,w11,w39,w363],[w320,w174,w335,w6,w4,w5,w11,w39],[w174,w427,w4,w5,w11,w39,w148],[w174,w6,w4,w207,w11,w39,w148],[w350,w174,w6,w4,w5,w359,w11,w148],[w6,w181,w291,w4,w5,w11,w39,w148],[w362,w6,w291,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 112 [13452497931118433202,3332093849616249779,16085593627957953465,2466982526927800674,10126569239086091580,16107383739051379746,18027658106649939584,12806600863001010081,5606354493763559953,11743751255391859746,14646514397080582687,16077355841631956477,13445710654181605283,16114428883574094755,26526792282772707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w6,w291,w4,w5,w359,w11,w39,w148],[w174,w6,w291,w4,w5,w11,w39,w363],[w174,w335,w6,w291,w4,w5,w11,w39],[w174,w6,w4,w5,w11,w196,w148],[w197,w174,w6,w5,w11,w39,w148],[w174,w6,w210,w5,w11,w39,w148],[w351,w174,w6,w4,w5,w11,w148],[w174,w428,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 378) (nx := stop_x_6) (decHints stop_P 195 [18023283917569921969,16114439542802181693,1988936932252563683,12760299881162151353,14136228318177576629,6583009907646110091,17779158954737896588,8941828394562819629,11196757477773253183,5320826329499408959,16112187130128907324,4818670576571645026,11114732089275020797,11114761228426109663,15640820453039519153,10524881740210388041,16072885262705622457,12980545174073572930,1988936932252564933,3310395131962663449,17705262156084775924,13299939137150645293,18248586055200234263,17296090598267221245,176]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13)))) ++ (((stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16)) ++ ((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20))) ++ ((stop_d_7_21 ++ (stop_d_7_22 ++ stop_d_7_23)) ++ ((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ stop_d_7_27))))) ++ ((((stop_d_7_28 ++ (stop_d_7_29 ++ stop_d_7_30)) ++ ((stop_d_7_31 ++ stop_d_7_32) ++ (stop_d_7_33 ++ stop_d_7_34))) ++ ((stop_d_7_35 ++ (stop_d_7_36 ++ stop_d_7_37)) ++ ((stop_d_7_38 ++ stop_d_7_39) ++ (stop_d_7_40 ++ stop_d_7_41)))) ++ (((stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44)) ++ ((stop_d_7_45 ++ stop_d_7_46) ++ (stop_d_7_47 ++ stop_d_7_48))) ++ (((stop_d_7_49 ++ stop_d_7_50) ++ (stop_d_7_51 ++ stop_d_7_52)) ++ ((stop_d_7_53 ++ stop_d_7_54) ++ (stop_d_7_55 ++ stop_d_7_56))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16)) (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20))) (LevelN_append (LevelN_append stop_l_7_21 (LevelN_append stop_l_7_22 stop_l_7_23)) (LevelN_append (LevelN_append stop_l_7_24 stop_l_7_25) (LevelN_append stop_l_7_26 stop_l_7_27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_28 (LevelN_append stop_l_7_29 stop_l_7_30)) (LevelN_append (LevelN_append stop_l_7_31 stop_l_7_32) (LevelN_append stop_l_7_33 stop_l_7_34))) (LevelN_append (LevelN_append stop_l_7_35 (LevelN_append stop_l_7_36 stop_l_7_37)) (LevelN_append (LevelN_append stop_l_7_38 stop_l_7_39) (LevelN_append stop_l_7_40 stop_l_7_41)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44)) (LevelN_append (LevelN_append stop_l_7_45 stop_l_7_46) (LevelN_append stop_l_7_47 stop_l_7_48))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_49 stop_l_7_50) (LevelN_append stop_l_7_51 stop_l_7_52)) (LevelN_append (LevelN_append stop_l_7_53 stop_l_7_54) (LevelN_append stop_l_7_55 stop_l_7_56))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 444 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w429,w80,w4,w5,w11,w39,w148],[w80,w4,w430,w5,w11,w39,w148],[w431,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 244 [1161561377054005777,1175195281425035953,9295712279925224478,12961745255558209953,16729502811529190930,3151131755544189461,12297264199001779979,2387490728655788977,17793759683345981970,1308209938869592401,602341344261864225,13479856544819126792,4794127468151579009,5671168940406610500,3075308593120676587,12296026457733991082,2612684426314400811,16441308196519420974,4749093370104939650,558216]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w80,w211,w4,w5,w11,w39,w148],[w217,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w432,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 214 [7908587795766305057,5837194577192942122,1259619290184745297,3310428305190097185,9430865210068492715,9812159611353087201,144116213273344505,4416597199290624,3380825225641066498,17677719573545855488,296216209386049543,16946470374692809502,1576333204871513344,15830914674669316894,1361515239254400582,16958408124328378494,6144411023524686715,12136707047906229,262217]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w80,w219,w4,w5,w11,w39,w148],[w220,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 175 [6509196804539637429,16161936099560635179,16958217445251743780,16158915600452357808,4689638279334659414,22606303391142880,3071922101988676688,12249817310816223967,13449049252780764139,16871876917238435314,12250330342581526337,765612624361732768,18108873985477360571,12694248773027815381,584952409649888002,34368305160]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w80,w4,w5,w11,w39,w148,w221],[w222,w80,w4,w5,w11,w39,w148],[w80,w225,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 236 [11568210980473178762,16569510018766898144,85016175538863183,17153017868840732607,10571812019122799487,8863092531511626027,2513197905377157264,1152956691711547888,17506250281116938240,16149521236731371520,12889481217004714657,15194938389452812770,5621251960560410112,12153149996216126090,6799964425027594,8901786909114652760,17761927181843859528,18248397616600756469,3101018616759508948,842222805643505136,9799880657299746944,32776]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w80,w1,w4,w5,w11,w39,w148],[w80,w4,w5,w19,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 154 [1232773605462093824,2469903050974778624,1058604564042030596,3311304613237481515,5553220181961334909,1514616939964400865,2167885370330447952,13915548814743089893,9151520181529091917,135464098790789462,16957828674990499088,384402413395989829,4613081230044423253]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w23,w80,w4,w5,w11,w39,w148],[w45,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 162 [5788791647829450421,6151553517811526430,15194957471288677716,8211418802214477342,1361764873686606957,5863494300806168085,347309715029382190,4611756388245604848,16937673023509512192,382825902847120704,4918569407714802975,16159268548525773536,4922522636661051474,132138050]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w80,w32,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w33,w39,w148],[w34,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 227 [16225081302948753681,1161386518768640692,4549164630741529067,72358027771256350,3142977825379967377,2459723136840379170,17443268957087797937,1813704567657919168,1360668914087956813,5553697626912858402,17460995774953483041,2171264509548827303,13254730192851745067,1386884320767115778,1234301519798594334,3310428305190097185,15856940289876943214,10572528879731352246,16254301493783607777,10572529712955007676,2698623]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w75,w80,w4,w5,w11,w39,w148],[w80,w104,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 139 [1360670122752586402,4477778708841542658,2173906197116690464,4819489467862884900,5273225555282371618,10673015732404634697,4825573607911531074,9216047430200906799,1225349981987230964,1157443882118615329,2179794863698247186,136276715456689999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w80,w4,w5,w11,w39,w147,w148],[w92,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 191 [1509018545196966433,3148824564620911375,18180949218349949482,17375469284311777111,17378899559232639510,1448310931948966619,5837318192384577857,2460113763751152114,17685404988265606644,17586870589769346918,3440743457612762925,1193191195831894560,1229505878481050129,1157726444157211599,12805107172640022288,4896116301805799121,1310007004598508879,17901621544094934174,2368568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w80,w179,w4,w5,w11,w39,w148],[w80,w4,w5,w11,w39,w148,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 157 [109178900077998353,15793552319186006033,1229488286341300232,4688565044690097295,17372967683830579729,1157443795948736987,11088670572108845072,10393727405603354880,2200439555513419794,10457940940673819360,422777880347546130,661469162557547776,36570158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w381,w80,w4,w5,w11,w39,w148],[w337,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 174 [360289072385654784,14925457115371351557,9299933987473726978,1576293445622694161,10532140523672887697,5899480774180795104,5926738407256130080,3315738950445912543,4917930978345013026,2900795043201689640,2602553111230841992,288301020310807586,5260367239210721344,262148]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w80,w4,w35,w5,w11,w39,w148],[w80,w4,w5,w11,w36,w39,w148],[w80,w4,w248,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 229 [16999816522443698865,3116740187714926512,6869429796306027563,16159451960977830145,6774539748062260913,71263699481939691,2167885372719367429,1005830153079959275,10377052084427945228,17472223667163621,16433330859388956337,15372269135640658609,1782040068950611284,13333000284336271360,3292901106468059,17406778767304556802,193913232423928118,10737989253016322560,5281954147880751184,503632608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w80,w4,w5,w11,w39,w148,w434],[w250,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 169 [2162260639751229921,1289442941048544949,5849707314911764574,280636393444676575,13066608630770320613,16501538633298086238,2251821379548482,12748351344218341386,1537205217097952014,5225469143272456584,10489174350102561504,22528249691195121,10665057180990698757,8062689353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w435,w80,w4,w5,w11,w39,w148],[w80,w4,w5,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 174 [5788637028963183596,13066356404725829717,5900002829418911070,136250252384332880,17028200215180600606,9419381982859093262,12684303389602000939,12718930794633148338,3103736939262687234,10156374908473307826,2951669153852994091,13741238965771502559,16945784386583793330,13033502004677903024,12876402100244523842,2173992541342654274,40542477655999152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w80,w4,w5,w11,w39,w148,w176],[w243,w80,w4,w5,w11,w39,w148],[w174,w80,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 231 [16176963437557842408,17490171920535187586,3315216533452976115,1431865603275218689,5830759703217163782,4468327924523309808,157068619908660745,2823204330408111,2165862994175655938,2197756893036806187,16177739233115013600,16106829807101272753,194464154119963395,1813025514860419374,5260220515344837612,10419244924544821545,12254647810175212,13371944350356801579,10665613778409694962,851988534218262784,13342768217911845599,10378829771192347538]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w436,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w374,w148],[w98,w6,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 245 [8904455097211664687,14649281600343450387,4797162880531907296,13343996500064910515,12878376304755053307,17623425043100570363,2175321377072677010,288335956265636596,17551359261588602944,10587969621672080530,13527900342657819158,7629657667468209,1345194344303759547,1657607267962720786,531431843382036240,1923319686965735712,93186221815198123,1007603179683843574,12683904270219590556,432363226392434187,31530007860311046]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w6,w1,w5,w11,w33,w39,w148],[w27,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 220 [1923330666606418353,4679437990648060860,13196122436802120525,12797876788633058240,11201040680056633145,13950951788952271809,14174887571925805851,1854297436801016187,16328852392209688350,804950775506836337,15356706028921294715,2384576511690384399,5412865733281231563,17604364364662789579,13924560290582682538,17586287488082317857,811250898890066752,2409801056567364571,5413644816290488850,6103867695534787413,2746630339090661924,9252]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w6,w4,w5,w226,w11,w39,w148],[w6,w4,w5,w19,w178,w11,w39,w148],[w174,w6,w4,w5,w19,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 264 [12182090804324471329,4680382455416322827,3168950014971659,2386347193578901510,9572353719083297,5787213827046441045,3899546696070157573,4747431969068610639,2158919695319979348,2272304112714400838,2019386479180118972,13961744614529568768,2041925386619591777,2158739207274743091,12809271919543792998,2457909891157838008,13470273339074564034,17562832999819312159,14767396641503453121,2158723634652950331,17591693516388383670,4320345915153168058,7185030564477644814,14103249567371705142,6934140869673202616,101429051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w6,w4,w5,w11,w274,w39,w148],[w6,w4,w5,w228,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 239 [5428162785021231857,9437214056281008175,18051262626899963771,17603246368529307165,6850339063194525314,14632870275262574870,6851183485440304735,6146100481014259478,6680163559135726411,17632917776204330165,2158432908017530397,2644810838511950599,12930361364256670283,4950585454954060553,6642616057385382219,14049756356805640944,17634955862125326203,5819477603639898050,17376627962957205765,1491846739938963810,32850452604215392,5766015221388150102,17946632443903632720,4111583178972419869,4950780168965874144,7205834613467776518]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w23,w6,w4,w35,w11,w39,w148],[w250,w23,w6,w4,w11,w39,w148],[w23,w6,w4,w5,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 282 [5428609276535593909,5423816871680630063,18136014166461665381,12397838094151953421,4952750221734449083,13910513145183186950,6151918485532003088,5422439916858532869,339570973273515083,81106625032863675,6070962280833441894,2158549133100956446,6103596077514274294,4320026530640454918,7227075947101109691,1492012252450110208,6945759311981188171,637409799982403424,17974392833854235072,16083252317489833757,18197791692954857585,13478071967501213702,1724018909549448525,6940626816247537996,17582165237015049814,7392927411730564893,626432]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w174,w23,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w377,w148],[w378,w6,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 211 [17806658699995862363,6150513280755184607,13898033313835753227,6149014458161295548,9490941439043962374,1665767553683686328,434157377806512987,14703679229728257627,15004651509476452511,18288870033974846911,13601171802113990808,1955155854082391233,12328360858137381915,12327322029548245522,2481953000886769521,8247359613264060215,6634672162747780370,6650428364447985985,14250682192387490015,4704875183818497093,3772992023331909953,14149261652900807135,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w281,w6,w4,w5,w11,w39,w148],[w6,w32,w5,w11,w33,w39,w148],[w337,w6,w4,w5,w46,w11,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 296 [9358334039966144435,5411217747747179543,14919879258602292544,16439458377126600959,3716396873759788338,950503678256919699,12114112090361580301,18307053449076493123,4950778583972023520,4471849319120784203,12912184363340594419,3509195861719560976,13196122436802120491,8224306367168711472,3972582180676427635,1303635073273273137,2482012994661327223,2823055338119503415,8371665806171468407,4465088690893037172,4735291033708360372,3427723383809983668,8989673871441588670,8246729422437237316,5423657781611885170,289554334789354676,656960602257633099]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w34,w6,w4,w5,w46,w11,w39,w148],[w6,w32,w4,w5,w11,w39,w148,w176],[w174,w6,w32,w4,w5,w11,w39,w148],[w6,w32,w4,w5,w11,w180,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 299 [15784538020924034331,2468785001551761267,4022908528546086836,14898152944664883979,2531358853291815605,2456662193343323250,15213857189425689459,807036224072584055,15010764795407282995,4043663756691025977,3832282019507707187,1084016261479658799,8444004253318599413,1089801700248708367,5977212334938328853,2323615042170449983,10428429329316934959,16078156027138096831,3832381938016395603,9491401304978890815,12748664725218470699,18245005808972805043,3725958891779015647,17535710472508388275,1084128917731357522,4902163456904458427,1320644770616578592,4970609663336755563,2391331306427318523,285746562123724577,4004226971091403761,17807838774572412991,515]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w381,w6,w4,w5,w46,w11,w39,w148],[w403,w4,w5,w11,w39,w148],[w381,w6,w5,w11,w33,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 235 [1116346369242238747,18104436349537940558,17529382974803428669,16209143852442801469,8584311142867477060,1185060298129809329,16208470518561448464,8985805024004403751,1204636737962353175,3321590133457320715,13482565725915845138,15502077669365914545,1214196362176559232,11182889847485434637,8221131864072993201,13551624995091194226,2813505184557234443,12734984264102932658,13578671166913780681,13196235072486490401,13558569493352664009,10666276722]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w6,w4,w35,w5,w11,w33,w39,w148],[w286,w6,w4,w11,w39,w148],[w6,w4,w248,w5,w11,w33,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 230 [15218555030315666227,13984305496191782204,3544821144055749419,16241655623126289459,3682171649588864962,5407799188443561137,17433649737455348635,8165225459654592948,13061922484104022805,4680382452968016724,1084032860516781835,5122599527332769972,15644926278147252513,6711529997057561055,5570124106912566109,1996739906127224157,12807318332024890834,13574682525767261466,15005202116538899388,16095191940011810053,772843526670500001,1853707658885877853,11188682402030394129,23808]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w250,w6,w4,w5,w11,w33,w39,w148],[w6,w4,w5,w178,w11,w33,w39,w148],[w6,w4,w5,w11,w33,w39,w148,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 264 [13558563574376119563,275560906431770914,17571282893888802877,4412702434745133597,9500411049996533145,4403027007753665597,12374973455967444751,14624511617472385179,2159952220204416175,3692107936419796026,9859379225791869707,1311129999470872717,12745683044719078067,13842780173431157049,3688886920767609953,3421664939440705308,10023943612267707186,10426028575763143819,13261835058470236345,795936991835960800,12365507716456833203,13389213789755322898,17995592031423503856,815427208013345234,12397192181987359155,792645657224219403,2355945623832468235,3686973083361450876]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w243,w6,w4,w5,w11,w33,w39,w148],[w174,w6,w4,w5,w11,w33,w39,w148],[w6,w4,w5,w11,w292,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 282 [1309353635545297675,14452297345372107027,2245936337405854247,14684001437567033138,7642043226262729531,18291845541470977212,5906949420346501405,10428559967893036188,12757303098559553339,2103087681878565411,12691162832664515313,12914003932593480227,9491442814491923379,3725525498230583099,4279458251697565243,16130486017361402860,13315371252466430881,11664246197718333635,17344050507523570444,17586287830442445632,1115498217405877056,13196122657411238820,8585877081650411952,8606978633500557791,13218670905399323056,5479109200087462441,17431665191338903989,2816087441849290182,11664212435081654130,2460216513132109307,2585207]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w293,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w175,w39,w148],[w75,w47,w6,w4,w5,w11,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 273 [18049232111889224353,1912492907516377792,1995684050770203182,2364813919808893371,18348192132320607730,16787363086570420765,10081587658339599499,10065139978008526479,13009748103470681979,5423543315238144180,16076736993043780063,2432272681372750257,2158548631502583988,5423658085953334347,6080268373556770112,16088182004242465972,10017913752729999025,16089305242458082114,12817082477998163633,2931962702827560442,12990290845856646324,3581144684698237108,13205805519842974578,4950378972181578820,5422934414747386651,13196140142465954891,1957713108614722625,2821266740636758451,531359198823235]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w34,w6,w5,w11,w39,w147,w148],[w34,w6,w5,w11,w39,w148,w433],[w34,w47,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 300 [1446800467314062785,4342526750031417890,7196746843339971835,13886222457540513983,2720749615221249781,12802427569589410827,17711168325424339994,12329366771959188253,6690974612754015681,12817221578429678115,6634103250461924863,6638558473676308959,1926046557788953358,12786037247562590987,4890762650430675642,17344505179192496314,15783950161255905600,8190669694021300747,1666801841794101537,2843779309844001319,8161051785601753639,16072778739680878967,8351096415982770531,5742778317970097260,9010513448920338356,13902814157392174861,2869100624559108721,15495511893312263986,17708946341726385600,14371588392227422749,3998628534252412405,8221298]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w34,w6,w4,w5,w178,w11,w39,w148],[w34,w6,w4,w5,w11,w39,w148,w176],[w243,w34,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 241 [232173783720922509,14452296621886599695,16068928118014606385,14029472649855578739,3682873652857148612,13920965981285298655,15215167125284052788,807229781918359031,3725023027252462863,12442492541273233872,15803394976591974301,4505889098003423,796307660114591159,2161077806574604251,16082548553543913324,1517454757295357873,1008156389454754322,12960006576404492605,15167030620625679805,817677244766346023,17371253627344325427,2446878704968872849,17308215116704548877,14539061302229766024,12876703585858966009,2158131452705739250,987189445444312844]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w34,w174,w6,w4,w5,w11,w39,w148],[w34,w6,w4,w5,w11,w180,w39,w148],[w381,w47,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 266 [4261445385884997041,6986127252788213851,14245927616331377715,16094464314932450744,2157462864778884723,11249413255216041356,18281712969103815282,11050440625477549392,16083396277183384845,12960006115977179585,2016363183581671869,4693318436740452575,18092843614281842609,17298242948142625860,13654734909916776253,3438493356702871760,16094864648762237298,16122801759523816129,15257102569148874007,4622900084210497495,13865466715253765824,7815647194011251782,2829224392048995396,9839027127973080103,76581127698037567,17841410147880746786,13672209554648053683,7835556079968135999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w6,w4,w408,w5,w11,w39,w148],[w75,w6,w4,w248,w5,w11,w39,w148],[w250,w75,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 268 [842049413970600459,17938047936913969019,17345369922947725579,2413806224647622648,8278304900932313202,17679818980618020642,1147324925744328944,6571352495130702646,18166956913687215887,2878064946085691151,8641314715589358450,1573393844485826418,17446133448390668290,3405853059354522112,17739397457487393974,1088658287219695360,1090929100274594992,4909560923936470192,3405848269195772148,1102024140427052214,17311025488034988544,70666828363395072,6860301711871982619,12991515071170717178,89294723063469124,13165217979712189771,17298162341498519796,68878562586380349,5434512916312181579,269057452343540]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w75,w6,w4,w5,w11,w39,w148,w176],[w75,w174,w6,w4,w5,w11,w39,w148],[w75,w6,w4,w5,w11,w180,w148],[w6,w104,w5,w11,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 305 [1083890525486680075,17510259250586398768,3581261871973457664,68610419181335323,67570624777929467,1101797831871625823,17510262754474407088,68189834269953536,9489807755393055170,1064450792825238456,12123109669993313075,4333092388059298075,15122858917500308063,12878240231198968646,3689804751188128562,2938548038446150540,4621382002153105435,3139535930470449268,5423490028266783239,10723316021119023387,17416775315602126004,5126265324920327437,5417342942918963831,12991632709879350452,2869320526085476596,14707431544949186850,12804333740562848716,2383725202157714625,13195868727798811415,5410150340709403412,18073472645520106097,177654127354952989]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w6,w104,w4,w5,w178,w11,w39,w148],[w6,w104,w4,w5,w11,w39,w148,w176],[w243,w6,w104,w4,w5,w11,w39,w148],[w174,w6,w104,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 289 [8859063904723589261,2373890192763582383,3616988365087445776,1279039619027172380,2159671468454126018,16139810082607893405,5093416086970170833,17595485628609471004,9276165581435768349,13280980057956087819,17892550102412657905,15762794386349481842,44203714186756873,3081025163829563820,1085572890463546379,17811471119463617045,16076110718565457165,15308566566328791265,1977914418566152777,7642028094687737519,2238888323029409826,4766069507734237461,12646705347344791343,9869795822665479670,1031873323000192816,15122978224455343872,16275853984316651979,16087688970357142258,6576084162103669985,2382785881793793041,5724908217308339986,4288473235537011272,17704827999681987320,4266519369757339744,15122960261113207611,17811658416728552892,120532509]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w6,w179,w5,w11,w39,w147,w148],[w6,w4,w35,w5,w11,w39,w147,w148],[w6,w4,w299,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 276 [3526620938673008881,3527179572686470974,1445970151033860738,2287741861994934548,2016235227136019265,1234287227653763618,12802356121824243739,13723557797150464790,16275757381695970801,12804034517676766903,1953202013002931697,1091561822359708082,4503576472179436275,3436458862123471821,5422803495621538828,1267474600500610113,13838440927403843780,14691268702293328416,12796684432299177648,5426925563630891284,17513431046405426251,139839321758879261,2457571216002507231,1998415276034207931,12682613404280520635,14636126434908140043,8216261197855879906,9745216916231685744,489633046534]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w183,w6,w4,w11,w39,w148],[w6,w4,w248,w5,w11,w39,w147,w148],[w250,w6,w4,w5,w11,w39,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 260 [5428162553041343669,1950658196032275781,12980021325243075788,1446238299340520641,16275989390757610002,17456587612726697471,17714298586726882608,869860076596780342,4905743920926049019,12469887670928399028,12835930688861370735,13844103037461744452,1246102990110979536,7731295951675262416,17714298844630180593,5409226801821998877,6703592510477162031,15073816043913698560,17777034563569787427,2789011428150848781,154195772751235874,17568852147972172546,5423658027558911302,4425706106047802173,274907916170628171,13165342321789940997,13542851008600677876,7727450505803144694,67071233618399]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w6,w4,w5,w301,w11,w39,w148],[w311,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 226 [8870738536358945307,14711882413256678307,1953192363479380403,1690857667937382835,2159262868390966307,14641269128136127086,17311642482754351587,8246732079564304157,17428702066522732306,11808283069186732670,18383127188606494498,13239670012593057274,14680061266054226295,2462537722159945085,18082518611839296071,206889617771987679,14707361249225616886,1953171133186165787,13601347728263442380,2827740644937727169,9059568958623047463,13771435733826892327,207025042790164349,176338587692838393]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w6,w4,w5,w178,w11,w39,w147,w148],[w6,w4,w5,w11,w39,w147,w148,w176],[w243,w6,w4,w5,w11,w39,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 286 [15451722276469781263,17375382279023005064,2083792176784588845,17920325088000991115,5462916861313973789,14461603958789168908,2159671798964587268,14114037315426610158,2489121200399403848,12735917160370541279,3312600607675513011,10163488248640495488,4696683458588827531,8001642409719304927,806408975091990711,1359923308299072271,12397278505278754998,7714867036781466079,794058141258093307,144082061187940528,1832713057766935659,795795128020913003,4255456556880560863,5434519592581668715,509715358688133698,2887615961937674251,1111153397316193024,7719775253739194819,11261451738509918129,2493879015157707298,822910983575351328,5906508260901674908,17998951522666140959,13166771725156531485,9867558349268187590,14107312500654595996,1359923722482219465,7754244644420056762,171526431904479]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w174,w6,w4,w5,w11,w39,w147,w148],[w6,w4,w5,w11,w39,w150,w148],[w6,w4,w5,w11,w39,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 274 [13624197270486250255,12817576536428311475,7713559601767136047,4767273834205404939,4261034146463159007,13768117535480405794,4288473837386053808,17925366388096761102,12950349076905053469,16085550565584209333,17927970158599336433,13812590581860521789,17561240751917889200,3310747018242837053,12732276152266371122,13960258077409262785,14734400409223035388,14757199884663108026,2821266743464041243,8584554965192808238,2847383407257722658,6273240182204407666,17777695008436908063,16100974983821385501,2512787300583945250,7733012561483791094,2512921928066863839,8579928083898969586,13956851103026018082,18213045955672719804,14707573424899890171,16079864073728501543,8225688346654997985,8140294669540467423,16114492964740231719,43051715001122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w300,w6,w4,w5,w11,w39],[w6,w4,w5,w11,w261,w39,w148],[w6,w437,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 276 [6945360308464550016,123857958104139552,9403991764768443419,3324714115450472224,4465080605899513952,14707573381949170167,13603036585339395020,16078689375811774407,13960245913883622690,2454780728858263068,1923506674647308065,2412893434769689515,8943629623672642225,17308142549184946911,2518774560509924141,13992538916084236735,14389205557799189543,12732595385728633763,806342392540236594,14645772043763717059,3756608062375345332,16419895800726013108,2603709652309132239,5417341357415087170,4747712384842613940,7488075]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w6,w4,w329,w5,w11,w39,w148],[w92,w6,w4,w5,w178,w11,w39,w148],[w92,w6,w4,w5,w11,w39,w148,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 271 [12806824996534690331,17586305079984235463,1964172025539795776,270815470266987535,12844895211494849570,270818244326333217,3665924821390939220,16438703875847861188,4921102552957404338,3665892564355904546,17922312799275721798,17852703301043286138,12914003259557901101,17294078426946350584,10344079068610895677,13985015093627175362,17421269924478235841,16105767266168390129,17447661022497937714,3311851257441067821,13886990956200946627,17450871358791648506,12400292184240206764,17451285261405128641,12822235358904541105,3665767033711828763,795919222965918413,3081044983754288044,2004347488893842703,7765100697424322783,13997833515940843278,112336682]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w243,w92,w6,w4,w5,w11,w39,w148],[w92,w174,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w268,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 277 [11243166251172147216,2788039476929043217,15474121004339522338,17906909917587186248,11243738461325204513,7710178626204873439,11592074079112720927,16625540637023572470,16103770219333496305,17572900703630982962,301560011303887612,4266511054054382427,3310623961582164795,6986788519976242964,16073954834018671387,4766129978833182048,1108153305465934527,14101814650320827830,16099009627281737144,12326546377245376050,795431375092781323,15542097664874705055,17528818580642794413,12731851019056268333,1268626522076999865,12759986230420114347,1482774033820945258,12731970450916368139,14671348461690657561,13050510007734715103,16256615530811208890,17835344882033835505,3312883197659800621,3081693933038919556,12725775857361998508,3036553807191840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w416,w6,w4,w5,w11,w39,w148],[w6,w179,w4,w5,w178,w11,w39,w148],[w174,w6,w179,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 275 [2527499728575495068,16430199395875754787,3473010079228402689,11255702473194194736,11261754187592614699,11259530455810783683,3386970870289134748,14142511488281359410,11262731769443797449,17915592583053629892,17803591782199040160,3311486181674063814,13817946101464096612,4818606411834443960,16275891357289333118,7350239698918335687,16079872958812712961,2679075550725733380,17741136825891618918,1126174253564004768,2466697076913804730,1250636362783068435,16100634917418828048,17769383904079995474,3311749940962712845,351058350571708292,12683178612111230393,267323033150635509,3310251438918493104,1637]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w6,w179,w4,w5,w11,w180,w39,w148],[w6,w179,w4,w5,w11,w180,w39],[w381,w6,w4,w5,w11,w180,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 303 [4251064756770813979,17417138882147748367,351275291630431501,2411520651619598263,154335915080434721,1977668137832775600,171185174849642975,16100635600811458817,17830022571847711554,2458972349549393197,1957970703305542352,1973054656979583602,15050779184651489503,2430485533082459390,12890084310548159271,2504531488197817039,8226992593941897767,3202660523690883884,1957625336400306939,3219278430925407858,8139992087944898221,8551681973239655853,2477088511248597120,9404297208325632514,6885952013716171904,2920523247537926024,3437028417704042632,3172542335026995756,3170569333854962368,8226738948218252156,124]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w6,w4,w5,w438,w11,w39,w148],[w439,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 206 [12140309318222751755,3134707835668560651,2409551179337443339,16300622888693757810,13114705728199722611,8234636235675928076,7052792480121954930,2307920950481548815,840050170842872587,7831785170175244217,5124573489462445413,587732453232238838,2885567161572196536,4478586220788056200,8205681805427220487,35216078956322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w6,w4,w5,w11,w440,w39,w148],[w6,w4,w5,w441,w11,w39,w148],[w6,w4,w5,w11,w382,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 277 [9491498599092140929,12140362815321387961,9225768663964265977,4256248068033282320,12682482981414351122,368363134882218243,18428647572056703233,12993252119401633853,16180699405294435119,615736089338318689,13440914724190990404,596929547330093752,16366946512158343296,14645712586965486401,5621622650159543296,15441509700451142468,5238683917362798088,9324896569463277123,14952435424612651026,2378200220312961458,513417032202627863,8225576260099047681,167511547910]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w6,w383,w5,w11,w39,w148],[w6,w4,w336,w11,w39,w148],[w6,w385,w4,w11,w39,w148],[w6,w4,w5,w11,w297,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 301 [1012731229730052993,594959276336710072,1274988300649697408,2162010399938379796,1274523505014190516,13604461556259729698,13122154662014614721,4715851628619832513,8382963946242576919,7733488985319036085,4563254885482835446,5899502567144374021,4539720737180767218,2163700370868994565,464476730085484327,13601353706747463520,5547521857646868161,14389487671838538523,8222417530381328300,8249681608114487730,2818727190851646066,7826531150819960690,2794300898300763595,12987808626376099698,445292669580767778,17808972291252382828,2158481131344016445,8247389469945908091,9927]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w6,w421,w4,w5,w11,w39,w148],[w337,w6,w4,w5,w178,w11,w39,w148],[w337,w174,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 276 [2453234170904935179,3509195861713423115,2410282529432144683,2322929193084612642,3472329414021367586,8247184322556536747,3427790375533092402,3904043510686781941,10024040310617483047,628458112628076572,12847480138475146022,16137855386025997352,1975021964484980834,4332957881752715704,16086889253093794527,2933002261565322594,7449762248020647714,628079382965567023,3624268453047443595,12949453908638760258,6946456276466140595,14466233663356795075,9879605381663350584,13989237836608987871,3310746661835260931,9843051800288343190,16097554521728617974,630610008525553809,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w422,w4,w5,w11,w39,w148],[w250,w6,w4,w11,w36,w39,w148],[w6,w4,w5,w178,w11,w36,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 229 [16968414410285623985,9226268473807806443,1446976325011178832,5787213826217454336,5360091698913662132,435641903773403904,3318577564630410753,1004773011885473888,15328488681929161022,28230765357282644,1492198570669552059,13021032448406066353,6103703703511238212,6918766323252480852,3110785790980071267,5607536297756139405,14178197046311204033,13141727174180217073,18173201001318909452,27028419300319967,27028336445800387]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w174,w6,w4,w5,w11,w36,w39,w148],[w6,w4,w5,w11,w344,w39,w148],[w304,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 305 [2277622268923974431,6150733010207584755,5821971157792574309,3818486565105456485,4289132519503783350,12949450739531248856,7124446541490029493,13314258775079571147,12782911251195848117,5624422012254427834,5624420687685934925,5624423883859365755,1176853476379675466,1345187788757840299,339183258422034763,5821841504717228880,14657200649455095888,6944660899953946624,6071497868664791775,4232165080321492053,7833448684051436411,14655894278575939787,12951011934594924640,13525359900099328779,459572772473125682,2274866407446540771,434041012768604261,28769847129269022,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w174,w6,w4,w248,w5,w11,w39],[w6,w386,w5,w11,w39,w148],[w387,w6,w4,w5,w11,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 231 [1018938740831416895,6943374482710126427,16095970994118058207,5620439560016515698,4549750252775858114,7079483106307474866,18252260412396552032,459374175625409087,16094713046152097627,6946345466734163697,8867013748609540150,3251033042713403488,7930258766760215037,5030387609177088223,1923324359167460536,361701942479860139,4950780147424514134,1315412016084836358,9313446513007941456,14952435424612929554,5086410936156294,1689283736175874]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w442,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w307,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 242 [18051398036378596543,1345215853795719499,4923943679092899521,14749395390459851339,17317749778247675070,5473210024032780107,1176855675939816600,5791630500743000491,4999090165940022981,9466571235155790667,9778344463003517059,38342387322858298,3616725263917147656,2161659527461286199,4374684500471073935,459370873056814592,432352175052513382,7256481126933545728,6986046953570918541,432454828201894371]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w250,w174,w6,w4,w5,w11,w39],[w6,w4,w5,w178,w11,w392,w39,w148],[w6,w4,w5,w178,w11,w279,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 264 [6955247602307882854,17727860695753973856,6281947233004329128,8277446128986895583,8277355865855615063,10306066129885708246,624022316462438554,6573599547172124262,18256413242059428831,17727962974584495968,5556878250950345533,15182394154462340093,3683079118497811848,14115164313742160323,14059282685133451745,4211674040562278196,4017523348799947200,3474029249293988386,14335459784478898611,4085762362601839616,3137657758786198411,15868630299524675763,3977297709897998108,12808768557755003899,2079568963006744760,14111798482430718771,10055372752928563005,3809814601756521695,4087213509550748852,15891822295717764147,139]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w6,w4,w5,w11,w279,w148],[w187,w6,w4,w5,w178,w11,w39,w148],[w187,w6,w5,w178,w11,w39,w148],[w187,w6,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 249 [13960245961389711899,1953192364851010364,3325669898961296332,2482570563343820583,3311232280406650311,17308333410538170120,18186432647604080416,3635494516602735499,3585200784560302942,14700557652513551071,2656926809935789556,16362284291364827442,3311134046206014401,3595213785951220552,9430339837396284127,16090476689899779269,10246449134578841474,3546728601878768433,15802246315679472414,17429976391045407564,12118609600658211917,13668515987308000227,12334817392365809149,1417255859462844721,4093546905686978769,1923372198881448717,4590041795603181995,16116181791923078111,67607966034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w6,w4,w5,w178,w11,w317,w39,w148],[w6,w4,w178,w11,w317,w39,w148],[w160,w6,w4,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 242 [10198633021110969142,5616916818186866536,126680353731588483,3906369973315330150,3759944826808049910,461113475233669116,441626235857207392,7413816910476403552,10614407727418643254,2373976773713638163,7264241108767472716,5616890562064043510,17524830091978399571,7377848243863117325,16203706267146910771,388118151316960866,6944774059905648134,12912870501119975520,6919251080605018939,17555961481297523507,2158318820466567213,17572908504581332957,7155641340221849700,5619987517894718175,432877419388876356,1611019776]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w160,w6,w4,w11,w39,w148],[w174,w6,w4,w5,w178,w11,w39,w148],[w174,w6,w4,w5,w178,w11,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 208 [6944656592461302704,16203735627428126816,12951007077731089337,3801565537343570027,17956660886936408543,17511752316574129981,484187494628591677,2039172791374810464,10055407798920956956,3919023566635940860,9430315227194274739,226551511078794170,137056761610821430,18434131038411961088,7927706849200464973,9430418018622909942,17883224869078314492,6986879155346943478,4962830784766835597,3899619494349778425,7053528940286370659,863441525816228783,17538762314155422399,7143799051901974573,8673257141215]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w6,w4,w5,w178,w11,w39,w176],[w287,w4,w5,w11,w39,w148],[w6,w388,w5,w11,w39,w148],[w389,w6,w4,w5,w11,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 267 [12936652065022706563,7494104693995176834,1359821134364870240,6919333274141797875,6944656618219069446,3908614304772939872,28819719698591222,11577541356566215270,12132600343291322235,2157453358149970015,16077320639991635834,29823015200880146,16072535656374863366,459373931899442019,16114987847494893920,11815565117922183904,1923319686243061688,1157530665858609579,18157374869562462224,9810529276366390239,11020543138587163,10142581467981709751,2812252226587392027,27549777275127591,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w390,w6,w4,w11,w39,w148],[w243,w174,w6,w4,w5,w11,w39],[w174,w181,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 241 [5787214495797806341,9651684048596918352,13279337976532033759,1491161082771802180,5044141857203159060,185455971352864256,7349881214809432120,10583339868167888950,8731901698879598068,1535147295314413152,9260389523768382175,13273107424235696902,16275760771559340082,12627528424670440946,8906310143862399072,11048822995241479673,16110185834283112704,10970374598416766036,9842785799468259336,2202429524573520016,17384703532396175839,4463226181290417981,69293356630274114,40542330905946377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w181,w4,w5,w11,w39,w148],[w320,w174,w6,w4,w5,w11,w39,w148],[w174,w6,w4,w349,w5,w11,w39,w148],[w350,w174,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 269 [13519991163849511647,18047416808139422608,12247414984778893613,2159911556670939024,17572804050960965454,16070009910565613054,3737711867364707682,5205590893112401422,9668647858175184905,10201461871286041403,13096122150674185051,6598949898301692677,4464883483742657420,17911624860597566327,12727981392164157741,1250612405056712179,4340390517751667547,11736183576598913759,13160326639541392820,13095925516118913253,10583419302154659261,17945599563965447604,12836298676024052269,17362983770593146291,15577379099407073039,16081856849912544028,410865759899482561,2158271797198566915,6281941431413833964,17362945428915323615,9773619919839362444,14245927639327914892,6957036173415266510,1048254792035655564,11671390172686541791,2576535872677188319,14465823480183899074,18293867481354072616,13900957888564422701,8277360126429350088,3314031962306177526,973929]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w174,w6,w291,w4,w5,w11,w39,w148],[w174,w6,w4,w5,w423,w11,w39,w148],[w340,w174,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 444) (nx := stop_x_7) (decHints stop_P 221 [13383059793010096443,5617027867003796371,17703955506040617814,16085798993333129042,9491401416450636962,6583112763581849497,14246490566413366704,7268806892426243576,6605124742735134780,17883219856135085915,17153636139969410351,1007097735489129977,6150615687365335534,3311550890167283712,16203786086856766985,13093003923500718958,13143110884703204787,13746675351339005541,16108350417193009109,434000189199856306,13749138231112105670,4277157075395916732,28628756066579983,7124525010122229168,10583456985326161406,16203949320284540410,6946052278064995103,6584705618007806976,17430879373042346390,6603828852525]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ (((stop_d_8_7 ++ stop_d_8_8) ++ (stop_d_8_9 ++ stop_d_8_10)) ++ ((stop_d_8_11 ++ stop_d_8_12) ++ (stop_d_8_13 ++ stop_d_8_14)))) ++ (((stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17)) ++ ((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21))) ++ (((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ stop_d_8_25)) ++ ((stop_d_8_26 ++ stop_d_8_27) ++ (stop_d_8_28 ++ stop_d_8_29))))) ++ ((((stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)) ++ ((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ stop_d_8_36))) ++ (((stop_d_8_37 ++ stop_d_8_38) ++ (stop_d_8_39 ++ stop_d_8_40)) ++ ((stop_d_8_41 ++ stop_d_8_42) ++ (stop_d_8_43 ++ stop_d_8_44)))) ++ (((stop_d_8_45 ++ (stop_d_8_46 ++ stop_d_8_47)) ++ ((stop_d_8_48 ++ stop_d_8_49) ++ (stop_d_8_50 ++ stop_d_8_51))) ++ (((stop_d_8_52 ++ stop_d_8_53) ++ (stop_d_8_54 ++ stop_d_8_55)) ++ ((stop_d_8_56 ++ stop_d_8_57) ++ (stop_d_8_58 ++ stop_d_8_59))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_7 stop_l_8_8) (LevelN_append stop_l_8_9 stop_l_8_10)) (LevelN_append (LevelN_append stop_l_8_11 stop_l_8_12) (LevelN_append stop_l_8_13 stop_l_8_14)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17)) (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 stop_l_8_25)) (LevelN_append (LevelN_append stop_l_8_26 stop_l_8_27) (LevelN_append stop_l_8_28 stop_l_8_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)) (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 stop_l_8_36))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_37 stop_l_8_38) (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append (LevelN_append stop_l_8_41 stop_l_8_42) (LevelN_append stop_l_8_43 stop_l_8_44)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_45 (LevelN_append stop_l_8_46 stop_l_8_47)) (LevelN_append (LevelN_append stop_l_8_48 stop_l_8_49) (LevelN_append stop_l_8_50 stop_l_8_51))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_52 stop_l_8_53) (LevelN_append stop_l_8_54 stop_l_8_55)) (LevelN_append (LevelN_append stop_l_8_56 stop_l_8_57) (LevelN_append stop_l_8_58 stop_l_8_59))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 173 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w80,w4,w5,w11,w39,w148],[w6,w1,w4,w5,w11,w39,w148],[w6,w4,w5,w19,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 275 [13770309610280251471,17359053230481042421,16080655042687561560,17388334323018100737,13040822850044419876,16080098414640476639,12817024592601938609,801076403784075262,4896171316642689503,16089987033156941439,5752212392907240881,12817168801900463869,16121614559484780028,1159601132364607728,18136260541079224747,485117401057180480,14656410216853543856,5725893760527592624,6944757462250972934,17651602579415720032,6946521368757369521,432533649805193473,8072244962260372230,13555766662965170721,1510091395033734999,8175554025234580004,1302790926960301937,6220689715100065618,8415916671085885270,8459859093525722229,2604230632640823844]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w23,w6,w4,w5,w11,w39,w148],[w45,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 211 [8212066904583567285,17635170085558968699,8463472461276820871,15122888972613407924,8211594777393045266,8212066815192232437,1663641861314474484,4568645722917091095,6218156433293923934,7397149706085201483,5117413517095816063,5117901671958343803,434324085125460171,13956730062245049863,1964172072912534460,4765977354193386240,532678681399664647,452049245116507166,1824]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w6,w32,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w33,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 226 [1923453970288687025,3683678357759799671,1212327228117043699,8510872881630810027,14409174050482621943,12328834736904207217,8206012748131604139,12328347894560184311,1923506617129498391,14780241625840986903,16275853400312378355,807253406395796336,3743405032623616831,12916177546264133387,13795439402109058855,17344275907282608317,9043077910221879091,2821261610509608743,15202674045104387879,13243722202228686127,8046585594290937716,17685479775617907380,8246779702794481510,11020896407050743]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w34,w6,w4,w5,w11,w39,w148],[w75,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 203 [17436244576577845169,14635215210537488064,12768821483447981233,1633587395456079732,17370032957860739766,18108761625079844800,8841035633455619776,8840857400973057822,12802355741882306417,17831808225665292058,16084879226220744460,17417586312107489601,8246779740740252341,16102453115012739698,2159320334975053232,1996767796865932175,13110466010001029983,1996767755308744031,8246902848843053919,12812584977700965170,3966254492852898548,2328888219986244303,1831]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w6,w104,w4,w5,w11,w39,w148],[w6,w4,w5,w11,w39,w147,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 225 [17375473064856725425,16086591736407331138,2658799370895553520,1005480564674015042,12786083379608514879,8235702132478252836,2159320032992129633,1491055557303628053,16087460490213266452,2604326287527703121,14055535635615326991,14194434598192820476,12858475336239817487,8990046650831258039,8223730661499123570,14949543323945475575,13461504801790961447,9592094805999121012,10014125266612744818,16275853414250426187,5899565047009632127,3084690995587033853,7052486874924513143,5052465349857254898,114]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w92,w6,w4,w5,w11,w39,w148],[w6,w179,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 210 [8581523014997358513,7052486478245704049,7453869850799077141,1232598857052714865,12862223480565537740,8150602442081415713,2821244217607656625,8190669721141162359,13616389869975286049,1329260500324513679,1088198854390189947,16865718512613527786,12781609461761407987,14275842073581144852,1690171065990036145,12781516327767818167,12789368749809430906,8169918296017500026,17794249308014469473,512846728415077917,2235504547426783]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w6,w4,w5,w11,w39,w148,w433],[w381,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 208 [9515836635372595211,9799982494728714251,8102543144340451451,8246204660834957170,445301118428645234,16102057960669579015,32776301887030129,9777444564112967458,724905248187281631,392340271838660102,8205407295323168614,8653509217417062151,1118283449152573697,576610802370576260,8174449703173689361,72340172929724513,17753196641554054942,1979721501]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w337,w6,w4,w5,w11,w39,w148],[w6,w4,w35,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 211 [2821419091858929586,10889128542866974503,17075242346921490290,1966699139704944498,14757200185443596066,14707392033859816475,2482172180679472667,8409992240360268402,8584465583018832422,8607073672382278031,17356797626060880694,16082560681274489781,12951002876640736752,507418527577866347,5420855654495811174,282800989423712463,6944656592103475046,6934731943726567115,28344577042898944,393318]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w6,w4,w5,w11,w36,w39,w148],[w6,w4,w248,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 204 [5989597422355952113,3600543374307025695,12907089997033764219,2252678538039074292,12329362278168465891,12781569008219764085,16097190414687661242,11476496435882184833,5428886304952284777,7226965024533765963,13236285845452534964,15635284459786066171,13659342735479365819,30326247528285179,12710854740892082363,10012832320042252026,14656409048321510315,7424014680288357552,16203775975742201931,16090060060856026626,2158919695470491105,6293080]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w6,w4,w5,w11,w39,w148,w434],[w250,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 228 [16100102518742297473,13278440768892012272,17904999678299080772,12802344281471741709,16098874843885292314,302549758836692609,7351199526471206069,7226952794856842592,9358318077051889152,8445144262097895496,8864878985540432997,533122094364298744,7831983391051393895,13141586618544951247,16085715182189526922,13800365575123208176,12324521932958468227,13379996233435362415,6919813769954616506,434039713530144262,453538611692784486,105581706606086]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w435,w6,w4,w5,w11,w39,w148],[w6,w4,w5,w178,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 211 [13077061470886234037,6200530238116943620,6944679750566457419,423889228384837398,17294647337392795167,1491161082763759841,5787208329583788052,28230284346418528,16082228869059706950,17507665345141142264,17933104961797283631,17932559604049194994,3426662042209062386,9358386801934057327,9358377968548896635,3976838862094596798,18063697440970175855,16097806934422511548,10511343364043336226,14645353290292161714,15489845174002424310,9452480243027538918,3168068490887987679,18347615601263653599,17428710526198755114,3098088855850573666,656969241311]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w6,w4,w5,w11,w39,w148,w176],[w243,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 222 [2236916276869958431,10024965460152849915,13300809793641417503,6883664713490339319,8067055678571798377,18000690880601609718,17774412506246340472,8371618270636185885,12683825814469369952,10511232259990801260,16081502018440338939,3395257167029167089,451168536339940960,7043875015538206215,9349718025044985776,14629392218246766715,8103771176132021424,9376356021380187318,17878179954307506048,613087143002568737,14931807121220984960,464202800424164853,16082882448855162976,10332953425672616417,6293089]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := [[w174,w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 173) (nx := stop_x_8) (decHints stop_P 111 [215488744197174799,3413992602251203039,11664230646350854064,7688385495142948720,13135793900258189259,3311478621429167724,11478536553552869332,6985135115696286462,17307158477711405103,9152147937104506720,6985135115444642039,6930761607383543855,4104009845818519903,13122920658021183967,2512840324346811103,15122918090228801387,17754739902480768864,18077976588744828957,7111159579175547933,2159031899683655526,231]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5))) ++ ((stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8)) ++ ((stop_d_9_9 ++ stop_d_9_10) ++ (stop_d_9_11 ++ stop_d_9_12))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5))) (LevelN_append (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8)) (LevelN_append (LevelN_append stop_l_9_9 stop_l_9_10) (LevelN_append stop_l_9_11 stop_l_9_12))))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w6,w4,w5,w11,w39,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 45 [8063402558297714299,18370428534983170559,5748264928631877417,11885103973084894454,6625990598903774031,17473901676029408895,8934384097694662484,18397112078553314719,302969]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12318377203132852736
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [11, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 6]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 34) (p1 := 50) (p2 := 54) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128893__k13

theorem PEqualNP.Outside.V_meta_128893__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318377203132852736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12318377203132852736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128893__k13.upper, PEqualNP.Outside.V_meta_128893__k13.lower⟩
