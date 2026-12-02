import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128688__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 17506321826814554866
def w2 : Nat := 12153149036796881064
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 2459565876494606882
def w6 : Nat := 18229723555195321596
def w7 : Nat := 868082074056920076
def w8 : Nat := 14757395258967641292
def w9 : Nat := 15914838024376868060
def w10 : Nat := 18085043209519168250
def w11 : Nat := 3472328296227680304
def w12 : Nat := 18374966859414961920
def w13 : Nat := 723401728380766730
def w14 : Nat := 5497853135693827148
def w15 : Nat := 14468034567615334600
def w16 : Nat := 5787213827046133840
def w17 : Nat := 14719114078010526788
def w18 : Nat := 17364456273855836410
def w19 : Nat := 17316604797659443280
def w20 : Nat := 9857404096456984780
def w21 : Nat := 17721934948970067440
def w22 : Nat := 11596945995831746800
def w23 : Nat := 18062524867779689130
def w24 : Nat := 768438411859724970
def w25 : Nat := 922126094231669964
def w26 : Nat := 12295014589755599520
def w27 : Nat := 6147507294877799760
def w28 : Nat := 14754017507706719424
def w29 : Nat := 11574427654092267680
def w30 : Nat := 12249977906276641280
def w31 : Nat := 18422818335611355050
def w32 : Nat := 47851476196393130
def w33 : Nat := 6124988953138320640
def w34 : Nat := 17294086455919964160
def w35 : Nat := 18442521884633399280
def w36 : Nat := 67555025218437360
def w37 : Nat := 1080880403494997760
def w38 : Nat := 1012762419733073422
def w39 : Nat := 17216961135462248174
def w40 : Nat := 13889313184910721216
def w41 : Nat := 18378344610675883788
def w42 : Nat := 14916149568230969088
def w43 : Nat := 1084258154755919628
def w44 : Nat := 14699973487531969536
def w45 : Nat := 18432388630850633676
def w46 : Nat := 57421771435671756
def w47 : Nat := 18446462603027742720
def w48 : Nat := 18396359284067467084
def w49 : Nat := 11595820078744772844
def w50 : Nat := 17072280789786094828
def w51 : Nat := 12288259087233755784
def w52 : Nat := 778571665642490574
def w53 : Nat := 17307597460963651632
def w54 : Nat := 759431075163933322
def w55 : Nat := 9847270842674219176
def w56 : Nat := 18413248040372076424
def w57 : Nat := 38281180957114504
def w58 : Nat := 18384537154654240546
def w59 : Nat := 9570295239278626
def w60 : Nat := 18420003542893920160
def w61 : Nat := 14766965554206919918
def w62 : Nat := 3038287259199220266
def w63 : Nat := 18429010879589711808
def w64 : Nat := 9982943851654580874
def w65 : Nat := 18388477864458649392
def w66 : Nat := 12259548201515919906
def w67 : Nat := 17365019232399323388
def w68 : Nat := 12252792698994076170
def w69 : Nat := 14770906264011328764
def w70 : Nat := 14703351238792891404
def w71 : Nat := 18419899089289257120
def w72 : Nat := 18442505391958978800
def w73 : Nat := 6872316011595390720
def w74 : Nat := 1085102528146640640
def w75 : Nat := 18377512271783528970
def w76 : Nat := 17723341293061797120
def w77 : Nat := 18397292786619535440
def w78 : Nat := 12659529495044140800
def w79 : Nat := 12295003594639319200
def w80 : Nat := 18445331179792694010
def w81 : Nat := 2825787833715210
def w82 : Nat := 6147501797319659600
def w83 : Nat := 18374686483949813760
def w84 : Nat := 18446742978492890880
def w85 : Nat := 280375465148160
def w86 : Nat := 71776119077928960
def w87 : Nat := 18446727516610621680
def w88 : Nat := 1085086035472220160
def w89 : Nat := 18377781652132396810
def w90 : Nat := 17654379923751630080
def w91 : Nat := 18446473641093696010
def w92 : Nat := 17723071912712929280
def w93 : Nat := 18397485201154441040
def w94 : Nat := 12610271374108307200
def w95 : Nat := 18446550907555369040
def w96 : Nat := 12659337080509235200
def w97 : Nat := 18082228416801733360
def w98 : Nat := 1083695196212432650
def w99 : Nat := 18085032171453214960
def w100 : Nat := 12297641735351828480
def w101 : Nat := 1085097073538173450
def w102 : Nat := 17361652519204354810
def w103 : Nat := 187647121205930
def w104 : Nat := 17723336826295808240
def w105 : Nat := 18446463633819894000
def w106 : Nat := 18378908608601456640
def w107 : Nat := 11577242446809702570
def w108 : Nat := 723578337436019370
def w109 : Nat := 12297818344407081120
def w110 : Nat := 12297652773417781770
def w111 : Nat := 18374967890207113200
def w112 : Nat := 18374702976624234240
def w113 : Nat := 11574438692158220970
def w114 : Nat := 18422724877122972330
def w115 : Nat := 48038393173158570
def w116 : Nat := 67818908009165040
def w117 : Nat := 12297828652328593920
def w118 : Nat := 18446650250148948650
def w119 : Nat := 6148820867675914240
def w120 : Nat := 17361376567555522560
def w121 : Nat := 264913582878960
def w122 : Nat := 864704322795998208
def w123 : Nat := 904111420840086668
def w124 : Nat := 39407098044088460
def w125 : Nat := 10088076361798257664
def w126 : Nat := 10127482910086532108
def w127 : Nat := 39406548288274444
def w128 : Nat := 14717988710679366848
def w129 : Nat := 18398611856975790080
def w130 : Nat := 18422817605466914560
def w131 : Nat := 57646071807790284
def w132 : Nat := 14757394382794312704
def w133 : Nat := 14755143424793693380
def w134 : Nat := 14178682706715790540
def w135 : Nat := 18377781609182723840
def w136 : Nat := 6192543978356758000
def w137 : Nat := 18443912766842859760
def w138 : Nat := 18397485888349208560
def w139 : Nat := 1083695153262759680
def w140 : Nat := 1085273682593426090
def w141 : Nat := 1148435428713435120
def w142 : Nat := 1085350949055099120
def w143 : Nat := 45036683478958240
def w144 : Nat := 6845575888801652480
def w145 : Nat := 11574251045037015040
def w146 : Nat := 18446639212082995360
def w147 : Nat := 6872211557990727680
def w148 : Nat := 2814792717434890
def w149 : Nat := 723390690314813440
def w150 : Nat := 5832250510525092080
def w151 : Nat := 47850746051952640
def w152 : Nat := 5787390436101386480
def w153 : Nat := 17361464872083148880
def w154 : Nat := 18442240478376099840
def w155 : Nat := 4222124651642880
def w156 : Nat := 67553994426286080
def w157 : Nat := 18442520853841248000
def w158 : Nat := 14757183328101338124
def w159 : Nat := 18379188984066604800
def w160 : Nat := 17361640450346250240
def w161 : Nat := 12297642465496268970
def w162 : Nat := 17361657973812822000
def w163 : Nat := 17361377598347673840
def w164 : Nat := 65866149587976426
def w165 : Nat := 47851768254169326
def w166 : Nat := 1083695213392301838
def w167 : Nat := 18398892301160414992
def w168 : Nat := 280444184624912
def w169 : Nat := 723407243118776078
def w170 : Nat := 66992066674950382
def w171 : Nat := 18445336677350834170
def w172 : Nat := 16204198715729174752
def w173 : Nat := 18438018216285503456
def w174 : Nat := 18446463565100417248
def w175 : Nat := 12658122850304700330
def w176 : Nat := 18446479095702163200
def w177 : Nat := 17298590124267859984
def w178 : Nat := 16927600444109941482
def w179 : Nat := 18440833009002938346
def w180 : Nat := 17357137812790505696
def w181 : Nat := 23925441745453072
def w182 : Nat := 17339123414276829408
def w183 : Nat := 18422818627669131246
def w184 : Nat := 18446463608050090218
def w185 : Nat := 6148914394883773712
def w186 : Nat := 18446515585744318512
def w187 : Nat := 6148838528581439504
def w188 : Nat := 11574498297714368736
def w189 : Nat := 12250053772578975488
def w190 : Nat := 11574515889900417248
def w191 : Nat := 12297923133019193326
def w192 : Nat := 12297904441321516782
def w193 : Nat := 18446478056320077326
def w194 : Nat := 18397484926276534032
def w195 : Nat := 18446463625229959406
def w196 : Nat := 6148909172203540560
def w197 : Nat := 18379752002739633936
def w198 : Nat := 12297922840961417130
def w199 : Nat := 16204216307915223264
def w200 : Nat := 70369817935872250
def w201 : Nat := 63051356870541536
def w202 : Nat := 1075813776603614958
def w203 : Nat := 17213020425657839328
def w204 : Nat := 12320347724212513530
def w205 : Nat := 16208139425533583598
def w206 : Nat := 12316969972951591662
def w207 : Nat := 18028747355170470450
def w208 : Nat := 5769199153654550544
def w209 : Nat := 17339123139398922400
def w210 : Nat := 18446479138651836170
def w211 : Nat := 18427322003959250874
def w212 : Nat := 18441958926089912302
def w213 : Nat := 281397667364846
def w214 : Nat := 17343626807746818224
def w215 : Nat := 17361429550272098352
def w216 : Nat := 18422801799987261600
def w217 : Nat := 23925716623360080
def w218 : Nat := 13901135314323947754
def w219 : Nat := 4553208699722678064
def w220 : Nat := 18446743184651321136
def w221 : Nat := 280581623578416
def w222 : Nat := 71776325236359216
def w223 : Nat := 3472555895134682928
def w224 : Nat := 18080539541171272426
def w225 : Nat := 18446727310452191424
def w226 : Nat := 17361376773713952816
def w227 : Nat := 11592442327483850976
def w228 : Nat := 18067028536127584954
def w229 : Nat := 18446687779573189836
def w230 : Nat := 18085047624745549566
def w231 : Nat := 723406143607148046
def w232 : Nat := 5787143183424032784
def w233 : Nat := 18442521059999678256
def w234 : Nat := 67554200584716336
def w235 : Nat := 18442296759627559728
def w236 : Nat := 18369900232523579118
def w237 : Nat := 17215835218375274218
def w238 : Nat := 6148914669761680720
def w239 : Nat := 12315844055864617706
def w240 : Nat := 18446463427661463744
def w241 : Nat := 6148821211273298000
def w242 : Nat := 17289019829028581358
def w243 : Nat := 18446691078108073932
def w244 : Nat := 3689345503322124336
def w245 : Nat := 1229781834440708112
def w246 : Nat := 18398892576038322000
def w247 : Nat := 18085042865921784490
def w248 : Nat := 17216979827159924718
def w249 : Nat := 4919131752989213764
def w250 : Nat := 4629771061636907072
def w251 : Nat := 22518341739479120
def w252 : Nat := 19140590478557252
def w253 : Nat := 225176545447116
def w254 : Nat := 18446743708637331370
def w255 : Nat := 281105609588650
def w256 : Nat := 17348130476094714048
def w257 : Nat := 281251638476748
def w258 : Nat := 18374967735588290508
def w259 : Nat := 18446726485818470400
def w260 : Nat := 3688504376926679856
def w261 : Nat := 18446744009285042160
def w262 : Nat := 281406257299440
def w263 : Nat := 54044020174749888
def w264 : Nat := 13511005043687472
def w265 : Nat := 1030792151280
def w266 : Nat := 71777149870080240
def w267 : Nat := 52982716575792
def w268 : Nat := 18446743854666219468
def w269 : Nat := 12297829382461849600
def w270 : Nat := 18216212550151634124
def w271 : Nat := 18446744073692774400
def w272 : Nat := 6148914691230924800
def w273 : Nat := 12605204747201282048
def w274 : Nat := 67253750442421998
def w275 : Nat := 7378697629483820646
def w276 : Nat := 18446744069414584320
def w277 : Nat := 18446744071981537536
def w278 : Nat := 28823035903895142
def w279 : Nat := 7378697629477135872
def w280 : Nat := 11068046444215703808
def w281 : Nat := 7378697627765859942
def w282 : Nat := 17216961135446650368
def w283 : Nat := 18446744069427953868
def w284 : Nat := 17216961135462187008
def w285 : Nat := 18446744071575470284
def w286 : Nat := 18446744071008419840
def w287 : Nat := 17216961132762254848
def w288 : Nat := 4966983229185606894
def w289 : Nat := 13522827173100698538
def w290 : Nat := 3732415143318664140
def w291 : Nat := 3741422480014455788
def w292 : Nat := 18374966859414896640
def w293 : Nat := 1426536949196002252
def w294 : Nat := 3674993371882992384
def w295 : Nat := 1435544285891793900
def w296 : Nat := 17005851681654631424
def w297 : Nat := 1369115177760330496
def w298 : Nat := 10650049725686649804
def w299 : Nat := 8084084684473004080
def w300 : Nat := 9165669668763140096
def w301 : Nat := 9165809523649150976
def w302 : Nat := 9165809525783199744
def w303 : Nat := 17050888365133589664
def w304 : Nat := 12964935256505103340
def w305 : Nat := 18446744072109465760
def w306 : Nat := 12943542831852598176
def w307 : Nat := 14786106144685477170
def w308 : Nat := 3617008641903833650
def w309 : Nat := 3660356449752330956
def w310 : Nat := 3673304496252531450
def w311 : Nat := 4210752250
def w312 : Nat := 14482108531202509050
def w313 : Nat := 17076784458133990652
def w314 : Nat := 4340410370284600380
def w315 : Nat := 13902824189954408688
def w316 : Nat := 3612504973555937826
def w317 : Nat := 12605204747216924398
def w318 : Nat := 7349986743765984768
def w319 : Nat := 8574984534393648896
def w320 : Nat := 17149969068787297792
def w321 : Nat := 17216698429492559872
def w322 : Nat := 4294901760
def w323 : Nat := 11024980115648977152
def w324 : Nat := 7378585041211097088
def w325 : Nat := 18403677745132797798
def w326 : Nat := 28710885717835878
def w327 : Nat := 18446744071132571238
def w328 : Nat := 1717986918
def w329 : Nat := 18446744073692839680
def w330 : Nat := 4278255360
def w331 : Nat := 18446744073709486080
def w332 : Nat := 5476460711041321984
def w333 : Nat := 16126510436727971788
def w334 : Nat := 9280934547926319308
def w335 : Nat := 6845471435196989440
def w336 : Nat := 104453604663040
def w337 : Nat := 18446744071008444160
def w338 : Nat := 1593859840
def w339 : Nat := 18446744072850558156
def w340 : Nat := 3435973836
def w341 : Nat := 6866968313454157644
def w342 : Nat := 262705969688302
def w343 : Nat := 2233819500556328704
def w344 : Nat := 13474975696904305408
def w345 : Nat := 5692636791740321536
def w346 : Nat := 2372307302254125292
def w347 : Nat := 18441395967546425324
def w348 : Nat := 66429108131463404
def w349 : Nat := 9172846507576819532
def w350 : Nat := 12898506148373639936
def w351 : Nat := 18446604216689459404
def w352 : Nat := 18446639538500509932
def w353 : Nat := 18446744072114446572
def w354 : Nat := 3602934678316659200
def w355 : Nat := 18389040823002136370
def w356 : Nat := 14073963587174450
def w357 : Nat := 14772032181098302720
def w358 : Nat := 18070969245931993800
def w359 : Nat := 18360329937284300492
def w360 : Nat := 275092655372850
def w361 : Nat := 4197644850
def w362 : Nat := 14844090874664635904
def w363 : Nat := 71777214277877760
def w364 : Nat := 18288271243717967308
def w365 : Nat := 4539697694678990592
def w366 : Nat := 935637099275357436
def w367 : Nat := 12587190073825341102
def w368 : Nat := 11719107999768421026
def w369 : Nat := 17510262536618963712
def w370 : Nat := 2497847057451721386
def w371 : Nat := 18226345803934399728
def w372 : Nat := 9847833801217706154
def w373 : Nat := 13450768479534365354
def w374 : Nat := 18446744070270235392
def w375 : Nat := 9991951188350372522
def w376 : Nat := 14119000270653408240
def w377 : Nat := 17577817561837401072
def w378 : Nat := 14973571339666640844
def w379 : Nat := 11683078652985254434
def w380 : Nat := 17524350579108937728
def w381 : Nat := 18446744069629283532
def w382 : Nat := 8594125124872206148
def w383 : Nat := 13513256877861419912
def w384 : Nat := 2516987647930278638
def w385 : Nat := 1157442765409226768
def w386 : Nat := 17159539364026576418
def w387 : Nat := 17207390840222969548
def w388 : Nat := 15924971278159633664
def w389 : Nat := 15982393049595305420
def w390 : Nat := 6144129543616877892
def w391 : Nat := 12731870419501494448
def w392 : Nat := 17197820544983690922
def w393 : Nat := 3963228146148325120
def w394 : Nat := 18014673391583296000
def w395 : Nat := 345656545701004492
def w396 : Nat := 14902075604643794638
def w397 : Nat := 4251462920413657856
def w398 : Nat := 14846905667382070794
def w399 : Nat := 4254277713131092746
def w400 : Nat := 1175457438800810064
def w401 : Nat := 4634274729984802896
def w402 : Nat := 4957412933946328268
def w403 : Nat := 18225219886847425772
def w404 : Nat := 4543075445939912460
def w405 : Nat := 17564306556793713600
def w406 : Nat := 3529750067663352060
def w407 : Nat := 18158790778715962368
def w408 : Nat := 18172301783759649840
def w409 : Nat := 13455272147882261178
def w410 : Nat := 16186184042337591456
def w411 : Nat := 13473286821273844474
def w412 : Nat := 3526372316402430192
def w413 : Nat := 2449995581255328256
def w414 : Nat := 12727366751153598624
def w415 : Nat := 16208702384077070576
def w416 : Nat := 3458817291183992832
def w417 : Nat := 216176080698999552
def w418 : Nat := 16932104112457837306
def w419 : Nat := 13892690936171643084
def w420 : Nat := 2464069544842502706
def w421 : Nat := 18394107449893519172
def w422 : Nat := 14178673876263027908
def w423 : Nat := 14738254668489084040
def w424 : Nat := 3684563667122271010
def w425 : Nat := 13835269164735971328
def w426 : Nat := 1224997790627664128

def s0_T : Nat := 6365935209750747224
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,64]
def s0_QM : List Nat := [1,2,4,32,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 15625477333024561368
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [2,4,32]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 8536140394893047414
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64]
def s2_QM : List Nat := [1,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w0,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w8,w10],[w11,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8603132461567997796
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32,256,512,1024,4096]
def s3_QM : List Nat := [1,2,8,16,128,2048]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 6 6 64 1090785345 68719476735 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1504]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 17795682518166861558
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,128]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w13,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w3,w6],[w13,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 18399737035328388952
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,4,6,9,10,15],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,64,512,1024,32768]
def s5_QM : List Nat := [1,2,4,32,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 6 5 32 34636833 1073741823 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [2016]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 6796035536974798416
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,4,[0,2,1],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[4,6,9,10],[0,1,2,5,7,8,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,64,512,1024]
def s6_QM : List Nat := [1,2,4,32,128,256,8192]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 127 4 7 128 2113665 268435455 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1504]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 15336116641672254676
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,128]
def s7_QM : List Nat := [1,8,32]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17816511984275879744
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,8,9,10,12,13,14,15],[1,2,4,7,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,256,512,1024,4096,8192,16384,32768]
def s8_QM : List Nat := [2,4,16,128,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 8 5 32 35468117025 1099511627775 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2,4,5,6,7,8,9,10,11,12,13,14,15]]
def s8_d_3 : List (List Nat) := [[w14,w0,w3,w12],[w0,w15,w3,w12],[w13,w16,w8,w12],[w0,w17,w3,w12],[w0,w8,w18,w12],[w0,w8,w19,w12],[w20,w0,w3,w12],[w0,w8,w21,w12],[w22,w0,w8,w12],[w8,w3,w23,w12],[w24,w8,w3,w12],[w25,w0,w3,w12],[w26,w8,w3,w12],[w27,w8,w3,w12],[w0,w28,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 15 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w29,w0,w8,w3,w12],[w0,w8,w3,w10,w12],[w13,w0,w8,w3,w12],[w16,w0,w8,w3,w12],[w30,w0,w8,w3,w12],[w0,w8,w3,w12,w31],[w32,w0,w8,w3,w12],[w33,w0,w8,w3,w12],[w0,w8,w34,w3,w12],[w0,w8,w3,w12,w35],[w36,w0,w8,w3,w12],[w37,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 15) (nx := s8_x_3) (decHints s8_P 22 [13445620267683480352,323115227904]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 16 [12213208543785067488,6923]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 14033993530586874562
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,64,128]
def s9_QM : List Nat := [1,4,8,16,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,2,1]]
def s9_d_1 : List (List Nat) := [[w38,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w8,w39,w3],[w13,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 10416984888683040912
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [16,128]
def s10_QM : List Nat := [1,8,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 2 4 16 17 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,2,1]]
def s10_d_1 : List (List Nat) := [[w11,w29]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w29,w8,w3],[w11,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 14087474592218137472
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false),(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(2,3,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(0,[(1,0,1)]),(1,[(3,1,2)]),(0,[(2,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1]],[7,8,9,14],[0,1,2,3,4,5,6,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,256,512,16384]
def s11_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 7 7 2047 4 11 2048 8594130945 17592186044415 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,7,8,11,0,14,3,4,15,5,6,9,16,10,12],[20,17,18,19,13]]
def s11_d_3 : List (List Nat) := [[w0,w40,w6,w12],[w0,w8,w3,w41],[w0,w8,w42,w3],[w0,w28,w3,w12],[w43,w0,w8,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [5]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 5 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w40,w8,w3,w12],[w0,w8,w3,w6,w12],[w7,w0,w8,w3,w12],[w0,w44,w8,w3,w12],[w0,w8,w3,w12,w45],[w46,w0,w8,w3,w12],[w37,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 5) (nx := s11_x_3) (decHints s11_P 24 [1190922151195116048,3120631881]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 24 [3602880801724699360,13237967942424668955,2488]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 6321739961904878848
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,25,29),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18446462603027742720,6,[2,0,3,1],true) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(18446462603027742720,6,[2,0,3,1],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[8,16,19,20,21,25,28],[0,3,5,9,18,22,27,29])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [256,65536,524288,1048576,2097152,33554432,268435456]
def s12_QM : List Nat := [1,8,32,512,262144,4194304,134217728,536870912]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 7 8 256 282578800148737 72057594037927935 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [135136]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 18293900829152837088
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[5,6,8,10,11,12,13],[1,2,3,4,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,256,1024,2048,4096,8192]
def s13_QM : List Nat := [2,4,8,16,512]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 7 5 32 1108378657 34359738367 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9020847700835335472
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s14_B s10_B s10_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,4,[1,2,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,8,11,14],[0,3,6,9,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,256,2048,16384]
def s14_QM : List Nat := [1,8,64,512,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 4 5 32 33825 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 18408181413480693622
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,4,5,6,8,11,15],[0,3,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,16,32,64,256,2048,32768]
def s15_QM : List Nat := [1,8,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 8 3 8 2396745 16777215 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2016]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 6161018299921487232
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[7,8,10,14],[0,2,3,4,5,6,9,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,256,1024,16384]
def s16_QM : List Nat := [1,4,8,16,32,64,512,2048,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 511 4 9 512 134480385 68719476735 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 18399267165906097152
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[10,12,17,18,24,29],[2,4,8,11,13,19,21])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1024,4096,131072,262144,16777216,536870912]
def s17_QM : List Nat := [4,16,256,2048,8192,524288,2097152]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 127 6 7 128 34630287489 4398046511103 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [114656]) s17_cfg (LevelN_nil true s17_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 6194794747378816256
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,17,19),(2,16,20),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,5,[0,1,4,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[8,10,12,19,20,21,22,24],[0,2,3,4,6,9,11,13,16,17,18,25,27])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [256,1024,4096,524288,1048576,2097152,4194304,16777216]
def s18_QM : List Nat := [1,4,8,16,64,512,2048,8192,65536,131072,262144,33554432,134217728]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [3040]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 8391460049216894068
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,16,32,64]
def s19_QM : List Nat := [1,128]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 3 4 2 4 85 255 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 17826645238058645348
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,4,[0,2,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(3,[(2,1,2)]),(1,[(2,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,5,6,8,9,10,12,13,15],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,32,64,256,512,1024,4096,8192,32768]
def s20_QM : List Nat := [1,2,8,16,128,2048]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 11 11 63 9 6 64 285942833483841 18014398509481983 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3,11,12,13,14,15,16,21,20,6,17,18,5],[19,23,42,22,8,4,7,24,25,29,30,31,32,33,36,43],[10,9,26,27,28,34,35,37,38,39,40,41,44,45,46,47],[48,49,50]]
def s20_d_2 : List (List Nat) := [[w4,w29,w48],[w4,w49,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 2 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w4,w50,w3,w12],[w4,w29,w50,w12],[w14,w4,w29,w12],[w4,w29,w12,w45],[w46,w4,w29,w12],[w32,w4,w3,w45],[w0,w8,w3,w48],[w29,w0,w8,w48],[w29,w51,w8,w12],[w49,w0,w8,w12],[w32,w13,w8,w45],[w52,w0,w8,w12],[w0,w8,w53,w45],[w54,w0,w8,w12],[w55,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 2) (nx := s20_x_2) (decHints s20_P 4 [21588]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 15 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w5,w4,w8,w3,w12],[w0,w8,w3,w12,w56],[w57,w0,w8,w3,w12],[w4,w29,w8,w3,w12],[w4,w29,w8,w12],[w32,w4,w8,w3,w12],[w4,w0,w3,w12,w45],[w46,w4,w0,w3,w12],[w0,w8,w3,w12,w58],[w59,w0,w8,w3,w12],[w5,w0,w3,w12,w45],[w46,w5,w0,w3,w12],[w0,w8,w50,w3,w12],[w14,w0,w8,w3,w12],[w0,w8,w3,w12,w60],[w29,w0,w8,w50,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 15) (nx := s20_x_3) (decHints s20_P 38 [10630576496395227664,3652420672206418071,22031026]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w14,w29,w0,w8,w12],[w29,w0,w8,w12,w60],[w29,w0,w8,w12,w45],[w46,w29,w0,w8,w12],[w32,w13,w8,w12],[w13,w0,w8,w12,w45],[w46,w13,w0,w8,w12],[w0,w8,w61,w3,w12],[w0,w17,w8,w3,w12],[w32,w0,w8,w3,w45],[w62,w0,w8,w3,w12],[w0,w8,w3,w12,w63],[w64,w0,w8,w3,w12],[w0,w8,w3,w12,w65],[w51,w0,w8,w3,w12],[w46,w0,w8,w3,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 15) (nx := s20_x_3) (decHints s20_P 40 [12707876853970057985,11653657475749623840,12835294848228667787,1717]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w36,w0,w8,w3,w45],[w66,w0,w8,w3,w12],[w46,w0,w8,w67,w12],[w46,w0,w8,w53,w12],[w0,w8,w53,w12],[w68,w0,w8,w3,w12],[w0,w8,w69,w3,w12],[w0,w70,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 15) (nx := s20_x_3) (decHints s20_P 19 [7719956078307387825,5114634348]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2))
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 40 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w4,w0,w8,w3,w12],[w5,w0,w8,w3,w12],[w29,w0,w8,w3,w12],[w29,w0,w8,w12],[w13,w0,w8,w12],[w32,w0,w8,w3,w12],[w0,w40,w8,w3,w12],[w11,w0,w8,w3,w12],[w0,w8,w3,w12,w45],[w46,w0,w8,w3,w12],[w36,w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 40) (nx := s20_x_4) (decHints s20_P 235 [288290106816724996,2305917444100720752,10061851096057066001,8299486504303374849,1158007987432919520,577783035978742816,6777935357727689566,223821105708713440,16181435733913942726,14700369033420655537,2382741599154147616,3673865414347063841,3589010647210332690,8877610380511153468,14989803860688945635,8884797020715164465,8878219680930116531,1240691588591518259,18774187122977]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 11 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 11) (nx := s20_x_5) (decHints s20_P 26 [3101013151592088836,7339449322257169]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 18376744769717489664
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(4919131752989213764,3,[2,3,4],false),(1229782938247303441,3,[2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[12,17,18,24,27,29],[2,4,8,13,19,21,22])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4096,131072,262144,16777216,134217728,536870912]
def s21_QM : List Nat := [4,16,256,8192,524288,2097152,4194304]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 127 6 7 128 34630287489 4398046511103 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1]]
def s21_d_5 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 8 [17829888]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 6579859456275798864
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,4,[1,0,2],true) := mkSlice (w := 8) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,4,[1,0,2],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,11],[0,3,5,10,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,256,2048]
def s22_QM : List Nat := [1,8,32,1024,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 3 5 32 1057 32767 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 18400404404526866000
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,7,[0,2,4,3],false) := mkSlice (w := 2) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (71776119077928960,4,[1,0,2],true) := mkSlice (w := 16) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(14757395258967641292,7,[0,2,4,3],false),(3689348814741910323,7,[0,2,3,4],false),(361700864190383365,3,[1,3,4],false),(280375465148160,4,[0,2,1],false),(9838263505978427528,4,[2,3,4],false),(71776119077928960,4,[1,0,2],true),(1085102592571150095,5,[1,0,3,4],false)]
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,2,3),(1,4,1)]),(2,[(0,2,3),(1,4,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,2,3)]),(2,[(0,2,3)]),(7,[]),(2,[(0,0,1)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(1,[(3,2,3)]),(2,[(2,2,3)]),(1,[(2,2,3)]),(2,[(3,2,3)]),(1,[(1,1,3)]),(2,[(1,1,2)]),(1,[(3,1,3)]),(2,[(3,1,2)]),(1,[(1,1,2)]),(2,[(1,1,3)]),(1,[(3,1,2)]),(2,[(3,1,3)]),(2,[(1,0,1)]),(1,[(2,0,1),(1,4,3)]),(2,[(2,0,1),(1,4,2)]),(1,[(2,0,1),(3,4,3)]),(2,[(2,0,1),(3,4,2)]),(1,[(2,0,1),(1,4,2)]),(2,[(2,0,1),(1,4,3)]),(1,[(2,0,1),(3,4,2)]),(2,[(2,0,1),(3,4,3)]),(1,[(2,0,1),(1,1,3)]),(2,[(2,0,1),(1,1,3)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(1,[(0,0,3),(1,1,3)]),(1,[(0,1,3)]),(2,[(1,0,2),(2,4,1)]),(1,[(2,0,3),(3,1,3)]),(2,[(3,0,2),(1,4,1)]),(2,[(1,0,3),(2,4,1)]),(2,[(3,0,3),(1,4,1)]),(1,[(0,1,3),(3,4,0)]),(2,[(0,1,2),(3,4,0)]),(1,[(1,1,3),(0,4,0)]),(2,[(1,1,2),(0,4,0)]),(1,[(2,1,3),(1,4,2)]),(2,[(2,1,2),(1,4,3)]),(1,[(2,1,3),(3,4,2)]),(2,[(2,1,2),(3,4,3)]),(1,[(3,1,3),(3,4,0)]),(1,[(1,1,2),(0,4,0)]),(1,[(2,1,2),(1,4,3)]),(2,[(2,1,3),(1,4,2)]),(1,[(2,1,2),(3,4,3)]),(2,[(2,1,3),(3,4,2)]),(1,[(3,1,2),(3,4,0)]),(2,[(3,1,3),(3,4,0)]),(2,[(0,2,3),(1,4,0)]),(1,[(0,2,3),(3,4,0)]),(2,[(0,2,3),(3,4,0)]),(1,[(0,2,3),(3,4,1)]),(2,[(0,2,3),(3,4,1)]),(1,[(1,2,3),(0,4,0)]),(2,[(1,2,3),(0,4,0)]),(2,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(2,4,1)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(1,[(2,0,3)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(1,[(0,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(1,[(2,0,2)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(2,[(0,1,2)]),(1,[(2,1,3)]),(2,[(2,1,2)]),(1,[(0,1,2)]),(2,[(0,1,3)]),(1,[(2,1,2)]),(2,[(2,1,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,6,9,10,11,12,14,16,17,19,20,22,24,26,29,31],[0,1,2,3,5,7,8,13,15,18,21,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,64,512,1024,2048,4096,16384,65536,131072,524288,1048576,4194304,16777216,67108864,536870912,2147483648]
def s23_QM : List Nat := [1,2,4,8,32,128,256,8192,32768,262144,2097152,8388608]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 93 93 4095 16 12 4096 (ofL [281543712968705,281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[6,7,0,11,5,8,1,2,41,3,4,9,13,15,17,38],[19,21,23,25,64,12,10,14,16,18,94,96,97,99,102,104],[93,95,20,22,24,26,98,100,101,103,74,77,27,51,53,57],[59,65,105,106,107,108,66,68,69,70,71,73,109,110,111,112],[113,114,115,116,80,83,86,87,89,91,39,46,47,48,55,56],[121,122,123,124,75,126,78,129,81,132,84,135,28,29,30,31],[32,33,34,35,36,37,40,42,43,44,45,49,50,52,54,58],[60,61,62,63,67,72,117,118,119,120,125,76,127,128,130,79],[131,82,133,134,136,85,137,138,139,140,141,88,142,90,143,144],[145,146,147,92,148,149,150,151,152,153,154,155,156]]
def s23_d_5_0 : List (List Nat) := [[w0,w8,w3,w12,w71,w47],[w29,w0,w8,w12,w72,w47],[w73,w0,w8,w3,w12,w47],[w0,w8,w10,w12,w72,w47],[w74,w0,w8,w10,w12,w47],[w0,w8,w3,w12,w75,w47],[w13,w0,w8,w12,w72,w47],[w0,w8,w3,w76,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 22 [8511876591086282594,6761106]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w0,w8,w3,w12,w77,w47],[w16,w0,w8,w12,w72,w47],[w0,w78,w8,w3,w12,w47],[w74,w16,w0,w8,w12,w47],[w79,w0,w8,w12,w72,w47],[w0,w8,w12,w72,w80,w47],[w81,w0,w8,w12,w72,w47],[w82,w0,w8,w12,w72,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 30 [1326034253117466466,1443287951583568]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := (s23_d_5_0 ++ s23_d_5_1)
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append s23_l_5_0 s23_l_5_1)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 16 = s23_d_5.length := rfl
def s23_d_6_0 : List (List Nat) := [[w29,w0,w8,w3,w83,w12,w47],[w29,w0,w8,w3,w12,w47,w84],[w85,w29,w0,w8,w3,w12,w47],[w86,w29,w0,w8,w3,w12,w47],[w0,w8,w3,w10,w12,w35,w47],[w37,w0,w8,w3,w10,w12,w47],[w0,w8,w3,w10,w12,w47,w87],[w88,w0,w8,w3,w10,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 86 [1445745649831295755,1471604215480843179,373901791162540459,179118227485275059,2561539944707334162,4689672525384979504,5513337852176]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w0,w8,w3,w10,w83,w12,w47],[w0,w8,w3,w10,w12,w47,w84],[w85,w0,w8,w3,w10,w12,w47],[w86,w0,w8,w3,w10,w12,w47],[w13,w0,w8,w3,w12,w89,w47],[w13,w0,w8,w3,w90,w12,w47],[w13,w0,w8,w3,w12,w47,w91],[w13,w0,w8,w3,w92,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 54 [2599193543951715137,1301562403625749275,3452918758670805762,4756979002265314033,6354423975776548143,64]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_2 : List (List Nat) := [[w13,w0,w8,w3,w12,w35,w47],[w13,w37,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w12,w47,w87],[w13,w88,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w83,w12,w47],[w13,w0,w8,w3,w12,w47,w84],[w85,w13,w0,w8,w3,w12,w47],[w86,w13,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 82 [2967612807436074075,6469337379290657281,10021934837801242880,1318361424539485612,4634780923872430868,987044920391617536,406741910786]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_3 : List (List Nat) := [[w0,w8,w3,w93,w47],[w0,w94,w8,w3,w47],[w0,w8,w3,w12,w95],[w0,w96,w8,w3,w12],[w16,w0,w8,w3,w83,w12,w47],[w16,w0,w8,w3,w12,w47,w84],[w85,w16,w0,w8,w3,w12,w47],[w86,w16,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_3 : LevelN true s23_T 6 s23_d_6_3 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 96 [2441054587834093537,3666266416747372830,16527708023302381854,3594186971070922257,152492071001666273,14635348378474778706,3598641422816838944,5838108617648243276,22027123472]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_4 : List (List Nat) := [[w0,w8,w3,w97,w12,w47],[w30,w0,w8,w3,w35,w47],[w98,w0,w8,w3,w12,w47],[w0,w8,w3,w18,w12,w47],[w32,w37,w0,w8,w3,w47],[w0,w8,w3,w21,w12,w47],[w0,w8,w3,w99,w12,w47],[w100,w0,w8,w3,w12,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_4 : LevelN true s23_T 6 s23_d_6_4 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 181 [8391972420772233700,2314943675048992294,12895003188299572002,2384487163804779040,16429345797652219904,465126706496217377,3674974829118822462,4899991173498806528,2771527840227730913,1521724457945814302,2585179742435492885,897222983225856,32989983609925]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_5 : List (List Nat) := [[w101,w0,w8,w3,w12,w47],[w0,w8,w3,w102,w12,w47],[w103,w88,w0,w8,w3,w12],[w0,w8,w3,w104,w12,w47],[w24,w0,w8,w3,w12,w47],[w26,w0,w8,w3,w12,w47],[w68,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_5 : LevelN true s23_T 6 s23_d_6_5 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 196 [6138969384185917921,1157458387532729875,10103855927027524,1153824547256078642,142674020394094622,2306438949187776543,2447255674869121840,1292626559633527671,8071069786305671711,158506842194208356,2162925459949765662,2383098297079771972,2175242142998339586,16149400560720859860,528170212146741]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_6 : List (List Nat) := [[w0,w8,w3,w12,w106],[w107,w0,w8,w3,w12,w47],[w108,w0,w8,w3,w12,w47],[w109,w0,w8,w3,w12,w47],[w110,w0,w8,w3,w12,w47],[w0,w8,w3,w111,w47],[w0,w8,w3,w112,w47],[w113,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_6 : LevelN true s23_T 6 s23_d_6_6 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 223 [16149401660500988884,16155309469497048629,2377926391953125921,2180620943985299486,8594669394871997730,3694078763118768403,8594669395439923680,4752444608494047233,7238186483736003615,6129962193417368678,4959822315850511425,16158411749747605325,17713885889473568309,2585916452701856595,135739331330789406,9382233456927856,4932556768489443634,279008]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_7 : List (List Nat) := [[w8,w3,w12,w114,w47],[w115,w0,w8,w3,w12,w47],[w115,w8,w3,w12,w47],[w0,w8,w3,w12,w72,w47],[w0,w8,w12,w72,w47],[w116,w0,w8,w12,w47],[w117,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_7 : LevelN true s23_T 6 s23_d_6_7 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 205 [2172952864757117409,5125692405237809633,1225509287719552614,2181670437861831744,13381326028964495842,4746827138163645257,153650282372075163,18134058497377042978,11142724700516133900,16293464772809550183,10195338297955332865,694092133218430365,2464075802539844126,2972302412596133426,8481495763247134,158826068959456471,15123163268129104160,3548]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_8 : List (List Nat) := [[w74,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_8 : LevelN true s23_T 6 s23_d_6_8 := levelStep_fast (nl := 16) (nx := s23_x_5) (decHints s23_P 30 [33337014177579284,5484520117954117634,98627069]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_d_6 : List (List Nat) := (((s23_d_6_0 ++ s23_d_6_1) ++ (s23_d_6_2 ++ s23_d_6_3)) ++ ((s23_d_6_4 ++ s23_d_6_5) ++ (s23_d_6_6 ++ (s23_d_6_7 ++ s23_d_6_8))))
set_option maxRecDepth 16384 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append (LevelN_append (LevelN_append s23_l_6_0 s23_l_6_1) (LevelN_append s23_l_6_2 s23_l_6_3)) (LevelN_append (LevelN_append s23_l_6_4 s23_l_6_5) (LevelN_append s23_l_6_6 (LevelN_append s23_l_6_7 s23_l_6_8))))
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 64 = s23_d_6.length := by decide +kernel
def s23_d_7_0 : List (List Nat) := [[w29,w0,w8,w3,w12,w47],[w0,w8,w3,w10,w12,w47],[w13,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_0 : LevelN true s23_T 7 s23_d_7_0 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 205 [8589316005869865779,3833462903255740689,3679910462791684147,3688783726130577683,6787394244562328241,2297176525628046172,7021517957107880400,3657974244267308769,5841451432939692492,1676239891785899025,1231581342606974991,5016170133299690788,1383925668039953109,67889625724699422,5410143988406635339,1095235842058817329,2268777652637940]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_1 : List (List Nat) := [[w16,w0,w8,w3,w12,w47],[w30,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w31,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_1 : LevelN true s23_T 7 s23_d_7_1 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 178 [1258493730895262177,14119380884129911315,16277117490377478625,17662939853370286393,7072657072390086497,2463256937118180902,17374818162455166499,4706546255568049297,215080011739156417,2329770730003243345,2167042933917212958,7021429655514066448,3320017142079906161,1157460430358970703,69649]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_2 : List (List Nat) := [[w32,w0,w8,w3,w12,w47],[w33,w0,w8,w3,w12,w47],[w100,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_2 : LevelN true s23_T 7 s23_d_7_2 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 197 [535935048828256802,1576278642881875715,1234571326970204369,17352599441361666578,148636517345862065,1306079221814260224,2464861125840364146,3325874249118507570,2441265601251238177,103670760446709790,23907988989305190,1265778544057786416,300170990406943,1161118986445722641,16204501077939261456,4]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_3 : List (List Nat) := [[w0,w8,w3,w12,w47,w118],[w103,w0,w8,w3,w12,w47],[w119,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_3 : LevelN true s23_T 7 s23_d_7_3 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 161 [16241379801474075617,382893952366371191,1230065303957987633,1613721673848393746,6004802775892325718,2238747454799683074,2166232520298938703,95123123457814848,384218842128519425,8169918340762828847,1225297068253573393,5701011783336071457,165703194]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_4 : List (List Nat) := [[w0,w8,w34,w3,w12,w47],[w0,w8,w3,w12,w35,w47],[w36,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_4 : LevelN true s23_T 7 s23_d_7_4 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 191 [2500889852802822888,7523395141736735203,16767167393187958648,16299092347866722854,2033308048568753714,14190877612933525775,8939182580147683344,2163424393466871843,3674990086151418418,17515364487652311075,2483510221527544788,17302335327459017528,431236483676959988,10101342206960099,3675836912052084226,8227]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_5 : List (List Nat) := [[w37,w0,w8,w3,w12,w47],[w0,w8,w120,w3,w12,w47],[w0,w8,w3,w12,w47,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_5 : LevelN true s23_T 7 s23_d_7_5 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 195 [7089354202016780834,153775645449527922,2171615711012335211,4089522118215085087,239573886198677986,18234878146571948770,135973536183563045,16385066808729891678,3684845008665665027,14044389539115449904,16280600636206033977,12904313857156384085,8432234181936398567,3473207904778417509,166635730175868419,13104]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_6 : List (List Nat) := [[w121,w0,w8,w3,w12,w47],[w88,w0,w8,w3,w12,w47],[w0,w8,w3,w83,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_6 : LevelN true s23_T 7 s23_d_7_6 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 192 [7364356628668420915,7345427212884456291,1144182943600550371,360378007837085518,3676432975433445461,8112654255654989360,3615829771330543712,234465097960819507,16157438718813155166,814592087347441717,2473027118873492270,16340733686257676818,7093745261352787459,2458404518416773730,16354243922286007794,2318826043856790017,123394]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_7 : List (List Nat) := [[w0,w8,w3,w12,w47,w84],[w85,w0,w8,w3,w12,w47],[w86,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_7 : LevelN true s23_T 7 s23_d_7_7 := levelStep_fast (nl := 64) (nx := s23_x_6) (decHints s23_P 183 [7058846220546682395,1152939126637469698,8277651308535291419,16149910876708692080,153159869244899378,7089354116921811502,3099288198531129970,16317094572703144750,135719158878510593,16158387698766307870,3490395678529556497,3331293870208057424,2306548861575630059,144154490011103712,2306443206499238430,2]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7 : List (List Nat) := (((s23_d_7_0 ++ s23_d_7_1) ++ (s23_d_7_2 ++ s23_d_7_3)) ++ ((s23_d_7_4 ++ s23_d_7_5) ++ (s23_d_7_6 ++ s23_d_7_7)))
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := (LevelN_append (LevelN_append (LevelN_append s23_l_7_0 s23_l_7_1) (LevelN_append s23_l_7_2 s23_l_7_3)) (LevelN_append (LevelN_append s23_l_7_4 s23_l_7_5) (LevelN_append s23_l_7_6 s23_l_7_7)))
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 24 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 24) (nx := s23_x_7) (decHints s23_P 32 [13554722640691491558,8207331948446403628,1085643323749160678,8139710216885186802,2063]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 6179032973313070528
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s24_B s19_B s19_L (by decide +kernel)
def s24_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,128,1024,16384]
def s24_QM : List Nat := [4,16,2048,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 4 4 16 4369 65535 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 18435766382111555544
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [8,16,256,512]
def s25_QM : List Nat := [1,2,4,32]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 4 4 16 4369 65535 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 18443344388050643968
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[10,11,13,14,16,21,22,24,26],[2,5,6,8,9,12,18])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1024,2048,8192,16384,65536,2097152,4194304,16777216,67108864]
def s26_QM : List Nat := [4,32,64,256,512,4096,262144]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 18407618454937206644
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [4,16,32,256,512,2048]
def s27_QM : List Nat := [1,2,8,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 6 4 16 1118481 16777215 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 4683815081811656960
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[8,14],[0,6,9,10,12,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [256,16384]
def s28_QM : List Nat := [1,64,512,1024,4096,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 2 6 64 65 4095 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w8,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2784]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 18409409404760448080
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (71777214294589695,5,[1,0,2,4],false) := mkSlice (w := 0) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (14757395258967641292,7,[0,2,4,3],false) := mkSlice (w := 2) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (71776119077928960,4,[0,2,1],true) := mkSlice (w := 16) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (18446462603027742720,5,[3,0,2,1],true) := mkSlice (w := 16) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,3,4,2],false),(361700864190383365,3,[1,3,4],false),(12297829382473034410,6,[2,1,3,4],false),(71777214294589695,5,[1,0,2,4],false),(280375465148160,3,[0,2,1],false),(14757395258967641292,7,[0,2,4,3],false),(18374966859414961920,4,[0,2,1,4],false),(225176545447116,3,[0,2,3],false),(71776119077928960,4,[0,2,1],true),(57421771435671756,4,[0,4,2],false),(14757170082422194176,4,[0,2,3],false),(281470681808895,4,[0,1,3,2],false),(18446462603027742720,5,[3,0,2,1],true)]
set_option maxRecDepth 16384 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,0,2),(2,0,2)]),(5,[(2,0,1),(2,4,3)]),(6,[]),(7,[]),(8,[]),(2,[(0,2,3),(1,4,0)]),(2,[(1,2,3),(2,4,0)]),(9,[]),(10,[]),(5,[]),(5,[(0,0,1),(2,0,1)]),(5,[(0,0,1),(1,4,3)]),(11,[]),(12,[]),(5,[(0,0,1),(2,4,3)]),(2,[(1,0,2)]),(5,[(0,0,1),(2,0,3)]),(5,[(0,0,1),(0,0,2)]),(2,[(3,0,2)]),(2,[(3,0,3)]),(2,[(1,0,3)]),(5,[(0,0,1)]),(2,[(2,0,2)]),(5,[(2,0,1),(1,4,3)]),(5,[(2,0,1),(0,4,2)]),(2,[(0,0,3)]),(5,[(2,0,1)]),(5,[(2,0,3),(1,4,1)]),(5,[(2,0,3),(3,4,1)]),(5,[(0,0,2),(2,4,3)]),(2,[(0,2,3)]),(5,[(1,1,3),(2,0,3)]),(5,[(3,1,3),(2,0,3)]),(5,[(0,0,2),(1,4,1)]),(5,[(0,0,2),(3,4,1)]),(2,[(1,2,3)]),(5,[(0,0,2),(1,4,3)]),(5,[(1,1,3),(0,4,0)]),(5,[(1,1,3),(2,1,3)]),(5,[(1,1,3),(2,2,3)]),(5,[(3,1,2),(2,4,3)]),(5,[(2,1,3),(3,4,0)]),(5,[(0,1,2),(2,4,3)]),(5,[(3,1,3),(2,1,3)]),(5,[(3,1,3),(3,4,0)]),(5,[(0,1,2),(3,4,0)]),(5,[(0,1,2),(1,4,3)]),(5,[(3,1,2),(3,4,0)]),(5,[(3,1,2),(1,4,3)]),(2,[(0,2,3),(3,4,1)]),(2,[(1,2,3),(0,4,1)]),(5,[(2,0,3)]),(5,[(0,0,2)]),(5,[(2,1,3)]),(5,[(1,1,3)]),(5,[(3,1,3)]),(5,[(0,1,2)]),(5,[(3,1,2)]),(5,[(1,2,3)]),(2,[(2,2,3)]),(5,[(2,2,3)]),(2,[(3,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,6,10,11,12,14,16,19,20,21,22,24,25,26,27,29,30,31],[0,2,3,5,7,8,9,13,15,18,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,64,1024,2048,4096,16384,65536,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s29_QM : List Nat := [1,4,8,32,128,256,512,8192,32768,262144,8388608]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 67 67 2047 18 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,9,18,2,1,0,14,12,13,17,4,7,59,26,31,20],[23,8,49,60,34,45,62,67,58,61,70,47,48,68,72,24],[37,56,63,65,69,10,71,73,22,25,76,77,81,83,84,99],[57,74,78,79,80,82,32,33,88,38,39,90,94,96,97,98],[50,100,124,137,6,11,15,21,75,85,86,35,40,95,42,44],[46,101,52,107,128,130,16,19,28,29,87,89,36,91,92,93],[43,54,102,103,55,104,109,110,114,115,118,121,125,126,132,138],[145,64,66,5,27,30,41,51,53,105,106,108,111,112,113,116],[117,119,120,122,123,127,129,131,133,134,135,136,139,140,141,142],[143,144,146,147,148,149,150,151,152,153,154,155,156,157,158,159],[160,161,162]]
def s29_d_4 : List (List Nat) := [[w29,w44,w8,w99,w47],[w46,w29,w8,w99,w47],[w122,w123,w0,w3,w47],[w124,w123,w0,w3,w47],[w125,w126,w0,w3,w47],[w127,w126,w0,w3,w47],[w0,w128,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 7 = s29_d_4.length := rfl
def s29_d_5_0 : List (List Nat) := [[w29,w8,w3,w12,w89,w47],[w29,w8,w3,w92,w12,w47],[w29,w8,w3,w12,w129,w47],[w29,w8,w99,w12,w47],[w29,w8,w3,w12,w130,w47],[w0,w8,w3,w12,w71,w47],[w131,w29,w0,w3,w12,w47],[w29,w0,w8,w12,w72,w47],[w73,w0,w8,w3,w12,w47],[w29,w0,w132,w3,w12,w47],[w37,w0,w8,w3,w89,w47],[w0,w133,w3,w12,w47],[w0,w134,w3,w12,w47],[w0,w8,w3,w135,w47],[w0,w8,w3,w92,w12,w87],[w0,w8,w3,w12,w75,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 7) (nx := s29_x_4) (decHints s29_P 25 [5009116633917868869,822827939217324303,53]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w131,w13,w0,w3,w12,w47],[w13,w0,w8,w12,w72,w47],[w0,w8,w3,w76,w12,w47],[w13,w0,w132,w3,w12,w47],[w136,w0,w8,w3,w35,w47],[w123,w0,w3,w12,w47],[w0,w8,w3,w12,w137,w47],[w126,w0,w3,w12,w47],[w0,w8,w3,w138,w47],[w139,w0,w8,w3,w12,w47],[w88,w140,w0,w8,w3,w12],[w25,w0,w3,w35,w47],[w141,w0,w8,w3,w35,w47],[w141,w0,w8,w3,w47],[w115,w8,w3,w35,w47],[w131,w0,w3,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 7) (nx := s29_x_4) (decHints s29_P 33 [13563369074477502643,8072555063321283644,528867090563102]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w116,w0,w8,w35,w47],[w142,w0,w8,w3,w12],[w88,w142,w0,w8,w3,w12],[w79,w0,w8,w12,w72,w47],[w81,w0,w8,w12,w72,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 7) (nx := s29_x_4) (decHints s29_P 6 [8484608]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := (s29_d_5_0 ++ (s29_d_5_1 ++ s29_d_5_2))
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append s29_l_5_0 (LevelN_append s29_l_5_1 s29_l_5_2))
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 37 = s29_d_5.length := rfl
def s29_d_6_0 : List (List Nat) := [[w13,w29,w8,w3,w12,w47],[w29,w0,w8,w3,w12,w60,w47],[w0,w8,w3,w12,w60,w47],[w143,w0,w8,w3,w12,w47],[w144,w29,w0,w8,w3,w12,w47],[w145,w0,w8,w3,w12,w47],[w29,w0,w8,w3,w12,w47,w146],[w147,w29,w0,w8,w3,w12,w47],[w147,w0,w8,w3,w12,w47],[w32,w29,w8,w3,w12,w47],[w29,w100,w8,w3,w12,w47],[w29,w0,w8,w3,w12,w35,w47],[w37,w29,w0,w8,w3,w12,w47],[w29,w0,w8,w3,w12,w47,w87],[w88,w29,w0,w8,w3,w12,w47],[w29,w0,w8,w3,w83,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 206 [3658432197168158259,3595338174644072691,4927138867707584309,6149984771147891459,2274921767243620198,13142318473142354108,6073785335241442390,7589464657558197650,12818661857281849014,6078750434662565030,1085654827194405685,2473379041126957308,14066356088635513941,6001982487239344621,3885539190938682432,14711943910238454820,1133]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w29,w0,w8,w3,w12,w47,w84],[w85,w29,w0,w8,w3,w12,w47],[w86,w29,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w12,w89,w47],[w0,w8,w3,w12,w89,w47],[w148,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w90,w12,w47],[w149,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w12,w47,w91],[w13,w0,w8,w3,w92,w12,w47],[w0,w8,w3,w92,w12,w47],[w13,w0,w8,w3,w12,w35,w47],[w13,w37,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w12,w47,w87],[w13,w88,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w83,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 177 [5809691881542578725,386377230228985171,851729343789481931,5981625626485550367,17682928625544437941,5013110065829608848,17682929722615445775,24098044937342433,6134686806104294805,7401267222743236396,5805334060039613035,951719901342466229,3885535782217561392,13056035170548855349,4444883]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w13,w0,w8,w3,w12,w47,w84],[w85,w13,w0,w8,w3,w12,w47],[w86,w13,w0,w8,w3,w12,w47],[w0,w8,w3,w97,w12,w47],[w150,w0,w8,w3,w12,w47],[w30,w0,w8,w3,w35,w47],[w0,w8,w3,w18,w12,w47],[w0,w8,w19,w3,w12,w47],[w151,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w129,w47],[w32,w0,w8,w3,w35,w47],[w32,w37,w0,w8,w3,w47],[w0,w8,w3,w99,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 303 [11546087043660664843,8373657721774606928,1369148239570298724,301749310862872866,8103101994922750720,2234919028861698112,6576857513247060239,15441669235485458523,3677826861175258475,15440104595321856576,3693045216505683276,1271215810087632963,1464040776506390117,1158269664926931729,17589484229104637232,17582076108821533698,3766315734640288786,293015498318222515,13835958559940396032,4775499253958788101,16057282539169264178,3612735771527914846]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w152,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w130,w47],[w100,w0,w8,w3,w12,w87],[w88,w100,w0,w8,w3,w12],[w0,w8,w3,w102,w12,w47],[w0,w8,w153,w3,w12,w47],[w103,w88,w0,w8,w3,w12],[w24,w0,w8,w3,w12,w47],[w25,w0,w3,w12,w47],[w0,w8,w34,w3,w35,w47],[w26,w0,w8,w3,w12,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 274 [5769108126490174258,2468817313373139973,14492102079164011316,17343662547270701563,1382394753561179827,2612725784674054421,10538732857491468851,4747528048351986483,9676057824598846270,3683963196031510550,9674331325021247554,3689046302192572486,4774452163225194788,7277958910062004275,4977076835776148854,5148818837607551232,16221404987103670752,4818884655355850753,17446667911464683264,1490127092191264]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_4 : List (List Nat) := [[w26,w0,w8,w3,w12,w47],[w36,w0,w8,w3,w35,w47],[w0,w8,w3,w83,w35,w47],[w86,w0,w8,w3,w35,w47],[w0,w8,w3,w12,w154,w47],[w155,w0,w8,w3,w12,w47],[w68,w0,w8,w3,w12,w47],[w156,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w106,w47],[w36,w37,w0,w8,w3,w47],[w107,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 274 [6103274710298420565,5428327751278469715,7052728225531818783,17311838135855165348,15006002153448210480,4751651791521779716,17590778811841057089,1392546947236167745,1229502493816698522,7689108364224168201,6129868659772955318,6003495129561822821,4922985382539450658,1243346512434713397,7611387063988982796,1450176749536613995,4760027815386026001,4900408976073563204,3473782982427783172,13068174376582652163,2163968032398165]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_5 : List (List Nat) := [[w107,w8,w3,w12,w47],[w108,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w157,w47],[w88,w0,w8,w120,w3,w12],[w0,w8,w120,w3,w12,w87],[w109,w0,w8,w3,w12,w47],[w109,w8,w3,w12,w47],[w110,w0,w8,w3,w12,w47],[w0,w158,w3,w12,w47],[w0,w8,w3,w111,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 236 [12817559024338017915,1288062549561836007,3685368802265128990,4994761999352400642,3837423471995884890,162517399649694005,2747776319419912450,2486306145319695426,6068713000830111524,6077704811215589635,6077704832416882196,1737849081665035796,3699819621526671842,2887410250572370180,9520083913067219012,6782950033324106056,9818377281421476996,423934377082756628]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_6 : List (List Nat) := [[w0,w8,w3,w112,w47],[w121,w88,w0,w8,w3,w12],[w88,w113,w0,w8,w3,w12,w47],[w113,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w159,w47],[w115,w0,w8,w3,w12,w47],[w115,w8,w3,w12,w47],[w131,w0,w3,w12,w47],[w0,w8,w3,w12,w72,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_6 : LevelN true s29_T 6 s29_d_6_6 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 223 [8593398319947215988,135739116582542852,2603683280459002398,17754690849164460318,6427569400671511409,824711921807283276,13117698457182884689,1153222294338805776,3531719606864864512,2166759483864610067,1288105658053624944,8462330581447710,425341683228476175,3399482131458623262,1152992904174706182,12411265732254433310,4469389933716911413,77865026017]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_7 : List (List Nat) := [[w0,w8,w12,w72,w47],[w116,w0,w8,w3,w12,w47],[w116,w0,w8,w12,w47],[w117,w0,w8,w3,w12,w47],[w0,w132,w3,w12,w47],[w0,w8,w160,w3,w12,w47],[w74,w0,w8,w3,w12,w47],[w161,w0,w8,w3,w12,w47],[w0,w8,w3,w162,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_7 : LevelN true s29_T 6 s29_d_6_7 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 230 [12430773654891921895,16149364997751701985,4611816191692185109,505660098717291232,8391019873513262340,16173679834260589824,2440984054013632017,14374140263294546,10592399150591054931,1290314424108908303,6005517246898771998,2310630455017620547,2911160664609329664,1877896530881417474,4991525938175811864,8080020978649989936,153650635683083573,33677854]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_8 : List (List Nat) := [[w0,w8,w163,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_8 : LevelN true s29_T 6 s29_d_6_8 := levelStep_fast (nl := 37) (nx := s29_x_5) (decHints s29_P 18 [2171826218698290485,8704]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_d_6 : List (List Nat) := (((s29_d_6_0 ++ s29_d_6_1) ++ (s29_d_6_2 ++ s29_d_6_3)) ++ ((s29_d_6_4 ++ s29_d_6_5) ++ (s29_d_6_6 ++ (s29_d_6_7 ++ s29_d_6_8))))
set_option maxRecDepth 16384 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append (LevelN_append s29_l_6_0 s29_l_6_1) (LevelN_append s29_l_6_2 s29_l_6_3)) (LevelN_append (LevelN_append s29_l_6_4 s29_l_6_5) (LevelN_append s29_l_6_6 (LevelN_append s29_l_6_7 s29_l_6_8))))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 96 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w29,w0,w8,w3,w12,w47],[w13,w0,w8,w3,w12,w47],[w30,w0,w8,w3,w12,w47],[w32,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 96) (nx := s29_x_6) (decHints s29_P 237 [3110691442208881843,5817801181593883443,3653493481236778044,2175470890842835806,10180339121051054772,4471860221389392340,3725521798242718667,215563592526660915,3401047103205543760,12987039143288319540,4760096033156843491,243746400435761935,517632512336723971,1152956689838255872,512852317853387235,16149362908716859873,7812730941381881905,3743604946881171381,3328247682133663571,7808189619530556412,414641257111645188,1198261803344932619,16]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w100,w0,w8,w3,w12,w47],[w103,w0,w8,w3,w12,w47],[w0,w8,w34,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 96) (nx := s29_x_6) (decHints s29_P 179 [6185331621329982243,82458978148480060,3518968279474713850,11195126640982307486,5339503009982911962,3540425446742225473,4968071282334769714,16357674257306939938,5225352260797195137,17501584191117165025,5693394385186710258,6917562089764438790,16161013745469911136,10098855389302897,135141055237713936]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w0,w8,w3,w12,w35,w47],[w36,w0,w8,w3,w12,w47],[w37,w0,w8,w3,w12,w47],[w0,w8,w120,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 96) (nx := s29_x_6) (decHints s29_P 269 [3388027498938572315,13353037589505946810,1966685055327472436,16264202613453598750,8138198057618381664,508866125923197664,1304442600338493759,5711482762046861490,3867765255232331,11678425505273941771,4661258933411531855,2079260992080580928,8138198048239652279,16145422951578088432,4028425652339505,10098030762722822,410424994114210576,2162265146797076254,16213872550296989835,3763969923781570049,2468335511479317748,884480957829933897,13990747501832639723,117643371794735648,2469083191155851513,4866969490]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w0,w8,w3,w12,w47,w87],[w121,w0,w8,w3,w12,w47],[w88,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 96) (nx := s29_x_6) (decHints s29_P 191 [2441492099469267432,2531690537471061295,3324080804392543010,16304141424484558376,4476894835524905907,2477655024635683619,6192768358541313528,16466431419780891106,9358833966446157329,3325133367285980705,10979624105561293049,1306813255514500027,13262977865208127392,3527657527816403902,11470425134173167948,13522827202898144187,2486260887085326993,4866593778]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w0,w8,w3,w83,w12,w47],[w0,w8,w3,w12,w47,w84],[w85,w0,w8,w3,w12,w47],[w86,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 96) (nx := s29_x_6) (decHints s29_P 266 [549820271612391,16154611908558729264,8097577683639149073,81645824527877616,8002719578189553408,16146003897981279744,3277626003781976082,17501552270447530271,1186636363066389014,7072606879995690001,3959475516609815074,2387505945426457314,6944550998802183136,16174378996265386096,7202961575992485666,16287019570930000352,1738128038717169153,17370772309334364947,600408811704737,17735021392628053900,8703078814407790707,2589852506532876560,9009535735959809]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ s29_d_7_1) ++ (s29_d_7_2 ++ (s29_d_7_3 ++ s29_d_7_4)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 s29_l_7_1) (LevelN_append s29_l_7_2 (LevelN_append s29_l_7_3 s29_l_7_4)))
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 18 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 18) (nx := s29_x_7) (decHints s29_P 28 [14121944566973903334,14776149628560817211,15193687026463920351,3]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 18399447485813094400
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(723401728380766730,3,[1,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[11,13,14,17,20,22,25,26,31],[3,5,6,9,10,19,21,23])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2048,8192,16384,131072,1048576,4194304,33554432,67108864,2147483648]
def s30_QM : List Nat := [8,32,64,512,1024,524288,2097152,8388608]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [480]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 18443665308007075808
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(93823560602965,4,[2,1,3],false),(4919131752989213764,4,[2,3,4],false),(14355442858917939,3,[0,2,4],false),(56294136361779,4,[2,0,3],false),(6148914691236517205,5,[2,1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,1,2)]),(0,[(2,1,2)]),(3,[(2,1,2)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(3,[(2,0,1),(1,3,2)]),(4,[]),(3,[(1,1,2)]),(3,[(2,0,1)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[5,6,7,8,9,10,16,18,20,21,23,25,27,29,30,31],[0,1,2,4,12,13,14,15,17,19])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [32,64,128,256,512,1024,65536,262144,1048576,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s31_QM : List Nat := [1,2,4,16,4096,8192,16384,32768,131072,524288]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 15 15 1023 16 10 1024 (ofL [1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1099511627775]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,3,4,5,12,15,16,0,26,7,35,17,18,31,19,20],[21,22,23,27,30,36,9,24,25,28,29,40,6,39,45,47],[50,53,58,10,13,32,8,38,42,43,44,46,48,59,60,74],[81,84,94,113,123,128,137,33,34,37,49,51,52,54,55,56],[61,66,68,71,73,79,80,82,83,85,86,87,91,95,96,97],[99,107,108,109,118,125,126,14,136,1,41,57,63,64,65,67],[77,78,88,89,90,93,98,102,103,104,110,111,112,114,115,116],[117,120,121,127,133,135,62,69,70,72,75,76,92,100,101,105],[106,119,122,124,129,130,131,132,134,138,139,140,141,11,142,143],[144,145,146,147]]
def s31_d_2 : List (List Nat) := [[w164,w98,w47],[w165,w166,w47],[w121,w3,w167],[w168,w3,w167],[w165,w169,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 5 = s31_d_2.length := rfl
def s31_d_3_0 : List (List Nat) := [[w170,w3,w171,w47],[w98,w172,w12,w47],[w170,w98,w3,w47],[w0,w34,w173,w47],[w0,w3,w12,w174],[w175,w172,w12,w47],[w0,w172,w12,w176],[w0,w177,w35,w47],[w170,w175,w3,w47],[w170,w0,w3,w176],[w164,w3,w31,w47],[w98,w178,w12,w47],[w98,w12,w179,w47],[w180,w12,w179,w47],[w164,w3,w179,w47],[w181,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3_0 : LevelN true s31_T 3 s31_d_3_0 := levelStep_fast (nl := 5) (nx := s31_x_2) (decHints s31_P 3 [29157]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_d_3_1 : List (List Nat) := [[w98,w180,w12,w47],[w182,w12,w31,w47],[w182,w12,w183,w47],[w166,w12,w183,w47],[w165,w3,w183,w47],[w32,w53,w35,w47],[w0,w3,w12,w184],[w178,w3,w12,w184],[w164,w3,w12,w184],[w164,w3,w35,w47],[w185,w3,w12,w47],[w3,w167,w47,w186],[w187,w188,w12,w47],[w187,w3,w167,w47],[w3,w12,w167,w47],[w3,w167,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3_1 : LevelN true s31_T 3 s31_d_3_1 := levelStep_fast (nl := 5) (nx := s31_x_2) (decHints s31_P 9 [482734853484063]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_d_3_2 : List (List Nat) := [[w187,w189,w3,w47],[w121,w187,w3,w12],[w190,w191,w12,w47],[w169,w191,w12,w47],[w165,w191,w3,w47],[w192,w3,w12,w193],[w192,w3,w194,w47],[w192,w182,w12,w47],[w166,w192,w12,w47],[w192,w3,w12,w195],[w165,w3,w12,w195],[w165,w3,w35,w47],[w180,w23,w12,w47],[w196,w3,w197,w47],[w198,w199,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3_2 : LevelN true s31_T 3 s31_d_3_2 := levelStep_fast (nl := 5) (nx := s31_x_2) (decHints s31_P 6 [31737491639]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_d_3 : List (List Nat) := (s31_d_3_0 ++ (s31_d_3_1 ++ s31_d_3_2))
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := (LevelN_append s31_l_3_0 (LevelN_append s31_l_3_1 s31_l_3_2))
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 47 = s31_d_3.length := rfl
def s31_d_4_0 : List (List Nat) := [[w172,w3,w10,w12,w47],[w178,w3,w10,w12,w47],[w170,w3,w10,w12,w47],[w39,w3,w12,w171,w47],[w200,w39,w3,w12,w47],[w172,w3,w12,w31,w47],[w170,w3,w12,w31,w47],[w170,w3,w31,w47],[w98,w39,w3,w12,w47],[w172,w178,w3,w12,w47],[w0,w3,w12,w173,w47],[w201,w0,w3,w12,w47],[w0,w172,w34,w12,w47],[w37,w0,w172,w12,w47],[w0,w177,w3,w12,w47],[w170,w0,w3,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_0 : LevelN true s31_T 4 s31_d_4_0 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 27 [1204203505943991568,7711768612200718363,20587]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_1 : List (List Nat) := [[w170,w37,w0,w3,w47],[w39,w3,w23,w12,w47],[w202,w0,w3,w12,w47],[w0,w203,w3,w12,w47],[w204,w39,w3,w12,w47],[w175,w39,w3,w12,w47],[w0,w205,w3,w12,w47],[w0,w39,w3,w12,w176],[w200,w8,w3,w31,w47],[w206,w3,w10,w12,w47],[w0,w3,w207,w12,w47],[w16,w178,w3,w12,w47],[w8,w3,w93,w31,w47],[w46,w0,w3,w93,w47],[w208,w0,w3,w12,w47],[w178,w3,w12,w31,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_1 : LevelN true s31_T 4 s31_d_4_1 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 14 [201355193447795579,531888]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_2 : List (List Nat) := [[w0,w3,w12,w179,w47],[w0,w40,w209,w12,w47],[w98,w0,w40,w12,w47],[w206,w3,w12,w31,w47],[w0,w8,w3,w12,w210],[w3,w12,w31,w179,w47],[w3,w12,w179,w47],[w40,w209,w12,w31,w47],[w98,w40,w12,w31,w47],[w3,w12,w65,w31,w47],[w3,w12,w31,w211,w47],[w3,w12,w31,w47,w186],[w53,w3,w12,w31,w47],[w3,w12,w212,w171,w47],[w98,w3,w12,w212,w47],[w180,w3,w12,w31,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_2 : LevelN true s31_T 4 s31_d_4_2 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 24 [18093421224880965632,804767837536127152,689]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_3 : List (List Nat) := [[w180,w12,w31,w47],[w213,w3,w12,w31,w47],[w214,w3,w12,w31,w47],[w215,w3,w12,w31,w47],[w3,w12,w31,w183,w47],[w3,w12,w183,w47],[w8,w3,w12,w31,w210],[w8,w3,w12,w216,w47],[w217,w8,w3,w12,w47],[w218,w3,w12,w47],[w32,w53,w3,w12,w47],[w32,w46,w3,w35,w47],[w164,w0,w3,w12,w47],[w178,w3,w12,w179,w47],[w164,w178,w3,w12,w47],[w164,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_3 : LevelN true s31_T 4 s31_d_4_3 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 38 [11151442633904106475,12369982708764499405,13813327861452107040,30515956296735]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_4 : List (List Nat) := [[w178,w3,w12,w35,w47],[w36,w178,w3,w12,w47],[w36,w0,w3,w63,w47],[w219,w0,w3,w12,w47],[w0,w34,w3,w65,w47],[w36,w0,w3,w65,w47],[w0,w3,w65,w47,w84],[w85,w0,w3,w65,w47],[w0,w3,w12,w47,w220],[w221,w0,w3,w12,w47],[w187,w3,w12,w47,w186],[w187,w3,w12,w47],[w121,w0,w3,w12,w186],[w222,w0,w3,w12,w47],[w11,w3,w23,w12,w47],[w11,w0,w34,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_4 : LevelN true s31_T 4 s31_d_4_4 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 18 [14901212458541056012,12813263984370176975,9]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_5 : List (List Nat) := [[w11,w175,w3,w12,w47],[w11,w0,w3,w12,w176],[w11,w196,w3,w12,w47],[w223,w0,w3,w12,w47],[w11,w198,w3,w12,w47],[w3,w224,w12,w47],[w0,w3,w12,w47,w225],[w196,w3,w12,w45,w47],[w191,w3,w12,w47],[w0,w226,w3,w12,w47],[w227,w0,w3,w12,w47],[w0,w3,w228,w12,w47],[w0,w53,w12,w35,w47],[w36,w0,w53,w12,w47],[w3,w23,w12,w47,w229],[w0,w3,w12,w105,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_5 : LevelN true s31_T 4 s31_d_4_5 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 14 [2378165679234813959,683]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_6 : List (List Nat) := [[w175,w3,w12,w47,w229],[w0,w3,w12,w176,w229],[w188,w192,w3,w12,w47],[w192,w3,w230,w12,w47],[w231,w192,w3,w12,w47],[w232,w192,w3,w12,w47],[w192,w3,w12,w183,w47],[w165,w192,w3,w12,w47],[w165,w3,w12,w47],[w192,w3,w12,w35,w47],[w36,w192,w3,w12,w47],[w0,w3,w12,w233,w47],[w234,w0,w3,w12,w47],[w0,w3,w12,w235,w47],[w3,w23,w236,w12,w47],[w141,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_6 : LevelN true s31_T 4 s31_d_4_6 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 21 [1094640858397671695,8942204687226087940,727]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4_7 : List (List Nat) := [[w237,w3,w12,w35,w47],[w121,w0,w8,w35,w84],[w238,w8,w3,w12,w47],[w36,w239,w3,w12,w47],[w36,w0,w3,w12,w240],[w241,w8,w3,w12,w47],[w175,w242,w3,w12,w47],[w0,w3,w12,w176,w243],[w244,w196,w3,w12,w47],[w121,w196,w8,w3,w12],[w245,w196,w3,w12,w47],[w8,w3,w12,w246,w47],[w8,w3,w247,w12,w47],[w198,w248,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4_7 : LevelN true s31_T 4 s31_d_4_7 := levelStep_fast (nl := 47) (nx := s31_x_3) (decHints s31_P 9 [17464883752990362380,2384]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_d_4 : List (List Nat) := (((s31_d_4_0 ++ s31_d_4_1) ++ (s31_d_4_2 ++ s31_d_4_3)) ++ ((s31_d_4_4 ++ s31_d_4_5) ++ (s31_d_4_6 ++ s31_d_4_7)))
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := (LevelN_append (LevelN_append (LevelN_append s31_l_4_0 s31_l_4_1) (LevelN_append s31_l_4_2 s31_l_4_3)) (LevelN_append (LevelN_append s31_l_4_4 s31_l_4_5) (LevelN_append s31_l_4_6 s31_l_4_7)))
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 126 = s31_d_4.length := by decide +kernel
def s31_d_5_0 : List (List Nat) := [[w39,w3,w10,w12,w47],[w39,w3,w12,w31,w47],[w0,w172,w3,w12,w47],[w170,w0,w3,w12,w47],[w0,w39,w34,w3,w12,w47],[w0,w39,w3,w12,w35,w47],[w36,w0,w39,w3,w12,w47],[w37,w0,w39,w3,w12,w47],[w249,w3,w12,w31,w47],[w249,w0,w3,w12,w35,w47],[w36,w249,w0,w3,w12,w47],[w16,w8,w3,w10,w12,w47],[w8,w3,w10,w12,w31,w47],[w0,w40,w3,w10,w12,w47],[w0,w15,w3,w10,w12,w47],[w46,w0,w3,w10,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 135 [4913439288128962640,483488111904635675,14628593497158123776,12684599476854521858,39561440025939085,13091964913751930881,15009030340183916550,12719468121254115516,2162057585452044362,4612251460267212801,17434010327515840513]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w0,w8,w3,w12,w171,w47],[w200,w0,w8,w3,w12,w47],[w250,w16,w0,w3,w12,w47],[w0,w8,w3,w12,w93,w47],[w251,w0,w8,w3,w12,w47],[w16,w8,w3,w12,w31,w47],[w16,w0,w40,w3,w12,w47],[w46,w16,w0,w3,w12,w47],[w0,w40,w3,w12,w31,w47],[w46,w0,w3,w12,w31,w47],[w252,w0,w3,w12,w31,w47],[w0,w8,w209,w3,w12,w47],[w98,w0,w8,w3,w12,w47],[w40,w3,w12,w31,w47],[w11,w3,w12,w31,w47],[w3,w12,w31,w45,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 91 [13896985589655536155,13835599019331746894,2100014504736472109,2310347003978145021,1157380793072484637,17442188198930353937,8935193355182145584,282574756777984]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := [[w46,w3,w12,w31,w47],[w3,w12,w31,w212,w47],[w252,w3,w12,w31,w47],[w3,w12,w31,w47,w229],[w253,w3,w12,w31,w47],[w8,w3,w12,w31,w35,w47],[w36,w8,w3,w12,w31,w47],[w8,w209,w3,w12,w31,w47],[w8,w3,w12,w31,w171,w47],[w251,w8,w3,w12,w31,w47],[w98,w8,w3,w12,w31,w47],[w8,w3,w12,w31,w47,w87],[w121,w8,w3,w12,w31,w47],[w8,w3,w12,w31,w47,w84],[w8,w3,w12,w31,w47,w254],[w255,w8,w3,w12,w31,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 90 [1098033994760454865,7711765512890397685,16155239945690946561,11243731115141241282,1661620390669119747,4404785418155924993,1097821751083084801,1153344804755689715,822292739]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_3 : List (List Nat) := [[w8,w3,w12,w31,w47],[w32,w40,w3,w12,w47],[w32,w46,w3,w12,w47],[w32,w8,w3,w12,w35,w47],[w32,w36,w8,w3,w12,w47],[w0,w8,w3,w21,w12,w47],[w22,w0,w8,w3,w12,w47],[w0,w178,w3,w12,w47],[w178,w3,w12,w47],[w0,w3,w12,w63,w47],[w0,w40,w3,w12,w35,w47],[w36,w0,w40,w3,w12,w47],[w0,w3,w12,w65,w47],[w0,w3,w12,w47,w186],[w11,w0,w34,w3,w12,w47],[w11,w0,w3,w12,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_3 : LevelN true s31_T 5 s31_d_5_3 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 143 [1026557125113942017,7812837856379136,10470052198928678928,6926538434778502353,5476412468962856384,7783611040128970559,1126165018554070319,15064941064925602331,1081639040752427013,2800411233605322203,14352692732447748098,2455009984936615431,11744559904517845023,8198096]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_4 : List (List Nat) := [[w36,w11,w0,w3,w12,w47],[w37,w11,w0,w3,w12,w47],[w11,w0,w3,w12,w47,w87],[w121,w11,w0,w3,w12,w47],[w11,w0,w3,w12,w47,w84],[w85,w11,w0,w3,w12,w47],[w0,w3,w12,w45,w35,w47],[w36,w0,w3,w12,w45,w47],[w0,w256,w3,w12,w47],[w0,w3,w12,w45,w47,w87],[w121,w0,w3,w12,w45,w47],[w0,w3,w12,w45,w47,w84],[w257,w0,w3,w12,w47],[w0,w206,w3,w12,w47],[w0,w53,w3,w12,w47],[w46,w0,w3,w12,w35,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_4 : LevelN true s31_T 5 s31_d_5_4 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 103 [2464014499901828384,8973050491978224,1999333274245869499,80504381934411809,126927695648858624,17366112091676679169,873734611610378978,17446949098109273536,17446947331804838996,84672628858721]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_5 : List (List Nat) := [[w46,w36,w0,w3,w12,w47],[w0,w34,w3,w12,w47,w229],[w0,w3,w12,w35,w47,w229],[w36,w0,w3,w12,w47,w229],[w37,w0,w3,w12,w47,w229],[w192,w3,w12,w47],[w0,w215,w3,w12,w47],[w0,w3,w12,w258,w47],[w253,w0,w3,w12,w35,w47],[w253,w36,w0,w3,w12,w47],[w0,w8,w3,w23,w12,w47],[w8,w3,w23,w12,w47],[w36,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w47,w259],[w0,w8,w34,w3,w35,w47],[w27,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_5 : LevelN true s31_T 5 s31_d_5_5 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 92 [17505529137164918530,17929396450681417763,17802540147711098659,4567759648430903185,2502700652236759831,1085861268764088143,17466067670760493335,3391775309555159684,10205125512634874,45217746]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_6 : List (List Nat) := [[w0,w28,w3,w12,w35,w47],[w260,w0,w3,w12,w35,w47],[w36,w0,w8,w3,w35,w47],[w0,w8,w12,w35,w47,w87],[w121,w0,w8,w12,w35,w47],[w0,w8,w3,w35,w47,w84],[w85,w0,w8,w3,w35,w47],[w0,w8,w3,w12,w47,w261],[w262,w0,w8,w3,w12,w47],[w0,w204,w8,w3,w12,w47],[w263,w36,w0,w3,w12,w47],[w264,w36,w0,w3,w12,w47],[w0,w8,w3,w12,w35,w47],[w0,w8,w3,w12,w47,w105],[w265,w0,w8,w3,w12,w47],[w36,w37,w0,w8,w3,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_6 : LevelN true s31_T 5 s31_d_5_6 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 35 [10733268523452336191,6733438135107715586,17508956588257389391,186581506]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_7 : List (List Nat) := [[w36,w0,w8,w12,w47,w87],[w121,w36,w0,w8,w12,w47],[w0,w175,w8,w3,w12,w47],[w175,w8,w3,w12,w47],[w0,w8,w3,w12,w47,w176],[w0,w8,w3,w12,w176],[w37,w0,w8,w3,w47,w84],[w196,w8,w3,w12,w47,w87],[w196,w8,w3,w12,w47],[w244,w0,w3,w12,w47,w87],[w121,w0,w8,w3,w12,w87],[w266,w0,w8,w3,w12,w47],[w267,w121,w0,w3,w12,w47],[w0,w8,w3,w12,w111,w47],[w121,w0,w8,w3,w12,w84],[w0,w3,w12,w47,w84,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_7 : LevelN true s31_T 5 s31_d_5_7 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 71 [2239487018386172691,2072219963703423250,4841670680675295006,3728349359434365983,18171815572579352143,2254683844797215681,3531404789431144269,34741421]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_8 : List (List Nat) := [[w0,w8,w160,w3,w12,w47],[w74,w0,w8,w3,w12,w47],[w198,w8,w3,w12,w47],[w0,w8,w3,w162,w12,w47],[w0,w8,w163,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_8 : LevelN true s31_T 5 s31_d_5_8 := levelStep_fast (nl := 126) (nx := s31_x_4) (decHints s31_P 26 [4832466931135041359,1369659655031222595]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_d_5 : List (List Nat) := (((s31_d_5_0 ++ s31_d_5_1) ++ (s31_d_5_2 ++ s31_d_5_3)) ++ ((s31_d_5_4 ++ s31_d_5_5) ++ (s31_d_5_6 ++ (s31_d_5_7 ++ s31_d_5_8))))
set_option maxRecDepth 16384 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append (LevelN_append (LevelN_append s31_l_5_0 s31_l_5_1) (LevelN_append s31_l_5_2 s31_l_5_3)) (LevelN_append (LevelN_append s31_l_5_4 s31_l_5_5) (LevelN_append s31_l_5_6 (LevelN_append s31_l_5_7 s31_l_5_8))))
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 133 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := [[w0,w39,w3,w12,w47],[w249,w0,w3,w12,w47],[w0,w8,w3,w10,w12,w47],[w16,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w31,w47],[w8,w3,w12,w31,w47],[w32,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 133) (nx := s31_x_5) (decHints s31_P 218 [12697305837829636164,13020944680212979200,170576052163065525,13596734819875947310,10053304185308701469,699148862594397236,14792106174789129283,4747667969008656416,14700009992584710212,13009570770976785456,13835835698860600906,11726743410300628480,1423156157066986732,3529997268252627152,17396298087899534784,3277547608330145568,12967287414133572675,16150735363876298307,4825060613021512437,32305]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w33,w0,w8,w3,w12,w47],[w0,w40,w3,w12,w47],[w11,w0,w3,w12,w47],[w0,w3,w12,w45,w47],[w46,w0,w3,w12,w47],[w0,w3,w12,w47,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 133) (nx := s31_x_5) (decHints s31_P 176 [1661566583799099201,91220175251328063,2452226684110254096,2517789457857440514,7939352608362332673,10661269028573425,16157910510705971007,6713476853525336820,954202841729346575,8727858844211936,3395749476004196894,2400172315600880153,12699623186337292802,2311242731231431689,14114384728575955232,5907367296524856837,157065111977198051,3]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_2 : List (List Nat) := [[w253,w0,w3,w12,w47],[w0,w8,w34,w3,w12,w47],[w0,w8,w3,w12,w35,w47],[w36,w0,w8,w3,w12,w47],[w37,w0,w8,w3,w12,w47],[w0,w8,w3,w12,w47,w87],[w121,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_2 : LevelN true s31_T 6 s31_d_6_2 := levelStep_fast (nl := 133) (nx := s31_x_5) (decHints s31_P 272 [5705536274560922160,217050201565884963,18243821519160475891,5698266570118017506,1162245432484643141,3537048716058891567,18209373882118510367,17946830170606669584,17302865223981338466,1788353451462357011,4897900024269258513,11979367634784171327,15065104205752726516,14822951256796903896,17446928438245802742,15582203058050707378,82262274459627850,18108713593050636544,1274784645014294980,16364180106745287967,11816688082922780609,17302867302923040210,3691776558091202769,2608511982628868593,17320583797375561762,1090771803896009121,4310979706958807804,202227]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_3 : List (List Nat) := [[w0,w8,w3,w12,w47,w84],[w85,w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_3 : LevelN true s31_T 6 s31_d_6_3 := levelStep_fast (nl := 133) (nx := s31_x_5) (decHints s31_P 79 [15056153903054967603,153689043877701935,10517135577702462527,3549151178008164895,1306606846794217055,16362108592903362399,3680308681676778786]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := ((s31_d_6_0 ++ s31_d_6_1) ++ (s31_d_6_2 ++ s31_d_6_3))
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append (LevelN_append s31_l_6_0 s31_l_6_1) (LevelN_append s31_l_6_2 s31_l_6_3))
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 22 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w0,w8,w3,w12,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 22) (nx := s31_x_6) (decHints s31_P 50 [12949004793315083524,146281450200324932,16944987320381801163,3737368918046130096,15034]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def stop_T : Nat := 12893439521483190524
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,0,4),(3,2,10),(4,9,25),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,2,1],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14355442858917939,3,[5,0,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (723401728380766730,5,[3,1,4,5],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2863311530,5,[3,4,1,2],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085086035472220160,5,[3,5,1,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (280375465148160,6,[1,5,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4278255360,6,[1,4,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,3,0],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914691236517205,7,[3,5,4,1,2],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3689292520605548544,5,[5,3,0,2],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (93823560602965,5,[5,3,1,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,3,5,2],false) := mkSlice (w := 17) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,1,3,5],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (252645135,5,[3,0,4,1],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,4,5,0,2],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085102592571150095,6,[3,4,5,1,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18446462598732840960,7,[3,1,2,0],false) := mkSlice (w := 48) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14714328930390887475,6,[1,4,5,0,2],false) := mkEqSlice (src := 1) (dst := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4294901760,7,[3,1,0,2],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,5,1,0,2],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16557098929935,4,[3,0,5,1],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1095216660735,4,[5,0,2,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (281470681743360,7,[3,1,2,0],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3689348814741910323,6,[4,5,3,0,2],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (281470681808895,9,[3,5,1,0,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71776119077928960,4,[5,0,2,1],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14106333703424951235,6,[3,4,5,0,1],false) := mkEqSlice (src := 1) (dst := 2) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (264913582878960,5,[0,1,3,5],true) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (12273903644374837845,8,[5,4,0,1,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s31_B s31_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914689804861440,4,[3,2,1],false),(14355442858917939,3,[5,0,2],false),(723401728380766730,5,[3,1,4,5],false),(2863311530,5,[3,4,1,2],false),(1085086035472220160,5,[3,5,1,0],false),(280375465148160,6,[1,5,0,2],false),(4278255360,6,[1,4,0,2],false),(17361641477096079360,4,[1,3,0],false),(6148914691236517205,7,[3,5,4,1,2],false),(3689292520605548544,5,[5,3,0,2],false),(93823560602965,5,[5,3,1,2],false),(12297641735351828480,5,[1,3,5,2],false),(5787213827046133840,6,[4,1,3,5],true),(252645135,5,[3,0,4,1],false),(18374966859414961920,7,[1,4,5,0,2],false),(1085102592571150095,6,[3,4,5,1,0],false),(18446462598732840960,7,[3,1,2,0],false),(14714328930390887475,6,[1,4,5,0,2],false),(4294901760,7,[3,1,0,2],false),(18446462603027742720,9,[3,5,1,0,2],false),(16557098929935,4,[3,0,5,1],false),(1095216660735,4,[5,0,2,1],false),(281470681743360,7,[3,1,2,0],false),(3689348814741910323,6,[4,5,3,0,2],false),(281470681808895,9,[3,5,1,0,2],false),(71776119077928960,4,[5,0,2,1],false),(14106333703424951235,6,[3,4,5,0,1],false),(264913582878960,5,[0,1,3,5],true),(12273903644374837845,8,[5,4,0,1,2],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2),(1,4,3)]),(3,[(2,0,3)]),(4,[(1,2,3)]),(5,[(3,0,2),(2,0,2)]),(5,[(0,0,3)]),(6,[(0,2,3),(1,4,0)]),(7,[]),(5,[(1,2,3),(2,4,0)]),(8,[]),(9,[]),(10,[]),(11,[]),(3,[]),(2,[]),(3,[(2,1,2)]),(2,[(0,0,2)]),(3,[(2,2,3)]),(12,[(2,1,2)]),(12,[(0,1,2)]),(12,[]),(2,[(2,0,2)]),(13,[(2,1,3)]),(4,[(3,2,3)]),(12,[(2,0,3)]),(14,[(3,0,3),(2,0,3)]),(15,[]),(12,[(1,1,2),(0,1,2)]),(16,[(0,2,3),(1,4,1)]),(13,[]),(17,[]),(14,[]),(16,[]),(18,[]),(19,[]),(16,[(0,2,3),(3,4,0)]),(11,[(2,1,3)]),(5,[(0,2,3)]),(4,[]),(20,[]),(8,[(3,0,3),(1,5,2)]),(12,[(2,1,2),(1,4,0)]),(21,[]),(18,[(0,2,3),(3,4,0)]),(22,[(0,2,3),(3,4,0)]),(8,[(3,0,3),(1,5,1)]),(12,[(2,1,2),(1,4,3)]),(8,[(3,0,3),(3,5,1)]),(6,[(0,2,3)]),(23,[]),(6,[(3,0,3)]),(24,[]),(22,[(0,0,2)]),(6,[(1,2,3)]),(25,[]),(14,[(0,3,4),(1,5,0)]),(26,[(0,0,1)]),(27,[]),(26,[(2,1,2)]),(6,[(1,0,3)]),(14,[(1,3,4),(2,5,0)]),(6,[(2,0,3),(1,4,2)]),(28,[(1,2,3)]),(5,[(0,0,2)]),(24,[(0,3,4),(1,2,3)]),(16,[(0,2,3),(1,1,3)]),(24,[(3,3,4),(1,2,3)]),(16,[(2,2,3),(1,1,3)]),(28,[(3,2,3)]),(14,[(1,0,3)]),(14,[(3,0,3)]),(5,[(3,0,2)]),(6,[(3,0,2)]),(19,[(0,0,2),(0,5,4)]),(24,[(0,0,2),(0,5,4)]),(8,[(1,0,3)]),(12,[(3,1,2)]),(24,[(1,2,3),(0,5,4)]),(19,[(1,0,2)]),(24,[(1,0,2)]),(24,[(1,2,3),(3,5,4)]),(5,[(1,0,2)]),(6,[(1,0,2)]),(24,[(2,0,2),(1,2,3)]),(16,[(1,1,3),(0,4,2)]),(16,[(3,1,2),(2,4,3)]),(12,[(1,1,2)]),(19,[(2,0,2)]),(24,[(2,0,2)]),(16,[(3,1,3),(3,4,0)]),(28,[]),(24,[(2,2,3),(3,5,4)]),(24,[(0,3,4),(1,5,2)]),(14,[(0,3,4),(3,5,0)]),(16,[(0,2,3),(3,4,1)]),(5,[(0,2,3),(3,4,0)]),(14,[(0,3,4)]),(16,[(0,0,1),(2,0,1)]),(6,[]),(16,[(0,0,1),(1,0,1)]),(16,[(3,0,1),(2,0,1)]),(14,[(1,3,4),(0,5,0)]),(5,[(1,2,3),(0,4,0)]),(16,[(1,2,3),(2,4,1)]),(6,[(1,2,3),(2,4,0)]),(14,[(1,3,4)]),(5,[(1,2,3)]),(16,[(1,2,3),(0,4,0)]),(19,[(2,3,4),(1,5,2)]),(16,[(3,2,3),(1,4,1)]),(18,[(2,2,3),(1,4,1)]),(14,[(1,0,4)]),(24,[(0,2,4),(1,5,3)]),(19,[(0,2,4),(1,5,3)]),(26,[]),(5,[(2,0,3)]),(5,[(3,0,3)]),(14,[(3,0,4)]),(16,[(1,1,2),(0,4,0)]),(16,[(0,0,2),(1,1,2)]),(16,[(2,1,2),(1,4,3)]),(14,[(2,0,4),(3,5,3)]),(16,[(2,1,2),(3,4,3)]),(5,[(2,0,3),(3,4,2)]),(24,[(3,2,4),(1,5,3)]),(16,[(3,1,2),(1,4,3)]),(5,[(1,0,3)]),(19,[(3,2,4)]),(24,[(3,2,4),(0,2,4)]),(14,[(0,0,4)]),(28,[(0,2,3)]),(16,[(2,0,1)]),(18,[(2,0,1)]),(19,[(2,0,2),(3,5,3)]),(16,[(2,0,1),(1,4,3)]),(19,[(2,0,2),(1,0,3)]),(19,[(2,0,2),(3,0,4)]),(16,[(2,0,1),(3,4,2)]),(24,[(0,0,4),(1,5,2)]),(16,[(0,0,2),(1,4,1)]),(2,[(1,1,3)]),(16,[(0,0,2)]),(19,[(2,0,4),(1,5,2)]),(16,[(2,0,2),(1,4,1)]),(18,[(2,0,3),(1,4,1)]),(24,[(0,2,3),(3,5,0)]),(19,[(0,2,3),(3,5,0)]),(16,[(0,1,3),(3,4,0)]),(18,[(0,1,2),(3,4,0)]),(24,[(0,2,3),(1,2,3)]),(16,[(0,1,3),(1,1,3)]),(16,[(1,0,1)]),(18,[(1,0,1)]),(24,[(2,0,2),(0,2,3)]),(16,[(0,1,3)]),(24,[(2,2,3),(1,2,3)]),(19,[(0,3,4),(1,2,3)]),(16,[(0,0,3),(1,1,3)]),(24,[(0,0,3),(1,2,3)]),(19,[(0,0,3),(1,2,3)]),(24,[(2,0,3),(1,2,3)]),(19,[(2,0,2),(1,2,3)]),(16,[(1,1,3)]),(16,[(0,0,1),(1,1,3)]),(24,[(0,0,2),(1,2,3)]),(16,[(0,0,1)]),(19,[(1,0,2),(1,2,3)]),(24,[(3,0,2),(1,2,3)]),(16,[(2,0,1),(1,1,3)]),(24,[(1,2,3),(0,5,0)]),(19,[(1,2,3),(0,5,0)]),(16,[(1,1,3),(0,4,0)]),(19,[(1,2,3),(2,5,0)]),(24,[(3,2,3),(3,5,0)]),(19,[(3,2,3),(3,5,0)]),(24,[(3,2,3),(2,2,3)]),(16,[(3,1,3),(2,1,3)]),(28,[(2,2,3)]),(16,[(3,1,3),(2,0,3)]),(24,[(3,2,3),(2,0,3)]),(19,[(3,2,3),(2,0,3)]),(16,[(3,1,3)]),(24,[(3,2,3),(0,0,2)]),(24,[(3,2,3),(2,0,2)]),(19,[(3,2,3),(2,0,2)]),(18,[(3,1,2)]),(19,[(2,2,3),(0,5,4)]),(24,[(2,2,3),(0,5,4)]),(18,[(2,1,2),(0,4,3)]),(16,[(0,1,2),(2,4,3)]),(14,[(2,0,3)]),(16,[(2,1,3),(3,4,0)]),(24,[(2,2,3),(3,5,0)]),(19,[(2,2,3),(3,5,0)]),(16,[(2,1,3)]),(24,[(2,2,3),(1,0,2)]),(16,[(2,0,1),(2,1,3)]),(24,[(2,0,2),(2,2,3)]),(19,[(0,3,4),(1,5,2)]),(24,[(0,3,4),(3,5,2)]),(19,[(0,3,4),(3,5,2)]),(24,[(0,3,4),(3,5,0)]),(19,[(0,3,4),(3,5,0)]),(16,[(0,2,3)]),(24,[(0,3,4),(0,0,2)]),(19,[(0,3,4),(0,0,2)]),(24,[(2,0,2),(0,3,4)]),(16,[(3,0,1)]),(19,[(3,0,2),(0,3,4)]),(24,[(3,0,2),(0,3,4)]),(19,[(2,0,2),(0,3,4)]),(24,[(1,3,4),(0,5,2)]),(16,[(1,2,3),(0,4,1)]),(24,[(1,3,4),(2,5,2)]),(19,[(1,3,4),(2,5,2)]),(16,[(1,2,3)]),(24,[(0,0,2),(1,3,4)]),(19,[(0,0,2),(1,3,4)]),(19,[(3,0,2),(1,3,4)]),(24,[(3,0,2),(1,3,4)]),(24,[(2,0,2),(1,3,4)]),(19,[(2,0,2),(1,3,4)]),(24,[(1,3,4),(0,5,0)]),(19,[(1,3,4),(0,5,0)]),(24,[(2,3,4),(1,5,2)]),(24,[(2,3,4),(3,5,2)]),(18,[(2,2,3),(3,4,1)]),(16,[(3,2,3),(3,4,1)]),(14,[(2,3,4)]),(18,[(2,2,3),(3,4,0)]),(16,[(3,2,3),(3,4,0)]),(24,[(2,3,4),(3,5,0)]),(19,[(2,3,4),(3,5,0)]),(16,[(3,2,3)]),(24,[(2,3,4),(0,0,2)]),(19,[(2,3,4),(0,0,2)]),(19,[(2,3,4),(1,0,2)]),(24,[(2,3,4),(1,0,2)]),(18,[(2,2,3)]),(19,[(3,0,2),(2,3,4)]),(24,[(3,0,2),(2,3,4)]),(24,[(2,3,4),(2,0,2)]),(19,[(2,3,4),(2,0,2)]),(14,[(3,3,4)]),(16,[(2,2,3)]),(24,[(3,3,4),(0,0,2)]),(19,[(3,3,4),(0,0,2)]),(24,[(2,0,2),(3,3,4)]),(19,[(3,3,4),(1,0,2)]),(24,[(3,3,4),(1,0,2)]),(19,[(3,0,2),(3,3,4)]),(24,[(3,0,2),(3,3,4)]),(19,[(2,0,2),(3,3,4)]),(19,[(0,0,3),(1,5,2)]),(16,[(0,0,3),(1,4,1)]),(24,[(0,0,3),(1,5,2)]),(24,[(0,0,3),(3,5,2)]),(18,[(0,0,2),(3,4,1)]),(16,[(0,0,3),(3,4,1)]),(19,[(3,0,3),(1,5,2)]),(16,[(2,0,3),(1,4,1)]),(24,[(2,0,3),(1,5,2)]),(19,[(2,0,3),(1,5,2)]),(24,[(2,0,3),(3,5,2)]),(16,[(2,0,3),(3,4,1)]),(24,[(2,0,3),(3,5,4)]),(24,[(2,0,3),(0,0,2)]),(16,[(0,1,2),(1,4,3)]),(18,[(0,1,3),(1,4,2)]),(19,[(3,2,4),(0,2,4)]),(18,[(3,1,3),(0,1,3)]),(16,[(3,1,2),(0,1,2)]),(19,[(0,2,4),(3,5,0)]),(24,[(0,2,4)]),(19,[(0,2,4)]),(18,[(0,1,3)]),(16,[(0,1,2)]),(16,[(0,1,2),(3,4,0)]),(24,[(0,2,4),(3,5,0)]),(24,[(0,2,4),(1,2,4)]),(16,[(0,1,2),(1,1,2)]),(19,[(1,0,2),(3,2,4)]),(24,[(0,2,4),(1,0,2)]),(19,[(2,0,2),(3,2,4)]),(24,[(2,0,2),(0,2,4)]),(24,[(0,0,2),(1,2,4)]),(19,[(0,0,4),(1,5,2)]),(19,[(0,0,4),(1,2,4)]),(16,[(1,1,2)]),(18,[(1,1,3)]),(24,[(2,0,2),(1,2,4)]),(19,[(2,0,2),(1,2,4)]),(24,[(0,0,4),(1,2,4)]),(24,[(1,2,4),(0,5,0)]),(19,[(1,2,4),(0,5,0)]),(24,[(2,2,4),(1,5,3)]),(19,[(2,2,4),(1,5,3)]),(18,[(2,1,3),(3,4,2)]),(24,[(2,2,4),(3,5,3)]),(19,[(2,2,4),(3,5,3)]),(16,[(2,1,2),(3,4,0)]),(18,[(2,1,3),(3,4,0)]),(24,[(2,2,4),(3,5,0)]),(19,[(2,2,4),(3,5,0)]),(24,[(2,2,4),(3,2,4)]),(16,[(2,1,2),(3,1,2)]),(16,[(2,1,2)]),(18,[(2,1,3),(2,0,1)]),(24,[(2,2,4),(2,0,2)]),(19,[(3,2,4),(3,5,0)]),(24,[(2,0,2),(0,5,4)]),(19,[(3,2,4),(1,5,0)]),(24,[(3,2,4),(3,5,0)]),(16,[(3,1,2),(3,4,0)]),(24,[(0,0,2),(3,2,4)]),(16,[(3,1,2)]),(24,[(3,0,2),(3,2,4)]),(24,[(2,0,2),(3,2,4)]),(24,[(3,2,4),(0,0,4)]),(19,[(2,0,4),(3,2,4)]),(24,[(2,0,4),(3,2,4)]),(16,[(2,0,2)]),(16,[(2,0,2),(3,1,2)]),(16,[(0,0,1),(1,4,3)]),(24,[(0,0,2),(1,5,3)]),(16,[(0,0,1),(3,4,3)]),(16,[(0,0,1),(1,4,2)]),(24,[(0,0,2),(3,5,4)]),(16,[(0,0,1),(3,4,2)]),(24,[(2,0,2),(0,0,2)]),(16,[(0,0,1),(0,0,2)]),(24,[(0,0,2),(0,0,4)]),(19,[(0,0,2),(0,0,4)]),(16,[(2,0,2),(0,0,1)]),(19,[(2,0,4),(0,0,2)]),(24,[(3,0,2),(2,0,2)]),(16,[(2,0,1),(0,4,3)]),(24,[(2,0,2),(1,5,3)]),(16,[(2,0,1),(2,4,3)]),(18,[(2,0,1),(3,4,2)]),(16,[(2,0,1),(3,4,3)]),(24,[(2,0,2),(3,5,4)]),(16,[(2,0,1),(0,4,2)]),(19,[(2,0,2),(1,5,4)]),(18,[(2,0,1),(1,4,3)]),(16,[(2,0,1),(1,4,2)]),(16,[(2,0,1),(2,4,2)]),(16,[(2,0,1),(0,0,2)]),(19,[(2,0,2),(0,0,4)]),(16,[(2,0,2),(2,0,1)]),(19,[(2,0,4),(2,0,2)]),(19,[(0,0,4),(1,5,3)]),(16,[(0,0,2),(1,4,3)]),(24,[(0,0,4),(1,5,3)]),(19,[(0,0,4)]),(24,[(0,0,4),(3,5,2)]),(24,[(0,0,4)]),(16,[(0,0,2),(3,4,1)]),(24,[(1,0,4),(0,5,2)]),(19,[(1,0,4),(2,5,2)]),(16,[(1,0,2),(2,4,1)]),(24,[(1,0,4),(2,5,2)]),(16,[(3,0,2),(1,4,3)]),(19,[(3,0,4),(1,5,3)]),(24,[(3,0,4),(1,5,3)]),(16,[(3,0,2),(1,4,1)]),(19,[(3,0,4),(1,5,2)]),(24,[(3,0,4),(1,5,2)]),(24,[(3,0,4),(3,5,2)]),(24,[(2,0,4),(1,5,2)]),(24,[(2,0,4),(3,5,2)]),(18,[(2,0,3),(3,4,1)]),(16,[(2,0,2),(3,4,1)]),(19,[(2,2,3)]),(18,[(0,1,2)]),(24,[(0,2,3)]),(19,[(0,2,3)]),(24,[(1,2,3)]),(19,[(1,2,3)]),(24,[(3,2,3)]),(19,[(3,2,3)]),(24,[(2,2,3)]),(24,[(0,3,4)]),(19,[(0,3,4)]),(24,[(1,3,4)]),(19,[(1,3,4)]),(24,[(2,3,4)]),(19,[(2,3,4)]),(24,[(3,3,4)]),(19,[(3,3,4)]),(19,[(0,0,3)]),(16,[(0,0,3)]),(24,[(0,0,3)]),(19,[(3,0,3)]),(16,[(2,0,3)]),(24,[(2,0,3)]),(19,[(2,0,3)]),(24,[(1,2,4)]),(19,[(1,2,4)]),(18,[(2,1,3)]),(24,[(2,2,4)]),(19,[(2,2,4)]),(24,[(3,2,4)]),(24,[(0,0,2)]),(19,[(0,0,2)]),(19,[(1,0,4)]),(16,[(1,0,2)]),(24,[(1,0,4)]),(16,[(3,0,2)]),(19,[(3,0,4)]),(24,[(3,0,4)]),(19,[(2,0,4)]),(18,[(2,0,3)]),(24,[(2,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,6,13,14,15,18,19,20,21,22,25,28,29,31,33,34,35,37,38,41,44,45,47,49,50,53,54,55,60],[0,1,8,9,10,16,17,24,27,30,36,40,43,46,48,52,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,64,8192,16384,32768,262144,524288,1048576,2097152,4194304,33554432,268435456,536870912,2147483648,8589934592,17179869184,34359738368,137438953472,274877906944,2199023255552,17592186044416,35184372088832,140737488355328,562949953421312,1125899906842624,9007199254740992,18014398509481984,36028797018963968,1152921504606846976]
def stop_QM : List Nat := [1,2,256,512,1024,65536,131072,16777216,134217728,1073741824,68719476736,1099511627776,8796093022208,70368744177664,281474976710656,4503599627370496,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 415 415 131071 31 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,562954248421376,144116287595872320,281477124210688,72058143797936160,1073750016]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,140737488355327]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[15,50,27,21,10,32,43,11,30,77,1,35,52,33,34,19],[39,20,14,13,51,87,58,76,6,89,99,118,88,31,112,12],[74,97,70,71,91,56,75,106,133,80,73,132,93,55,229,29],[128,244,79,36,166,130,61,187,275,273,4,60,152,153,116,0],[191,3,64,115,234,355,188,82,129,310,63,280,84,95,114,287],[2,512,101,185,204,245,271,272,274,276,277,94,143,163,216,28],[435,38,49,109,142,182,189,270,288,7,415,417,419,422,423,429],[26,436,443,454,65,83,90,556,162,184,8,416,426,427,437,438],[439,441,442,445,453,456,62,474,104,563,155,207,248,254,281,282],[320,322,418,420,424,425,428,430,431,23,432,433,444,446,450,457],[54,462,463,464,465,468,72,473,494,528,529,531,98,535,557,140],[284,338,412,421,434,440,447,449,451,452,455,460,461,467,469,470],[472,488,491,492,516,532,540,551,558,575,119,123,144,145,170,178],[195,202,203,307,313,352,360,391,17,448,459,466,471,66,475,476],[477,478,479,482,484,495,500,501,502,503,508,511,513,520,522,524],[530,533,536,541,548,549,550,107,561,564,565,570,110,111,574,121],[122,590,134,601,603,186,239,267,289,290,316]]
def stop_d_4 : List (List Nat) := [[w269,w44,w3,w270,w271],[w272,w44,w3,w270,w271],[w273,w8,w3,w12,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 3 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w274,w275,w8,w3,w12,w276],[w275,w8,w39,w3,w12,w271],[w275,w8,w3,w12,w47,w277],[w278,w275,w8,w3,w12,w276],[w275,w8,w3,w12,w271],[w279,w8,w3,w12,w47,w276],[w280,w8,w3,w12,w47,w276],[w281,w275,w8,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [4256783]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w14,w39,w3,w12,w271],[w14,w282,w3,w12,w47,w276],[w144,w8,w39,w3,w47,w283],[w144,w8,w39,w3,w271],[w144,w8,w282,w3,w47,w276],[w144,w8,w284,w3,w12,w276],[w144,w8,w39,w3,w47,w285],[w144,w8,w39,w3,w286]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 17 [2256860118183268858,17663018848300044197,21999188561]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w144,w8,w287,w3,w47,w276],[w144,w8,w284,w3,w276],[w288,w8,w39,w3,w12,w271],[w5,w289,w8,w3,w12,w271],[w290,w0,w50,w3,w47,w276],[w291,w0,w50,w3,w47,w276],[w0,w44,w50,w3,w12,w271],[w0,w44,w50,w3,w292,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 9 [6986226505510614031,5501310271711]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w293,w0,w50,w3,w47,w276],[w294,w0,w50,w3,w12,w271],[w295,w0,w8,w3,w47,w276],[w295,w0,w50,w3,w47,w276],[w0,w296,w50,w3,w12,w271],[w0,w296,w50,w3,w292,w276],[w297,w0,w50,w3,w12,w271],[w298,w0,w8,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 1 [219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w144,w206,w8,w3,w47,w285],[w144,w299,w0,w8,w47,w285],[w144,w300,w301,w0,w8,w3],[w144,w302,w0,w8,w3,w276],[w0,w8,w303,w3,w12,w271],[w0,w8,w303,w3,w292,w276],[w0,w304,w8,w3,w47,w276],[w290,w0,w8,w3,w47,w305]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [898335]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w0,w306,w8,w3,w12,w271],[w0,w8,w307,w3,w47,w276],[w308,w309,w0,w3,w47,w276],[w310,w0,w8,w3,w12,w271],[w311,w290,w0,w8,w3,w47],[w0,w312,w8,w3,w12,w271],[w0,w8,w313,w3,w12,w271],[w22,w0,w44,w8,w3,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 4 [65496350138]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w314,w0,w8,w12,w271],[w0,w315,w8,w6,w12,w271],[w11,w219,w0,w8,w12,w271],[w0,w289,w44,w8,w3,w271],[w0,w315,w44,w8,w3,w271],[w0,w44,w8,w3,w23,w271],[w0,w44,w3,w270,w271],[w316,w0,w8,w3,w12,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 10 [12294914887732428607,151052251]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w317,w8,w3,w12,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [5369919]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 57 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w318,w8,w39,w3,w12,w47,w276],[w319,w8,w320,w39,w3,w47,w276],[w170,w319,w8,w39,w3,w47,w276],[w319,w8,w321,w39,w3,w12,w276],[w322,w319,w8,w39,w3,w12,w276],[w323,w8,w39,w3,w12,w47,w276],[w324,w275,w8,w39,w3,w12,w276],[w275,w8,w320,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 4 [43636]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w170,w275,w8,w3,w12,w47,w276],[w275,w8,w321,w3,w12,w276],[w275,w8,w39,w3,w83,w12,w276],[w318,w275,w8,w3,w12,w47,w276],[w275,w8,w3,w12,w325,w47,w276],[w326,w275,w8,w3,w12,w47,w276],[w275,w323,w8,w3,w12,w47,w276],[w324,w275,w8,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 32 [17508442341146840180,5509033498885398607,16090307013983580223,17690640]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w275,w8,w3,w12,w47,w276,w327],[w328,w275,w8,w3,w12,w47,w276],[w275,w8,w3,w83,w12,w276],[w275,w8,w3,w12,w47,w276,w329],[w330,w275,w8,w3,w12,w47,w276],[w322,w275,w8,w3,w12,w276],[w14,w39,w3,w83,w12,w276],[w14,w39,w3,w12,w47,w276,w329]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 42 [4682242186294904652,5494664771984335167,11874434940147124903,6893379302971846047,1959005961]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w330,w14,w39,w3,w12,w47,w276],[w322,w14,w39,w3,w12,w276],[w144,w44,w8,w39,w3,w47,w276],[w144,w8,w39,w3,w45,w47,w276],[w46,w144,w8,w39,w3,w47,w276],[w294,w144,w8,w39,w3,w47,w276],[w144,w8,w39,w3,w83,w276],[w85,w144,w8,w39,w3,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 41 [5510007505597451434,18041223281837320779,15707057550105683040,17730917124325458170,47199332928]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w144,w8,w39,w3,w47,w276,w329],[w330,w144,w8,w39,w3,w47,w276],[w144,w8,w39,w3,w12,w276,w331],[w322,w144,w8,w39,w3,w12,w276],[w332,w144,w8,w39,w3,w47,w276],[w144,w8,w333,w39,w3,w47,w276],[w297,w144,w8,w39,w3,w47,w276],[w144,w334,w8,w39,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 23 [6893515508001210959,7758095903106220283,106602150296835]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w335,w144,w8,w39,w3,w276],[w336,w144,w8,w39,w3,w276],[w144,w8,w39,w3,w47,w276,w337],[w338,w144,w8,w39,w3,w47,w276],[w144,w8,w39,w3,w47,w276,w339],[w340,w144,w8,w39,w3,w47,w276],[w144,w8,w39,w3,w276,w331],[w322,w144,w8,w39,w3,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 57 [12298309415133117098,4680947413176655692,5494656347221609642,6986226402275076861,4683708242471215018,14978936489023436303,6916963195576561620,2551827187758286]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w341,w8,w39,w3,w12,w47,w276],[w49,w8,w39,w3,w12,w47,w276],[w306,w8,w39,w3,w12,w47,w276],[w288,w8,w39,w3,w83,w12,w276],[w342,w0,w8,w320,w3,w45,w276],[w46,w343,w0,w8,w3,w47,w276],[w342,w170,w294,w0,w8,w3,w276],[w322,w5,w344,w8,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 8 [2006198271603172]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w5,w289,w8,w3,w83,w12,w276],[w345,w0,w8,w3,w45,w47,w276],[w0,w44,w50,w3,w45,w47,w276],[w294,w0,w44,w50,w3,w47,w276],[w346,w0,w44,w3,w12,w47,w276],[w0,w44,w50,w3,w347,w47,w276],[w297,w0,w44,w50,w3,w47,w276],[w0,w44,w50,w3,w83,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 10 [17448404296017073146,3469923]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w85,w0,w44,w50,w3,w12,w276],[w0,w44,w50,w3,w12,w276,w331],[w322,w0,w44,w50,w3,w12,w276],[w0,w8,w296,w3,w45,w47,w276],[w0,w296,w50,w3,w45,w47,w276],[w46,w294,w0,w50,w3,w47,w276],[w46,w297,w0,w50,w3,w47,w276],[w294,w0,w296,w50,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 8 [5715900597480519757,37]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w348,w294,w0,w50,w3,w47,w276],[w294,w0,w50,w3,w83,w12,w276],[w85,w294,w0,w50,w3,w12,w276],[w294,w0,w50,w3,w12,w276,w331],[w322,w294,w0,w50,w3,w12,w276],[w0,w8,w296,w3,w347,w47,w276],[w348,w297,w0,w8,w3,w47,w276],[w297,w0,w296,w50,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 11 [7275711262783133247,9807]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w296,w50,w3,w347,w47,w276],[w0,w296,w50,w3,w83,w12,w276],[w85,w0,w296,w50,w3,w12,w276],[w0,w296,w50,w3,w12,w276,w331],[w322,w0,w296,w50,w3,w12,w276],[w348,w297,w0,w50,w3,w47,w276],[w297,w0,w50,w3,w83,w12,w276],[w85,w297,w0,w50,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 7 [17820487506235488079,132]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w297,w0,w50,w3,w12,w276,w331],[w322,w297,w0,w50,w3,w12,w276],[w294,w349,w0,w3,w12,w47,w276],[w322,w294,w14,w0,w3,w12,w276],[w322,w14,w0,w350,w3,w12,w276],[w0,w44,w8,w333,w3,w47,w276],[w0,w8,w333,w3,w12,w276,w331],[w322,w0,w8,w333,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 12 [3101752756364126285,2107]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w332,w0,w8,w333,w3,w47,w276],[w334,w0,w8,w333,w3,w47,w276],[w144,w0,w8,w333,w3,w276,w331],[w322,w144,w0,w8,w333,w3,w276],[w297,w334,w0,w8,w3,w47,w276],[w144,w334,w206,w8,w3,w47,w276],[w144,w299,w334,w0,w8,w47,w276],[w144,w334,w0,w8,w3,w351,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 28 [5423019078775022191,3895534470682512880,16108988298079614128,7330207488099087648,203480973]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w144,w300,w334,w0,w8,w3,w276],[w144,w334,w0,w8,w3,w47,w285],[w144,w301,w334,w0,w8,w3,w47],[w144,w334,w0,w8,w3,w276,w331],[w322,w144,w334,w0,w8,w3,w276],[w294,w0,w8,w303,w3,w47,w276],[w0,w8,w303,w3,w45,w47,w276],[w297,w0,w8,w303,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 41 [17879536136767287131,18311882066196681229,15623565419839746573,1006680892654969080,15596797591041114050,6986985237086428040,611502638116684]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w0,w8,w303,w3,w83,w12,w276],[w85,w0,w8,w303,w3,w12,w276],[w0,w8,w303,w3,w12,w276,w331],[w322,w0,w8,w303,w3,w12,w276],[w0,w306,w44,w8,w3,w47,w276],[w341,w0,w44,w8,w3,w47,w276],[w290,w29,w0,w8,w3,w47,w276],[w297,w341,w0,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 23 [17560300779982026075,1526487816941504743,11199053239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w332,w49,w0,w3,w12,w47,w276],[w208,w49,w0,w8,w12,w47,w276],[w49,w0,w8,w3,w12,w352,w276],[w49,w0,w8,w3,w12,w47,w353],[w294,w49,w0,w8,w3,w47,w276],[w46,w0,w306,w8,w3,w47,w276],[w332,w0,w306,w8,w3,w47,w276],[w0,w306,w8,w3,w83,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 22 [3403361339907094290,13056180697896776919,4362149867525363]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w85,w0,w306,w8,w3,w12,w276],[w0,w306,w8,w3,w12,w276,w331],[w322,w0,w306,w8,w3,w12,w276],[w354,w0,w8,w3,w355,w47,w276],[w46,w354,w308,w0,w3,w47,w276],[w356,w0,w8,w357,w3,w47,w276],[w308,w0,w357,w3,w45,w47,w276],[w0,w8,w357,w3,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 13 [5114487773359474778,742849103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w46,w308,w294,w0,w3,w47,w276],[w310,w0,w8,w3,w83,w12,w276],[w85,w310,w0,w8,w3,w12,w276],[w310,w0,w8,w3,w12,w276,w331],[w322,w310,w0,w8,w3,w12,w276],[w0,w312,w44,w8,w3,w47,w276],[w290,w0,w8,w3,w10,w47,w276],[w0,w44,w8,w3,w358,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 7 [11500924279893705183,15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w0,w44,w8,w3,w359,w47,w276],[w208,w8,w3,w207,w12,w47,w276],[w360,w0,w8,w3,w207,w12,w276],[w361,w0,w8,w3,w207,w12,w47],[w46,w0,w312,w8,w3,w47,w276],[w0,w312,w8,w3,w83,w12,w276],[w85,w0,w312,w8,w3,w12,w276],[w0,w312,w8,w3,w12,w276,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 15 [6265547991549064236,12948006344929965423,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w322,w0,w312,w8,w3,w12,w276],[w0,w8,w3,w359,w12,w276,w331],[w322,w0,w8,w3,w359,w12,w276],[w0,w8,w362,w3,w45,w47,w276],[w363,w0,w8,w362,w3,w47,w276],[w0,w8,w3,w364,w12,w276,w331],[w322,w0,w8,w3,w364,w12,w276],[w13,w290,w0,w8,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 12 [448999916844531519,3877677]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w290,w16,w0,w8,w3,w47,w276],[w0,w8,w313,w3,w83,w12,w276],[w22,w0,w44,w8,w3,w83,w276],[w322,w365,w0,w8,w6,w12,w276],[w314,w0,w8,w83,w12,w276],[w314,w0,w8,w12,w47,w276,w329],[w330,w314,w0,w8,w12,w47,w276],[w322,w314,w0,w8,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 24 [16902869178528626092,13543432639141114865,610993387583961767]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w0,w315,w8,w6,w83,w12,w276],[w366,w0,w8,w270,w12,w47,w276],[w322,w294,w367,w8,w3,w12,w276],[w322,w294,w368,w8,w3,w12,w276],[w322,w11,w0,w8,w369,w12,w276],[w294,w0,w8,w3,w65,w186,w276],[w0,w8,w42,w3,w45,w186,w276],[w219,w0,w8,w42,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 3 [689914]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w11,w219,w0,w8,w83,w12,w276],[w370,w0,w44,w8,w3,w12,w271],[w0,w44,w8,w3,w371,w12,w271],[w0,w289,w44,w8,w3,w83,w276],[w0,w315,w44,w8,w3,w83,w276],[w0,w44,w8,w3,w23,w83,w276],[w0,w44,w3,w270,w83,w276],[w294,w372,w0,w8,w3,w12,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 21 [13450479583401998703,68374947118910205,731519820687]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w373,w8,w3,w12,w47,w276,w374],[w375,w8,w3,w12,w47,w276,w374],[w0,w376,w8,w12,w47,w276],[w294,w0,w8,w3,w377,w12,w271],[w0,w315,w8,w378,w12,w47,w276],[w0,w315,w376,w8,w12,w47,w276],[w316,w0,w8,w3,w83,w12,w276],[w379,w8,w34,w3,w380,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 15 [15828572531521367341,76528986]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w379,w8,w34,w3,w12,w47,w381],[w317,w8,w3,w83,w12,w276],[w373,w8,w378,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 57) (nx := stop_x_5) (decHints stop_P 10 [47897619966786218]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 195 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w319,w8,w39,w3,w12,w47,w276],[w275,w8,w39,w3,w12,w47,w276],[w275,w8,w3,w12,w47,w276],[w4,w8,w320,w39,w3,w12,w47,w276],[w170,w4,w8,w39,w3,w12,w47,w276],[w382,w0,w8,w3,w12,w47,w276],[w294,w0,w383,w8,w3,w12,w47,w276],[w344,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 169 [4947841911453855488,12264277460231671569,17897290556864992247,233908175756347271,554078026041220976,5693447260536797791,16701026664525538545,1157715097738934193,17811789509775339678,8625852991040251654,356417633231716126,4629476068369043370,11817518209636058112,12948324676748909339,1472949388171260594,2162026888600493637,505770]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w14,w39,w3,w12,w47,w276],[w144,w8,w39,w3,w12,w47,w276],[w144,w8,w39,w3,w47,w276],[w29,w44,w8,w39,w3,w12,w47,w276],[w29,w8,w39,w3,w12,w45,w47,w276],[w46,w29,w8,w39,w3,w12,w47,w276],[w294,w29,w8,w39,w3,w12,w47,w276],[w16,w44,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 121 [17801882745473729604,6121604796889818932,16145820825490165983,17820573232555271233,18267995139056168819,11508937918331158490,16716657266010317054,18300364741555779919,2158472583631753213,16128731533506121644,436577582861841615,7418767310360151294,17614969348671214845,12697534691209199478,10878232795951371256,5158541029140]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w16,w8,w39,w3,w12,w45,w47,w276],[w46,w16,w8,w39,w3,w12,w47,w276],[w294,w16,w8,w39,w3,w12,w47,w276],[w288,w8,w39,w3,w12,w47,w276],[w30,w44,w8,w39,w3,w12,w47,w276],[w294,w30,w8,w39,w3,w12,w47,w276],[w30,w8,w320,w39,w3,w12,w47,w276],[w33,w44,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 59 [246294501030490881,3565518356700258187,17429005607647461648,8902361967520404493,16070272852884238596,47500087909483840]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w294,w33,w8,w39,w3,w12,w47,w276],[w384,w0,w8,w39,w3,w12,w47,w276],[w384,w0,w8,w3,w12,w47,w276],[w0,w44,w8,w172,w3,w12,w47,w276],[w385,w0,w44,w8,w3,w12,w47,w276],[w0,w8,w172,w3,w12,w45,w47,w276],[w385,w0,w8,w3,w12,w45,w47,w276],[w0,w8,w320,w39,w3,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 87 [8894346772920483844,4770193006593572884,12876831132019176448,8701263171806106546,14174612200539500487,6621432715863178181,5827636465297977589,721008776775089]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w8,w320,w3,w45,w47,w276],[w0,w8,w386,w39,w3,w12,w47,w276],[w46,w0,w8,w172,w3,w12,w47,w276],[w46,w385,w0,w8,w3,w12,w47,w276],[w294,w289,w8,w39,w3,w12,w47,w276],[w294,w372,w8,w39,w3,w12,w47,w276],[w294,w0,w8,w172,w3,w12,w47,w276],[w385,w294,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 77 [3183031474394697984,13905496599048093866,2524198283554930948,5827627191448515091,6567145920557042565,10726299312933916895,2533602080435996176,246531667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w294,w0,w8,w320,w39,w3,w47,w276],[w294,w0,w8,w320,w3,w47,w276],[w170,w294,w0,w8,w39,w3,w47,w276],[w343,w0,w8,w3,w12,w47,w276],[w0,w8,w320,w387,w3,w12,w47,w276],[w0,w8,w388,w389,w3,w12,w47,w276],[w0,w8,w388,w3,w45,w47,w276],[w294,w0,w8,w388,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 124 [17363170993021190208,11967779130236209921,19016994200642266,12731871532726995732,8026135831485002673,17364368765903086122,10454062328287619744,14467432026023183542,1444320447324111087,445119009218586163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w5,w344,w8,w3,w12,w47,w276],[w5,w249,w3,w12,w45,w47,w276],[w5,w33,w44,w8,w3,w12,w47,w276],[w5,w390,w8,w3,w12,w47,w276],[w5,w206,w8,w3,w12,w47,w276],[w5,w0,w8,w53,w12,w47,w276],[w5,w294,w289,w8,w3,w12,w47,w276],[w5,w289,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 140 [2162925549886439577,12811413793532892145,6048708071957466300,1443901763088411153,4943768581902744204,5426276787110429696,1852316198275353685,18192163752978432736,16684804500648755201,10089385740766805121,10583623223311203447,17671935753351069766,2072742682]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w345,w0,w8,w3,w12,w47,w276],[w0,w391,w8,w3,w12,w45,w47,w276],[w294,w0,w391,w8,w3,w12,w47,w276],[w294,w382,w0,w8,w3,w12,w47,w276],[w0,w44,w8,w50,w3,w12,w47,w276],[w0,w44,w50,w3,w12,w47,w276],[w0,w8,w50,w3,w12,w45,w47,w276],[w0,w50,w3,w12,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 146 [1953335054775173124,12876551860360624651,12261087805102385923,9021328361227203048,2531922925026489068,5412459586637645393,12611209691687317323,13092485031642997939,12634086759967064533,16275743100212570869,15646953759193220849,7693905311714788785,14173711100843601074,15399419859117920746,3993301548879233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w46,w0,w8,w50,w3,w12,w47,w276],[w46,w0,w50,w3,w12,w47,w276],[w294,w0,w8,w50,w3,w12,w47,w276],[w294,w0,w50,w3,w12,w47,w276],[w0,w8,w296,w50,w3,w12,w47,w276],[w0,w8,w296,w3,w12,w47,w276],[w0,w8,w50,w3,w12,w347,w47,w276],[w348,w0,w8,w50,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 165 [14433224658065779520,4949456730334796538,13991209817451444932,15121610791763172538,18070280827426417793,13704421757883407901,19537977037460780,14191461597550785828,9571512728667495787,17766515682626167263,12856502580185898525,9868915233377083172,7543289761265369158,1948663476878643814,5401555012237863739,5422434133975038380,12431291587197561634,15263765881311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w297,w0,w8,w50,w3,w12,w47,w276],[w297,w0,w8,w3,w12,w47,w276],[w0,w296,w50,w3,w12,w47,w276],[w0,w50,w3,w12,w347,w47,w276],[w348,w0,w50,w3,w12,w47,w276],[w297,w0,w50,w3,w12,w47,w276],[w0,w350,w8,w3,w12,w47,w276],[w14,w0,w3,w12,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 226 [16275839599129589195,1974304187716206669,7366529080169794315,5452737665723704876,2115384632734065458,15490916840171164888,17506018551305138655,10442381539047391005,2097866726769308332,9571512728667532379,4921027064085282351,12403665659659185068,2098022179092045259,18071476953044802248,4613061499673291962,12814638074758876076,12454414830436210101,16134987546474761135,2454767603156011249,4259010014935589682,16242137572757416747,1239107840308867426,17307200840985770666,1625258017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w294,w14,w0,w3,w12,w47,w276],[w14,w0,w3,w12,w48,w47,w276],[w14,w0,w350,w3,w12,w47,w276],[w144,w0,w8,w333,w3,w12,w47,w276],[w0,w8,w333,w3,w12,w47,w276],[w144,w334,w0,w8,w3,w12,w47,w276],[w144,w0,w44,w8,w3,w47,w276],[w144,w0,w8,w3,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 229 [1234885973357752799,1518021083475706343,1166201521774230177,12295129499284029487,9376216215388320967,211953891859107319,9360469193373516817,7778243749345358367,4749649149881133590,2536198146916520000,800263741701694155,11795686858886787258,11969651855696272890,10188745770595922954,18083683763911042664,13136723465707235942,9695548398231505766,8429233016297055789,5506268686505477323,3425223672803474011,25335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w46,w144,w0,w8,w3,w47,w276],[w294,w144,w0,w8,w3,w47,w276],[w332,w144,w0,w8,w3,w47,w276],[w144,w0,w8,w333,w3,w47,w276],[w297,w144,w0,w8,w3,w47,w276],[w144,w334,w0,w8,w3,w47,w276],[w0,w44,w8,w303,w3,w12,w47,w276],[w0,w8,w303,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 261 [7369097353770617708,16552635331593319602,14323937031846913728,5436964752182765702,19723186033850159,9695548398231538532,5288964915060151905,16583153552294543366,9199277390424345985,5431893156824274621,7567178547706111519,7328968869902164786,7358932307447175384,15572992533426749444,10735071894524291176,16097588441562964697,4921027058891137794,7072061947515286118,14298979329570636511,9840415698526060420,3083561527672092735,7719455653212107967,13811604167362522130,16153833668092236068,12876551860360622521,414321263401512435]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w29,w44,w8,w392,w3,w12,w47,w276],[w294,w29,w0,w44,w8,w3,w47,w276],[w29,w0,w44,w8,w3,w45,w47,w276],[w341,w0,w8,w3,w12,w47,w276],[w49,w0,w8,w3,w12,w47,w276],[w46,w294,w29,w0,w8,w3,w47,w276],[w294,w0,w306,w8,w3,w12,w47,w276],[w0,w306,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 182 [5698389598593638672,17424477534514276124,12997634658338296262,16126021147077929977,7787335849550714386,1948664048571759137,12176809180864916283,487623473458974316,2389144356445768448,5428363821229085003,7129445295617678114,17357640504056683291,14322261245782866802,7131220273964068342,12622667203811866303,9152144142216574745,2997592985606115664,2490810767148142639,12948324676608822258,3438762400284914354,157062018558406128,74463]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w393,w0,w8,w3,w12,w47,w276],[w0,w15,w3,w12,w45,w47,w276],[w354,w308,w0,w8,w3,w12,w47,w276],[w354,w0,w8,w3,w12,w47,w276],[w308,w0,w8,w3,w12,w355,w47,w276],[w356,w308,w0,w8,w3,w12,w47,w276],[w308,w0,w8,w357,w3,w12,w47,w276],[w0,w8,w357,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 145 [1311427105453522948,12876551860360622513,16075053539958789651,8506726982096205408,3615816702509101829,7360080994924372580,4263549005093079835,5918538475986365542,8902414904519807030,6618531528059755855,73188630535904246,7076041662210793734,12876551860360622521,6478499]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w308,w0,w44,w8,w3,w12,w47,w276],[w308,w0,w8,w3,w12,w45,w47,w276],[w308,w0,w3,w12,w45,w47,w276],[w46,w308,w0,w8,w3,w12,w47,w276],[w46,w308,w0,w3,w12,w47,w276],[w308,w294,w0,w8,w3,w12,w47,w276],[w310,w0,w44,w8,w3,w12,w47,w276],[w310,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 118 [13620303350930822731,12321961469336259515,17504318242775808688,12696499166140929549,14482403413772794808,3689772662742936509,7143517282087189949,10812575201971451581,18064789472332546271,2377922740785340616,12803928017923510852,18148335203606770355,16114492964740235821,2850]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w294,w0,w44,w8,w3,w10,w47,w276],[w0,w44,w8,w3,w10,w45,w47,w276],[w0,w44,w8,w3,w394,w47,w276],[w0,w8,w3,w358,w12,w47,w276],[w0,w8,w3,w207,w12,w47,w276],[w46,w294,w0,w8,w3,w10,w47,w276],[w46,w0,w8,w3,w394,w47,w276],[w294,w289,w8,w3,w10,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 148 [17545769060320165730,6918761441050605016,7418042070818239307,17945349334486932134,12806549659724205272,3110644954964926641,12978894515496528443,13979455831502111300,2002958707238118444,6264982829793217307,12876550216167930683,3186293160116276419,14348357902162402895,14754693203127631884,18061171924749044412,25875496790]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w294,w0,w312,w8,w3,w12,w47,w276],[w0,w312,w8,w3,w12,w47,w276],[w0,w8,w3,w394,w359,w12,w47,w276],[w0,w8,w3,w359,w12,w47,w276],[w395,w0,w8,w3,w394,w12,w47,w276],[w0,w44,w8,w396,w3,w12,w47,w276],[w0,w8,w396,w3,w12,w45,w47,w276],[w46,w0,w8,w396,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 122 [6125531338425896432,12731871520344917024,6980513398890083249,18428707643643127030,766006005050860333,8008208729550137931,84460131154339372,4259010017177481658,3312453462146100011,16098315538912194707,6682299142340328544,3439481193060651215,17424351654369997832,514860]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w294,w0,w8,w396,w3,w12,w47,w276],[w0,w8,w362,w3,w12,w47,w276],[w397,w0,w8,w3,w12,w47,w276],[w0,w8,w3,w364,w12,w47,w276],[w0,w44,w8,w398,w3,w12,w47,w276],[w13,w294,w0,w44,w8,w3,w47,w276],[w13,w0,w44,w8,w3,w45,w47,w276],[w46,w13,w294,w0,w8,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 113 [289388073148482624,9009814072017152,4259010017177481658,12911246916749830955,144154844649768493,12876551860360622512,16158985859576696835,12732155607736395362,3313140463782048176,4391674550458441667,975]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w294,w399,w0,w8,w3,w12,w47,w276],[w13,w294,w289,w8,w3,w12,w47,w276],[w400,w0,w44,w8,w3,w12,w47,w276],[w16,w44,w8,w392,w3,w12,w47,w276],[w294,w16,w0,w44,w8,w3,w47,w276],[w16,w0,w44,w8,w3,w45,w47,w276],[w46,w294,w16,w0,w8,w3,w47,w276],[w294,w401,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 17 [3396858761204416660,16793898772]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w0,w44,w8,w387,w3,w12,w47,w276],[w0,w44,w387,w3,w12,w47,w276],[w294,w0,w8,w387,w3,w12,w47,w276],[w294,w0,w387,w3,w12,w47,w276],[w294,w402,w0,w3,w12,w47,w276],[w0,w8,w3,w403,w12,w47,w276],[w0,w44,w8,w389,w3,w12,w47,w276],[w0,w44,w389,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 113 [1829363831083243083,14267760896199433889,12976353313477800290,7120729852191597360,466862884428923926,3594501681496211520,12876831132019176277,45426084626547634,18206479622112019142,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w294,w0,w8,w389,w3,w12,w47,w276],[w294,w0,w389,w3,w12,w47,w276],[w294,w20,w0,w3,w12,w47,w276],[w0,w8,w313,w3,w12,w47,w276],[w22,w0,w44,w8,w3,w12,w47,w276],[w294,w22,w0,w8,w3,w12,w47,w276],[w0,w8,w178,w3,w12,w45,w47,w276],[w294,w0,w8,w178,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 112 [6917636336430156976,11640774132933263696,3320593362378452938,14610207173041481642,795760078243113098,4818730909134699291,3511783381814248880,4517613080957502175,17397651092455818000,31796448473137]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w11,w365,w0,w8,w12,w47,w276],[w365,w0,w8,w6,w12,w47,w276],[w314,w0,w8,w12,w47,w276],[w404,w0,w8,w3,w12,w47,w276],[w294,w0,w8,w3,w405,w12,w47,w276],[w0,w8,w3,w405,w12,w47,w276],[w406,w0,w8,w3,w12,w47,w276],[w0,w44,w3,w6,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 205 [11605778580790972962,10453452878739740810,2383248843679431337,9293319611826995442,217020518480578575,2194170971049493251,8608777209978826232,3612188442290963167,4259010014936633891,1358814548269411115,1234304126557474485,800263737663759137,11795686858886787258,16222284802064322426,1004549793942549026,16229613146834934615,1454400006813442241,69651613727068476]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w44,w8,w34,w6,w12,w47,w276],[w0,w8,w256,w6,w12,w47,w276],[w0,w8,w3,w407,w45,w47,w276],[w206,w8,w3,w6,w12,w47,w276],[w0,w8,w53,w6,w12,w47,w276],[w0,w8,w3,w408,w12,w47,w276],[w294,w0,w315,w8,w6,w12,w47,w276],[w0,w315,w8,w6,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 149 [17447527700343360530,1239484588470121088,4353498054759494505,270497458491023375,13380730278633032449,4467587835138605300,6035704363054407970,326638249644553397,1302123107043053828,12731871529507533761,69651603601404849,16111102180119963939,142980930]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w294,w0,w8,w34,w6,w12,w47,w276],[w294,w0,w8,w3,w407,w47,w276],[w0,w8,w34,w270,w6,w12,w47,w276],[w25,w0,w8,w34,w6,w12,w47,w276],[w366,w0,w8,w34,w12,w47,w276],[w0,w8,w3,w407,w270,w12,w47,w276],[w367,w8,w3,w12,w45,w47,w276],[w294,w367,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 125 [1599792399982338849,15426542832145477811,13092580016198193762,6571634962419092987,11755103310225900303,1166496327247489162,11606624011770613521,18108828379766306730,1967844354663349172,14937586407539016496,4818704958676211636,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w368,w8,w3,w12,w45,w47,w276],[w294,w368,w8,w3,w12,w47,w276],[w11,w0,w8,w369,w12,w47,w276],[w294,w404,w0,w8,w3,w12,w47,w276],[w0,w409,w44,w8,w3,w12,w47,w276],[w0,w409,w8,w3,w12,w45,w47,w276],[w46,w0,w409,w8,w3,w12,w47,w276],[w294,w0,w409,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 125 [1923541992889692619,11606623988147932945,6700898262334551978,4653563177788108959,16569278564326708687,14923118949654196383,9291271565133652245,17806847964988110622,13069499183035233325,13650655683292082954,15496312038560383749,6143155406216523999,179308848]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w11,w294,w0,w8,w3,w65,w47,w276],[w11,w0,w8,w42,w3,w45,w47,w276],[w11,w294,w0,w8,w42,w3,w47,w276],[w37,w11,w0,w8,w42,w12,w47,w276],[w0,w8,w42,w378,w3,w12,w47,w276],[w0,w8,w42,w3,w45,w47,w276],[w294,w0,w8,w42,w3,w47,w276],[w11,w0,w8,w3,w408,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 90 [2684975353569343010,15357878846008602098,1600653987391939170,1154099369232960682,11584039325142283798,891723419489051178,7017039392855427873,1310390121565400490]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w11,w0,w44,w8,w34,w12,w47,w276],[w37,w11,w0,w44,w8,w12,w47,w276],[w11,w406,w0,w8,w3,w12,w47,w276],[w11,w294,w0,w8,w377,w12,w47,w276],[w11,w294,w0,w315,w8,w12,w47,w276],[w11,w294,w0,w8,w34,w12,w47,w276],[w37,w11,w294,w0,w8,w12,w47,w276],[w11,w219,w0,w8,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 60 [1228439339484127548,4166099937917341175,1302126410179121702,1234669035332981297,2398856320843810]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w294,w0,w8,w392,w3,w12,w47,w276],[w0,w44,w8,w410,w3,w12,w47,w276],[w370,w0,w44,w8,w3,w83,w12,w276],[w322,w370,w0,w44,w8,w3,w12,w276],[w0,w44,w8,w3,w371,w83,w12,w276],[w322,w0,w44,w8,w3,w371,w12,w276],[w0,w411,w44,w8,w3,w12,w47,w276],[w412,w294,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 54 [1635401412026582704,17431842847764194994,17701975211337516333,6947651707898041645,681607491167525]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w37,w412,w0,w8,w12,w47,w276],[w0,w289,w44,w8,w3,w12,w47,w276],[w0,w315,w44,w8,w3,w12,w47,w276],[w294,w0,w289,w44,w8,w3,w47,w276],[w294,w372,w0,w44,w8,w3,w47,w276],[w294,w0,w44,w8,w3,w377,w47,w276],[w294,w0,w315,w44,w8,w3,w47,w276],[w290,w0,w8,w3,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 81 [180744534032978605,5971509585105160864,8359616451749946658,13970480694068186934,16256635850016584162,2197351160149404657,11177505335071734683,140402071698427]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w0,w44,w8,w3,w23,w12,w47,w276],[w0,w44,w8,w3,w270,w12,w47,w276],[w0,w44,w3,w270,w12,w47,w276],[w0,w44,w8,w378,w3,w12,w47,w276],[w0,w44,w378,w3,w12,w47,w276],[w413,w289,w8,w3,w12,w47,w276],[w294,w0,w414,w8,w3,w12,w47,w276],[w85,w294,w0,w289,w8,w3,w12,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 93 [5971593595201787395,7071713545911779524,16098786555547379244,1606483311302452562,2207073206265066410,17958118853630203547,4118029119162784240,13897740965436482194,7404205]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w294,w0,w289,w8,w3,w12,w276,w331],[w294,w0,w289,w8,w3,w12,w47,w276],[w294,w0,w8,w415,w3,w12,w47,w276],[w294,w372,w0,w8,w3,w83,w12,w276],[w322,w294,w372,w0,w8,w3,w12,w276],[w294,w0,w373,w8,w3,w12,w47,w276],[w294,w373,w8,w3,w12,w47,w276],[w294,w375,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 81 [683271769864244013,9803767566422938404,10838122225552515051,3391044494831950080,7387721079046693529,3221832971012711980,7387738671232737843,1658496556]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w294,w0,w8,w3,w270,w12,w47,w276],[w294,w0,w3,w270,w12,w47,w276],[w416,w0,w8,w377,w12,w47,w276],[w294,w0,w8,w3,w377,w83,w12,w276],[w322,w294,w0,w8,w3,w377,w12,w276],[w294,w0,w8,w378,w3,w12,w47,w276],[w294,w0,w378,w3,w12,w47,w276],[w417,w0,w315,w8,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 97 [7358883525320319659,12255356054504871202,16612927362188075023,16135181037299476883,4064178618395130240,3589000982268015393,887743710714074419,10159085979698929313,6793202343161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w294,w0,w8,w418,w3,w12,w47,w276],[w85,w294,w0,w315,w8,w3,w12,w276],[w294,w0,w315,w8,w3,w12,w276,w331],[w294,w0,w315,w8,w3,w12,w47,w276],[w37,w0,w315,w8,w12,w47,w276],[w294,w0,w8,w3,w23,w12,w47,w276],[w25,w294,w0,w3,w12,w47,w276],[w294,w0,w419,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 76 [13478671276559041680,2561001034143973290,11709977309583569561,15068177298078501002,12254613445220310554,8836433971544208231,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w316,w0,w8,w3,w12,w47,w276],[w25,w0,w8,w3,w270,w12,w47,w276],[w25,w379,w8,w34,w3,w12,w47,w276],[w25,w0,w8,w34,w3,w12,w47,w381],[w317,w8,w3,w12,w47,w276],[w420,w0,w8,w3,w12,w47,w276],[w416,w0,w8,w378,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 195) (nx := stop_x_6) (decHints stop_P 126 [4941086645485183492,12876551860360622518,15361210825546326163,16094495260083456907,17310341709783628672,6914483373232587021,9220326378923032590,9597416628254346740,17842709635778087041,8871653555902547501,12994365160209785415,266471812818317489,3558652933237935134,11464471064874906027,43554]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24))) ++ (((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)) ++ ((stop_d_7_29 ++ stop_d_7_30) ++ (stop_d_7_31 ++ (stop_d_7_32 ++ stop_d_7_33))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append (LevelN_append stop_l_7_29 stop_l_7_30) (LevelN_append stop_l_7_31 (LevelN_append stop_l_7_32 stop_l_7_33))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 271 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w319,w0,w8,w3,w12,w47,w276],[w4,w8,w39,w3,w12,w47,w276],[w4,w0,w8,w3,w12,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 209 [3616695501185881572,1953200003338224174,1972770922064470198,1005065963882542006,3531946148837473113,17393307897694196017,16099211264591481101,7426266705790657168,2958291255160170255,208295813422777415,11389622204698391268,10439185692209050080,217017735453898502,2195101157771379459,16680058745791766395,1923338079832706545,1756246561982075307,1220790847345776593,1233056176039596303,1087354401169933316,12181664879325938439,8628702757676087207,1807]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w294,w4,w0,w8,w3,w12,w47,w276],[w249,w8,w39,w3,w12,w47,w276],[w29,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 134 [3465255205914548351,13785506329083187459,13913331296346642711,1211698229741162945,12254700245226474945,4579598643717803511,18305409816899902978,8207724454974715660,4630883428337154846,16198966684096455684,10661216268579706099,12875557103128775563,10055293291748851207,3094728839255658719,4581284044633504635,2233]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w16,w8,w39,w3,w12,w47,w276],[w30,w8,w39,w3,w12,w47,w276],[w33,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 161 [229125322050639072,6905703089635083358,1143947819494344447,2196382826495867057,9170475514035117707,135962189168127561,13311531520633586991,16793358483712622840,10017549630083031163,8863260948636340447,3472328298020188315,10055404431493509168,8909236925022380255,10439274600991787899,4917373744442116287,17362589591198260740,9079793075055054716,1006748098956582405,8871681278997334810,139]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w44,w8,w39,w3,w12,w47,w276],[w0,w8,w39,w3,w12,w45,w47,w276],[w46,w0,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 232 [17370782958520370196,9156121848348172052,8174547830714688762,8940044843010302705,17777598129367998225,14685048304705033843,11213291939428064373,12811432581018263775,5696909311982113052,13455837252857103484,12785575116964723738,14247128360676555450,4990076656303535447,16104288344140214512,17370138566437885856,17359055576121872144,14391191824678067985,1495467346603221751,1197088822559772672,1264228467243749683,8867907564836295159,14942862135620473211,14409198706170206151,1005082647588719435,8212067196893771658,9487036939419]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w294,w0,w8,w39,w3,w12,w47,w276],[w0,w8,w172,w3,w12,w47,w276],[w385,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 207 [8970120320769906676,229758691484652617,17451303231404457745,501094801213061922,17852686814244304447,4582857895692966413,17750171527199258616,12808744486170258193,18248323996687850958,16303595946590150611,1315686757592867329,14407419231016727266,2473569241012746575,2355957794427641330,16301661424820924955,2875581742093039033,12870199378469659138,1953192294583677473,2441016018238907314,8035819486133739550,6601751384597169139,139096369483999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w8,w320,w39,w3,w12,w47,w276],[w0,w8,w320,w3,w12,w47,w276],[w170,w0,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 240 [5621622860343703024,17293940497112236879,12943132045412892454,2196502674415227384,10016069300500546784,11457165906590539999,7712053415902689459,43978285884918208,6947654204928688284,483767825081891313,13310007127301420998,8919957390642609000,4176525713079495456,12734949252580907803,13126807700173626208,481990741967746994,1006101103037672198,10045199488273573562,13970245980414255327,12961531284693455943,8868142609479727288,5412772340005335070,5622675828802830336,11172763132546309083,10050762832418441136,123]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w8,w388,w3,w12,w47,w276],[w5,w249,w8,w3,w12,w47,w276],[w5,w33,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 216 [7029164680641826788,7419271475020308016,12969029905307120630,13122192183079937020,7114349560636771168,14889146022553713707,5507797750662172148,12967706881625946310,1463615594257424607,281611946180671,72340200454361347,218672551613698305,8120235813213766403,8870699222742039326,4920732653844296167,333003158010019392,10017206444131095711,10876249242846562480,14179786513308421260,3679374585011834367,1005643034513310512,14972434324648594507,5502006731783851976,264548575]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w5,w0,w44,w8,w3,w12,w47,w276],[w5,w0,w8,w3,w12,w45,w47,w276],[w46,w5,w0,w8,w3,w12,w47,w276],[w5,w294,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 286 [6205515081913035537,7754525366707600485,12760581280840815771,8183323303874064614,16073782613082567025,8992300301188298672,13066573969506413515,4990076677495781580,14694257663997152459,8006481706506563855,289579789591428280,11007233010699382668,18320377803913048204,14470004889611716579,91848026482526415,77459499299963535,17803153700127709807,12465894611803181539,2195721778157931281,5409127380495891531,8614414192242428942,1226672708764603644,13145841652518736889,10326130580964622798,3678518148832988931,11745326390680088848,1486075252673858095,4576211512237539724,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w250,w0,w8,w3,w12,w47,w276],[w0,w391,w8,w3,w12,w47,w276],[w249,w0,w8,w3,w12,w421,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 200 [3009005244707381282,12842895810951688731,135672167197190946,12753307812144341662,12745163915763064525,2462583954252608254,2459002793327993888,6044468546113513952,2355578462906544674,12838394410615644683,17390915089739168546,2464280991975436742,8957905241347665443,17861293716460123575,554066383127769168,1224983513872203931,12752803995397919764,13239227966788786893,129479415]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w249,w0,w344,w8,w3,w12,w47,w276],[w0,w344,w8,w3,w12,w47,w276],[w249,w0,w8,w3,w12,w45,w47,w276],[w294,w249,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 279 [17645121297547673344,322860252400836688,1098319831259749892,17849941461613468891,20767264946061490,16174389044494468252,10416984886421227970,10633566160115790864,6968769987695608323,12877527515286189595,1590141139725910967,10416961249993496087,7357771243855057040,17827418108816703711,1259907405017656333,1086791468310272689,1085665609942636997,1923107720733176082,11606623984926658334,18220678769406578602,17848598337829941168,17582132518588468237,14829703697406296400,1958883274410621711,1591209306832837951,10489197722108604700,8836445158826643217,442591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w8,w50,w3,w12,w47,w276],[w0,w50,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 146 [2176050739317845476,12640185437394284322,2128779726298160631,2183551052968516381,17573572558420386440,16093298667789868954,6560437454210922465,13029675493356150027,3617008641903836034,9356158816428432669,15120766339465629005,2536263547611112577,9869515086395728351,3640268423492754205,6565435933203771954,9821591582430781275,142738267889499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w14,w0,w8,w3,w12,w47,w276],[w14,w0,w3,w12,w47,w276],[w0,w8,w3,w60,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 206 [2454797346150814788,1275044389702422801,12766319220096020747,4768822993594104594,1230082014018397220,1231471829413076335,2531911469295931671,2195716884285039395,13897958334551499256,17375224106139468936,17397811213969198877,2531913475349971233,8614275532149957411,9809387680575373535,5227568601033870839,2184865024242369054,3643341424241105883,6595492183060656690,150723579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w144,w0,w8,w3,w12,w47,w276],[w144,w0,w8,w3,w47,w276],[w29,w0,w44,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 250 [7201782672600950244,7125290761116645007,826962535343306399,9418763556280710667,16439337400865342523,7843853059995349805,9681432330255691439,2531922542259113357,13144306121372279587,14448891731627188069,17760496778426018006,12618516548187736169,11478588252126704095,9860869207102961078,2730347141125529412,10199954715755987507,15537237858239849256,16098997743123982840,1255139471110569457,12760587481351124657,14749120233669879478,13383514771893372603,17316263286663666134,14044107440936140811,13095264171836253366,7790093286300945333,18356918217382174572,59070475277]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w29,w0,w8,w3,w12,w45,w47,w276],[w46,w29,w0,w8,w3,w12,w47,w276],[w294,w29,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 249 [13598248930213219275,6150998701297725212,2692223262975290571,15906364251513342757,1224060726437261543,2662206964082979087,13764131634492984267,7803385971500705473,13093572451833461534,2405756934505327755,5410143872866367170,7740636948456719394,13532028400464770226,7818354211691584364,5425580175357245727,1492011860729984177,13740320058940449969,5425671911008335037,11212638482982631199,7825275686089964383,17449527769138519822,10849055367191154733,2243692888636523554,17951220252276405942,11002045528771500177,2159077264188944153,11091217514825902991,3356377840124235021,1004407636931036703,25565388605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w15,w8,w3,w12,w47,w276],[w308,w0,w8,w3,w12,w47,w276],[w0,w44,w8,w3,w10,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 275 [3738005287739654209,4693560259244994608,8083381962876723265,1418945116102136241,1225281534052970795,3472328296233833151,1006468648728917808,15050781979195793245,4837394053676942196,206950048563404867,16153845627226472283,1998203551490972603,8875421629686954875,229683787157472059,17302319607897588483,573575595111215149,15345940657335941775,217020518514539855,15050901910641834931,13526488156403645367,5239604875833970168,1311432309654073408,17777606586081390955,13500485169148027181,206909059548263160,6982464534251076607,14683624113077555935,13382089800879093195,11316976015270917823,707311075854045407]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w0,w8,w3,w10,w12,w45,w47,w276],[w46,w0,w8,w3,w10,w12,w47,w276],[w294,w0,w8,w3,w10,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 239 [12755324505678392267,18406119210471861242,2534608209315810427,11614216961704418499,14900916565684432976,2376421518920562654,13452550127532814863,13095559226585115844,14696775568226814904,12856594154947349700,21133373742002996,12379464286672306177,13527630599289556155,8902715702087187656,5430199080497266251,1030142034671616127,15801806547267928012,13382926494627837915,14755112690321061044,1359890072479796732,7076046429764517902,11462469195120851961,6583061349238055647,1807044625147558075,7610181288815229583,12808739941272754517,1006850343761140894,15051009124060946397,13]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w0,w8,w3,w394,w12,w47,w276],[w0,w8,w396,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 184 [225253649774674691,229686892466208816,2512764697810493206,14757329705576953363,6980433637153335487,4836939806590504444,13563782407324464,17729371774129332064,16085557928581074445,1006056966958791776,14730366600613947133,10087234090828691638,13780466083274434788,17883719117203024889,3238597330295831426,5764750656848191520,795729806434087392,265759668561445296,13478854710137961374,3439392157501027023,36857695100961528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w422,w8,w3,w12,w47,w276],[w0,w8,w3,w90,w12,w47,w276],[w13,w0,w44,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 180 [613536092906532,49569321954770949,12694242930601340939,3318580758584573443,1005675866233893351,8277861436993101646,2512812879806473956,3255370518867476746,9083188568669425142,4962406038466126047,4251873084517128964,7557285793978057392,3270693313604095478,13164823121089913055,318419332678828358,6153806813979209985,13166794386094541766,3685268109195755593,1120188724474921970,18176313954231947513,16126842695416004109,3040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w13,w0,w8,w3,w12,w45,w47,w276],[w46,w13,w0,w8,w3,w12,w47,w276],[w13,w294,w0,w8,w3,w12,w47,w276],[w16,w0,w44,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 273 [13455825274997427147,311879792343635292,1224062964267401277,17311919091357978571,15326632593744346423,10445452641314779619,16131346276522645691,4949457091019677408,2788805985748139332,15833728096463434571,15617282005040952755,13533180351174643955,6128918695319114932,13021911258230151997,1026214831852741817,16070132231463563487,14479522528098520866,16941447695604226329,10376297037378130137,13167468830933073220,10993560535575147963,17356659490922708766,3390634310343003634,3296392395567033195,6227188657362243859,11343331319768464485,17313723739008861339,5702456852716874693,2279376370001492894,17356843237727190922,8002324726821096950]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w16,w0,w8,w3,w12,w45,w47,w276],[w46,w16,w0,w8,w3,w12,w47,w276],[w294,w16,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 207 [18211626177879190443,2676074029796513264,12830733887129533107,13455835109192831226,15640559416019798716,1584055298919965478,11670753783580421467,5413919323898973688,12682256681561829683,2797636191392289860,13173281483591956178,15481721449531053563,5409789945662716038,11230701879523896651,7867309118807547723,16122620519326400365,3665705329114639600,17452339945720005158,11671284435386067940,6240045420003297823,10437616513754917781,7925199403960143983,1584687488214888799]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w0,w8,w387,w3,w12,w47,w276],[w402,w0,w8,w3,w12,w47,w276],[w30,w0,w44,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 212 [3312171985356783588,1084515607182605443,1007187564603319804,2513892204283486207,17361642079864344479,803313854019919808,17418813998868329055,18378612560562699171,2160619093378088747,14573503421778721792,17464719644487885815,16434836411078795200,1230907742937616919,12761812321665397148,16434835960689142547,16263393213433319487,2157759752895438389,2194677092748431136,11270755134083236319,3312171985940841572,13571152616012998275,14268700398293113948,11197449967967946313,8048748741159572891,503090707903632795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w294,w30,w0,w8,w3,w12,w47,w276],[w0,w423,w8,w3,w12,w47,w276],[w424,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 245 [7224917322792461385,7304894693576870336,10605406567622179630,13055543012587311311,7205136039196869070,1655968237501371737,377740518526029828,1309991897196332805,1951488089953272083,1346922710731264177,639881751510102315,9104502095432058117,2163014113536487911,12777930768181859218,12807587222596923837,10644735730674283449,651139927089481984,13311993869866371337,361706064233217464,18125822460988819721,10222555]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w8,w209,w3,w12,w47,w276],[w0,w8,w61,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 127 [2458998537051054560,2171065092372834784,10211267556470497827,12833890175486845470,3108242659877194528,16510798208555951026,4483584462904639111,12970893868277806053,5921725783418583485,12970893712537047121,4295057297228439024,6477086226732755963,43905543634148222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w17,w8,w3,w12,w47,w276],[w0,w8,w389,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 159 [1230064421830721508,12757308722306682901,3536364930971286289,6477039516998783713,57140294292989822,11243733312833848523,12961582982938430640,14466634933959920314,10055331736065140984,14195873035642194799,14125806328819134991,13308624460558994520,16085727690047404208,4322377365468656897,770303598682376880,16108122836668477355,13819523917972817665,18185568261065678328]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w20,w0,w8,w3,w12,w47,w276],[w22,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 183 [1305485413050224705,1951203320786977043,1274994854770445073,12948150955809640763,702733331989594131,4785094741657351,12703253638192952033,134954814366222084,8903649410265325176,2459002949592805863,5629818539735982628,2355578462909242915,12838394410615644683,153687674583005986,16099361739307606686,16299901572016878658,569738731739542965]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w33,w0,w44,w8,w3,w12,w47,w276],[w294,w33,w0,w8,w3,w12,w47,w276],[w0,w8,w178,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 248 [7007953277404844117,7401122168437551839,7765830611450938079,4967547631296951965,3676443324963973487,6220977102715250016,28986860274251350,5044038454623900742,13185183346997790036,1612362196052219225,13084156345536561887,6124268829287760334,10512925151498441887,2306654577661246293,16151034180865491714,17394078175334363425,2157716931320344881,2744528129762000,12731676902945398277,4252154696983124736,17518723283141394946,16127423190348535565,3602037337478790145,214504103710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w11,w0,w40,w8,w12,w47,w276],[w0,w425,w8,w3,w12,w47,w276],[w0,w40,w8,w3,w12,w63,w47,w276],[w365,w0,w40,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 183 [15996803340061160674,16239460474510254370,18095215650616099577,15056074718869987265,16293462856054221871,2428263931486313985,12838394410616009227,11396887868738779938,144159065971145820,8281465689292804670,6783513000457437810,15987125417468361386,10241170155717655839,2251274115370262024,2301900297183550941,16078433411412451839,17090828407415121730,9847720992181420674]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w365,w0,w8,w3,w12,w47,w276],[w0,w40,w8,w6,w12,w47,w276],[w0,w40,w8,w3,w12,w45,w47,w276],[w294,w0,w40,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 281 [1249285800681660489,13749980950286645538,1287813446889422544,9165613623370422,10412582986356162706,1676147346379766048,2157766413104782033,17090829161114796385,9362657147121140354,2914143354521945773,3472328296225575424,10677457670730952752,1302123601179255058,8079310275042484754,2267413443037755422,264324568119636352,12473512264951992579,1229235039671829215,3651604365898879503,12528204725128663346,17437691337676676573,3310990404750376479,1311428946699350452,2297395598243779057,16255253431090934271,15126203295713023985,8836373429122882576,856543]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w44,w8,w3,w6,w12,w47,w276],[w0,w8,w3,w6,w12,w45,w47,w276],[w46,w0,w8,w3,w6,w12,w47,w276],[w294,w0,w8,w3,w6,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 289 [1301841449803514625,1809676152614293779,12784330762323171095,17370400328839543830,6655401492774384685,9084287782837001148,14676047748900396535,12997295180741804971,13912684933795494938,12335975461811923635,13067956371338807987,12908762747423148730,18064518563728583738,139645734446279440,6860662294795219911,2679061309176156035,3310727587114857232,8150021386362204469,14931105191166025007,1233505900418793757,12952655723234006193,1102145088931582916,4336969743844230320,3310802331912868523,1250121876711286373,9466344281057226783,13924032013554750441,11057794973457907955,13965303271754378742,16082950174805970609,881667700814881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w8,w34,w6,w12,w47,w276],[w0,w8,w3,w407,w12,w47,w276],[w367,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 221 [217020643051319299,17928568445729964803,14109569683625714989,17923019591596191219,16401251710311302925,3827558478494456609,13093408736452095854,6595522701328896757,3778019062751935791,5971515824436950064,5971558024152367612,17738884433372472257,3689063889929998080,6968769987711217970,68317244340549147,7359409261998110267,8038710293199724022,16097872635482066831,217067797480535585,3310428506814612227,5544337350260027861,12899157069189547953,13526880199450435067,2440805552000814327,32247774137]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w368,w8,w3,w12,w47,w276],[w0,w8,w3,w369,w12,w47,w276],[w7,w11,w0,w8,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 197 [2257111636283248612,16073521991605314271,17832884394312743457,11459965750215426589,13529409180416482800,234999802150724063,7124467231070815043,3526623489919349265,16077043486814574097,6994616003471752737,2158925585592558047,2440734813910141699,16096918545839645373,7138036097979150113,17446371024751256335,1157452879242522903,3017717611919122977,8250861152973819936,216455917137360679,16103149345691599619,3593629639288713521,142051202529410]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w7,w0,w8,w3,w12,w45,w47,w276],[w7,w294,w0,w8,w3,w12,w47,w276],[w0,w409,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 243 [3313718165340400401,1086228518442963445,17010515243677527539,17442178646290665964,16261109640777018144,12254631252202696945,9940305877039299450,11830378302635446136,445285793434302737,1232891258965430545,15914613930972015595,16650127995340533763,17406942080029728641,2159381751589310768,2449995594073252435,3458838044530979296,2744528129761856,121609287521468421,2440990237577621563,17681940579521618655,13238484329149720109,10016570728872280711,8901567754075467999,2387639082387579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w416,w0,w8,w3,w12,w47,w276],[w11,w0,w8,w3,w12,w65,w47,w276],[w11,w0,w8,w42,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 192 [4751900422222643682,2355578462919520994,12876393532471583243,2171263040369077026,13093759347700148704,7382277159242557541,6783742660428334683,3593691233025835532,2467418614504731176,2527389529301329935,868106421015809054,6704837097428028552,2288387298741260125,16307748016064833675,17735985664319430850,17447810357455389337,2173377007351362176,15058241798057648863,18234896074033978639,16077335135157755825,33595495938658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w8,w42,w3,w12,w47,w276],[w11,w0,w44,w8,w3,w12,w47,w276],[w11,w0,w8,w3,w12,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 262 [2307086558039552107,1013035038452769280,1208009433504836360,14280334727305409078,7930804819582645772,874413224473337336,13122112287348237155,17561816849027305312,874326710251397917,11486474994055063074,17908670332611393129,7124531374352895968,5971525040920556531,16557409698472597172,11357405070220271088,2382740795456422299,2026370307967768561,3310445622500989727,16102535933855981558,13598706237683055409,7124506940843039418,2545414235315105992,17359076797172466469,1085633660409632525,1923321830163816689,2369110553450824107,5039740270580740620,15408045081684152076,12825160756846645493,635999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w46,w11,w0,w8,w3,w12,w47,w276],[w11,w294,w0,w8,w3,w12,w47,w276],[w11,w0,w8,w34,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 193 [313648024595953,6850574349496292145,2094122085622599956,17634039990148121073,869498969396303405,13670627319489170517,2165156187267076585,4121446997429492599,17731122087112093177,3311999700111291949,16365501473406053334,3459850887375940587,16083254163221536524,1107144235382088562,1809074593338470909,8277412902768544793,3593687739589139957,11395600353457290798,3326436219811799592,8277347889939608097,6583738334709933492,9115503029944005087]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w37,w11,w0,w8,w12,w47,w276],[w0,w44,w8,w392,w3,w12,w47,w276],[w0,w8,w392,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 225 [3688785645799661363,13993581381802992161,6193961498170053200,6856272495006055346,217017413252875142,3310357658910786307,2159681999187458903,13925657519260294964,9843475204731262448,1261361799816934751,3665661755192837809,17366279304837666402,12773367365957154605,13166399813014269463,14683214587845073910,11357405068603979211,1176598351311921051,288234781413067744,1663824369473274142,4655598511420060027,792645636321304640,12694242930601340939,13310236149500583427,539178011542546360]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w370,w0,w44,w8,w3,w12,w47,w276],[w0,w44,w8,w3,w371,w12,w47,w276],[w412,w0,w44,w8,w3,w12,w47,w276],[w412,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 235 [6152452217623374609,13166794386094541766,1614178395861238089,2157630429072134929,8751302292392624484,1289913191755099639,17397811703742294878,2167292316357850141,11221945924867937894,3312251784262294891,7740522266166782919,1034838106154721585,13391974367563891167,2168116125714788377,1819981014699504351,8665452787503206680,2468572938316815863,16209055615091352114,1955137423263539634,16157546236745069083,1207282588547292705,3325934812264297183,8665452741552730847,2122368439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w294,w0,w44,w8,w3,w12,w47,w276],[w294,w0,w44,w8,w3,w47,w276],[w0,w44,w8,w3,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 156 [7401192470493015542,11343377539780412127,1609299744950000054,16938532872169558353,7302042629093200081,6221256028076498789,5852478251027265127,3311913938216882353,2260278929932871256,18115578751977727990,8602051081206755711,17759786463691014070,9186201669171913757,18157276877736504307,14951412564265197979,11177496555120045590,575086877722016763]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w0,w44,w8,w34,w3,w12,w47,w276],[w37,w0,w44,w8,w3,w12,w47,w276],[w390,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 227 [6153724104759706371,3900722090624819733,9697085757115737651,7017057017597013489,6153418981693670111,11198718052925226070,7328515458617795925,7409580230762578399,3908578457654048363,7747000222449275410,7765830611451072790,3901619554592863901,17878839100050449971,7358407295474828901,16093144756698658133,288241097495310145,1946680960472985090,193719662411448496,391250969750646827,10055371516371049278,9104555080102419419,170956266638299]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w0,w8,w256,w3,w12,w47,w276],[w0,w206,w8,w3,w12,w47,w276],[w206,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 214 [3017480075217084896,2329169277801996066,2201615585030300962,12829385012723995618,4261164095798123296,4505821887077426466,25016264380387808,11168934772689862736,1130302248824832,1946686436556287490,193719662411448496,8174404207491919915,13248321653325895601,373238632346533304,16068978752003037957,18092955407299383890,1130644329665464753,575295250612348315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w66,w8,w3,w12,w47,w276],[w0,w8,w67,w12,w47,w276],[w0,w8,w53,w3,w12,w47,w276],[w0,w8,w53,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 209 [1663258809051656164,9058961643214600983,3593363648203709435,11177847900947435825,9204161059307280867,2314900941161243104,3310957243849154050,9327360897328484917,802118137042690689,2500108175456018610,2482084080793035323,16752924567590284722,12704744709313458195,1392420567554459405,5945309059695842578,8682474061205500498,150723579]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w46,w294,w0,w8,w3,w47,w276],[w413,w294,w0,w8,w3,w12,w47,w276],[w294,w0,w289,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 151 [3173346785097624593,3214196233543438622,15635248418402704172,11201005463365648319,11201005463365646817,17985413832576463335,16962515726396003117,16111307231653993500,16614686996023581826,12277593717532335604,11065351741283853869,2895234675474649332,13150382867805668063,17755361820064353783,6931848934708187095,3665817775465649430,15982907573539001702,14034640479014731984,9221170808181712882,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w0,w289,w8,w3,w12,w47,w276],[w426,w294,w0,w8,w3,w12,w47,w276],[w294,w372,w0,w8,w3,w12,w47,w276],[w416,w294,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 244 [337217767575450848,4655598511419819264,1945748600343494720,17428995440655401904,12723477436076853293,13150382947698192872,11004459827478376936,6936352567763400265,14333731617142661017,7353548502261784801,7169976442118855900,7156746810589515535,10844495118961763963,13190823466261628048,17802565741052507036,2158440141532155772,5879806783481044821,1016862121827363093,16854719170416131769,16081277233066598241,11040906503836725906,10837229566040077971,9884828967333434079,7979642826405518838,6976311593931247132,16111078362085969350,8439174223580535186,108691230320262]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w294,w0,w8,w3,w377,w12,w47,w276],[w417,w294,w0,w8,w3,w12,w47,w276],[w294,w0,w315,w8,w3,w12,w47,w276],[w0,w315,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 241 [11037752498420922771,5201079872115413817,13512239209357753195,18037443882861023711,5859507668488131869,7607440878033208031,13963723919233996137,16116463289220583089,2781978683540109393,11069164948997141225,15702675436293402102,7149915990868090000,17777148041798168057,10378935507482338816,3312794597450240921,6618910663022665705,9980222687134931803,1536117997028584953,15918848218405097830,3976103782329879821,2159030524949398239,5899462821491695461,135703933319389734,2464561988614890142,2428015384161103570,3310747924205580859,16117728960790536805,16293616313450738338,7286258729781702130,8695922285485]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w294,w0,w8,w34,w3,w12,w47,w276],[w37,w294,w0,w8,w3,w12,w47,w276],[w0,w8,w3,w23,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 244 [1385194857036066819,9360263581229343266,16075199347202484527,6498120422769256338,10584976943742266870,6757103059995840181,17680096258676357461,2383509663996368157,10583398848633366822,14894975541930039709,5980848238874243521,7305862099827374373,6281951475851982878,6189386219606594902,2306443205936107999,3314933000447209518,16126489182246249183,16107862231972705442,154250658430447969,9042521602785316,49569399182722051,12694244029576032432,6582897190532758274,13295015188811795103,2293710014360053]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w0,w8,w34,w3,w270,w12,w47,w276],[w0,w8,w3,w270,w12,w47,w276],[w25,w0,w8,w34,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 240 [11736136682840261120,17447620254825913896,9393142897116809773,9377553125987000962,2199622463877502258,2306406693617764522,770303554021754027,13452850955855507627,4366290384106499626,12979243481625190204,2487252841299834293,12874430904209122219,4340435260799101738,818277727372776389,13006179677128035163,9286213471683954674,5184707757163787707,10052279842652511112,11736136746091279072,2171625980742082344,7052371625965401427,3425729547467874148,11736132276772150921,2478706210088361512,1092167040680535218,36685644323]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w25,w0,w8,w3,w12,w47,w276],[w0,w28,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 177 [4904702268817805377,5841540429227561698,797331408597102865,1347333936671038225,144132785550594347,12718288974853983008,3310956208475677188,8246736481618878810,1117428470901080706,5052466449741127155,2153598101218137112,1302966436487172638,4256377783924628245,5972108541516518065,7052389041787779297,119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w260,w0,w8,w3,w12,w47,w276],[w0,w204,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 155 [2513890276968432451,17346633331199255269,7052421078856698809,16373851481740014265,13527119619243790479,6024573982020329371,13527119619247987171,2319881720406106591,3315561933784096770,288828564749352961,12689740785978180132,3099233261062195968,6583096203603354544,183347823299655899,9792235172433887264,636729372943966043]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w0,w8,w69,w3,w12,w47,w276],[w0,w70,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 196 [144195453649457161,16287558362261161248,15806328314388425106,2488491810618466184,15804596969430718777,13266437969168522011,9421075081647758835,9404240129094406715,2161093823287756773,72075203672545287,12718288975380480032,1373899294587937286,1274812335841285393,2383006396671242555,8246744382122840338,1665759529950085762,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w0,w8,w378,w3,w12,w47,w276],[w0,w419,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 271) (nx := stop_x_7) (decHints stop_P 149 [17329819494293652707,3310357706423904301,12767444341045256137,3617128384508668411,887435693468283438,1956565529990409713,12732009379947163419,17487933904511941552,16121653235980118809,3025206390448767601,12767444340830215948,1445677544424021499,3535921771151826448,12820922496388832787,3104019297990675217,3312082176836309681,12481477841629077866,6277449245974834551,7933306988461]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))) ++ (((stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14)) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))) ++ ((stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))))) ++ ((((stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27)) ++ (stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30))) ++ ((stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)) ++ (stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36)))) ++ (((stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39)) ++ (stop_d_8_40 ++ (stop_d_8_41 ++ stop_d_8_42))) ++ ((stop_d_8_43 ++ (stop_d_8_44 ++ stop_d_8_45)) ++ ((stop_d_8_46 ++ stop_d_8_47) ++ (stop_d_8_48 ++ stop_d_8_49))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14)) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))) (LevelN_append (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30))) (LevelN_append (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)) (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39)) (LevelN_append stop_l_8_40 (LevelN_append stop_l_8_41 stop_l_8_42))) (LevelN_append (LevelN_append stop_l_8_43 (LevelN_append stop_l_8_44 stop_l_8_45)) (LevelN_append (LevelN_append stop_l_8_46 stop_l_8_47) (LevelN_append stop_l_8_48 stop_l_8_49))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 151 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w4,w0,w8,w3,w12,w47,w276],[w0,w8,w39,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 195 [3766192656781013732,12988861755886425156,4878554100268744880,4916588582174634676,284062338074427471,2157775014314735089,8678963874096604023,8583291964971490807,17867177690146340687,17602186231508080413,4568653263954527236,161927821974331201,4918001437788815108,5698454716974898736,2519677265580331506,4540476196693455407,11242662477640484340,10019103658864664459,4286049160152183263,3472328342709449392,10063044813830238256,17451302398247165835,2520733621375695650,146436575]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w5,w0,w8,w3,w12,w47,w276],[w249,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 185 [3766192658123191012,811127349864322116,4806514272095649972,17502170009251865659,5707457378735481938,16426914284010689780,18006425925698386639,2159510664470716387,14961795994750959575,18027864357104231162,13194967736286955293,454585398983590980,12688600851465850780,4251885196497960145,4540828780552268667,289360691362001985,9579441263338587140,1557993747815409393,1094427692976058491,17758220880714341883,15784970845260053424,14836860461527801340]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w29,w0,w8,w3,w12,w47,w276],[w0,w8,w3,w10,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 222 [4913039855933727812,17673323629408929780,4734009979097596631,12833881542180778164,4268080023920096323,3090635115240906564,17613478084932268595,10518473040916601605,428725023350661928,6847756174570254815,9358299192821882752,4901047308623254000,289360692140770371,3507211139382510596,17757439277231895344,17523360720552180598,217020518535297842,12912670273344320259,3580373846488449457,12694287473438864307,9358351980220513203,13526477021130505138,626424621098868216]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w13,w0,w8,w3,w12,w47,w276],[w16,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 190 [4847011143196537828,4662381486920713540,12982543692681294859,18045645739245403715,10446398106948112184,3511955654694391739,9358404366340468784,14968637080065773811,17946769460401508603,3499564649596799005,4909825464542592803,2356256868074207682,12910450909974213387,3765858249778655299,2536093955456762884,12780999122845365647,3641758029194851765,2157610365682332210,17876465333575572312,2263091753953927073,139992570]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w30,w0,w8,w3,w12,w47,w276],[w0,w8,w3,w12,w31,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 173 [3766235193552860132,12973535395542479940,4270173494613121856,16427915678989827908,11514003060826663665,13295153350686258380,18203366633186827839,11514015079420900809,289361754693956812,4631279337180840964,16275778500328177728,13311991657249703168,3473130456792808888,217020527104536323,793110421367440131,5958327529043069781,13816410032020107307,9]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w32,w0,w8,w3,w12,w47,w276],[w33,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 176 [4943532114929644516,811803817144501300,12987046181942113291,16383609177902426946,12114114008409906769,9104558380793175003,382977474356313051,16112925115903089820,9087683712868157153,13384891656455259204,4880145733134334721,306315419675014128,18087599269262677061,14960427951727772464,18123012098328410300,3472331401493985309,17921450323311800368,17921993333257132061,39345052883867677]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w40,w8,w3,w12,w47,w276],[w0,w8,w3,w6,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 171 [119330274761633858,217020518516130307,17910575850825396483,1957570325816663581,2250429537935559645,17428705974606832319,17374638810372124976,17433981564518215453,15938857222389510881,17437691337488850207,5252285484220931615,15268063783187333939,15779680411890868021,18360896392753508383,16423204952395861980,3581262561129995770,12910469601135997707,18244055830781442866,15924392939917270994,9358430479468789199,231990542402047]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w7,w0,w8,w3,w12,w47,w276],[w11,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 197 [17596462728538698561,1527585812084010781,795785950686994227,3112896714624938161,1383471173059391787,17428671051468054243,1774162166278119197,8183567994814763487,9939604767710453239,2962796512563558559,17441298150086270907,2246688798898602051,206919489640799222,15038094249182436131,3135545595070586357,225182193330913970,3708980387888956163,3311556260367956723,18433094624005513056,2955169712201214204,6717433260846293795,16077390592010418206,381841]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w0,w44,w8,w3,w12,w47,w276],[w0,w8,w3,w12,w45,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 184 [13926466711142514497,17334218563559972633,14683581232117551014,6133825562914571717,206938245993302257,12820612336900386302,15254003907334026689,4548056438633337529,8063401654939392241,576374565660351519,16121696744421101397,17709641502831917529,17711467239270865181,285350282210859293,17406403730663078495,13786738179331354424,1085632557475819206,16131645357076454898,17205416604397950210,3337746839273152753,17433085978835555039,2003629108888669984,13050113065122575643,9073887088779537235,3820]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := [[w46,w0,w8,w3,w12,w47,w276],[w294,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 205 [17606067911066080577,3843001573291692333,10354107549985936095,797331426850723163,1347338609595456341,1463411430232118571,12818868469036939855,12617326661231032189,1552600462778359580,8636530081000003351,9058961633589304283,3311519213574413307,16112773555336437745,17734949030579225122,16644336360264299419,858810851570614127,3102201534875372523,5702955016556129037,4247368849029015285,15861374001985443759,16130472136037633293,6194418092071583473,13893848675441282037,17201818594325966333,16960202968916876737,12812387674738246940,238]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := [[w0,w8,w34,w3,w12,w47,w276],[w0,w8,w3,w12,w35,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 165 [13997365960055587587,3472328296227799081,4034169400725114656,13773110415466638735,2207036646071011314,12840665591168602872,12834028518762062065,3829523388837276547,17551357410774557475,9628970947082051488,6205380749659837173,3595489008931884600,18136051633555972831,2159963889106643229,6765342572598648697,12912017060673060435,3653311223775834288,13504357902493662011,163090911]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := [[w36,w0,w8,w3,w12,w47,w276],[w37,w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 151) (nx := stop_x_8) (decHints stop_P 167 [3311643537222398018,3691279693286560291,1969492647075991986,232870730924274203,217020518516130307,13093580063400735235,3830479837098794893,13294154560422749470,4867144212952980981,18154911611351155427,3509160842746720995,16373736615340913435,3311652673646620831,10511326179233872786,6044913847572063741,17719727175749727715,6223796091148009335,18343688753521328059,119]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5))) ++ ((stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8)) ++ (stop_d_9_9 ++ (stop_d_9_10 ++ stop_d_9_11))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5))) (LevelN_append (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8)) (LevelN_append stop_l_9_9 (LevelN_append stop_l_9_10 stop_l_9_11))))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 24 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w12,w47,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 24) (nx := stop_x_9) (decHints stop_P 54 [17383742761383296815,6887678657645019013,4263549005143414010,18257529067214860879,3115116602399420405,4968402104653658923,1948716320362798603,2164889102476582411,2843]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12893439521483190524
def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [13]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [17, 11]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 14) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128688__k13

theorem PEqualNP.Outside.V_meta_128688__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12893439521483190524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12893439521483190524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128688__k13.upper, PEqualNP.Outside.V_meta_128688__k13.lower⟩
