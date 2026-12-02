import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7004

def Tval : ℕ := (2 * 1152921504606846976 + 805466260606150942)

def codeF (x : Fin 6 → Bool) : ℕ :=
  ∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0

def ptFun (p : ℕ) : Fin 6 → Bool := fun i => p.testBit i.val

def matchB (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Bool :=
  (List.range 6).all fun i =>
    if h : i < 6 then
      let ci := c ⟨i, h⟩
      decide (ci = (2 : Fin 3) ∨ ci = (if x ⟨i, h⟩ then (1 : Fin 3) else (0 : Fin 3)))
    else true

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem orT {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem matchB_spec (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :
    matchB c x = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0) := by
  simp only [matchB, List.all_eq_true, List.mem_range]
  constructor
  · intro h i; simpa [i.isLt] using h i.val i.isLt
  · intro h i hi; simp [hi, h ⟨i, hi⟩]

def finCons (b : Bool) {k : ℕ} (v : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => Fin.cases b v i

def allBoolVec : (k : ℕ) → ((Fin k → Bool) → Bool) → Bool
  | 0, f => f (fun i => Fin.elim0 i)
  | k + 1, f =>
    allBoolVec k (fun v => f (finCons true v)) &&
    allBoolVec k (fun v => f (finCons false v))

theorem allBoolVec_spec : ∀ (k : ℕ) (f : (Fin k → Bool) → Bool),
    allBoolVec k f = true → ∀ v : Fin k → Bool, f v = true
  | 0, f, h, v => by
    have hv : v = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rwa [hv]
  | k + 1, f, h, v => by
    rcases andT h with ⟨ht, hf⟩
    have hv : v = finCons (v 0) (fun j : Fin k => v j.succ) := by
      funext i; refine Fin.cases rfl (fun j => rfl) i
    rw [hv]
    cases hv0 : v 0
    · exact allBoolVec_spec k _ hf _
    · exact allBoolVec_spec k _ ht _

theorem code_ok_bool : allBoolVec 6 (fun x => decide (codeF x < 2 ^ 6) &&
    (List.range 6).all fun i => if h : i < 6 then decide ((codeF x).testBit i == x ⟨i, h⟩) else true) = true := by
  decide +kernel

theorem code_lt (x : Fin 6 → Bool) : codeF x < 2 ^ 6 := by
  have h := andT (allBoolVec_spec 6 _ code_ok_bool x)
  exact of_decide_eq_true h.1

theorem code_pt (x : Fin 6 → Bool) : ptFun (codeF x) = x := by
  have h := (andT (allBoolVec_spec 6 _ code_ok_bool x)).2
  simp only [List.all_eq_true, List.mem_range] at h
  funext i
  have hi := h i.val i.isLt
  simp only [i.isLt, dite_true, decide_eq_true_eq, beq_iff_eq] at hi
  exact hi

theorem pt_code_ok : ((List.range (2 ^ 6)).all fun p => decide (codeF (ptFun p) = p)) = true := by
  decide +kernel

theorem pt_code_eq {p : ℕ} (hp : p < 2 ^ 6) : codeF (ptFun p) = p := by
  have h := List.all_eq_true.1 pt_code_ok p (List.mem_range.2 hp)
  exact of_decide_eq_true h

def maskOfList (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if f m then maskOfList f m ||| (1 <<< m) else maskOfList f m

theorem testBit_maskOfList (f : ℕ → Bool) : ∀ m p : ℕ,
    (maskOfList f m).testBit p = (decide (p < m) && f p)
  | 0, p => by simp [maskOfList]
  | m + 1, p => by
    by_cases hfm : f m = true
    · simp only [maskOfList, hfm, ite_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [testBit_maskOfList f m p]
      by_cases hp : p = m
      · subst hp; simp [hfm]
      · by_cases hlt : m ≤ p
        · have h1lt : (1 : ℕ) < 2 ^ (p - m) := lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ p - m))
          have htb : (1 : ℕ).testBit (p - m) = false := Nat.testBit_eq_false_of_lt h1lt
          have hge : decide (p ≥ m) = true := decide_eq_true (by omega)
          have hltm : decide (p < m + 1) = decide (p < m) := by apply decide_eq_decide.2; omega
          rw [hge, htb, hltm]; simp
        · have hnge : decide (p ≥ m) = false := decide_eq_false (by omega)
          have hltm : decide (p < m + 1) = decide (p < m) := by apply decide_eq_decide.2; omega
          rw [hnge, hltm]; simp
    · have hfmf : f m = false := Bool.eq_false_iff.2 hfm
      simp only [maskOfList, hfmf, Bool.false_eq_true, ite_false]
      rw [testBit_maskOfList f m p]
      by_cases hp : p = m
      · subst hp; simp [hfmf]
      · have hltm : decide (p < m + 1) = decide (p < m) := by apply decide_eq_decide.2; omega
        rw [hltm]

theorem maskOfList_lt (f : ℕ → Bool) : ∀ m : ℕ, maskOfList f m < 2 ^ m
  | 0 => by simp [maskOfList]
  | m + 1 => by
    have ih := maskOfList_lt f m
    have hsh : (1 <<< m) = 2 ^ m := by simp [Nat.shiftLeft_eq]
    by_cases hfm : f m = true
    · simp only [maskOfList, hfm, ite_true]
      rw [hsh]
      have hm2 : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h1 : maskOfList f m < 2 ^ (m + 1) := lt_trans ih hm2
      exact Nat.or_lt_two_pow h1 hm2
    · have hfmf : f m = false := Bool.eq_false_iff.2 hfm
      simp only [maskOfList, hfmf, Bool.false_eq_true, ite_false]
      exact lt_trans ih (Nat.pow_lt_pow_right (by omega) (by omega))

def cubeMask (c : Fin 6 → Fin 3) : ℕ :=
  maskOfList (fun p => matchB c (ptFun p)) (2 ^ 6)

theorem testBit_cubeMask (c : Fin 6 → Fin 3) (p : ℕ) :
    (cubeMask c).testBit p = (decide (p < 2 ^ 6) && matchB c (ptFun p)) :=
  testBit_maskOfList _ (2 ^ 6) p

theorem testBit_cubeMask_code (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :
    (cubeMask c).testBit (codeF x) = matchB c x := by
  rw [testBit_cubeMask, decide_eq_true (code_lt x), Bool.true_and, code_pt x]

theorem Tval_lt : Tval < 2 ^ (2 ^ 6) := by decide +kernel

def subMask (a b : ℕ) : Bool := decide ((a &&& b) = a)

theorem subMask_spec {a b : ℕ} (h : subMask a b = true) (p : ℕ) (ha : a.testBit p = true) :
    b.testBit p = true := by
  have heq : (a &&& b) = a := of_decide_eq_true h
  have h1 : (a &&& b).testBit p = true := by rw [heq]; exact ha
  rw [Nat.testBit_and] at h1
  exact (andT h1).2

theorem subMask_iff_testBit {a b : ℕ} : subMask a b = true ↔ ∀ p : ℕ, a.testBit p = true → b.testBit p = true := by
  constructor
  · exact subMask_spec
  · intro h; apply decide_eq_true; apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_and]
    by_cases hap : a.testBit p = true
    · rw [hap, h p hap]; rfl
    · have haf : a.testBit p = false := Bool.eq_false_iff.2 hap
      simp [haf]

def maskDiff (a b : ℕ) : ℕ := a ^^^ (a &&& b)

theorem testBit_maskDiff (a b p : ℕ) :
    (maskDiff a b).testBit p = (a.testBit p && !(b.testBit p)) := by
  simp only [maskDiff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit p <;> cases b.testBit p <;> rfl

def validCover (cover : Finset (Fin 6 → Fin 3)) : Prop :=
  ∀ c ∈ cover, subMask (cubeMask c) Tval = true

def coversMask (cover : Finset (Fin 6 → Fin 3)) (rem : ℕ) : Prop :=
  ∀ p : ℕ, rem.testBit p = true → ∃ c ∈ cover, (cubeMask c).testBit p = true

theorem validCover_of_spec (cover : Finset (Fin 6 → Fin 3))
    (h : ∀ x : Fin 6 → Bool, Tval.testBit (codeF x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :
    validCover cover := by
  intro c hc
  apply subMask_iff_testBit.2; intro p hcp
  rw [testBit_cubeMask] at hcp
  rcases andT hcp with ⟨hlt, hm⟩
  have hp_lt : p < 2 ^ 6 := of_decide_eq_true hlt
  have hmc : ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if ptFun p i then 1 else 0) :=
    ⟨c, hc, (matchB_spec c (ptFun p)).1 hm⟩
  have ht := (h (ptFun p)).2 hmc
  rwa [pt_code_eq hp_lt] at ht

theorem coversMask_T_of_spec (cover : Finset (Fin 6 → Fin 3))
    (h : ∀ x : Fin 6 → Bool, Tval.testBit (codeF x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :
    coversMask cover Tval := by
  intro p hp
  have hp_lt : p < 2 ^ 6 := by
    by_contra hge
    have hle : 2 ^ 6 ≤ p := Nat.le_of_not_lt hge
    have hpow : Tval < 2 ^ p := lt_of_lt_of_le Tval_lt (Nat.pow_le_pow_right (by omega) hle)
    rw [Nat.testBit_eq_false_of_lt hpow] at hp
    cases hp
  have hx := (h (ptFun p)).1 (by rwa [pt_code_eq hp_lt])
  rcases hx with ⟨c, hc, hmc⟩
  exact ⟨c, hc, by rw [testBit_cubeMask, decide_eq_true hp_lt, Bool.true_and]; exact (matchB_spec c (ptFun p)).2 hmc⟩

def matchPair (p q z : ℕ) : Bool :=
  (List.range 6).all fun k => !decide (p.testBit k = q.testBit k) || decide (z.testBit k = p.testBit k)

def pairIncompat (p q : ℕ) : Bool :=
  (List.range (2 ^ 6)).any fun z => matchPair p q z && !(Tval.testBit z)

theorem no_shared_cube {c : Fin 6 → Fin 3} (hc : subMask (cubeMask c) Tval = true)
    {p q : ℕ} (hp_lt : p < 2 ^ 6) (hq_lt : q < 2 ^ 6)
    (hpi : pairIncompat p q = true)
    (hcp : (cubeMask c).testBit p = true) (hcq : (cubeMask c).testBit q = true) : False := by
  rw [testBit_cubeMask] at hcp hcq
  have hmp := (matchB_spec c (ptFun p)).1 (andT hcp).2
  have hmq := (matchB_spec c (ptFun q)).1 (andT hcq).2
  rcases List.any_eq_true.1 hpi with ⟨z, hz_mem, hz_ok⟩
  have hz_lt : z < 2 ^ 6 := List.mem_range.1 hz_mem
  rcases andT hz_ok with ⟨hm_pq, hz_off⟩
  have hz_all := List.all_eq_true.1 hm_pq
  have hmz : matchB c (ptFun z) = true := by
    rw [matchB_spec]; intro i
    have hip := hmp i; have hiq := hmq i
    have hcond := hz_all i.val (List.mem_range.2 i.isLt)
    rcases orT hcond with hneq | heq
    · have hne : p.testBit i.val ≠ q.testBit i.val := by simpa using hneq
      rcases hip with hip2 | hipb
      · exact Or.inl hip2
      · rcases hiq with hiq2 | hiqb
        · exact Or.inl hiq2
        · exfalso
          rw [hipb] at hiqb
          cases hpv : ptFun p i <;> cases hqv : ptFun q i
          · exact hne (hpv.trans hqv.symm)
          · rw [hpv, hqv] at hiqb; cases hiqb
          · rw [hpv, hqv] at hiqb; cases hiqb
          · exact hne (hpv.trans hqv.symm)
    · have hzeq : ptFun z i = ptFun p i := of_decide_eq_true heq
      simpa [hzeq] using hip
  have hcz : (cubeMask c).testBit z = true := by
    rw [testBit_cubeMask, decide_eq_true hz_lt, Bool.true_and]; exact hmz
  have htz : Tval.testBit z = true := subMask_spec hc z hcz
  rw [htz] at hz_off; simp at hz_off

def indepOK (rem : ℕ) (pts : List ℕ) : Bool :=
  (pts.all fun p => decide (p < 2 ^ 6) && rem.testBit p) &&
  ((List.range pts.length).all fun i =>
    (List.range pts.length).all fun j =>
      if i < j then pairIncompat (pts.getD i 0) (pts.getD j 0) else true)

theorem lb_indep (rem : ℕ) (pts : List ℕ) (k : ℕ) (hok : indepOK rem pts = true) (hlen : k + 1 ≤ pts.length) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover rem ∧ cover.card ≤ k) := by
  rintro ⟨cover, hv, hcov, hcard⟩
  rcases andT hok with ⟨hpts, hpair⟩
  have hpts_all := List.all_eq_true.1 hpts
  have hpair_all := List.all_eq_true.1 hpair
  have hpi_spec : ∀ a : Fin pts.length, ∃ c ∈ cover, (cubeMask c).testBit (pts.get a) = true := by
    intro a
    have hmem := hpts_all (pts.get a) (List.get_mem _ _)
    exact hcov (pts.get a) (andT hmem).2
  let f : Fin pts.length → cover := fun a => ⟨Classical.choose (hpi_spec a), (Classical.choose_spec (hpi_spec a)).1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hc_eq : Classical.choose (hpi_spec a) = Classical.choose (hpi_spec b) := congrArg Subtype.val hab
    have ha_lt : pts.get a < 2 ^ 6 := of_decide_eq_true (andT (hpts_all (pts.get a) (List.get_mem _ _))).1
    have hb_lt : pts.get b < 2 ^ 6 := of_decide_eq_true (andT (hpts_all (pts.get b) (List.get_mem _ _))).1
    have hca := (Classical.choose_spec (hpi_spec a)).2
    have hcb := (Classical.choose_spec (hpi_spec b)).2
    rw [← hc_eq] at hcb
    have hc_val := hv _ (Classical.choose_spec (hpi_spec a)).1
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hpab := List.all_eq_true.1 (hpair_all a.val (List.mem_range.2 a.isLt)) b.val (List.mem_range.2 b.isLt)
      simp only [hlt, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.isLt, List.getElem?_eq_getElem b.isLt] at hpab
      exact no_shared_cube hc_val ha_lt hb_lt hpab hca hcb
    · have hpba := List.all_eq_true.1 (hpair_all b.val (List.mem_range.2 b.isLt)) a.val (List.mem_range.2 a.isLt)
      simp only [hgt, ite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.isLt, List.getElem?_eq_getElem b.isLt] at hpba
      exact no_shared_cube hc_val hb_lt ha_lt hpba hcb hca
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

def encFree (c : Fin 6 → Fin 3) : ℕ :=
  maskOfList (fun i => if h : i < 6 then decide (c ⟨i, h⟩ = (2 : Fin 3)) else false) 6

def cubeAt (p D : ℕ) : Fin 6 → Fin 3 :=
  fun i => if D.testBit i.val then (2 : Fin 3) else if p.testBit i.val then (1 : Fin 3) else (0 : Fin 3)

def maskAt (p D : ℕ) : ℕ := cubeMask (cubeAt p D)

theorem encFree_lt (c : Fin 6 → Fin 3) : encFree c < 2 ^ 6 :=
  maskOfList_lt _ 6

theorem cubeMask_eq_maskAt (c : Fin 6 → Fin 3) {p : ℕ} (hp : p < 2 ^ 6)
    (hcp : (cubeMask c).testBit p = true) : cubeMask c = maskAt p (encFree c) := by
  rw [testBit_cubeMask] at hcp
  have hmp := (matchB_spec c (ptFun p)).1 (andT hcp).2
  have hceq : c = cubeAt p (encFree c) := by
    funext i
    have hf : (encFree c).testBit i.val = decide (c i = (2 : Fin 3)) := by
      rw [encFree, testBit_maskOfList, decide_eq_true i.isLt, Bool.true_and]
      simp [i.isLt]
    simp only [cubeAt, hf]
    by_cases h2 : c i = (2 : Fin 3)
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
      rcases hmp i with h2' | hb
      · exact absurd h2' h2
      · simp only [hb, ptFun]
        exact rfl
  exact congrArg cubeMask hceq

def branchOK (rem p : ℕ) (Ds : List ℕ) : Bool :=
  decide (p < 2 ^ 6) && rem.testBit p &&
  ((List.range (2 ^ 6)).all fun D =>
    if subMask (maskAt p D) Tval then Ds.any (fun D' => subMask (maskAt p D) (maskAt p D')) else true)

theorem branch_cons {P : ℕ → Prop} {x : ℕ} {xs : List ℕ}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (hxs y)

theorem lb_cast {A B k : ℕ} (h : A = B)
    (hn : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover B ∧ cover.card ≤ k)) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover A ∧ cover.card ≤ k) :=
  h ▸ hn

theorem lb_branch (rem p : ℕ) (Ds : List ℕ) (k : ℕ)
    (hok : branchOK rem p Ds = true)
    (hkids : ∀ D' ∈ Ds, ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (maskDiff rem (maskAt p D')) ∧ cover.card ≤ k)) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover rem ∧ cover.card ≤ k + 1) := by
  rintro ⟨cover, hv, hcov, hcard⟩
  rcases andT hok with ⟨hp_info, hallD⟩
  rcases andT hp_info with ⟨hp_lt_b, hrem_p⟩
  have hp_lt : p < 2 ^ 6 := of_decide_eq_true hp_lt_b
  rcases hcov p hrem_p with ⟨c, hc_mem, hcp⟩
  have hcm := cubeMask_eq_maskAt c hp_lt hcp
  have hD_lt : encFree c < 2 ^ 6 := encFree_lt c
  have hD_chk := List.all_eq_true.1 hallD (encFree c) (List.mem_range.2 hD_lt)
  have hc_sub : subMask (maskAt p (encFree c)) Tval = true := by rw [← hcm]; exact hv c hc_mem
  simp only [hc_sub, ite_true, List.any_eq_true] at hD_chk
  rcases hD_chk with ⟨D', hD'_mem, hsub_D'⟩
  refine hkids D' hD'_mem ⟨cover.erase c, ?_, ?_, ?_⟩
  · intro c' hc'; exact hv c' (Finset.mem_of_mem_erase hc')
  · intro q hq
    rw [testBit_maskDiff] at hq
    rcases andT hq with ⟨hq_rem, hq_nD'⟩
    rcases hcov q hq_rem with ⟨c', hc'_mem, hc'q⟩
    refine ⟨c', Finset.mem_erase.2 ⟨?_, hc'_mem⟩, hc'q⟩
    intro h_eq; subst h_eq
    rw [hcm] at hc'q
    have hq_in : (maskAt p D').testBit q = true := subMask_spec hsub_D' q hc'q
    rw [hq_in] at hq_nD'; cases hq_nD'
  · have hcard_er : (cover.erase c).card + 1 = cover.card := Finset.card_erase_add_one hc_mem
    omega

theorem lb_node_12 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover 724235115156277248 ∧ cover.card ≤ 5) :=
  lb_indep 724235115156277248 [11, 57, 51, 48, 26, 23] 5 (by decide +kernel) (by decide)
theorem lb_node_13 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover 723955839202822144 ∧ cover.card ≤ 5) :=
  lb_indep 723955839202822144 [11, 41, 59, 50, 26, 23] 5 (by decide +kernel) (by decide)
theorem lb_node_11 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover 724237318474500096 ∧ cover.card ≤ 6) :=
  lb_branch 724237318474500096 32 [9, 24] 5 (by decide +kernel) (branch_cons (lb_cast (by decide +kernel) lb_node_12) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_13)))
theorem lb_node_10 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733244517731338240) ∧ cover.card ≤ 7) :=
  lb_branch (2 * 1152921504606846976 + 733244517731338240) 53 [40] 6 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_11))
theorem lb_node_9 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733385255219693568) ∧ cover.card ≤ 8) :=
  lb_branch (2 * 1152921504606846976 + 733385255219693568) 47 [32] 7 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_10))
theorem lb_node_8 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733402847405737984) ∧ cover.card ≤ 9) :=
  lb_branch (2 * 1152921504606846976 + 733402847405737984) 44 [4] 8 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_9))
theorem lb_node_7 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733407245452249088) ∧ cover.card ≤ 10) :=
  lb_branch (2 * 1152921504606846976 + 733407245452249088) 42 [2] 9 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_8))
theorem lb_node_6 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733407520330156032) ∧ cover.card ≤ 11) :=
  lb_branch (2 * 1152921504606846976 + 733407520330156032) 38 [0] 10 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_7))
theorem lb_node_5 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733407521403914240) ∧ cover.card ≤ 12) :=
  lb_branch (2 * 1152921504606846976 + 733407521403914240) 14 [17] 11 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_6))
theorem lb_node_4 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 733407524088309760) ∧ cover.card ≤ 13) :=
  lb_branch (2 * 1152921504606846976 + 733407524088309760) 13 [18] 12 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_5))
theorem lb_node_3 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 805466217654642944) ∧ cover.card ≤ 14) :=
  lb_branch (2 * 1152921504606846976 + 805466217654642944) 8 [48] 13 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_4))
theorem lb_node_2 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 805466217655691536) ∧ cover.card ≤ 15) :=
  lb_branch (2 * 1152921504606846976 + 805466217655691536) 4 [16] 14 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_3))
theorem lb_node_1 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 805466217656477972) ∧ cover.card ≤ 16) :=
  lb_branch (2 * 1152921504606846976 + 805466217656477972) 2 [17] 15 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_2))
theorem lb_node_0 : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover (2 * 1152921504606846976 + 805466260606150942) ∧ cover.card ≤ 17) :=
  lb_branch (2 * 1152921504606846976 + 805466260606150942) 1 [34] 16 (by decide +kernel) (fun D' hD' => by simp only [List.mem_singleton] at hD'; subst hD'; exact (lb_cast (by decide +kernel) lb_node_1))

theorem lb_main : ¬ (∃ cover : Finset (Fin 6 → Fin 3), validCover cover ∧ coversMask cover Tval ∧ cover.card ≤ 17) :=
  lb_node_0

theorem lb_for (T : ℕ) (hT : T = Tval) : ¬ (∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool,
    (Nat.testBit T (codeF x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  subst hT
  intro ⟨cover, hcard, hspec⟩
  exact lb_main ⟨cover, validCover_of_spec cover hspec, coversMask_T_of_spec cover hspec, hcard⟩

end PEqualNP.Outside.L_lib_7004

theorem PEqualNP.Outside.L_lib_7004 :
  ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3858622750 : Nat) + (724408139 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_7004.lb_for _ (by decide +kernel)
