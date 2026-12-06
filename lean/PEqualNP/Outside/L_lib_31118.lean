import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31118

def gl (L : List (List Nat)) (v : Nat) : List Nat := L.getD v []

def setK (K : List (List Nat)) (v w : Nat) : List (List Nat) := K.set v (w :: gl K v)

def leafOk (n a b : Nat) (K : List (List Nat)) (lab nx : List Nat) : Bool :=
  lab.getD a 0 == 1 && lab.getD b 0 == 2 &&
  (List.range n).all (fun v => lab.getD v 0 == 0 ||
    ((gl K v).contains (nx.getD v 0) && lab.getD (nx.getD v 0) 0 == lab.getD v 0))

def go (n d a b : Nat) : Nat → List (List Nat) → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, K, t :: ts =>
    if t = 0 then
      (if leafOk n a b K (ts.take n) ((ts.drop n).take n) then some (ts.drop (2 * n)) else none)
    else
      (match ts with
      | [] => none
      | v :: ts' =>
        if v < n ∧ (gl K v).length < d then
          (List.range n).foldl (fun acc w => acc.bind (fun s =>
            if w = v ∨ w ∈ gl K v then some s else go n d a b f (setK K v w) s)) (some ts')
        else none)

theorem fold_none (g : Nat → List Nat → Option (List Nat)) (P : Nat → Prop) [DecidablePred P] :
    ∀ ws : List Nat, ws.foldl (fun acc w => acc.bind (fun s => if P w then some s else g w s)) none = none := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

theorem fold_some (g : Nat → List Nat → Option (List Nat)) (P : Nat → Prop) [DecidablePred P] :
    ∀ (ws : List Nat) (acc : Option (List Nat)) (r : List Nat),
      ws.foldl (fun acc w => acc.bind (fun s => if P w then some s else g w s)) acc = some r →
      ∀ w ∈ ws, ¬ P w → ∃ s r', g w s = some r' := by
  intro ws
  induction ws with
  | nil => intro acc r _ w hw; simp at hw
  | cons w0 ws ih =>
    intro acc r h w hw hP
    rcases acc with _ | s
    · rw [List.foldl_cons] at h
      simp only [Option.bind_none] at h
      rw [fold_none] at h
      exact absurd h (by simp)
    · rw [List.foldl_cons] at h
      rcases List.mem_cons.mp hw with hw | hw
      · subst hw
        refine ⟨s, ?_⟩
        simp only [Option.bind_some, if_neg hP] at h
        cases hg : g w s with
        | none => rw [hg, fold_none] at h; exact absurd h (by simp)
        | some r' => exact ⟨r', rfl⟩
      · exact ih _ r h w hw hP

theorem gl_set (K : List (List Nat)) (v u : Nat) (l : List Nat) (x : Nat) (hx : x ∈ gl (K.set v l) u) :
    x ∈ gl K u ∨ (u = v ∧ x ∈ l) := by
  unfold gl at hx ⊢
  rw [List.getD_eq_getElem?_getD] at hx ⊢
  rw [List.getElem?_set] at hx
  by_cases h : v = u
  · subst h
    simp only [if_true] at hx
    by_cases h2 : v < K.length
    · simp only [h2, if_true, Option.getD_some] at hx
      exact Or.inr ⟨rfl, hx⟩
    · simp only [h2, if_false] at hx
      exact absurd hx (by simp)
  · simp only [h, if_false] at hx
    exact Or.inl hx

theorem getD_ne (l : List Nat) (v : Nat) (h : l.getD v 0 ≠ 0) : v < l.length := by
  by_contra hc
  exact h (List.getD_eq_default _ _ (by omega))

theorem go_sound (n d a b : Nat) (M : List (List Nat))
    (hM2 : ∀ v : Nat, v < n → (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ d ≤ (M.getD v []).toFinset.card) :
    ∀ (f : Nat) (K : List (List Nat)) (ts r : List Nat), go n d a b f K ts = some r →
      (∀ v, v < n → ∀ w ∈ gl K v, w ∈ M.getD v []) →
      ∃ p q : Nat → Nat, p 0 = a ∧ q 0 = b ∧
        (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : Nat, p i ≠ q j) := by
  intro f
  induction f with
  | zero => intro K ts r h; simp [go] at h
  | succ f ih =>
    intro K ts r h hK
    rcases ts with _ | ⟨t, ts⟩
    · simp [go] at h
    by_cases ht : t = 0
    · simp only [go, ht, if_true] at h
      by_cases hl : leafOk n a b K (ts.take n) ((ts.drop n).take n) = true
      · clear h
        have hlab : (ts.take n).length ≤ n := List.length_take_le _ _
        generalize ts.take n = lab at hl hlab
        generalize (ts.drop n).take n = nx at hl
        simp only [leafOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, List.contains_iff_mem] at hl
        obtain ⟨⟨ha, hb⟩, hall⟩ := hl
        have step : ∀ v, lab.getD v 0 ≠ 0 → nx.getD v 0 ∈ M.getD v [] ∧
            lab.getD (nx.getD v 0) 0 = lab.getD v 0 := by
          intro v hv
          have hvn : v < n := Nat.lt_of_lt_of_le (getD_ne lab v hv) hlab
          rcases hall v hvn with h0 | ⟨h1, h2⟩
          · exact absurd h0 hv
          · exact ⟨hK v hvn _ h1, h2⟩
        have inv : ∀ (c x : Nat), c ≠ 0 → lab.getD x 0 = c → ∀ i, lab.getD ((fun v => nx.getD v 0)^[i] x) 0 = c := by
          intro c x hc hx i
          induction i with
          | zero => exact hx
          | succ i ihi =>
            rw [Function.iterate_succ_apply']
            rw [(step _ (by rw [ihi]; exact hc)).2]
            exact ihi
        refine ⟨fun i => (fun v => nx.getD v 0)^[i] a, fun i => (fun v => nx.getD v 0)^[i] b, rfl, rfl, ?_, ?_⟩
        · intro i
          constructor
          · show (fun v => nx.getD v 0)^[i + 1] a ∈ _
            rw [Function.iterate_succ_apply']
            exact (step _ (by rw [inv 1 a (by decide) ha i]; decide)).1
          · show (fun v => nx.getD v 0)^[i + 1] b ∈ _
            rw [Function.iterate_succ_apply']
            exact (step _ (by rw [inv 2 b (by decide) hb i]; decide)).1
        · intro i j hij
          have h1 := inv 1 a (by decide) ha i
          have h2 := inv 2 b (by decide) hb j
          simp only at hij
          rw [hij] at h1
          rw [h1] at h2
          exact absurd h2 (by decide)
      · simp [hl] at h
    · simp only [go, ht, if_false] at h
      rcases ts with _ | ⟨v, ts'⟩
      · simp at h
      simp only at h
      by_cases hc : v < n ∧ (gl K v).length < d
      · rw [if_pos hc] at h
        obtain ⟨hvn, hlen⟩ := hc
        have hw : ∃ w ∈ M.getD v [], w ∉ gl K v := by
          by_contra hno
          push_neg at hno
          have hsub : (M.getD v []).toFinset ⊆ (gl K v).toFinset := by
            intro x hx
            rw [List.mem_toFinset] at hx ⊢
            exact hno x hx
          have := Finset.card_le_card hsub
          have := List.toFinset_card_le (gl K v)
          have := (hM2 v hvn).2
          omega
        obtain ⟨w, hwM, hwK⟩ := hw
        obtain ⟨hwn, hwv⟩ := (hM2 v hvn).1 w hwM
        obtain ⟨s, r', hg⟩ := fold_some (fun w s => go n d a b f (setK K v w) s) (fun w => w = v ∨ w ∈ gl K v)
          (List.range n) (some ts') r h w (List.mem_range.mpr hwn) (by
            rintro (h1 | h1)
            · exact hwv h1
            · exact hwK h1)
        apply ih (setK K v w) s r' hg
        intro u hu x hx
        rcases gl_set K v u _ x hx with h1 | ⟨h1, h2⟩
        · exact hK u hu x h1
        · subst h1
          rcases List.mem_cons.mp h2 with h3 | h3
          · rw [h3]; exact hwM
          · exact hK u hu x h3
      · rw [if_neg hc] at h
        simp at h

theorem apart_main (n d a b : Nat) (N M : List (List Nat)) (f : Nat) (toks : List Nat)
    (hrun : (go n d a b f N toks).isSome = true)
    (hM : ∀ v : Nat, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ d ≤ (M.getD v []).toFinset.card) :
    ∃ p q : Nat → Nat, p 0 = a ∧ q 0 = b ∧
      (∀ i : Nat, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : Nat, p i ≠ q j) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hrun
  exact go_sound n d a b M (fun v hv => (hM v hv).2) f N toks r hr (fun v hv w hw => (hM v hv).1 w hw)

def Nn : List (List Nat) := [[3, 4], [10, 11], [18, 19], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [0, 2, 17], [0, 2], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 1, 35], [0, 1]]

set_option maxRecDepth 100000 in
def toks : List Nat := [1, 9, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 0, 5, 6, 7, 8, 9, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 6, 8, 0, 9, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 8, 9, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 19, 1, 5, 7, 0, 9, 0, 10, 12, 13, 14, 15, 16, 17, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 11, 2, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 0, 2, 0, 2, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 1, 9, 12, 2, 0, 14, 0, 16, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 1, 9, 13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 1, 9, 14, 2, 0, 0, 0, 15, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 1, 9, 15, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 0, 1, 0, 1, 1, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 19, 1, 6, 1, 8, 1, 9, 16, 0, 13, 0, 14, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 19, 1, 6, 1, 8, 1, 9, 17, 0, 13, 0, 14, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 1, 9, 18, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 1, 2, 1, 2, 1, 0, 2, 0, 2, 0, 2, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 11, 18, 4, 5, 7, 2, 9, 1, 19, 0, 13, 0, 15, 0, 16, 2, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 1, 0, 0, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 5, 7, 0, 9, 0, 20, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 10, 19, 1, 6, 1, 8, 0, 9, 21, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 18, 5, 2, 6, 8, 0, 9, 22, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 10, 19, 5, 2, 6, 8, 0, 9, 23, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 21, 1, 0, 25, 0, 27, 0, 29, 0, 30, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 18, 5, 2, 6, 8, 0, 9, 24, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 11, 19, 5, 2, 6, 8, 0, 9, 25, 0, 12, 2, 0, 0, 0, 0, 0, 0, 1, 21, 1, 0, 0, 0, 27, 0, 29, 0, 30, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 10, 18, 5, 2, 6, 8, 0, 9, 26, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 3, 11, 18, 5, 2, 6, 8, 0, 9, 27, 0, 12, 2, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 29, 0, 30, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 11, 18, 5, 2, 6, 8, 0, 9, 28, 0, 13, 0, 14, 2, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 11, 18, 5, 2, 6, 8, 0, 9, 29, 0, 12, 2, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 31, 0, 33, 0, 34, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 11, 18, 5, 2, 6, 8, 0, 9, 30, 0, 13, 0, 14, 2, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 3, 11, 19, 5, 2, 6, 8, 0, 9, 31, 0, 13, 0, 14, 2, 0, 0, 0, 0, 1, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 0, 35, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 10, 18, 5, 2, 6, 8, 0, 9, 32, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 3, 11, 19, 5, 2, 6, 8, 0, 9, 33, 0, 12, 2, 0, 0, 0, 0, 0, 0, 1, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 11, 18, 5, 2, 6, 8, 0, 9, 34, 0, 12, 2, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 11, 18, 5, 2, 6, 8, 0, 9, 35, 0, 12, 2, 0, 0, 0, 0, 0, 20, 0, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hrun : (go 36 3 3 20 3 Nn toks).isSome = true := by decide +kernel

end PEqualNP.Outside.L_lib_31118

theorem PEqualNP.Outside.L_lib_31118 :
let N : List (List ℕ) := [[3, 4], [10, 11], [18, 19], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [2, 15, 16], [0, 16, 17], [0, 2, 17], [0, 2], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 1, 35], [0, 1]]
∀ M : List (List ℕ), M.length = 36 →
  (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  exact PEqualNP.Outside.L_lib_31118.apart_main 36 3 3 20 PEqualNP.Outside.L_lib_31118.Nn M 3 PEqualNP.Outside.L_lib_31118.toks PEqualNP.Outside.L_lib_31118.hrun hM
