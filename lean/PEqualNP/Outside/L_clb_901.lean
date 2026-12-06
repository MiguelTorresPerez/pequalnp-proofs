import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_901

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Le (w w' : List Bool) : Prop :=
  w.length = w'.length ∧ ∀ i, w.getD i false = true → w'.getD i false = true

theorem getD_app (w : List Bool) (a : Bool) (i : ℕ) :
    (w ++ [a]).getD i false = if i < w.length then w.getD i false else if i = w.length then a else false := by
  simp only [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy i w.length with h | h | h
  · simp [h, List.getElem?_append_left h]
  · subst h; simp
  · have h1 : ¬ i < w.length := by omega
    have h2 : i ≠ w.length := by omega
    rw [List.getElem?_append_right (by omega)]
    simp [h1, h2]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem le_app (w w' : List Bool) (a b : Bool) (h : Le w w') (hab : a = true → b = true) :
    Le (w ++ [a]) (w' ++ [b]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [getD_app] at hi ⊢
  rw [← h.1]
  split_ifs at hi ⊢ <;> first | exact h.2 i hi | exact hab hi

theorem step_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (w w' : List Bool) (h : Le w w') :
    Le (step w g) (step w' g) := by
  unfold step
  apply le_app w w' _ _ h
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval, List.all_map, List.any_map, List.all_eq_true, List.any_eq_true, Function.comp, id]
  · intro H x hx; exact h.2 x (H x hx)
  · rintro ⟨x, hx, H⟩; exact ⟨x, hx, h.2 x H⟩

theorem fold_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ w w' : List Bool, Le w w' → Le (gs.foldl step w) (gs.foldl step w') := by
  intro gs
  induction gs with
  | nil => intro _ w w' h; exact h
  | cons g t ih =>
    intro hg w w' h
    simp only [List.foldl_cons]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem g hx)) _ _
      (step_mono g (hg g List.mem_cons_self) w w' h)

theorem split (p : Gate → Bool) : ∀ l : List Gate, (l.filter p).length ≤ 1 →
    (∀ g ∈ l, p g = false) ∨ ∃ pre a post, l = pre ++ a :: post ∧ p a = true ∧
      (∀ g ∈ pre, p g = false) ∧ (∀ g ∈ post, p g = false) := by
  intro l
  induction l with
  | nil => intro _; left; simp
  | cons a t ih =>
    intro hl
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha] at hl
      simp only [List.length_cons] at hl
      have h0 : (t.filter p).length = 0 := by omega
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      right
      refine ⟨[], a, t, rfl, ha, by simp, fun g hg => ?_⟩
      simpa using h0 g hg
    · have ha' : p a = false := by simpa using ha
      rw [List.filter_cons_of_neg (by simpa using ha')] at hl
      rcases ih hl with h | ⟨pre, b, post, he, hb, hpre, hpost⟩
      · left
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ha'
        · exact h g hg
      · right
        refine ⟨a :: pre, b, post, by simp [he], hb, fun g hg => ?_, hpost⟩
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ha'
        · exact hpre g hg

theorem ofFn_le (n : ℕ) (a b : Fin n → Bool) (h : ∀ i, a i = true → b i = true) :
    Le (List.ofFn a) (List.ofFn b) := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hi ⊢
  by_cases hn : i < n
  · simp [hn] at hi ⊢; exact h _ hi
  · simp [hn] at hi

theorem andor (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C) (g : Gate) (hg : g ∈ C.gates)
    (hp : decide (g.op.eval [true] = false) = false) : g.op = GateOp.and ∨ g.op = GateOp.or := by
  have h := (hF g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hp; simp [GateOp.eval] at hp

theorem isnot (C : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo C) (g : Gate) (hg : g ∈ C.gates)
    (hp : decide (g.op.eval [true] = false) = true) : g.op = GateOp.not := by
  have h := (hF g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · rw [h] at hp; simp [GateOp.eval] at hp
  · rw [h] at hp; simp [GateOp.eval] at hp
  · exact h

def nv (a : Gate) (w : List Bool) : Bool := (a.inputs.map fun i => w.getD i false).headD false

theorem nv_mono (a : Gate) (w w' : List Bool) (h : Le w w') : nv a w = true → nv a w' = true := by
  unfold nv
  cases hi : a.inputs with
  | nil => simp
  | cons i t => simp only [List.map_cons, List.headD_cons]; exact h.2 i

theorem eval_mono (C : Circuit) (x y : List Bool) (h : Le (C.wires x) (C.wires y)) :
    C.eval x = true → C.eval y = true := h.2 C.output

theorem main (n : ℕ) (C : Circuit) (x0 x1 x2 x3 : Fin n → Bool)
    (hF : PEqualNP.MetaComplexity.FanInTwo C)
    (h01 : ∀ i : Fin n, x0 i = true → x1 i = true) (h12 : ∀ i : Fin n, x1 i = true → x2 i = true)
    (h23 : ∀ i : Fin n, x2 i = true → x3 i = true)
    (e0 : C.eval (List.ofFn x0) = true) (e1 : C.eval (List.ofFn x1) = false)
    (e2 : C.eval (List.ofFn x2) = true) (e3 : C.eval (List.ofFn x3) = false)
    (hc : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1) : False := by
  have hw : ∀ x : List Bool, C.wires x = C.gates.foldl step x := fun x => rfl
  rcases split _ C.gates hc with hall | ⟨pre, a, post, hg, ha, hpre, hpost⟩
  · have hm : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or :=
      fun g hg => andor C hF g hg (hall g hg)
    have H := eval_mono C (List.ofFn x0) (List.ofFn x1) (by rw [hw, hw]; exact fold_mono C.gates hm _ _ (ofFn_le n x0 x1 h01)) e0
    rw [e1] at H; exact Bool.false_ne_true H
  · have hamem : a ∈ C.gates := by rw [hg]; simp
    have hnot := isnot C hF a hamem ha
    have hmpre : ∀ g ∈ pre, g.op = GateOp.and ∨ g.op = GateOp.or :=
      fun g h => andor C hF g (by rw [hg]; simp [h]) (hpre g h)
    have hmpost : ∀ g ∈ post, g.op = GateOp.and ∨ g.op = GateOp.or :=
      fun g h => andor C hF g (by rw [hg]; simp [h]) (hpost g h)
    have hstep : ∀ w : List Bool, step w a = w ++ [!(nv a w)] := by
      intro w; unfold step nv; rw [hnot]; rfl
    have hW : ∀ x : List Bool, C.wires x = post.foldl step (pre.foldl step x ++ [!(nv a (pre.foldl step x))]) := by
      intro x; rw [hw, hg, List.foldl_append, List.foldl_cons, hstep]
    have seg : ∀ u v : Fin n → Bool, (∀ i, u i = true → v i = true) →
        nv a (pre.foldl step (List.ofFn u)) = nv a (pre.foldl step (List.ofFn v)) →
        C.eval (List.ofFn u) = true → C.eval (List.ofFn v) = true := by
      intro u v huv heq
      apply eval_mono
      rw [hW, hW, heq]
      apply fold_mono post hmpost
      apply le_app _ _ _ _ (fold_mono pre hmpre _ _ (ofFn_le n u v huv)) (fun h => h)
    have m01 := nv_mono a _ _ (fold_mono pre hmpre _ _ (ofFn_le n x0 x1 h01))
    have m12 := nv_mono a _ _ (fold_mono pre hmpre _ _ (ofFn_le n x1 x2 h12))
    have m23 := nv_mono a _ _ (fold_mono pre hmpre _ _ (ofFn_le n x2 x3 h23))
    by_cases q : nv a (pre.foldl step (List.ofFn x0)) = nv a (pre.foldl step (List.ofFn x1))
    · have H := seg x0 x1 h01 q e0; rw [e1] at H; exact Bool.false_ne_true H
    · have q1 : nv a (pre.foldl step (List.ofFn x1)) = true := by
        cases h0 : nv a (pre.foldl step (List.ofFn x0)) <;> cases h1 : nv a (pre.foldl step (List.ofFn x1)) <;> simp_all
      have q2 := m12 q1
      have q3 := m23 q2
      have H := seg x2 x3 h23 (by rw [q2, q3]) e2; rw [e3] at H; exact Bool.false_ne_true H

end PEqualNP.Outside.L_clb_901

theorem PEqualNP.Outside.L_clb_901 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (x0 x1 x2 x3 : Fin n → Bool), PEqualNP.MetaComplexity.FanInTwo C → (∀ i : Fin n, x0 i = true → x1 i = true) → (∀ i : Fin n, x1 i = true → x2 i = true) → (∀ i : Fin n, x2 i = true → x3 i = true) → C.eval (List.ofFn x0) = true → C.eval (List.ofFn x1) = false → C.eval (List.ofFn x2) = true → C.eval (List.ofFn x3) = false → 2 ≤ (C.gates.filter (fun g => g.op.eval [true] = false)).length := by
  intro n C x0 x1 x2 x3 hF h01 h12 h23 e0 e1 e2 e3
  by_contra hlt
  exact PEqualNP.Outside.L_clb_901.main n C x0 x1 x2 x3 hF h01 h12 h23 e0 e1 e2 e3 (by omega)
