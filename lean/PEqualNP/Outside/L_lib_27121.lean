import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27121

def lt (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def negl (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

theorem lt_negl (a : Nat → Bool) (l : Nat) : lt a (negl l) = !lt a l := by
  unfold lt negl
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [if_pos h, h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h0 : ¬ l % 2 = 0 := by omega
    have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    rw [if_neg h0, h1, h2, h]
    cases a (l / 2) <;> rfl

def prop (S : List (List Nat)) : List Nat → List Nat → Bool
  | _, [] => false
  | fs, h :: hs =>
    match S[h]? with
    | none => false
    | some D =>
      match D.filter (fun l => !(fs.contains l)) with
      | [] => true
      | [u] => prop S (negl u :: fs) hs
      | _ :: _ :: _ => false

theorem prop_sound (a : Nat → Bool) (S : List (List Nat)) (hS : ∀ D ∈ S, ∃ l ∈ D, lt a l = true) :
    ∀ (hs fs : List Nat), (∀ l ∈ fs, lt a l = false) → prop S fs hs = true → False := by
  intro hs
  induction hs with
  | nil => intro fs _ h; simp [prop] at h
  | cons h hs ih =>
    intro fs hfs hp
    unfold prop at hp
    cases hg : S[h]? with
    | none => simp [hg] at hp
    | some D =>
      simp only [hg] at hp
      have hD : D ∈ S := List.mem_of_getElem? hg
      obtain ⟨l, hl, hlt⟩ := hS D hD
      have hlr : l ∈ D.filter (fun l => !(fs.contains l)) := by
        rw [List.mem_filter]
        refine ⟨hl, ?_⟩
        cases hc : fs.contains l
        · rfl
        · exfalso
          have h3 := hfs l (by simpa using hc)
          rw [h3] at hlt
          cases hlt
      split at hp
      · rename_i heq
        rw [heq] at hlr
        cases hlr
      · rename_i u heq
        rw [heq] at hlr
        have hu : l = u := by simpa using hlr
        subst hu
        apply ih (negl l :: fs) _ hp
        intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx, lt_negl, hlt]
          rfl
        · exact hfs x hx
      · simp at hp

def run (S : List (List Nat)) : List (List Nat × List Nat) → Bool
  | [] => false
  | (C, hs) :: rest => prop S C hs && (C.isEmpty || run (C :: S) rest)

theorem run_sound (a : Nat → Bool) : ∀ (steps : List (List Nat × List Nat)) (S : List (List Nat)),
    (∀ D ∈ S, ∃ l ∈ D, lt a l = true) → run S steps = true → False := by
  intro steps
  induction steps with
  | nil => intro S _ h; simp [run] at h
  | cons st rest ih =>
    obtain ⟨C, hs⟩ := st
    intro S hS h
    simp only [run, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    have hC : ∃ l ∈ C, lt a l = true := by
      apply Classical.byContradiction
      intro hn
      apply prop_sound a S hS hs C _ hp
      intro l hl
      cases hx : lt a l
      · rfl
      · exact absurd ⟨l, hl, hx⟩ hn
    rcases hr with he | hr
    · obtain ⟨l, hl, _⟩ := hC
      cases C with
      | nil => cases hl
      | cons _ _ => simp at he
    · apply ih (C :: S) _ hr
      intro D hD
      rcases List.mem_cons.mp hD with hD | hD
      · rw [hD]
        exact hC
      · exact hS D hD

def naeF (Cl : List (List Nat)) : List (List Nat) := Cl ++ Cl.map (List.map negl)

theorem val_lt (A : Nat → Bool) (x : Nat) : (A (x / 2) != (x % 2 == 1)) = lt A x := by
  unfold lt
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> cases A (x / 2) <;> rfl

theorem bridge (Cl : List (List Nat)) (steps : List (List Nat × List Nat)) (hrun : run (naeF Cl) steps = true) :
    ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < Cl.length → ∃ p : Nat, p < (Cl.getD c []).length ∧ ∃ q : Nat, q < (Cl.getD c []).length ∧
      (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cl.getD c []).getD q 0 / 2) != ((Cl.getD c []).getD q 0 % 2 == 1)) := by
  rintro ⟨A, hA⟩
  have key : ∀ d ∈ Cl, (∃ l ∈ d, lt A l = true) ∧ (∃ l ∈ d, lt A l = false) := by
    intro d hd
    obtain ⟨c, hc, hcd⟩ := List.getElem_of_mem hd
    obtain ⟨p, hp, q, hq, hne⟩ := hA c hc
    have e : Cl.getD c [] = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hcd]
    rw [e] at hp hq hne
    rw [val_lt, val_lt] at hne
    have mp : d.getD p 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      exact List.getElem_mem hp
    have mq : d.getD q 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
      exact List.getElem_mem hq
    cases h1 : lt A (d.getD p 0) <;> cases h2 : lt A (d.getD q 0) <;> rw [h1, h2] at hne
    · exact absurd rfl hne
    · exact ⟨⟨_, mq, h2⟩, ⟨_, mp, h1⟩⟩
    · exact ⟨⟨_, mp, h1⟩, ⟨_, mq, h2⟩⟩
    · exact absurd rfl hne
  apply run_sound A steps (naeF Cl) _ hrun
  intro D hD
  rcases List.mem_append.mp hD with hD | hD
  · exact (key D hD).1
  · obtain ⟨d, hd, hdD⟩ := List.mem_map.mp hD
    obtain ⟨l, hl, hf⟩ := (key d hd).2
    rw [← hdD]
    exact ⟨negl l, List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [lt_negl, hf]; rfl⟩

def colF (E : List (Nat × Nat)) (V K : Nat) : List (List Nat) :=
  (List.range V).map (fun v => (List.range K).map (fun c => 2 * (K * v + c))) ++
  E.flatMap (fun e => (List.range K).map (fun c => [2 * (K * e.1 + c) + 1, 2 * (K * e.2 + c) + 1]))

theorem lt_pos (a : Nat → Bool) (y : Nat) : lt a (2 * y) = a y := by
  unfold lt
  have h1 : 2 * y / 2 = y := by omega
  have h2 : 2 * y % 2 = 0 := by omega
  rw [h1, h2]
  cases a y <;> rfl

theorem lt_neg (a : Nat → Bool) (y : Nat) : lt a (2 * y + 1) = !a y := by
  unfold lt
  have h1 : (2 * y + 1) / 2 = y := by omega
  have h2 : (2 * y + 1) % 2 = 1 := by omega
  rw [h1, h2]
  cases a y <;> rfl

theorem idx (K v c : Nat) (h : c < K) : (K * v + c) / K = v ∧ (K * v + c) % K = c := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem colBridge (E : List (Nat × Nat)) (V K : Nat) (steps : List (List Nat × List Nat))
    (hrun : run (colF E V K) steps = true) : ¬ ∃ col : Nat → Fin K, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, hcol⟩
  have ha : ∀ v c, c < K → decide ((col ((K * v + c) / K)).val = (K * v + c) % K) = decide ((col v).val = c) := by
    intro v c hc
    obtain ⟨h1, h2⟩ := idx K v c hc
    simp only [h1, h2]
  apply run_sound (fun x => decide ((col (x / K)).val = x % K)) steps (colF E V K) _ hrun
  intro D hD
  rcases List.mem_append.mp hD with hD | hD
  · obtain ⟨v, _, hvD⟩ := List.mem_map.mp hD
    rw [← hvD]
    refine ⟨2 * (K * v + (col v).val), List.mem_map.mpr ⟨(col v).val, List.mem_range.mpr (col v).isLt, rfl⟩, ?_⟩
    rw [lt_pos]
    show decide ((col ((K * v + (col v).val) / K)).val = (K * v + (col v).val) % K) = true
    rw [ha v _ (col v).isLt]
    simp
  · obtain ⟨e, he, hD⟩ := List.mem_flatMap.mp hD
    obtain ⟨c, hc, hcD⟩ := List.mem_map.mp hD
    rw [← hcD]
    have hcK : c < K := List.mem_range.mp hc
    by_cases h1 : (col e.1).val = c
    · have h2 : (col e.2).val ≠ c := fun h2 => hcol e he (Fin.ext (h1.trans h2.symm))
      refine ⟨2 * (K * e.2 + c) + 1, by simp, ?_⟩
      rw [lt_neg]
      show (!decide ((col ((K * e.2 + c) / K)).val = (K * e.2 + c) % K)) = true
      rw [ha e.2 c hcK]
      simp [h2]
    · refine ⟨2 * (K * e.1 + c) + 1, by simp, ?_⟩
      rw [lt_neg]
      show (!decide ((col ((K * e.1 + c) / K)).val = (K * e.1 + c) % K)) = true
      rw [ha e.1 c hcK]
      simp [h1]

def steps : List (List Nat × List Nat) := [([77, 18, 36], [53, 77, 3, 6, 49]),
  ([75, 79, 46], [61, 55, 53, 77, 4, 48, 51, 5, 7, 59, 70, 8]),
  ([63, 10, 58], [36, 87, 3, 11, 32]),
  ([9, 16, 52], [28, 31, 5, 11, 42]),
  ([65, 52], [39, 48, 0, 5, 28, 31, 6, 12, 44]),
  ([10, 64, 58], [2, 15, 38, 89, 6, 14, 36]),
  ([61, 16, 34], [48, 69, 8, 11, 43]),
  ([79, 89], [87, 30, 61, 97, 5, 19, 75, 90, 6, 22, 79, 7, 26, 18, 96, 2, 1, 33, 0, 17, 50, 71, 9, 12, 43]),
  ([73, 89], [103, 0, 21, 69, 63, 88, 59, 83, 11, 55, 58, 12, 14, 65, 78, 15]),
  ([16, 64, 34], [2, 19, 52, 73, 11, 14, 45]),
  ([89], [33, 105, 2, 23, 65, 101, 1, 22, 63, 78, 87, 13, 58, 16, 26, 83, 10, 93, 28, 21, 99, 5, 4, 0, 36]),
  ([36, 77], [0, 103, 88, 10, 17, 56, 65, 81, 24, 72, 105, 15, 25, 70, 89, 18]),
  ([77], [1, 65, 104, 0, 60, 81, 15, 58, 67, 25, 72, 105, 16, 26, 71, 91, 19]),
  ([63, 10, 50], [47, 56, 14, 37, 40, 15, 21, 54]),
  ([10, 64, 75], [96, 81, 0, 24, 47, 56, 77, 15, 19, 39, 52, 16]),
  ([64, 37], [2, 4, 87, 30, 90, 27, 106, 63, 67, 18, 71, 28, 108, 29, 37, 15, 35, 26, 103, 97, 0, 41, 44, 47, 23, 24, 54, 99, 17, 25, 58]),
  ([37], [3, 5, 31, 64, 88, 91, 28, 68, 83, 107, 19, 72, 29, 109, 30, 38, 16, 36, 27, 104, 0, 51, 60, 81, 102, 21, 25, 52, 46, 18, 17, 41]),
  ([15, 62, 10], [4, 0, 6, 42, 54, 18, 47, 50, 27, 82, 103, 22, 26, 83, 105, 29, 69, 93, 108, 23, 34, 67, 88, 91, 20, 15, 28, 62, 30, 35, 79, 17, 21, 39, 75, 31, 24, 95]),
  ([41, 46, 78, 18, 66], [7, 35, 68, 92, 21, 29, 64, 73, 37, 31, 18, 80, 39, 22, 32, 75, 97, 25]),
  ([46, 66, 78, 18], [8, 2, 0, 25, 68, 89, 22, 26, 75, 97, 32, 33, 113]),
  ([66, 18, 78], [9, 3, 0, 91, 26, 36, 69, 93, 23, 31, 76, 40, 33, 20, 114, 41, 34]),
  ([13, 62, 10], [8, 45, 57, 63, 22, 31, 52, 86, 107, 26, 30, 88, 108, 33, 72, 111, 0]),
  ([62, 10], [9, 4, 0, 24, 63, 66, 7, 32, 34, 55, 103, 23, 30, 50]),
  ([10], [10, 0, 57, 66, 87, 9, 24, 105, 47, 35, 25, 89, 61, 28]),
  ([17], [0, 50]),
  ([53], [1, 54]),
  ([59], [2, 58]),
  ([65], [3, 62]),
  ([73], [2, 1, 3, 0, 79, 109, 118, 7, 36, 115, 68, 37, 30, 113, 70, 38]),
  ([74], [0, 16, 41]),
  ([21], [0, 82]),
  ([39], [1, 107]),
  ([51], [2, 114]),
  ([81], [3, 124]),
  ([40], [2, 17, 40]),
  ([48], [2, 9, 43]),
  ([5], [1, 53]),
  ([23], [2, 87]),
  ([47], [3, 109]),
  ([71], [4, 113]),
  ([13], [4, 79]),
  ([18], [3, 10, 44]),
  ([79], [3, 12, 40]),
  ([14], [2, 18, 45]),
  ([25], [2, 89]),
  ([82], [2, 11, 58]),
  ([63], [2, 89]),
  ([29], [1, 109]),
  ([60], [1, 20, 58]),
  ([26], [1, 4, 53]),
  ([55], [1, 134]),
  ([45], [1, 109]),
  ([56], [1, 25, 61]),
  ([42], [1, 14, 60]),
  ([69], [1, 142]),
  ([85], [1, 133]),
  ([66], [1, 16, 67]),
  ([86], [1, 46, 71]),
  ([1], [1, 76]),
  ([3], [1, 81]),
  ([], [0, 1, 23, 60])]

theorem hrun : run (colF [(0, 6), (0, 11), (0, 14), (1, 2), (1, 8), (1, 9), (1, 10), (2, 5), (2, 8), (2, 10), (3, 4), (3, 6), (3, 12), (3, 13), (4, 7), (4, 13), (5, 10), (5, 12), (6, 7), (6, 11), (6, 12), (7, 14), (8, 12), (9, 10), (9, 11), (12, 13), (13, 14)] 15 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27121

theorem PEqualNP.Outside.L_lib_27121 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 11), (0, 14), (1, 2), (1, 8), (1, 9), (1, 10), (2, 5), (2, 8), (2, 10), (3, 4), (3, 6), (3, 12), (3, 13), (4, 7), (4, 13), (5, 10), (5, 12), (6, 7), (6, 11), (6, 12), (7, 14), (8, 12), (9, 10), (9, 11), (12, 13), (13, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27121.colBridge _ 15 3 PEqualNP.Outside.L_lib_27121.steps PEqualNP.Outside.L_lib_27121.hrun
