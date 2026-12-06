import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26201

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

def steps : List (List Nat × List Nat) := [([65, 42, 48, 36, 6, 18, 0], [68, 74, 7, 8, 61, 40, 6, 3, 29, 20, 1, 0, 13]),
  ([39, 10, 34], [29, 53, 2, 6, 25]),
  ([21, 42, 64, 71], [61, 52, 21, 39, 6, 23, 47, 2, 12, 16, 69, 9, 64, 0, 8, 29, 53, 3, 7, 27]),
  ([41, 12, 42], [35, 65, 5, 10, 37]),
  ([55, 64, 71], [63, 54, 46, 67, 73, 1, 7, 24, 45, 12, 59, 77, 9, 14, 55, 49, 8, 26, 4, 19, 0, 10, 35, 65, 6, 11, 39]),
  ([39, 57, 71], [75, 48, 64, 55, 57, 3, 10, 19, 59, 13, 46, 8, 23, 41, 5, 9, 27]),
  ([31, 38, 50, 44, 20, 64, 28], [57, 60, 12, 14, 68, 47, 13, 9, 72, 42, 16, 10, 52]),
  ([27, 0, 8, 38, 44, 64], [29, 53, 7, 17, 21, 73, 8, 14, 34, 69, 13]),
  ([47, 14, 38], [43, 70, 10, 14, 38]),
  ([14, 38, 44], [0, 16, 42, 69, 11, 15, 41]),
  ([43, 2, 8, 38, 20, 64, 28], [70, 76, 16, 20, 39, 56, 11, 14, 22, 46, 10, 13, 30]),
  ([64, 71], [88, 70, 61, 6, 20, 54, 75, 81, 5, 4, 16, 36, 1, 27, 0, 18, 73, 17, 38, 12, 25, 11, 29, 32, 14, 15, 52, 57, 19, 21, 83]),
  ([57, 38, 71], [0, 86, 80, 71, 55, 76, 82, 19, 2, 20, 72, 28, 51, 66, 18, 15, 17, 41, 32, 37, 13, 12, 24]),
  ([38, 71], [1, 87, 90, 72, 0, 22, 55, 76, 82, 21, 68, 18, 37, 64, 19, 12, 9, 28]),
  ([71], [91, 2, 82, 0, 75, 8, 21, 23, 77]),
  ([1, 59, 39], [86, 59, 67, 43, 27, 33, 16, 18, 41, 55, 20, 23, 69]),
  ([43, 56, 39], [47, 49, 79, 82, 18, 25, 33, 60, 87, 0, 16, 35, 38, 19, 52, 55, 20, 24, 63, 89, 26]),
  ([51, 26, 18, 64], [57, 90, 20, 27, 55, 62, 21]),
  ([56, 39], [3, 79, 49, 1, 25, 53, 83, 86, 20, 27, 33, 60, 87, 93, 29, 67, 0, 26, 59, 74, 21, 16, 37, 32, 18]),
  ([39], [4, 47, 71, 0, 62, 89, 95, 30, 67, 76, 24, 45, 75, 20, 27, 31, 58, 22, 39, 57, 19, 23, 41]),
  ([23, 49], [5, 0, 92, 89, 74, 40, 58, 64, 29, 84, 96, 10, 31, 36, 68, 20, 24, 32, 66, 30, 88, 27, 80, 26, 49, 73, 21, 25, 45]),
  ([25, 46, 2, 30], [6, 1, 42, 69, 21, 32, 38, 79, 26, 74, 27, 51, 81, 23, 28, 55]),
  ([49, 18], [2, 76, 91, 94, 1, 25, 41, 59, 65, 31, 87, 0, 26, 45, 69, 22, 32, 34, 89, 29, 82, 28, 51, 75, 23, 27, 47]),
  ([31, 51, 18], [8, 63, 26, 61, 93, 67, 32, 98, 34, 72, 27, 44, 5, 86, 0, 47, 74, 22]),
  ([51, 18], [9, 4, 64, 79, 94, 27, 44, 62, 68, 33, 99, 35, 73, 28, 45, 24, 37, 0, 29, 50, 77, 25, 30, 51]),
  ([18], [10, 5, 2, 0, 33, 66, 81, 96, 99, 28, 44, 62, 68, 34, 88, 100, 36, 83, 30, 76, 31, 87, 21, 32, 40, 92, 25, 35, 48, 70, 29]),
  ([1], [0, 44]),
  ([25], [1, 63]),
  ([49], [2, 67]),
  ([55], [3, 71]),
  ([31], [10, 15, 2, 3, 54, 81, 87, 36, 41, 59, 79, 31, 34, 43, 53, 30]),
  ([33], [2, 1, 11, 3, 4, 56, 86, 39, 102, 105, 40, 95, 21, 23, 47, 35, 31, 54]),
  ([34], [0, 1, 37]),
  ([11], [0, 59]),
  ([41], [1, 87]),
  ([53], [2, 91]),
  ([36], [1, 16, 42]),
  ([50], [1, 8, 45]),
  ([7], [1, 65]),
  ([13], [2, 69]),
  ([43], [3, 100]),
  ([57], [3, 111]),
  ([8], [3, 8, 43]),
  ([58], [1, 13, 52]),
  ([3], [1, 57]),
  ([47], [1, 110]),
  ([4], [1, 19, 46]),
  ([44], [1, 6, 54]),
  ([17], [1, 65]),
  ([15], [1, 83]),
  ([], [0, 1, 10, 52])]

theorem hrun : run (colF [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 4), (3, 8), (3, 9), (4, 10), (4, 11), (5, 6), (5, 8), (5, 11), (6, 7), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11)] 12 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26201

theorem PEqualNP.Outside.L_lib_26201 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 4), (3, 8), (3, 9), (4, 10), (4, 11), (5, 6), (5, 8), (5, 11), (6, 7), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_26201.colBridge _ 12 3 PEqualNP.Outside.L_lib_26201.steps PEqualNP.Outside.L_lib_26201.hrun
