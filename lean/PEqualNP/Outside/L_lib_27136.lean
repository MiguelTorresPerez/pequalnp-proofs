import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27136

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

def steps : List (List Nat × List Nat) := [([89, 78, 54, 42, 6, 18, 0], [39, 57, 1, 3, 32, 35, 53, 9, 7, 105, 21, 0, 23, 26, 10, 13, 64, 72, 5]),
  ([35, 8, 72, 28], [34, 70, 2, 13, 29, 60, 5]),
  ([81, 88, 95], [104, 65, 50, 28, 73, 97, 10, 75, 90, 93, 99, 16, 40, 0, 7, 33, 66, 3, 38, 11, 106, 12, 26, 80, 2, 8, 18, 46, 4]),
  ([65, 38, 0, 16], [27, 81, 3, 9, 20, 46, 5]),
  ([9, 74, 30, 28], [33, 36, 8, 9, 62, 73, 16]),
  ([79, 88, 95], [107, 68, 53, 30, 75, 99, 13, 79, 94, 97, 103, 19, 42, 1, 0, 6, 38, 41, 10, 14, 70, 108, 15]),
  ([1, 18, 44, 16], [22, 25, 8, 13, 47, 60, 9]),
  ([51, 88, 95], [4, 1, 20, 34, 70, 55, 81, 90, 96, 99, 105, 21, 44, 62, 0, 7, 3, 30, 17, 71, 110, 2, 16, 8, 43]),
  ([3, 20, 42, 16], [25, 28, 10, 15, 48, 62, 11]),
  ([63, 8, 54, 34], [74, 113, 14, 18, 40, 45, 10]),
  ([88, 95], [112, 58, 7, 4, 23, 37, 82, 2, 18, 83, 92, 98, 107, 24, 48, 66, 1, 10, 26, 32, 12, 54, 16, 0, 88, 20]),
  ([8, 64, 49, 95], [105, 102, 99, 93, 0, 50, 74, 59, 12, 9, 39, 42, 16, 1, 15, 82, 21, 61, 24, 33, 2, 38, 11]),
  ([25, 49, 95], [106, 100, 94, 1, 69, 60, 40, 61, 15, 11, 65, 5]),
  ([49, 95], [2, 70, 76, 61, 86, 0, 17, 42, 63, 1, 16, 91, 53, 19, 15, 57]),
  ([20, 95], [116, 0, 22, 109, 103, 97, 3, 71, 53, 77, 62, 17, 63, 66, 18, 21, 5, 43, 35, 15, 14, 48, 36, 39, 23, 27, 119, 86, 24, 4]),
  ([95], [63, 78, 117, 4, 54, 1, 23, 89, 107, 110, 0, 56, 65, 17, 19, 31, 43, 11, 16, 10, 79, 85, 25, 28, 38, 42, 15]),
  ([54, 56, 6, 50, 18, 0, 86], [25, 106, 24, 98, 110, 113, 15, 30]),
  ([55, 64, 13], [1, 63, 32, 118, 60, 105, 120, 25, 27, 92, 94, 23]),
  ([64, 72, 6, 28, 13, 86], [2, 64, 33, 119, 58, 34, 0, 1, 53, 122, 19, 16, 28, 57, 82, 32, 23, 115, 86, 26, 30, 111]),
  ([53, 80, 34, 72], [112, 115, 31, 32, 87, 89, 24]),
  ([28, 13, 86, 26], [4, 66, 35, 121, 60, 36, 24, 48, 78, 1, 44, 86, 20, 46, 0, 28, 102, 108, 114, 117, 19, 34]),
  ([49, 76, 18, 0, 86, 44], [103, 109, 112, 115, 118, 28, 33, 35, 42, 89, 20, 21, 52, 47, 26, 34, 93]),
  ([21, 16], [6, 63, 72, 75, 78, 24, 38, 62, 68, 37, 123, 1, 52, 82, 0, 30, 121, 36, 59, 23, 54, 57, 5, 4, 46, 88, 22, 27, 48, 89, 2]),
  ([3, 72, 34, 48, 16], [7, 40, 49, 25, 3, 69, 31, 38, 124]),
  ([18, 8, 86, 56, 44, 38, 80, 2, 34, 16], [1, 27, 17, 81, 24, 20, 38, 51, 61, 37, 25, 94, 60, 29, 33, 89, 127, 34]),
  ([8, 86, 16, 56, 44, 38, 80, 2, 34], [0, 77, 80, 32, 39, 46, 64, 25, 26, 47, 59, 34, 15, 130, 35]),
  ([80, 72, 34, 48, 16], [10, 2, 6, 34, 100, 109, 115, 118, 124, 127, 38, 41, 86, 87, 30, 55, 0]),
  ([86, 26, 88, 16], [11, 4, 41, 82, 30, 78, 6, 31, 29, 88, 74, 42]),
  ([72, 34, 16, 48], [12, 4, 1, 99, 123, 33, 36, 59, 92, 103, 121, 127, 40, 87, 0, 66, 29, 58, 32, 89, 43, 75, 30, 44, 71, 28, 34, 52, 105, 38]),
  ([38, 0, 40, 62, 16], [35, 25, 105, 39]),
  ([13, 24, 20], [14, 70, 76, 33, 45, 81, 92, 34]),
  ([53, 38, 80, 62, 16], [106, 127, 1, 44, 56]),
  ([34, 48, 16], [9, 3, 90, 99, 37, 64, 97, 103, 1, 34, 49, 76, 0, 40, 115, 121, 130, 6]),
  ([51, 2, 35, 20], [105, 102, 66, 116, 125, 128, 131, 45, 46, 100, 58, 33, 54, 40, 85, 36, 84, 90, 28, 47, 34, 70]),
  ([15, 48, 16], [1, 100, 67, 11, 51, 78, 0, 42, 109, 124, 133, 40, 110, 44, 138, 43, 68, 35, 63, 72, 6]),
  ([48, 16], [12, 2, 68, 101, 0, 37, 75, 4, 38, 63, 93, 86, 36, 16, 73]),
  ([16], [20, 13, 0, 118, 124, 127, 130, 136, 27, 51, 83, 98, 38, 52, 76, 36, 39, 60, 63, 87, 49, 15, 107, 74, 34, 26, 41, 46, 100]),
  ([5], [0, 55]),
  ([23], [1, 80]),
  ([41], [2, 84]),
  ([49, 8, 24], [0, 24, 2, 113, 131, 134, 140, 46, 55, 117, 102, 44, 70, 100, 41, 52, 71, 108, 45, 106, 112, 50, 53, 62, 66, 40]),
  ([35, 60, 58, 8], [74, 107, 42, 51, 75, 145, 50]),
  ([87, 19], [4, 94, 91, 80, 140, 1, 50, 126, 132, 135, 138, 49, 62, 42, 64, 67, 55, 113, 0, 47, 73, 109, 43, 54, 72, 101, 46]),
  ([8, 34, 19], [3, 98, 0, 57, 142, 82, 92, 2, 44, 51, 77, 117, 132, 33, 49, 52, 119, 148, 53]),
  ([34, 19], [4, 99, 1, 58, 143, 93, 0, 73, 76, 79, 48, 49, 104, 108, 111, 56, 136, 52, 117, 132, 50, 53, 121, 149, 54]),
  ([63, 20], [6, 5, 48, 0, 100, 2, 59, 144, 68, 122, 11, 51, 53, 118]),
  ([20], [7, 8, 6, 49, 101, 3, 60, 145, 1, 112, 118, 0, 56, 68, 122, 46, 52, 72, 120, 59, 54, 140]),
  ([27], [0, 97]),
  ([45], [1, 101]),
  ([87], [2, 105]),
  ([61, 35], [12, 10, 0, 122, 83, 72, 126, 153, 50, 56, 76, 124, 63, 144, 58, 140, 149, 59, 64, 85, 87, 51]),
  ([35], [13, 11, 2, 117, 123, 0, 61, 74, 128, 51, 57, 70, 76, 124, 58, 64, 135, 146, 59]),
  ([19], [0, 7]),
  ([51, 60], [37, 5, 1, 142, 145, 154, 68, 114, 57, 83, 113, 65, 120, 58, 85, 118, 54, 63, 87, 158, 62]),
  ([49, 60], [14, 4, 127, 142, 151, 60, 68, 131, 93, 64, 159, 63, 89, 13, 55, 82]),
  ([53], [6, 5, 17, 3, 7, 139, 151, 154, 62, 69, 74, 92, 55, 81, 68, 35, 125, 113, 60, 59, 87, 85, 56]),
  ([60], [0, 2, 1, 64]),
  ([1], [0, 79]),
  ([31], [1, 122]),
  ([37], [2, 135]),
  ([55], [3, 163]),
  ([32], [2, 9, 66]),
  ([38], [2, 22, 68]),
  ([9], [1, 95]),
  ([51], [1, 138]),
  ([48], [0, 9, 73]),
  ([43], [0, 148]),
  ([79], [1, 161]),
  ([85], [2, 165]),
  ([24], [3, 5, 28]),
  ([88], [1, 20, 84]),
  ([7], [1, 99]),
  ([], [0, 1, 5, 14, 19, 11, 4, 71])]

theorem hrun : run (colF [(0, 2), (0, 7), (0, 10), (0, 13), (1, 4), (1, 5), (1, 9), (1, 14), (2, 3), (2, 6), (2, 15), (3, 4), (3, 7), (3, 14), (4, 12), (4, 15), (5, 10), (5, 12), (5, 13), (6, 8), (6, 10), (6, 11), (7, 8), (7, 11), (8, 9), (8, 12), (8, 13), (8, 14), (8, 15), (9, 10), (11, 14)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27136

theorem PEqualNP.Outside.L_lib_27136 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 10), (0, 13), (1, 4), (1, 5), (1, 9), (1, 14), (2, 3), (2, 6), (2, 15), (3, 4), (3, 7), (3, 14), (4, 12), (4, 15), (5, 10), (5, 12), (5, 13), (6, 8), (6, 10), (6, 11), (7, 8), (7, 11), (8, 9), (8, 12), (8, 13), (8, 14), (8, 15), (9, 10), (11, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27136.colBridge _ 16 3 PEqualNP.Outside.L_lib_27136.steps PEqualNP.Outside.L_lib_27136.hrun
