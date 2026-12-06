import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27122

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

def steps : List (List Nat × List Nat) := [([71, 54, 30, 24, 0], [68, 92, 98, 5, 9, 37, 64, 4, 17, 35, 0, 1, 25, 39, 10]),
  ([61, 70, 30, 54, 46], [40, 97, 12, 68, 80, 92, 6, 8, 10, 39, 61, 66, 2, 5, 35]),
  ([63, 70, 12, 0, 46], [27, 42, 99, 2, 13, 19, 80, 9, 45, 63, 4, 6, 34, 35, 3]),
  ([70, 73, 79, 89], [72, 51, 96, 30, 86, 80, 1, 0, 13, 29, 3, 19, 22, 9, 75, 14, 82, 94, 10, 12, 63, 68, 7]),
  ([73, 79, 89], [97, 31, 87, 52, 73, 0, 72, 3, 9, 37, 64, 41, 11, 5, 47, 36, 6]),
  ([45, 70, 32, 0, 40], [66, 84, 16, 71, 77, 101, 10, 11, 43, 24, 5, 22, 31, 9, 15, 38, 45, 6]),
  ([79, 89], [107, 89, 83, 33, 63, 99, 1, 18, 55, 61, 76, 9, 59, 0, 13, 48, 66, 84, 8, 3, 17, 38, 97, 15, 71, 10, 22, 40, 6, 7, 32, 45, 16]),
  ([43, 70, 89], [111, 0, 20, 35, 108, 84, 49, 67, 85, 18, 74, 80, 104, 13, 25, 7, 24, 33, 11, 17, 41, 46, 8, 39, 45, 9, 12, 56, 76, 19]),
  ([70, 89], [112, 1, 21, 102, 36, 109, 91, 85, 0, 15, 69, 87, 19, 98, 104, 17, 73, 12, 23, 8, 2, 34, 78, 18, 20, 5, 56]),
  ([29, 89], [0, 77, 110, 113, 2, 22, 67, 62, 12, 63, 21, 79, 14, 45, 107, 37, 26, 44, 9, 10, 33, 49, 19]),
  ([89], [93, 111, 114, 3, 23, 68, 104, 1, 63, 78, 102, 13, 19, 64, 73, 22, 59, 80, 15, 46, 0, 14, 44, 71, 11, 17, 42, 52, 12]),
  ([71, 44, 36], [0, 85, 91, 17, 18, 87, 92, 25]),
  ([27, 63, 1], [1, 109, 52, 39, 30, 73, 76, 0, 23, 63, 78, 90, 102, 19, 21, 107, 25, 70, 115, 15, 26, 68, 111, 24, 56, 61, 82, 14, 17, 42, 50, 13]),
  ([67, 12, 58, 46, 78], [2, 64, 91, 103, 20, 22, 56, 95, 107, 15, 27, 26, 63, 112, 72, 25, 16, 68]),
  ([63, 1, 24], [3, 41, 32, 54, 111, 1, 18, 49, 76, 79, 15, 44, 50, 0, 25, 82, 2, 19, 57, 96, 84, 16, 28, 64, 113, 26]),
  ([45, 46, 1, 24], [4, 39, 0, 25, 113, 56, 42, 76, 94, 97, 19, 26, 29, 80, 66, 81, 105, 1, 114, 24, 45, 109, 16, 28, 52, 74, 20, 18, 86, 70, 27]),
  ([43, 70, 10, 78, 48], [5, 58, 94, 97, 27, 30, 68, 83, 101, 116, 119, 24, 29, 63, 75, 18, 19, 47, 70, 17, 28, 52, 87, 21]),
  ([46, 1, 24], [38, 44, 41, 2, 27, 58, 115, 0, 1, 24]),
  ([83, 74, 30, 56, 70], [77, 113, 27, 108, 29, 70, 85, 21, 23, 72, 89, 30]),
  ([1, 24], [8, 43, 46, 4, 29, 60, 117, 1, 63, 81, 23, 53, 83, 20, 49, 55, 21, 68, 0, 32, 77, 122, 33, 118, 31, 75, 90, 22, 24, 70, 86, 30]),
  ([15, 67, 24], [104, 98, 0, 63, 66, 27, 28, 82, 43, 24, 20, 36]),
  ([67, 7, 70, 24], [60, 51, 1, 105, 0, 23, 65, 68, 18, 29, 31, 43, 47, 21]),
  ([7, 70, 24], [11, 2, 58, 61, 0, 33, 101, 113, 119, 32, 48, 22, 38, 50, 26, 84, 87, 29, 31, 103, 115, 36, 35, 122, 3]),
  ([29, 43, 56, 6, 70], [12, 104, 37, 126, 123, 65, 58, 88, 24, 32, 54, 116, 25, 36, 73, 4, 35, 92]),
  ([43, 69, 70, 24], [13, 115, 91, 76, 1, 4, 105, 38, 124, 127, 0, 28, 40, 58, 24, 25, 53, 62, 37, 29, 81, 93, 27, 36, 80]),
  ([69, 70, 24], [14, 2, 5, 77, 92, 98, 104, 0, 32, 87, 29, 41, 59, 25, 26, 45, 54, 63, 31, 30, 100, 94, 39, 125, 128, 37, 38, 81, 82, 28]),
  ([47, 70, 24], [15, 0, 37, 5, 98, 92, 77, 3, 6, 70, 88, 28, 30, 74, 42, 60, 26, 27, 46, 55, 64, 32, 31, 102, 96, 40, 38, 128, 82, 39, 29, 84]),
  ([70, 24], [16, 7, 4, 1, 38, 78, 93, 105, 0, 34, 88, 109, 31, 41, 44, 62, 126, 129, 27, 28, 55, 64, 40, 32, 86, 98, 30, 39, 82]),
  ([29, 6, 24], [17, 0, 114, 102, 96, 8, 45, 63, 28, 29, 47, 50, 59, 65, 34, 36, 33, 103, 73, 97, 42, 30, 128, 78, 40]),
  ([27, 24], [18, 1, 121, 9, 45, 90, 93, 29, 17, 38, 58, 104, 122, 43, 42, 132]),
  ([24], [10, 2, 128, 0, 34, 47, 1, 30, 69, 55, 40]),
  ([1], [0, 46]),
  ([7], [1, 65]),
  ([43], [2, 93]),
  ([55], [3, 97]),
  ([85, 3], [0, 2, 63, 60, 54, 110, 134, 137, 41, 48, 109, 94, 130, 44, 126, 46, 86, 101, 131, 38, 45, 90, 76, 47, 36, 106, 72, 40]),
  ([67, 3], [25, 2, 3, 0, 50, 118, 43, 80, 136, 61, 102, 132, 46, 77, 37, 67, 73, 38, 41, 84, 107, 48]),
  ([3], [26, 3, 2, 4, 65, 1, 51, 119, 137, 44, 81, 117, 0, 48, 89, 104, 128, 46, 132, 50, 94, 40, 93, 49, 85, 106, 39, 42, 68, 75, 38]),
  ([4], [0, 6, 38]),
  ([41], [0, 59]),
  ([65], [1, 66]),
  ([83], [2, 70]),
  ([73, 30, 70], [31, 2, 8, 9, 90, 141, 56, 118, 124, 48, 49, 114, 86, 53, 44, 109, 73, 47, 43, 80]),
  ([30, 74, 70], [3, 1, 32, 0, 55, 99, 114, 48, 110, 54, 94, 115, 46, 49, 101, 119, 56, 57, 145]),
  ([74, 70], [33, 2, 4, 0, 110, 113, 55, 56, 96, 117, 100, 47, 50, 101, 119, 57, 58, 147]),
  ([70], [34, 5, 4, 12, 0, 115, 145, 59, 120, 51, 118, 56, 111, 141, 50, 55, 83, 85, 46]),
  ([47], [0, 126]),
  ([59], [1, 139]),
  ([44], [1, 14, 55]),
  ([56], [1, 14, 58]),
  ([87], [1, 132]),
  ([81], [1, 145]),
  ([84], [1, 41, 66]),
  ([78], [1, 11, 66]),
  ([], [0, 1, 156])]

theorem hrun : run (colF [(0, 4), (0, 6), (0, 8), (0, 10), (0, 13), (1, 2), (1, 4), (1, 5), (1, 10), (2, 7), (2, 8), (2, 12), (3, 11), (3, 12), (3, 13), (4, 7), (4, 9), (5, 11), (5, 12), (6, 11), (6, 14), (7, 11), (7, 14), (8, 11), (8, 14), (9, 11), (9, 13), (10, 11), (12, 14), (13, 14)] 15 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27122

theorem PEqualNP.Outside.L_lib_27122 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 8), (0, 10), (0, 13), (1, 2), (1, 4), (1, 5), (1, 10), (2, 7), (2, 8), (2, 12), (3, 11), (3, 12), (3, 13), (4, 7), (4, 9), (5, 11), (5, 12), (6, 11), (6, 14), (7, 11), (7, 14), (8, 11), (8, 14), (9, 11), (9, 13), (10, 11), (12, 14), (13, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27122.colBridge _ 15 3 PEqualNP.Outside.L_lib_27122.steps PEqualNP.Outside.L_lib_27122.hrun
