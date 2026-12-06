import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27132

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

def steps : List (List Nat × List Nat) := [([77, 0, 54, 42], [27, 93, 96, 0, 9, 20, 23, 68, 7, 10, 66, 70, 4]),
  ([49, 95], [82, 64, 74, 86, 6, 30, 39, 78, 15, 37, 100, 103, 2, 32, 12, 54, 4, 44, 47, 50, 56, 59, 14, 84, 7, 43, 3, 17, 0, 13, 27, 93, 96, 1, 10, 22, 25, 70, 8, 11, 66, 71, 5]),
  ([73, 95], [83, 92, 0, 10, 76, 7, 39, 65, 88, 78, 16, 101, 30, 38, 3, 34, 13, 54, 5, 46, 104, 61, 15, 84, 8, 44, 4, 19, 52, 49, 27, 93, 96, 2, 11, 23, 26, 71, 9, 12, 66, 73, 6]),
  ([95], [66, 84, 93, 1, 11, 77, 89, 8, 31, 40, 79, 17, 39, 102, 105, 4, 35, 14, 55, 6, 47, 50, 53, 59, 62, 16, 85, 9, 45, 5, 20, 0, 15, 30, 96, 99, 3, 12, 22, 25, 70, 10, 13, 69, 74, 7]),
  ([55, 42, 26, 22], [53, 71, 7, 8, 51, 70, 11]),
  ([49, 32, 78, 36, 12], [78, 90, 10, 44, 83, 7, 19, 46, 106, 11, 18, 89]),
  ([63, 77], [2, 99, 63, 33, 29, 77, 6, 22, 25, 1, 15, 56, 9, 49, 58, 64, 67, 21, 86, 95, 0, 14, 81, 93, 11, 34, 82, 20, 41, 104, 7, 17, 39]),
  ([19, 77], [103, 0, 17, 29, 53, 56, 6]),
  ([33, 21], [4, 70, 23, 96, 61, 37, 82, 85, 16, 95, 22, 42, 105, 9, 19, 41]),
  ([77], [5, 36, 66, 105, 2, 19, 31, 9, 26, 1, 12, 53, 68, 71, 24, 88, 97, 0, 14, 48, 84, 87, 11, 17, 49, 95, 15, 23, 93, 109, 22]),
  ([51, 18], [6, 0, 84, 96, 99, 25, 89, 15, 40, 49, 88, 24, 44, 107, 110, 11, 42, 21, 64, 13, 54, 57, 60, 66, 69, 22, 23, 35, 101, 104, 94, 19, 16, 79, 50, 12, 27, 10, 31, 34, 17, 20, 74, 81, 14]),
  ([49, 18], [7, 84, 96, 99, 26, 73, 91, 14, 16, 65, 41, 89, 25, 46, 109, 12, 22, 42]),
  ([3, 23], [2, 63, 60, 32, 35, 38, 19, 24, 76, 103, 106, 21, 22, 80, 84, 16]),
  ([31, 18], [9, 3, 2, 1, 21, 100, 50, 89, 92, 27, 28, 114, 75, 16, 58, 61, 64, 73, 26, 95, 19, 54, 15, 31, 0, 13, 32, 35, 38, 20, 25, 78, 105, 108, 22, 23, 80, 85, 17]),
  ([18], [4, 3, 2, 22, 89, 101, 0, 19, 52, 91, 5, 28, 17, 114, 59, 62, 65, 74, 1, 27, 97, 20, 54, 16, 32, 14, 33, 36, 39, 21, 26, 79, 106, 109, 23, 24, 81, 86, 18]),
  ([37], [0, 58]),
  ([43], [1, 62]),
  ([55], [2, 66]),
  ([67], [3, 70]),
  ([73], [4, 74]),
  ([79], [5, 78]),
  ([91], [6, 82]),
  ([74], [2, 12, 34]),
  ([92], [1, 19, 38]),
  ([3], [1, 50]),
  ([57], [2, 117]),
  ([63], [3, 121]),
  ([33], [3, 107]),
  ([51], [4, 117]),
  ([58], [3, 11, 38]),
  ([29], [0, 99]),
  ([53], [3, 12, 106, 118, 36, 59, 107, 45, 66, 129, 32, 42, 64]),
  ([48], [0, 3, 40]),
  ([12], [0, 5, 17, 12, 27]),
  ([1], [0, 50]),
  ([4], [0, 10, 35]),
  ([47], [0, 57]),
  ([65], [1, 61]),
  ([44], [1, 21, 45]),
  ([60], [1, 12, 49]),
  ([27], [1, 105]),
  ([25], [1, 111]),
  ([], [0, 1, 11, 46])]

theorem hrun : run (colF [(0, 2), (0, 7), (0, 10), (0, 12), (1, 5), (1, 11), (1, 14), (2, 5), (2, 6), (3, 6), (3, 7), (3, 9), (3, 11), (3, 12), (3, 13), (3, 15), (4, 7), (4, 9), (4, 10), (5, 8), (5, 14), (5, 15), (6, 13), (8, 14), (8, 15), (9, 12), (10, 12), (11, 14), (13, 14)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27132

theorem PEqualNP.Outside.L_lib_27132 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 10), (0, 12), (1, 5), (1, 11), (1, 14), (2, 5), (2, 6), (3, 6), (3, 7), (3, 9), (3, 11), (3, 12), (3, 13), (3, 15), (4, 7), (4, 9), (4, 10), (5, 8), (5, 14), (5, 15), (6, 13), (8, 14), (8, 15), (9, 12), (10, 12), (11, 14), (13, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27132.colBridge _ 16 3 PEqualNP.Outside.L_lib_27132.steps PEqualNP.Outside.L_lib_27132.hrun
