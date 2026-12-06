import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27128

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

def steps : List (List Nat × List Nat) := [([89, 48, 0], [27, 87, 0, 8, 23]),
  ([61, 88, 40], [83, 92, 15, 27, 66, 87, 7, 9, 20, 25, 1]),
  ([88, 95], [98, 71, 0, 12, 85, 94, 16, 27, 66, 87, 8, 10, 22, 26, 2]),
  ([81, 46, 70], [83, 104, 10, 14, 76]),
  ([67, 46, 76], [77, 101, 11, 16, 81]),
  ([46, 11], [44, 41, 0, 16, 79, 103, 12, 17, 81]),
  ([69, 82, 58, 22, 76], [104, 107, 18, 19, 94, 58, 15, 9, 56]),
  ([63, 95], [4, 94, 34, 76, 70, 66, 90, 15, 29, 38, 7, 24, 27, 8, 13, 37, 43, 46, 53, 11, 62, 12, 51, 9, 49, 1, 79, 88, 0, 18, 104, 107, 19, 20, 96, 60, 16, 10, 56]),
  ([95], [71, 77, 104, 5, 95, 0, 18, 66, 90, 7, 16, 24, 27, 40, 14, 9, 55, 38, 44, 47, 2, 12, 80, 89, 64, 13, 51, 10, 50, 1, 19, 105, 108, 20, 21, 97, 61, 17, 11, 57]),
  ([61, 11], [0, 42, 27, 91, 100, 103, 17, 24, 32, 95, 77, 9, 23, 28, 75, 15]),
  ([51, 11], [0, 28, 33, 93, 96, 10, 20, 35, 103, 24]),
  ([11], [2, 29, 44, 1, 0, 19, 33, 96, 11, 31, 37, 25, 77, 104, 17, 21, 78, 106, 26]),
  ([53, 60, 12, 88, 24, 0], [3, 36, 96, 12, 22, 32, 38, 71, 107, 26, 16, 27, 76, 69, 73, 18, 17, 60, 56, 14]),
  ([60, 12, 48, 24, 0], [4, 12, 0, 21, 36, 96, 99, 13, 23, 27, 34, 73, 77, 17, 19, 69, 60, 81, 15, 28, 58, 74, 18]),
  ([7, 68, 82], [30, 42, 45, 48, 51, 13, 25, 89, 113, 26, 91, 103, 21, 84, 93, 23, 27, 65, 67, 17, 54, 0, 105, 12, 28, 35, 40, 14]),
  ([46, 81, 74], [95, 11, 22, 114, 91, 27]),
  ([47, 74, 68], [91, 94, 27, 28, 113]),
  ([61, 14, 50, 26], [8, 75, 99, 111, 21, 25, 32, 74, 104, 79, 22, 15, 60, 65, 19]),
  ([53, 88, 60, 2], [42, 102, 18, 28, 43, 110, 32]),
  ([88, 14, 50, 26, 2], [10, 1, 0, 27, 41, 104, 19, 33, 40, 84, 111, 25, 29, 65, 86, 79, 21, 34, 23, 64, 81, 74, 24]),
  ([14, 2, 50, 26], [0, 47, 107, 20, 28, 42]),
  ([68, 82], [9, 6, 22, 38, 50, 53, 59, 4, 5, 34, 73, 100, 121, 28, 32, 92, 120, 33, 109, 30, 72, 24, 62, 0]),
  ([82], [10, 0, 57, 96, 120, 123, 23, 35, 59, 101, 34, 29, 100]),
  ([23], [0, 77]),
  ([47], [1, 105]),
  ([71], [2, 127]),
  ([14, 26, 50], [1, 2, 0, 14, 8, 5, 43, 27, 42, 54, 57, 60, 63, 12, 37, 66, 100, 124, 29, 33, 38, 76, 96, 116, 35]),
  ([3, 12], [15, 44, 53, 28, 43, 55, 58, 13, 26, 118, 41]),
  ([7, 2, 50], [44, 59, 28, 36, 52]),
  ([19, 50], [17, 3, 4, 69, 78, 1, 0, 30, 64, 40, 102, 24, 36, 119, 100, 38]),
  ([14, 50], [18, 3, 59, 89, 31, 46, 61, 1, 29, 38, 56, 44, 114, 121, 40]),
  ([50], [7, 1, 34, 72, 0]),
  ([3], [0, 55]),
  ([9], [1, 65]),
  ([6], [0, 22, 35]),
  ([1], [0, 51]),
  ([25], [1, 64]),
  ([49], [2, 68]),
  ([67], [3, 72]),
  ([73], [4, 76]),
  ([4], [4, 7, 40]),
  ([89], [3, 5, 40]),
  ([68], [3, 16, 53]),
  ([41], [2, 64]),
  ([45], [1, 118]),
  ([75], [2, 143]),
  ([61], [2, 4, 44]),
  ([42], [2, 22, 54]),
  ([76], [2, 8, 60]),
  ([12], [2, 12, 11, 13, 35]),
  ([55], [2, 120]),
  ([59], [2, 141]),
  ([19], [2, 92]),
  ([56], [1, 2, 62]),
  ([20], [1, 30, 57]),
  ([], [0, 1, 105])]

theorem hrun : run (colF [(0, 1), (0, 6), (0, 8), (0, 14), (1, 4), (1, 8), (1, 11), (1, 12), (2, 3), (2, 5), (2, 6), (3, 9), (3, 13), (4, 5), (4, 10), (5, 15), (6, 14), (6, 15), (7, 9), (7, 11), (7, 12), (7, 13), (8, 10), (8, 14), (9, 12), (10, 14), (10, 15), (11, 12), (11, 13)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27128

theorem PEqualNP.Outside.L_lib_27128 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 8), (0, 14), (1, 4), (1, 8), (1, 11), (1, 12), (2, 3), (2, 5), (2, 6), (3, 9), (3, 13), (4, 5), (4, 10), (5, 15), (6, 14), (6, 15), (7, 9), (7, 11), (7, 12), (7, 13), (8, 10), (8, 14), (9, 12), (10, 14), (10, 15), (11, 12), (11, 13)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27128.colBridge _ 16 3 PEqualNP.Outside.L_lib_27128.steps PEqualNP.Outside.L_lib_27128.hrun
