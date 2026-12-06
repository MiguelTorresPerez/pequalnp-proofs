import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27129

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

def steps : List (List Nat × List Nat) := [([11, 54, 66], [36, 42, 9, 11, 86]),
  ([89, 9], [39, 33, 67, 97, 6, 11, 62]),
  ([9, 95], [104, 86, 37, 43, 46, 15, 75, 93, 11, 74, 89, 8, 13, 70, 81, 10]),
  ([7, 95], [105, 87, 37, 43, 46, 16, 77, 95, 12, 75, 90, 9, 14, 70, 83, 11]),
  ([61, 88, 34], [65, 98, 9, 18, 69]),
  ([88, 11], [44, 38, 0, 15, 67, 100, 10, 19, 69]),
  ([63, 46, 11], [0, 30, 39, 33, 68, 83, 11, 13, 61, 25, 9, 6, 23]),
  ([46, 11], [1, 31, 46, 40, 34, 0, 17, 68, 83, 12, 14, 63, 27, 10, 7, 23]),
  ([69, 95], [5, 4, 9, 0, 59, 44, 38, 107, 67, 94, 12, 17, 54, 96, 10, 20, 61]),
  ([95], [108, 6, 5, 10, 39, 45, 51, 1, 60, 0, 20, 67, 94, 13, 18, 56, 98, 11, 21, 61]),
  ([25, 54, 8], [38, 68, 11, 9]),
  ([29, 8, 68], [41, 71, 12, 22, 51]),
  ([65, 7, 42], [43, 37, 75, 90, 108, 17, 19, 68, 77, 32, 15, 26, 30, 34, 12]),
  ([7, 42], [38, 44, 50, 0, 23, 75, 90, 108, 18, 20, 70, 79, 34, 16, 27, 30, 35, 13]),
  ([54, 28, 80, 38, 8, 16], [4, 3, 18, 61, 16, 63, 0, 15, 59, 13, 27, 93, 87, 114, 20, 29, 83, 97, 22]),
  ([28, 80, 16, 38, 8], [0, 49, 106, 16, 28, 60]),
  ([57, 68, 16], [51, 87, 108, 4, 0]),
  ([47, 9], [15, 55, 43, 38, 95, 27, 111, 12, 31, 74, 40, 20, 17, 33]),
  ([55, 68, 16], [52, 103, 29, 60, 78, 19, 44, 47, 50, 56, 16, 22, 64, 20, 68, 0, 25, 37, 94, 28, 81, 23, 73, 82, 21, 32, 36, 41, 18]),
  ([68, 16], [9, 2, 0, 28, 55, 106, 109, 112, 30, 59, 20, 45, 51, 57, 63, 17, 1, 32, 119, 34, 117, 31, 71, 21, 69, 26, 38, 95, 29, 82, 24, 74, 83, 22, 33, 37, 42, 19]),
  ([7, 16], [10, 0, 106, 54, 63, 6, 29, 69, 110, 113, 22, 33, 73, 121, 32, 35, 117]),
  ([16], [11, 1, 62, 101, 107, 0, 22, 57, 66, 30, 91, 112, 34, 95, 122, 27, 36, 90, 103, 29]),
  ([29], [0, 70]),
  ([47], [1, 74]),
  ([77], [2, 78]),
  ([11], [1, 17]),
  ([7], [3, 1, 16, 54, 60, 66, 69, 30, 85, 37, 107, 113, 35, 97, 115, 118, 38, 39, 123, 101, 41, 32, 109, 93, 34]),
  ([8], [0, 1, 28]),
  ([27], [0, 57]),
  ([57], [1, 64]),
  ([69], [2, 71]),
  ([81], [3, 75]),
  ([24], [3, 9, 36]),
  ([67], [0, 91]),
  ([70], [0, 3, 45]),
  ([53], [0, 116]),
  ([59], [1, 123]),
  ([54], [0, 7, 46]),
  ([37], [0, 108]),
  ([73], [1, 127]),
  ([79], [2, 131]),
  ([74], [1, 16, 53]),
  ([82], [1, 10, 55]),
  ([93], [1, 141]),
  ([41], [1, 119]),
  ([90], [1, 35, 60]),
  ([38], [1, 7, 52]),
  ([49], [1, 129]),
  ([51], [1, 116]),
  ([], [1, 0, 13, 57])]

theorem hrun : run (colF [(0, 3), (0, 7), (0, 14), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10), (1, 11), (1, 13), (2, 4), (2, 7), (2, 12), (3, 5), (4, 11), (5, 10), (5, 14), (6, 8), (6, 9), (6, 13), (7, 10), (8, 11), (8, 15), (9, 11), (9, 12), (9, 13), (10, 14), (12, 15), (13, 15)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27129

theorem PEqualNP.Outside.L_lib_27129 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 7), (0, 14), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10), (1, 11), (1, 13), (2, 4), (2, 7), (2, 12), (3, 5), (4, 11), (5, 10), (5, 14), (6, 8), (6, 9), (6, 13), (7, 10), (8, 11), (8, 15), (9, 11), (9, 12), (9, 13), (10, 14), (12, 15), (13, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27129.colBridge _ 16 3 PEqualNP.Outside.L_lib_27129.steps PEqualNP.Outside.L_lib_27129.hrun
