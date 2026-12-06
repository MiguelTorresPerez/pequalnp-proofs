import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27130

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

def steps : List (List Nat × List Nat) := [([83, 36, 51], [56, 32, 42, 75, 1, 6, 28, 34, 68, 4, 9, 60]),
  ([21, 4, 16], [21, 45, 1, 3, 17]),
  ([41, 16], [29, 53, 0, 5, 21, 45, 2, 4, 19]),
  ([19, 89], [51, 0, 102, 52, 55, 9, 13, 74]),
  ([21, 89], [52, 1, 103, 54, 57, 10, 14, 74]),
  ([37, 80, 74, 26, 8, 42], [72, 78, 18, 47, 6, 33, 42, 9, 17, 65, 89, 14, 12, 82]),
  ([19, 41, 34], [3, 54, 78, 33, 25, 58, 6, 16, 29, 104, 11, 20, 67]),
  ([41, 34], [34, 58, 79, 4, 55, 0, 10, 27, 60, 7, 17, 29, 104, 12, 21, 69]),
  ([51, 37, 70], [40, 64, 94, 97, 100, 19, 2, 87]),
  ([29, 6, 54], [39, 69, 10, 18, 44]),
  ([37, 95], [112, 106, 77, 1, 18, 41, 65, 0, 14, 39, 69, 11, 19, 46]),
  ([27, 95], [77, 3, 0, 17, 85, 107, 40, 67, 19, 42, 102, 12, 24, 53]),
  ([11, 95], [0, 78, 4, 1, 18, 80, 42, 48, 16, 21, 70]),
  ([7, 95], [1, 79, 5, 2, 19, 81, 41, 47, 17, 22, 73]),
  ([95], [110, 116, 2, 1, 0, 15, 46, 52, 22, 69, 99, 102, 18, 25, 26, 4, 94, 98, 90, 21]),
  ([19, 88, 2, 32], [34, 58, 15, 33, 39, 17, 20, 62, 76, 29]),
  ([88, 62, 20, 2, 32], [0, 19, 37, 61, 70, 16, 26, 32, 113, 18, 30, 63]),
  ([62, 32, 20, 2], [0, 80, 13, 22, 20, 39, 38, 17]),
  ([55, 10, 26], [3, 52, 76, 85, 19, 22, 50, 59, 75, 26, 109, 112, 31, 33, 93, 83, 24, 44, 68, 89, 0]),
  ([23, 60, 0, 30], [40, 64, 73, 19, 29, 36, 42, 117, 21, 24, 65, 82, 33]),
  ([7, 26], [5, 48, 51, 60, 24, 77, 28, 112, 115, 33, 35, 19, 84, 45, 69, 90, 0, 23, 40, 64, 15, 20, 38, 44, 22, 25, 66, 82, 34]),
  ([10, 26], [6, 0, 2, 22, 11, 53, 56, 59, 62, 25, 30, 76, 90, 99, 29, 108, 111, 114, 33, 34, 103, 94, 28, 27, 101, 47, 71, 92, 32, 3, 121, 86, 36]),
  ([26], [7, 0, 52, 55, 58, 61, 26, 77, 80, 30, 31, 108, 111, 117, 99, 34, 37, 104, 122, 29, 33, 103]),
  ([9], [0, 52]),
  ([51], [1, 80]),
  ([57], [2, 84]),
  ([91, 20], [1, 2, 0, 90, 120, 34, 59, 119, 27, 60, 66, 35, 39, 95, 100, 32, 51, 75, 96, 29, 6]),
  ([55, 68], [3, 2, 61, 103, 28, 60, 66, 35, 112, 115, 38, 39, 108, 110, 34]),
  ([68], [2, 4, 3, 0, 37, 64, 106, 29, 59, 65, 36, 115, 118, 39, 40, 107, 111, 35]),
  ([93], [0, 130]),
  ([90], [0, 15, 45]),
  ([31], [0, 95]),
  ([49], [1, 126]),
  ([20], [2, 6]),
  ([52], [1, 9, 42]),
  ([3], [1, 55]),
  ([15], [2, 80]),
  ([39], [3, 87]),
  ([89], [4, 33]),
  ([11], [4, 72]),
  ([6], [0, 16, 41]),
  ([55], [0, 75]),
  ([58], [0, 16, 51]),
  ([41], [0, 112]),
  ([36], [0, 6, 50]),
  ([1], [0, 70]),
  ([4], [0, 10, 46]),
  ([17], [0, 65]),
  ([35], [1, 72]),
  ([12], [1, 12, 51]),
  ([32], [1, 18, 55]),
  ([85], [1, 97]),
  ([87], [1, 114]),
  ([], [0, 1, 14, 67])]

theorem hrun : run (colF [(0, 2), (0, 3), (0, 5), (0, 6), (1, 4), (1, 8), (1, 9), (1, 12), (1, 13), (2, 3), (2, 14), (3, 6), (3, 10), (4, 8), (4, 9), (5, 14), (5, 15), (6, 9), (6, 10), (6, 13), (7, 9), (7, 11), (7, 12), (8, 11), (8, 12), (8, 13), (8, 15), (10, 14), (11, 15)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27130

theorem PEqualNP.Outside.L_lib_27130 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 5), (0, 6), (1, 4), (1, 8), (1, 9), (1, 12), (1, 13), (2, 3), (2, 14), (3, 6), (3, 10), (4, 8), (4, 9), (5, 14), (5, 15), (6, 9), (6, 10), (6, 13), (7, 9), (7, 11), (7, 12), (8, 11), (8, 12), (8, 13), (8, 15), (10, 14), (11, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27130.colBridge _ 16 3 PEqualNP.Outside.L_lib_27130.steps PEqualNP.Outside.L_lib_27130.hrun
