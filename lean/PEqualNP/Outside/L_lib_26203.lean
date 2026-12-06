import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26203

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

def steps : List (List Nat × List Nat) := [([59, 6, 24, 48, 12], [58, 67, 4, 2, 45, 36, 8, 1, 34]),
  ([51, 58, 65], [71, 29, 20, 13, 34, 61, 7, 4, 21, 63, 51, 10, 67, 3, 26, 38, 1, 2, 16, 54, 8]),
  ([49, 58, 65], [72, 30, 21, 13, 34, 61, 8, 5, 23, 65, 53, 11, 67, 4, 27, 39, 2, 3, 16, 56, 9]),
  ([45, 28, 10, 58, 40], [18, 45, 57, 7, 4, 59, 38, 12, 66, 69, 9, 5, 23, 28, 3]),
  ([58, 65], [74, 32, 2, 1, 12, 38, 50, 0, 11, 18, 45, 57, 8, 5, 61, 40, 13, 66, 69, 10, 6, 25, 29, 4]),
  ([43, 65], [0, 54, 24, 34, 46, 58, 10, 44, 8, 55, 64, 4]),
  ([65], [25, 34, 1, 55, 64, 73, 0, 13, 36, 48, 60, 11, 10, 44, 50, 9, 57, 66, 8, 14, 41, 40, 7]),
  ([21, 48, 13, 42, 40], [0, 42, 30, 25, 67, 17, 15, 75, 41, 13, 8, 28, 61, 7, 14, 23]),
  ([51, 6, 42, 40], [1, 20, 41, 14, 9, 76, 63, 18, 15, 35]),
  ([48, 13, 42, 40], [44, 0, 59, 1, 17, 12, 70]),
  ([13, 42, 59], [74, 68, 33, 0, 21, 54, 16, 14, 31, 52, 10, 17, 26]),
  ([49, 8, 42, 28], [43, 55, 12, 15, 66, 53, 18]),
  ([61, 48, 20, 40], [29, 80, 15, 18, 73, 24, 20]),
  ([42, 59], [6, 80, 77, 71, 2, 15, 37, 49, 64, 1, 0, 23, 40, 82, 20, 19, 29, 33, 13]),
  ([59], [7, 72, 78, 0, 40, 55, 67, 24, 18, 32, 83, 59, 20, 25, 13, 22, 64, 75, 17]),
  ([27, 48, 38], [0, 60, 72, 23, 24, 28, 77, 21]),
  ([57, 16, 43], [9, 42, 26, 34, 45, 64, 82, 21, 18, 56, 66, 19]),
  ([16, 43], [10, 2, 43, 27, 86, 31, 0, 26, 79, 82, 23, 19, 39, 41, 17]),
  ([43], [11, 44, 59, 71, 28, 36, 87, 0, 55, 70, 19, 21, 51, 77, 26, 2, 64, 22]),
  ([40, 17, 55], [12, 0, 4, 71, 56, 81, 66, 25, 31, 88, 29, 36, 22, 58, 24, 50, 26, 73, 15, 20, 65, 51, 27]),
  ([49, 17, 30], [1, 72, 57, 52, 79, 21, 23, 74, 59, 27, 25, 51]),
  ([17, 55], [2, 14, 77, 68, 73, 1, 34, 0, 29, 66, 81, 25, 24, 64, 38, 28, 31, 48]),
  ([19, 24], [15, 3, 39, 81, 32, 49, 91, 29, 6, 65, 26]),
  ([55], [4, 70, 79, 88, 1, 25, 59, 74, 0, 26, 63, 84, 28, 53, 30, 66, 27, 11, 68, 31]),
  ([56], [0, 9, 33]),
  ([33], [0, 73]),
  ([27], [1, 83]),
  ([39], [2, 90]),
  ([15], [3, 94]),
  ([23, 10, 48], [0, 81, 90, 31, 37, 64, 62, 30]),
  ([21, 48], [23, 2, 48, 90, 40, 38, 98, 43, 36]),
  ([48, 18], [2, 12, 0, 34, 83, 1, 33, 86, 54, 21, 38, 53, 46, 31]),
  ([49], [4, 5, 13, 3, 43, 64, 76, 38, 36, 54, 75, 39, 47, 86, 32, 33, 55, 69, 34]),
  ([18], [0, 1]),
  ([61], [0, 51]),
  ([31], [1, 73]),
  ([62], [1, 29, 46]),
  ([34], [1, 11, 42]),
  ([45], [1, 65]),
  ([47], [1, 70]),
  ([], [1, 0, 21, 47])]

theorem hrun : run (colF [(6, 8), (0, 7), (3, 10), (0, 6), (0, 2), (7, 10), (5, 7), (1, 8), (1, 2), (3, 5), (4, 7), (4, 8), (5, 9), (2, 3), (1, 7), (4, 9), (3, 8), (6, 9), (2, 9), (6, 10)] 11 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26203

theorem PEqualNP.Outside.L_lib_26203 :
∀ (E : List (ℕ × ℕ)),
  E = [(6, 8), (0, 7), (3, 10), (0, 6), (0, 2), (7, 10), (5, 7), (1, 8), (1, 2), (3, 5), (4, 7), (4, 8), (5, 9), (2, 3), (1, 7), (4, 9), (3, 8), (6, 9), (2, 9), (6, 10)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_26203.colBridge _ 11 3 PEqualNP.Outside.L_lib_26203.steps PEqualNP.Outside.L_lib_26203.hrun
