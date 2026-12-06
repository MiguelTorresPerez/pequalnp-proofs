import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27125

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

def steps : List (List Nat × List Nat) := [([89, 54, 6, 66], [39, 57, 99, 1, 11, 29, 32, 62, 3, 9, 49, 60, 4]),
  ([59, 18, 6], [34, 55, 2, 4, 30]),
  ([18, 61], [93, 36, 0, 11, 34, 55, 3, 5, 32]),
  ([33, 61, 95], [85, 25, 105, 51, 20, 71, 3, 24, 30, 10, 15, 77, 89, 46, 82, 9, 16, 5, 81, 91, 44, 11]),
  ([61, 95], [76, 38, 95, 1, 53, 59, 0, 9, 68, 3, 18, 42, 102, 5, 15, 37, 67, 13, 8, 63]),
  ([31, 95], [101, 0, 15, 88, 28, 107, 53, 21, 72, 5, 26, 32, 12, 17, 78, 90, 49, 85, 18, 7, 11, 94, 45, 83, 13]),
  ([55, 95], [78, 0, 11, 71, 102, 1, 16, 41, 37, 58, 64, 7, 36, 45, 9, 56, 62, 10, 20, 69, 103, 17]),
  ([95], [79, 103, 2, 17, 42, 99, 1, 12, 72, 0, 16, 40, 61, 67, 8, 35, 44, 10, 57, 63, 11, 21, 68, 106, 18]),
  ([18, 59], [0, 101, 68, 62, 6, 5, 11, 45, 18, 58, 64, 31, 91, 103, 12, 22, 23, 69, 107, 54, 78, 108, 19, 73, 13, 26, 77, 8, 27, 33, 15, 20, 83, 95, 52, 88, 21, 10, 14, 97, 50, 84, 16]),
  ([59], [1, 42, 102, 0, 37, 61, 64, 10, 44, 47, 19, 23, 31, 91, 103, 8, 24, 73, 56, 80, 110, 14, 27, 78, 9, 29, 35, 16, 21, 84, 96, 52, 88, 22, 11, 15, 97, 51, 86, 17]),
  ([19], [0, 2, 38, 59, 62, 65, 19, 42, 69, 102, 11, 14, 46, 49, 73, 20, 24, 32, 92, 104, 108, 25, 21, 57, 81, 111, 74, 15, 28, 79, 10, 30, 36, 17, 22, 85, 97, 53, 89, 23, 12, 16, 98, 52, 87, 18]),
  ([61], [0, 8]),
  ([87, 6], [1, 50, 68, 13, 15, 42]),
  ([89, 6], [2, 52, 70, 14, 16, 42]),
  ([21, 6], [4, 2, 6, 1, 0, 28, 111, 43, 64, 67, 15, 23, 50, 72, 24, 18, 37, 97, 109, 77, 29, 25, 60, 84, 114, 79, 19, 32, 83, 14, 33, 39, 21, 26, 89, 101, 58, 94, 27, 16, 20, 103, 56, 90, 22]),
  ([33, 65], [7, 99, 39, 32, 83, 86, 15, 30, 34, 40, 61, 115, 22, 27, 89, 101, 60, 96, 21, 28, 17, 91, 105, 56, 23]),
  ([6], [5, 6, 4, 8, 3, 2, 30, 113, 1, 19, 46, 67, 17, 48, 51, 25, 26, 74, 40, 100, 20, 78, 27, 82, 0, 21, 32, 83, 86, 16, 31, 36, 42, 63, 117, 23, 28, 89, 101, 61, 97, 22, 29, 18, 93, 106, 56, 24]),
  ([55], [0, 48]),
  ([85], [1, 55]),
  ([56], [1, 9, 28]),
  ([21], [0, 73]),
  ([27], [1, 80]),
  ([63], [2, 114]),
  ([22], [2, 12, 26]),
  ([64], [1, 12, 34]),
  ([29], [1, 76]),
  ([89], [2, 83]),
  ([5], [2, 51]),
  ([47], [3, 112]),
  ([33], [4, 13]),
  ([24], [4, 8, 34]),
  ([86], [4, 12, 45]),
  ([67], [1, 93]),
  ([69], [1, 131]),
  ([70], [0, 1, 45]),
  ([35], [0, 101]),
  ([30], [0, 6, 41]),
  ([1], [0, 53]),
  ([73], [1, 105]),
  ([91], [2, 109]),
  ([2], [2, 12, 40]),
  ([92], [1, 33, 56]),
  ([45], [1, 62]),
  ([75], [2, 69]),
  ([15], [2, 91]),
  ([81], [3, 146]),
  ([42], [3, 17, 53]),
  ([76], [3, 8, 59]),
  ([37], [1, 121]),
  ([79], [2, 134]),
  ([17], [2, 95]),
  ([41], [3, 132]),
  ([38], [3, 0, 58]),
  ([82], [3, 7, 66]),
  ([12], [3, 9, 56]),
  ([51], [2, 132]),
  ([53], [2, 146]),
  ([49], [2, 97]),
  ([], [1, 0, 2, 66])]

theorem hrun : run (colF [(0, 5), (0, 7), (0, 10), (0, 12), (1, 3), (1, 9), (1, 10), (1, 14), (2, 8), (2, 12), (2, 15), (3, 4), (3, 9), (3, 14), (4, 9), (4, 11), (5, 11), (5, 12), (5, 15), (6, 7), (6, 8), (6, 12), (7, 10), (7, 13), (8, 13), (9, 10), (10, 15), (11, 14), (13, 15)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27125

theorem PEqualNP.Outside.L_lib_27125 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 7), (0, 10), (0, 12), (1, 3), (1, 9), (1, 10), (1, 14), (2, 8), (2, 12), (2, 15), (3, 4), (3, 9), (3, 14), (4, 9), (4, 11), (5, 11), (5, 12), (5, 15), (6, 7), (6, 8), (6, 12), (7, 10), (7, 13), (8, 13), (9, 10), (10, 15), (11, 14), (13, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27125.colBridge _ 16 3 PEqualNP.Outside.L_lib_27125.steps PEqualNP.Outside.L_lib_27125.hrun
