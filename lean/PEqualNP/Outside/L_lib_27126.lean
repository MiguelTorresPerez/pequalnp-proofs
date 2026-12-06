import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27126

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

def steps : List (List Nat × List Nat) := [([89, 45], [77, 74, 93, 102, 9, 37, 85, 88, 12, 13, 20, 41, 68, 24, 72, 84, 2, 0, 6, 36, 16, 61, 8, 5, 65]),
  ([67, 95], [82, 55, 29, 50, 95, 4, 45, 48, 11, 28, 61, 2, 5, 33, 56, 8, 75, 78, 0, 15, 92, 101, 10, 40, 88, 91, 13, 14, 21, 42, 69, 23, 71, 83, 3, 1, 7, 35, 19, 64, 6, 9, 66]),
  ([87, 43], [78, 75, 94, 103, 11, 41, 89, 92, 14, 15, 21, 42, 69, 25, 73, 85, 2, 4, 8, 20, 37, 65, 10, 7, 66]),
  ([95], [57, 84, 102, 1, 14, 32, 53, 98, 6, 46, 49, 13, 30, 63, 4, 7, 34, 59, 10, 76, 79, 0, 17, 96, 105, 12, 41, 89, 92, 15, 16, 22, 43, 70, 27, 75, 87, 5, 3, 9, 39, 20, 65, 11, 8, 67]),
  ([83, 89], [3, 106, 97, 28, 76, 82, 88, 11, 77, 13, 42, 90, 16, 23, 44, 71, 4, 6, 10, 21, 40, 66, 12, 9, 68]),
  ([67, 10], [1, 33, 54, 99, 102, 6, 20, 31, 58, 15, 8, 53]),
  ([69, 10], [2, 35, 56, 101, 104, 7, 21, 31, 58, 16, 9, 54]),
  ([19, 28, 64], [50, 53, 11, 17, 66]),
  ([28, 71], [104, 59, 0, 11, 52, 55, 12, 18, 66]),
  ([89], [42, 102, 8, 4, 3, 2, 20, 0, 66, 16, 82, 85, 18, 22, 98]),
  ([21, 71], [6, 0, 1, 67, 106, 40, 57, 63, 20, 25, 35, 89, 11, 17, 42, 84, 87, 24, 101, 110, 19, 49, 97, 100, 22, 23, 30, 51, 78, 32, 80, 92, 10, 12, 16, 28, 44, 73, 18, 15, 75]),
  ([71], [7, 1, 41, 62, 107, 2, 68, 0, 14, 57, 63, 21, 26, 37, 91, 12, 18, 42, 8, 25]),
  ([75, 58], [2, 98, 113, 21, 26, 103]),
  ([73, 58], [3, 98, 113, 22, 27, 105]),
  ([57, 47], [89, 1, 0, 26, 83, 56, 35, 92, 52, 103, 16, 27, 48, 36, 84, 96, 14, 20, 31, 76, 22, 19, 80]),
  ([47], [90, 93, 2, 1, 27, 36, 57, 84, 0, 24, 52, 103, 17, 28, 50, 38, 86, 98, 15, 21, 31, 76, 23, 20, 81]),
  ([43, 64, 20], [12, 4, 71, 95, 31, 114, 27, 65, 110, 19, 26, 61, 75, 20]),
  ([64, 20], [5, 13, 1, 0, 24, 73, 97, 32, 69, 114, 20, 28, 62, 112, 21, 27, 75]),
  ([10], [6, 12, 11, 29]),
  ([65], [0, 46]),
  ([20], [0, 2]),
  ([63], [0, 68]),
  ([69], [1, 72]),
  ([60], [1, 3, 33]),
  ([66], [1, 12, 35]),
  ([], [1, 0, 119])]

theorem hrun : run (colF [(0, 8), (0, 12), (0, 13), (1, 10), (1, 11), (1, 14), (2, 5), (2, 9), (2, 12), (3, 4), (3, 10), (3, 11), (3, 15), (4, 7), (4, 10), (5, 6), (5, 8), (6, 12), (6, 13), (7, 9), (7, 13), (7, 15), (8, 13), (9, 12), (9, 13), (9, 14), (10, 11), (11, 15), (12, 14)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27126

theorem PEqualNP.Outside.L_lib_27126 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 12), (0, 13), (1, 10), (1, 11), (1, 14), (2, 5), (2, 9), (2, 12), (3, 4), (3, 10), (3, 11), (3, 15), (4, 7), (4, 10), (5, 6), (5, 8), (6, 12), (6, 13), (7, 9), (7, 13), (7, 15), (8, 13), (9, 12), (9, 13), (9, 14), (10, 11), (11, 15), (12, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27126.colBridge _ 16 3 PEqualNP.Outside.L_lib_27126.steps PEqualNP.Outside.L_lib_27126.hrun
