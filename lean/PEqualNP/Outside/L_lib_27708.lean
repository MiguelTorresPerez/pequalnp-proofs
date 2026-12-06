import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27708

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

def steps : List (List Nat × List Nat) := [([49, 59, 12, 40], [58, 52, 47, 53, 4, 5, 45, 33, 39, 6, 2, 41, 31, 3]),
  ([59, 43, 65], [23, 15, 1, 13, 36, 68, 62, 53, 59, 0, 9, 49, 55, 5, 6, 27, 45, 39, 2, 7, 26, 43, 4]),
  ([51, 30, 24, 8, 12], [50, 56, 6, 7, 30, 36, 42, 3, 4, 25, 32, 5]),
  ([19, 24, 8, 40], [26, 44, 4, 9, 31, 48, 7]),
  ([21, 30, 12], [34, 43, 6, 9, 38]),
  ([43, 65], [66, 27, 19, 40, 5, 17, 23, 3, 14, 55, 61, 1, 0, 8, 36, 45, 7, 10, 38]),
  ([23, 65], [28, 70, 0, 13, 21, 6, 23, 17, 42, 73, 31, 37, 46, 7, 8, 33, 38, 11, 60, 63, 14, 15, 53, 58, 10]),
  ([33, 65], [0, 29, 71, 1, 14, 22, 7, 24, 74, 68, 46, 61, 64, 10, 15, 16, 36, 6]),
  ([31, 65], [1, 30, 72, 2, 15, 23, 8, 19, 75, 69, 46, 61, 11, 16, 32, 50, 56, 9, 14, 36, 52, 12]),
  ([65], [31, 70, 73, 3, 16, 24, 45, 9, 20, 26, 2, 1, 0, 14, 43, 67, 11, 18, 38, 60, 12, 33, 51, 10, 15, 37, 53, 13]),
  ([21, 51, 32], [0, 76, 20, 72, 69, 30, 58, 34, 40, 52, 16, 56, 14, 36, 60, 11, 23, 10, 25, 28, 17, 19, 47, 68, 12, 15, 42]),
  ([51, 32, 22], [1, 77, 21, 31, 73, 0, 14, 40, 49, 16, 45, 69, 13, 47, 18, 27, 11, 23, 29, 8, 20, 61]),
  ([19, 50, 32], [2, 35, 50, 53, 17, 67, 70, 20, 59, 77, 22, 33, 72, 18, 58, 16, 39, 63, 13, 21, 25, 29, 12]),
  ([35, 14, 8, 50], [3, 47, 68, 71, 15, 21, 48, 60, 78, 23, 34, 76, 20, 29, 13, 24, 30, 14, 22, 41, 64, 17]),
  ([1, 46], [4, 28, 34, 21, 24, 77]),
  ([3, 46], [5, 30, 36, 22, 25, 77]),
  ([32, 22], [4, 3, 19, 40, 46, 2, 21, 48, 69, 72, 18, 24, 53, 65, 1, 0, 16, 29, 35, 17, 25, 42, 67, 20]),
  ([22], [7, 0, 50, 56, 71, 74, 20, 40, 46, 58, 19, 54, 2, 1, 17, 30, 36, 18, 26, 44, 67, 21, 63, 66, 23, 25, 77, 82, 27]),
  ([11], [0, 43]),
  ([17], [1, 50]),
  ([35], [2, 60]),
  ([41], [3, 64]),
  ([33, 5], [2, 12, 0, 41, 38, 55, 76, 79, 24, 31, 57, 72, 29, 85, 32, 81, 87, 28, 30, 67, 71, 26]),
  ([5], [2, 3, 13, 1, 39, 42, 0, 28, 55, 76, 79, 25, 32, 59, 74, 30, 85, 33, 83, 89, 29, 31, 67, 72, 27]),
  ([1], [5, 14, 2, 3, 35, 41, 44, 25, 34, 51, 84, 90, 30, 68, 28, 73, 76, 32, 33, 77, 81, 29]),
  ([2], [0, 1, 25]),
  ([9], [0, 38]),
  ([57], [1, 45]),
  ([63], [2, 49]),
  ([6], [2, 10, 30]),
  ([60], [1, 20, 40]),
  ([25], [1, 57]),
  ([37], [1, 91]),
  ([49], [2, 98]),
  ([38], [1, 12, 40]),
  ([27], [0, 80]),
  ([28], [0, 4, 40]),
  ([53], [0, 86]),
  ([59], [1, 90]),
  ([50], [1, 5, 47]),
  ([54], [1, 12, 49]),
  ([33], [1, 95]),
  ([31], [1, 98]),
  ([], [0, 1, 22, 48])]

theorem hrun : run (colF [(0, 1), (0, 7), (0, 9), (0, 10), (1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 8), (4, 9), (5, 8), (5, 9), (6, 10), (7, 10), (8, 10)] 11 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27708

theorem PEqualNP.Outside.L_lib_27708 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 9), (0, 10), (1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 8), (4, 9), (5, 8), (5, 9), (6, 10), (7, 10), (8, 10)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27708.colBridge _ 11 3 PEqualNP.Outside.L_lib_27708.steps PEqualNP.Outside.L_lib_27708.hrun
