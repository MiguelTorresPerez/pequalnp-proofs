import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26200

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

def steps : List (List Nat × List Nat) := [([65, 54, 42, 24, 6], [35, 80, 1, 7, 28, 76, 4, 9, 62]),
  ([19, 6, 26, 64], [49, 55, 5, 11, 30, 35, 2]),
  ([57, 64, 71], [70, 61, 49, 45, 63, 66, 78, 4, 7, 41, 32, 0, 5, 54, 57, 10, 12, 76, 80, 9]),
  ([7, 55, 64, 71], [50, 45, 5, 43, 78, 62, 29, 15, 36, 3, 13, 25, 58, 10, 6, 77, 54, 11]),
  ([55, 64, 71], [72, 63, 51, 46, 64, 67, 79, 6, 9, 44, 35, 0, 5, 33, 8, 53, 7, 55, 58, 12, 14, 78, 83, 11]),
  ([63, 6, 64, 71], [2, 0, 14, 82, 64, 31, 60, 84, 8, 12, 3, 26, 21, 5]),
  ([61, 59, 71], [83, 68, 65, 32, 60, 84, 9, 13, 55, 28, 10, 6, 21]),
  ([64, 71], [33, 4, 2, 16, 69, 0, 17, 1, 19, 34, 7, 11, 23]),
  ([3, 26, 71], [0, 88, 43, 76, 21, 30, 9, 15, 35, 38, 83, 12, 13, 70, 72, 17]),
  ([1, 71], [1, 44, 77, 21, 24, 30, 10, 8, 40, 72, 14]),
  ([71], [36, 0, 10, 26, 1]),
  ([55, 3], [0, 36, 22, 68, 33, 27, 24, 71, 86, 15, 18, 40, 61, 91, 12, 14, 44, 66, 21]),
  ([29, 3], [1, 0, 37, 23, 69, 57, 34, 25, 41, 62, 74, 13, 15, 21, 45, 64, 67, 55, 22, 14, 92, 53, 19, 20, 84]),
  ([3], [2, 26, 29, 35, 38, 24, 58, 70, 79, 1, 0, 17, 40, 14, 45, 48, 18, 77, 22, 57, 90, 15, 20, 53, 85, 91, 21, 23, 66, 68, 16]),
  ([43, 62, 32, 18, 54], [3, 86, 92, 24, 70, 17, 66, 72, 22, 25, 55, 59, 80, 16, 19, 57, 79, 23]),
  ([25, 54, 5], [4, 38, 29, 42, 63, 16, 46, 49, 0, 22, 88, 91, 24, 59, 80, 20, 81, 26, 61, 73, 17, 18, 54, 68, 23]),
  ([54, 5], [5, 39, 33, 30, 0, 20, 44, 65, 77, 17, 25, 46, 49, 60, 81, 21, 83, 27, 61, 73, 18, 19, 56, 69, 72, 24, 26, 88, 95, 23]),
  ([5], [6, 31, 34, 40, 0, 59, 77, 92, 21, 24, 45, 66, 90, 96, 18, 50, 27, 73, 20, 68, 74, 25, 28, 58, 63, 19]),
  ([0], [0, 4, 18]),
  ([7], [0, 31]),
  ([25], [1, 35]),
  ([43], [2, 42]),
  ([67], [3, 46]),
  ([68], [0, 12, 34]),
  ([15], [0, 70]),
  ([21], [1, 83]),
  ([33], [2, 93]),
  ([55], [2, 0, 6, 1, 7, 5, 69, 90, 29, 32, 68, 59, 28, 55, 31, 77, 30, 78, 25, 35, 107, 100, 34]),
  ([65], [0, 8, 7, 6, 27]),
  ([26], [8, 9, 0, 3, 33, 27, 79, 32]),
  ([57], [0, 91]),
  ([58], [0, 3, 40]),
  ([17], [0, 76]),
  ([47], [1, 110]),
  ([12], [1, 9, 36]),
  ([44], [1, 13, 42]),
  ([49], [1, 75]),
  ([51], [1, 110]),
  ([63], [2, 117]),
  ([52], [1, 2, 47]),
  ([60], [1, 11, 50]),
  ([23], [1, 94]),
  ([19], [1, 96]),
  ([], [1, 0, 17, 46])]

theorem hrun : run (colF [(0, 1), (0, 4), (0, 6), (0, 7), (0, 11), (1, 4), (1, 5), (1, 10), (2, 6), (2, 8), (2, 9), (2, 11), (3, 4), (3, 8), (3, 10), (3, 11), (4, 9), (5, 9), (5, 11), (6, 10), (7, 8), (7, 9), (7, 10)] 12 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_26200

theorem PEqualNP.Outside.L_lib_26200 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (0, 7), (0, 11), (1, 4), (1, 5), (1, 10), (2, 6), (2, 8), (2, 9), (2, 11), (3, 4), (3, 8), (3, 10), (3, 11), (4, 9), (5, 9), (5, 11), (6, 10), (7, 8), (7, 9), (7, 10)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_26200.colBridge _ 12 3 PEqualNP.Outside.L_lib_26200.steps PEqualNP.Outside.L_lib_26200.hrun
