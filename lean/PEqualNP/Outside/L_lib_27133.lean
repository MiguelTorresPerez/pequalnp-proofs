import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27133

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

def steps : List (List Nat × List Nat) := [([87, 82, 16], [35, 101, 2, 13, 31]),
  ([75, 58, 38, 48], [87, 90, 9, 10, 70, 71, 7]),
  ([37, 8, 2], [24, 27, 2, 3, 20]),
  ([8, 33], [62, 23, 0, 9, 27, 30, 3, 4, 19]),
  ([58, 56, 76, 38, 48], [2, 13, 16, 92]),
  ([79, 64, 46], [84, 96, 12, 15, 82]),
  ([89, 46], [102, 108, 0, 19, 86, 98, 13, 16, 82]),
  ([82, 88, 16], [6, 21, 41, 107, 9, 20, 39]),
  ([85, 64, 28], [60, 102, 12, 18, 58]),
  ([88, 95], [66, 48, 1, 102, 0, 23, 62, 104, 13, 19, 58]),
  ([33, 95], [0, 3, 85, 109, 51, 69, 72, 6, 21, 39, 53, 92, 5, 13, 58]),
  ([41, 6, 0], [35, 38, 11, 12, 28]),
  ([6, 31], [70, 31, 0, 18, 35, 38, 12, 13, 30]),
  ([95], [79, 112, 3, 6, 88, 2, 18, 53, 71, 74, 24, 57, 96, 16, 61, 0, 41, 22, 84, 102, 19, 25, 82, 98, 21]),
  ([89, 93], [70, 52, 50, 68, 110, 116, 16, 18, 45, 63, 27, 24, 106]),
  ([63, 82, 88], [107, 110, 28, 29, 115]),
  ([61, 82, 88], [107, 110, 29, 30, 117]),
  ([82, 88, 26, 44], [1, 0, 27, 68, 95, 21, 24, 69, 96, 31, 30, 118]),
  ([41, 8], [4, 14, 45, 78, 90, 19, 23, 46, 82, 27, 33, 92, 56, 74, 3, 0, 51, 99, 111, 20, 25, 52, 94, 32, 28, 113]),
  ([69, 74, 22, 48], [63, 102, 22, 27, 65, 106, 31]),
  ([88, 26, 14, 44], [2, 53, 101, 113, 22, 27, 54, 96, 34, 30, 115]),
  ([8, 38], [7, 17, 2, 27, 46, 79, 88, 91, 22, 26, 51, 63, 84, 19, 30, 95, 1, 32, 118, 36, 59, 77, 0, 6]),
  ([89], [8, 58, 76, 118, 124, 7, 37, 59, 77, 24, 26, 54, 72, 35, 32, 113]),
  ([59, 91, 38], [120, 87, 1, 40, 95, 113, 29, 45, 90, 23, 44, 28, 64, 85, 34, 68, 107, 26, 31, 69, 109, 35]),
  ([27, 42], [1, 74, 77, 38, 118, 124, 34, 102, 117, 31, 37, 104]),
  ([61, 12], [2, 119, 8, 39, 58, 60, 27]),
  ([91, 38], [3, 4, 55, 63, 81, 2, 35, 99, 1, 30, 77, 0, 36, 103, 10, 33, 107]),
  ([55, 38], [13, 0, 42, 92, 55, 97, 14, 33, 32, 87]),
  ([38], [14, 6, 45, 57, 1, 43, 93, 0, 37, 100, 34, 50, 86, 28, 33, 49]),
  ([3], [0, 52]),
  ([9], [1, 56]),
  ([33], [2, 90]),
  ([51], [3, 100]),
  ([57], [4, 104]),
  ([59], [3, 4, 2, 20, 1, 64, 124, 35, 50, 34, 55, 39, 74, 95, 98, 49, 132, 45, 79, 118, 37, 42, 81, 119, 46]),
  ([54], [0, 1, 44]),
  ([7], [0, 64]),
  ([43], [1, 110]),
  ([73], [2, 126]),
  ([31], [2, 26]),
  ([27], [2, 15]),
  ([34], [1, 9, 46]),
  ([23], [0, 84]),
  ([71], [1, 106]),
  ([67], [1, 11, 5, 87, 126, 47, 52, 91, 131, 56]),
  ([68], [0, 1, 56]),
  ([93], [0, 144]),
  ([90], [0, 33, 62]),
  ([13], [0, 85]),
  ([25], [1, 104]),
  ([61], [1, 24]),
  ([28], [1, 10, 55]),
  ([65], [0, 103]),
  ([62], [0, 2, 63]),
  ([45], [0, 131]),
  ([82], [1, 32, 39]),
  ([46], [1, 18, 63]),
  ([], [0, 1, 138])]

theorem hrun : run (colF [(0, 1), (0, 5), (0, 6), (1, 6), (1, 9), (2, 13), (2, 14), (2, 15), (3, 5), (3, 11), (3, 12), (4, 10), (4, 14), (4, 15), (5, 6), (5, 11), (5, 15), (6, 8), (6, 9), (7, 9), (7, 10), (7, 13), (8, 11), (8, 12), (9, 12), (10, 13), (10, 14), (11, 15), (13, 14)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27133

theorem PEqualNP.Outside.L_lib_27133 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 5), (0, 6), (1, 6), (1, 9), (2, 13), (2, 14), (2, 15), (3, 5), (3, 11), (3, 12), (4, 10), (4, 14), (4, 15), (5, 6), (5, 11), (5, 15), (6, 8), (6, 9), (7, 9), (7, 10), (7, 13), (8, 11), (8, 12), (9, 12), (10, 13), (10, 14), (11, 15), (13, 14)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27133.colBridge _ 16 3 PEqualNP.Outside.L_lib_27133.steps PEqualNP.Outside.L_lib_27133.hrun
