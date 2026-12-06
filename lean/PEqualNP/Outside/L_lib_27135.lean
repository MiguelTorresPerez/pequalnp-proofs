import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27135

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

def steps : List (List Nat × List Nat) := [([37, 95], [105, 102, 99, 96, 87, 81, 78, 72, 63, 57, 48, 42, 33, 24, 19, 64, 0, 9, 17, 53, 3, 4, 43, 49, 5, 7, 59, 26, 12, 1, 88, 28, 11, 13, 92, 38, 14, 2, 82, 34, 10, 8, 74]),
  ([95], [25, 34, 43, 49, 58, 64, 70, 73, 79, 82, 88, 97, 100, 103, 106, 0, 7, 21, 66, 1, 10, 17, 53, 4, 5, 45, 51, 6, 8, 59, 26, 13, 2, 90, 30, 12, 14, 92, 38, 15, 3, 84, 36, 11, 9, 74]),
  ([39], [0, 22, 67, 70, 17, 24, 33, 42, 48, 57, 63, 72, 78, 81, 87, 96, 99, 102, 105, 2, 11, 20, 56, 5, 6, 46, 52, 7, 9, 62, 29, 14, 3, 91, 31, 13, 15, 95, 41, 16, 4, 85, 37, 12, 10, 77]),
  ([37], [1, 22, 67, 70, 18, 26, 35, 44, 50, 59, 65, 74, 80, 83, 89, 98, 101, 104, 107, 3, 12, 21, 57, 6, 7, 46, 52, 8, 10, 63, 30, 15, 4, 91, 31, 14, 16, 96, 42, 17, 5, 85, 37, 13, 11, 78]),
  ([40], [0, 1, 10]),
  ([5], [0, 26]),
  ([59], [1, 72]),
  ([1], [5, 0, 23, 29, 22, 39, 48, 54, 63, 69, 78, 84, 87, 93, 102, 105, 108, 111, 10, 16, 52, 59, 12, 11, 65, 58, 19, 14, 97, 32, 18, 8, 98, 37, 21, 20, 91, 44, 17, 9, 80, 43, 15]),
  ([2], [0, 2, 8]),
  ([21], [0, 26]),
  ([93], [1, 33]),
  ([90], [0, 9, 26]),
  ([7], [0, 43]),
  ([13], [1, 53]),
  ([19], [2, 60]),
  ([25], [3, 70]),
  ([31], [4, 77]),
  ([43], [5, 87]),
  ([49], [6, 94]),
  ([55], [7, 98]),
  ([61], [8, 105]),
  ([67], [9, 115]),
  ([73], [10, 119]),
  ([79], [11, 123]),
  ([85], [12, 127]),
  ([22], [10, 15, 28]),
  ([56], [6, 19, 35]),
  ([35], [1, 72]),
  ([27], [1, 81]),
  ([32], [1, 12, 34]),
  ([28], [1, 14, 34]),
  ([75], [1, 90]),
  ([47], [1, 83]),
  ([76], [1, 10, 45]),
  ([44], [1, 16, 41]),
  ([71], [1, 125]),
  ([9], [1, 62]),
  ([68], [1, 15, 48]),
  ([10], [1, 25, 39]),
  ([87], [1, 131]),
  ([83], [1, 70]),
  ([88], [1, 16, 55]),
  ([80], [1, 18, 55]),
  ([65], [1, 127]),
  ([15], [1, 82]),
  ([62], [1, 24, 55]),
  ([16], [1, 32, 48]),
  ([51], [1, 121]),
  ([53], [1, 84]),
  ([], [0, 1, 30, 57])]

theorem hrun : run (colF [(0, 3), (0, 6), (0, 15), (1, 7), (1, 13), (1, 15), (2, 8), (2, 13), (2, 15), (3, 5), (3, 15), (4, 7), (4, 9), (4, 15), (5, 12), (5, 15), (6, 9), (6, 15), (7, 15), (8, 10), (8, 15), (9, 15), (10, 14), (10, 15), (11, 12), (11, 14), (11, 15), (12, 15), (13, 15), (14, 15)] 16 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27135

theorem PEqualNP.Outside.L_lib_27135 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 6), (0, 15), (1, 7), (1, 13), (1, 15), (2, 8), (2, 13), (2, 15), (3, 5), (3, 15), (4, 7), (4, 9), (4, 15), (5, 12), (5, 15), (6, 9), (6, 15), (7, 15), (8, 10), (8, 15), (9, 15), (10, 14), (10, 15), (11, 12), (11, 14), (11, 15), (12, 15), (13, 15), (14, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27135.colBridge _ 16 3 PEqualNP.Outside.L_lib_27135.steps PEqualNP.Outside.L_lib_27135.hrun
