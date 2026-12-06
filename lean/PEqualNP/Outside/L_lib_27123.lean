import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27123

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

def steps : List (List Nat × List Nat) := [([75, 16, 58], [37, 100, 2, 9, 33]),
  ([55, 16, 10, 89], [99, 81, 34, 91, 3, 9, 23, 74, 2, 7, 25]),
  ([16, 10, 89], [106, 100, 82, 0, 11, 36, 93, 4, 10, 23, 74, 3, 8, 27]),
  ([75, 89], [101, 74, 70, 97, 8, 11, 63]),
  ([73, 89], [102, 75, 70, 97, 9, 12, 65]),
  ([69, 89], [112, 94, 64, 90, 114, 12, 44, 86, 15, 48, 54, 8, 9, 52, 59, 18]),
  ([89], [65, 95, 113, 2, 1, 18, 44, 3, 35, 0, 17, 90, 114, 13, 46, 88, 16, 48, 54, 9, 10, 53, 61, 19]),
  ([77, 48, 30], [75, 102, 12, 15, 68]),
  ([51, 12, 36, 30, 6], [69, 81, 13, 14, 40, 34, 10, 9, 30]),
  ([45, 70], [2, 91, 94, 97, 20, 23, 36, 72, 66, 87, 105, 114, 19, 59, 13, 61, 1, 21, 45, 0, 17, 71, 83, 14, 15, 40, 34, 11, 10, 32]),
  ([53, 72, 38, 8], [84, 102, 105, 16, 22, 34, 9, 11, 33]),
  ([43, 70], [4, 92, 95, 98, 22, 25, 39, 75, 69, 90, 108, 117, 21, 61, 15, 62, 0, 19, 71, 83, 16, 17, 43, 79, 37, 23, 12, 48, 32, 13]),
  ([41, 16, 72, 52, 70], [5, 2, 0, 19, 95, 53, 38, 89, 24, 49, 64, 106, 14, 20, 33, 108, 13, 26, 40, 118, 23, 22, 120, 54, 60, 15, 16, 58, 68, 25]),
  ([37, 52], [6, 85, 91, 21, 27, 110]),
  ([39, 52], [7, 87, 93, 22, 28, 110]),
  ([72, 52, 70], [1, 0, 21, 92, 2, 27, 47, 82, 109, 20, 23, 75]),
  ([52, 70], [9, 6, 4, 23, 99, 57, 2, 0, 52, 67, 82, 109, 24, 113, 7, 30, 43, 121, 27, 26, 125, 59, 65, 19, 20, 61, 72, 29]),
  ([31, 70], [0, 112, 80, 83, 28, 29, 45, 93, 6]),
  ([70], [1, 80, 92, 113, 0, 23, 49, 82, 85, 29, 30, 45, 54, 93, 20, 24, 41, 43, 19]),
  ([35], [0, 84]),
  ([47], [1, 106]),
  ([83], [2, 131]),
  ([33, 76], [15, 1, 0, 89, 92, 34, 36, 73, 109, 127, 29, 62, 104, 32, 66, 72, 25, 26, 67, 77, 35]),
  ([76], [3, 16, 2, 1, 0, 28, 89, 92, 35, 37, 75, 111, 129, 30, 62, 104, 33, 67, 73, 26, 27, 69, 77, 36]),
  ([41], [0, 101]),
  ([53], [1, 120]),
  ([37], [0, 12]),
  ([39], [1, 12]),
  ([], [0, 1, 3, 34])]

theorem hrun : run (colF [(0, 7), (0, 14), (1, 2), (1, 6), (1, 11), (2, 5), (2, 9), (2, 12), (3, 7), (3, 10), (3, 13), (4, 10), (4, 12), (4, 13), (4, 14), (5, 8), (5, 11), (5, 12), (5, 14), (6, 8), (6, 12), (6, 14), (7, 10), (7, 11), (7, 14), (8, 9), (8, 12), (8, 14), (9, 12), (9, 14), (10, 14), (11, 13)] 15 3) steps = true := by decide +kernel

end PEqualNP.Outside.L_lib_27123

theorem PEqualNP.Outside.L_lib_27123 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 14), (1, 2), (1, 6), (1, 11), (2, 5), (2, 9), (2, 12), (3, 7), (3, 10), (3, 13), (4, 10), (4, 12), (4, 13), (4, 14), (5, 8), (5, 11), (5, 12), (5, 14), (6, 8), (6, 12), (6, 14), (7, 10), (7, 11), (7, 14), (8, 9), (8, 12), (8, 14), (9, 12), (9, 14), (10, 14), (11, 13)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact PEqualNP.Outside.L_lib_27123.colBridge _ 15 3 PEqualNP.Outside.L_lib_27123.steps PEqualNP.Outside.L_lib_27123.hrun
