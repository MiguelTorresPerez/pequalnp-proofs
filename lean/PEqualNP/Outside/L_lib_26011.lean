import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26011

open PEqualNP.Library.LRAT

def keyList (q : Nat) : List Nat → List Nat
      | [] => []
      | g :: gs => List.replicate g 0 ++ q :: keyList (q + 1) gs

    noncomputable def lgp (B P : Nat) : Nat :=
      Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun lo _ => lo)
        (fun _ ih lo hi =>
          Bool.rec (motive := fun _ => Nat) (ih (Nat.div (Nat.add lo hi) (nat_lit 2)) hi)
            (ih lo (Nat.div (Nat.add lo hi) (nat_lit 2)))
            (Nat.beq (Nat.shiftRight P (Nat.div (Nat.add lo hi) (nat_lit 2))) (nat_lit 0)))
        B (nat_lit 0) (Nat.shiftLeft (nat_lit 1) B)

    noncomputable def fR (W M : Nat) (ih : Nat → Cont) (w : Nat) : Cont :=
      fun db id mode C F P => tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M) db id mode C F P

    noncomputable def fU (B : Nat) (ih : Nat → Cont) (w : Nat) : Cont :=
      fun db id mode C F P => tokenStep (ih w) (lgp B P) db id mode C F P

    noncomputable def fM (W1 M1 W2 M2 : Nat) (ih : Nat → Cont) (w : Nat) : Cont :=
      fun db id mode C F P =>
        Bool.rec (motive := fun _ => Bool) (fR W1 M1 ih w db id mode C F P)
          (fR W2 M2 ih w db id mode C F P) mode

    noncomputable def fN (W1 M1 W2 M2 : Nat) (k : Cont) (ih : Nat → Cont) (w : Nat) : Cont :=
      fun db id mode C F P =>
        Bool.rec (motive := fun _ => Bool) (fM W1 M1 W2 M2 ih w db id mode C F P)
          (k db id mode C F P) (Nat.beq w (nat_lit 1))

    noncomputable def feedW (B W1 M1 W2 M2 : Nat) (k : Cont) (fuel : Nat) : Nat → Cont :=
      Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
        (fun _ ih w db id mode C F P =>
          Bool.rec (motive := fun _ => Bool) (fN W1 M1 W2 M2 k ih w db id mode C F P)
            (Bool.rec (motive := fun _ => Bool) (fU B ih w db id mode C F P)
              (fN W1 M1 W2 M2 k ih w db id mode C F P) (Nat.beq P (nat_lit 0))) mode)
        fuel

    noncomputable def feedL (B W1 W2 fu : Nat) (e : Cont) (words : List Nat) : Cont :=
      List.rec (motive := fun _ => Cont) e
        (fun w _ k => feedW B W1 (Nat.sub (Nat.shiftLeft (nat_lit 1) W1) (nat_lit 1))
          W2 (Nat.sub (Nat.shiftLeft (nat_lit 1) W2) (nat_lit 1)) k fu w) words

    theorem feedW_good (a : Nat → Bool) {Q : Prop} (B W1 M1 W2 M2 : Nat) {k : Cont}
        (hk : Good a Q k) : ∀ fuel w, Good a Q (feedW B W1 M1 W2 M2 k fuel w)
      | 0, _ => hk
      | fuel + 1, w => by
        intro db id mode C F P hdb hinv h
        have ih := feedW_good a B W1 M1 W2 M2 hk fuel
        have hR : ∀ W M : Nat, fR W M (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P = true → Q :=
          fun W M h' => tokenStep_good a (ih _) _ db id mode C F P hdb hinv h'
        have hU : fU B (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P = true → Q :=
          fun h' => tokenStep_good a (ih _) _ db id mode C F P hdb hinv h'
        have hN : fN W1 M1 W2 M2 k (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P = true → Q := by
          intro h'
          change Bool.rec (motive := fun _ => Bool)
            (fM W1 M1 W2 M2 (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P)
            (k db id mode C F P) (Nat.beq w 1) = true at h'
          revert h'
          cases (Nat.beq w 1)
          · intro h'
            change Bool.rec (motive := fun _ => Bool)
              (fR W1 M1 (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P)
              (fR W2 M2 (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P) mode = true at h'
            revert h'
            cases mode
            · exact hR W1 M1
            · exact hR W2 M2
          · exact hk db id mode C F P hdb hinv
        change Bool.rec (motive := fun _ => Bool)
          (fN W1 M1 W2 M2 k (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P)
          (Bool.rec (motive := fun _ => Bool) (fU B (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P)
            (fN W1 M1 W2 M2 k (feedW B W1 M1 W2 M2 k fuel) w db id mode C F P) (Nat.beq P 0))
          mode = true at h
        revert h
        cases mode
        · exact hN
        · cases (Nat.beq P 0)
          · exact hU
          · exact hN

    theorem feedL_good (a : Nat → Bool) {Q : Prop} (B W1 W2 fu : Nat) {e : Cont}
        (he : Good a Q e) : ∀ words, Good a Q (feedL B W1 W2 fu e words)
      | [] => he
      | w :: ws => feedW_good a B W1 _ W2 _ (feedL_good a B W1 W2 fu he ws) fu w

    theorem sound2 (F : List (List Nat)) (fk : List Nat) (B W1 W2 fu : Nat) (words : List Nat)
        (h : feedL B W1 W2 fu stop words (loadF F fk .nil) 0 false 0 0 0 = true) :
        ¬ FormulaSat F := by
      rintro ⟨a, ha⟩
      exact feedL_good a B W1 W2 fu (stop_good a False) words _ _ false 0 0 0
        (loadF_all a F fk (t := .nil) trivial ha) (by simp) h
    
set_option maxRecDepth 100000 in
def gapW0 : List Nat := [0x8000000000000000,0x80000000000]

def gapW : List Nat := gapW0

def negL (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

def naeF (Cl : List (List Nat)) : List (List Nat) :=
  Cl.map (List.map (· + 2)) ++ Cl.map (List.map (fun x => negL x + 2))

theorem val_eq (A : Nat → Bool) (x : Nat) :
    litVal (fun v => A (v - 1)) (x + 2) = (A (x / 2) != (x % 2 == 1)) := by
  have h1 : (x + 2) / 2 - 1 = x / 2 := by omega
  have h2 : (x + 2) % 2 = x % 2 := by omega
  unfold litVal
  beta_reduce
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> cases A (x / 2) <;> rfl

theorem val_neg (A : Nat → Bool) (x : Nat) :
    litVal (fun v => A (v - 1)) (negL x + 2) = !(A (x / 2) != (x % 2 == 1)) := by
  unfold negL litVal
  beta_reduce
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h]
    have e1 : (x + 1 + 2) / 2 - 1 = x / 2 := by omega
    have e2 : (x + 1 + 2) % 2 = 1 := by omega
    rw [e1, e2, h]; cases A (x / 2) <;> rfl
  · rw [if_neg (by omega)]
    have e1 : (x - 1 + 2) / 2 - 1 = x / 2 := by omega
    have e2 : (x - 1 + 2) % 2 = 0 := by omega
    rw [e1, e2, h]; cases A (x / 2) <;> rfl

theorem bridge (Cl : List (List Nat)) (h : ¬ FormulaSat (naeF Cl)) :
    ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < Cl.length →
      ∃ p : Nat, p < (Cl.getD c []).length ∧ ∃ q : Nat, q < (Cl.getD c []).length ∧
        (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((Cl.getD c []).getD q 0 / 2) != ((Cl.getD c []).getD q 0 % 2 == 1)) := by
  rintro ⟨A, hA⟩
  apply h
  refine ⟨fun v => A (v - 1), ?_⟩
  intro c hc
  simp only [naeF, List.mem_append, List.mem_map] at hc
  have key : ∀ d ∈ Cl, ∃ p q : Nat, p < d.length ∧ q < d.length ∧
      (A (d.getD p 0 / 2) != (d.getD p 0 % 2 == 1)) = true ∧
      (A (d.getD q 0 / 2) != (d.getD q 0 % 2 == 1)) = false := by
    intro d hd
    obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
    obtain ⟨p, hp, q, hq, hne⟩ := hA i hi
    have hg : Cl.getD i [] = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp [hdi]
    rw [hg] at hp hq hne
    cases hv : (A (d.getD p 0 / 2) != (d.getD p 0 % 2 == 1))
    · rw [hv] at hne
      refine ⟨q, p, hq, hp, ?_, hv⟩
      revert hne; cases (A (d.getD q 0 / 2) != (d.getD q 0 % 2 == 1)) <;> simp
    · rw [hv] at hne
      refine ⟨p, q, hp, hq, hv, ?_⟩
      revert hne; cases (A (d.getD q 0 / 2) != (d.getD q 0 % 2 == 1)) <;> simp
  rcases hc with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · obtain ⟨p, q, hp, hq, h1, h2⟩ := key d hd
    refine ⟨d.getD p 0 + 2, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hp, rfl⟩
    · rw [val_eq]; exact h1
  · obtain ⟨p, q, hp, hq, h1, h2⟩ := key d hd
    refine ⟨negL (d.getD q 0) + 2, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩
    · rw [val_neg, h2]; rfl

def clList : List (List Nat) := [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 74], [77, 78, 72], [76, 79, 75], [76, 78, 80], [77, 79, 82], [85, 86, 80], [84, 87, 83], [84, 86, 88], [85, 87, 90], [93, 94, 88], [92, 95, 91], [92, 94, 96], [93, 95, 98], [101, 102, 96], [100, 103, 99], [100, 102, 104], [101, 103, 104]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0xeb2b1498066c57ea,0x986cf060600d11a1,0x8fda281802c149ec,0xc77cdcbba00d0b1d,0x9666c773c9b0b600,0x92df2a2ed1fa8034,0xc184066bc00d0b0f,0x896e4803f1612586,0xf10304c0026805f0,0xca932370068599ae,0x8de1ae584160f78e,0xb42ccc7eb82d8446,0x8b1c0e4ef2bbb880,0xc16c2230de1ae584,
  0x9816341802c18983,0x802cd19eb9618270,0x92120a605d7138ee,0x84822c0cd7ef01b5,0x93880129d5fba586,0xbcd601a162412194,0xcb7a188c184066ef,0xee0b3049200fc584,0xeb0059a03290e44a,0x90da09f476a0f604,0xce3401cb60720795,0x930c0ce0078e4203,0x881ad8c0700d59a5,0xc084e00170e48446,
  0x8f202dd8c2cd9ccd,0x8710023be6e00bb5,0x862cedc8c80d8c0a,0x8e0c400351e709ac,0x95003ce2d1c3f549,0x971601a971e187c8,0x892401f88701873a,0x8c27125001c7560b,0xa2120463b008848c,0x971c480019a30012,0x9624e40407e21c00,0xc37a048c51616609,0x800c01a970120a6e,0x8a80e4b0c6c34c07,
  0x9900e1b807c0a3b5,0x81006c03a700404f,0xc104042523c020be,0xd100f5c000280044,0xbf000e80076e4180,0xc2800c180a674040,0xd644024c60400f80,0x80049004c920c182,0x808704080aa022c0,0x80ae840488e000d4,0xce02011809520081,0xd4a20c083b498051,0x80b2026c80005400,0xd09e00158012e482,
  0x80a540102016d280,0x83bca8059ac08027,0xd00009600b964182,0xdc014e8810174055,0x81017d480b15c001,0xe1bc0402b016ac01,0x80c9841810789700,0x82018405db0000b0,0x80c17c002c002dd9,0xaf018b00204031ad,0x820799900d398100,0xe5c00016801af483,0x81c8031e10203280,0x8102033b101a3380,
  0x8301ac080d2035e8,0xe7020198101a0001,0x8200040006804000]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 7 7 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 7 7  c0 seg0

end PEqualNP.Outside.L_lib_26011

theorem PEqualNP.Outside.L_lib_26011 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [7, 9, 11], [12, 15, 1], [17, 19, 20], [20, 22, 25], [26, 29, 12], [31, 11, 33], [17, 51, 11], [35, 36, 7], [15, 38, 0], [3, 18, 17], [18, 23, 20], [7, 10, 31], [4, 17, 8], [41, 42, 34], [26, 44, 47], [13, 48, 42], [48, 4, 36], [0, 39, 3], [47, 45, 42], [47, 43, 41], [45, 13, 43], [21, 25, 33], [29, 15, 13], [9, 17, 10], [53, 54, 20], [52, 55, 51], [52, 54, 56], [53, 55, 58], [61, 62, 56], [60, 63, 59], [60, 62, 64], [61, 63, 66], [69, 70, 64], [68, 71, 67], [68, 70, 72], [69, 71, 74], [77, 78, 72], [76, 79, 75], [76, 78, 80], [77, 79, 82], [85, 86, 80], [84, 87, 83], [84, 86, 88], [85, 87, 90], [93, 94, 88], [92, 95, 91], [92, 94, 96], [93, 95, 98], [101, 102, 96], [100, 103, 99], [100, 102, 104], [101, 103, 104]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26011.bridge PEqualNP.Outside.L_lib_26011.clList PEqualNP.Outside.L_lib_26011.unsat
