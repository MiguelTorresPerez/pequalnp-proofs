import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26020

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
def gapW0 : List Nat := [0x8000000000000000,0x8000]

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

def clList : List (List Nat) := [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x802ce003f0cf5dce,0x9e9e1db0b39220a6,0x870071e800ce90a2,0xbb001c006429cb50,0x9b06013842b44d83,0xd36041c804811452,0x953d4401b209d204,0x8674d10a29e74652,0xac68b513f9e84041,0x925494a00a74044a,0xb6010433d74d17cf,0xc17ef5a23a0ca0cf,0xc35a89fc14338f80,0x9024a8a53945d634,
  0xce3e020bf7ad27b0,0xac68b513f17427a1,0xd036a8925014c44a,0xcb4a000067ad5105,0x994e90dd436a9012,0xa208653d5a6b0004,0xcb4751dd2a220035,0xba140809e3ad572b,0xbfa00033d6a88fd6,0xbd74d51509480cd5,0xc17ef673dad40006,0xc364fe0d09f38f80,0xaa29511cb5eb8b8f,0x807ef1a859ec0812,
  0xbf6a10f264d20b11,0x86788dabd90f5300,0x971f0d93f4d3c03f,0xbf467dea397517ae,0x97690d13d9c7c041,0xbb2e01f844b597c7,0x8078793d76e25c83,0x9200942a9b08e3c0,0x9f9c020bf46f5b89,0x8e081c0562ebebbd,0xc2551549362a2258,0xd8015803f0c892d9,0x807e19e165e16d25,0x9f0105f9f6c1e780,
  0xa6b566b8b3869ece,0xb394752350eda93b,0x8376f803e0859ebc,0x99007dea69cdc4b9,0x9c7a01f220942520,0xb55cad3d042e0d4d,0x8a0404f1da54444e,0xaa28f803e0a92d3a,0x9a008931f9cc0812,0xdc84a80054c52dce,0xb38af02805060a9a,0xd8116a8007c8a844,0xa0941ae5b3138025,0xa35054b0309208a4,
  0xa963154441c10380,0xdbb0011a54c14213,0x86b8600042306194,0xb900942120c9244a,0x8608011a54c11b89,0xc14e501866c1a103,0xbf6488ac04740f80,0x84061861e1cb07b4,0xc70c9e81fa2020a7,0x8442f44cd4305c4b,0x8f42ca6c1714003e,0x867b40f80829c206,0x9b183d924af1c4ae,0x969b028007c9c2a8,
  0xc41cb8a8f28861b2,0x860940f80829470c,0xc3645a6c18e8c658,0xd03e020865c3e5a1,0x9746f41090d6978e,0xb7125c4d25d30004,0xb88eee886009c223,0xd4ac85fc6969c4c1,0xc00c01384361872d,0x804e11189a959fc6,0xae4e399404625dd1,0x88120138436387a4,0x825cad3d31cee8d2,0x804e100811475d35,
  0x8e706a91c1025dd1,0x825cac2cbaa856a3,0x85484c1011475d35,0x81009c9056040900,0x820a040276e24daa,0x8c2f0d916831c908,0x81009c0ae1f2d0ad,0xc319011891008905,0xd8096c0800a94117,0xa4412ae184b66750,0xce5e080800aa004f,0xa09570c004af8a5b,0xaf04040056c167a4,0xb6493d03e296c5ce,
  0x8228180800a54007,0xbc1b28280922e72f,0x8100140333ad43b6,0x800c01b822c0805b,0xbc06f5d8d9266501,0x836675ab616bdcd6,0x8300f82045e04023,0x99940c30100dc150,0x9f021db0216706c9,0x810600b859c04180,0xb5002c08300b819c,0x8300800a60200200,0x8048080000401b00,0x870a00080]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 7 7 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 7 7  c0 seg0

end PEqualNP.Outside.L_lib_26020

theorem PEqualNP.Outside.L_lib_26020 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26020.bridge PEqualNP.Outside.L_lib_26020.clList PEqualNP.Outside.L_lib_26020.unsat
