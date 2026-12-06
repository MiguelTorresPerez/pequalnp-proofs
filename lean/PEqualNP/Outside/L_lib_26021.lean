import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26021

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

def clList : List (List Nat) := [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0xac01261837654d6a,0xea66ca8076b3a3a4,0x8097258c3820c7bb,0xb9d4c57413932795,0xc106f754266cb4c3,0xc6d55404b931d8c3,0xb1860dd273886f1c,0xa465ad2ac8390e00,0xc1d5781c16401893,0x95ba8c04b931e2c3,0xec6672121d6ab518,0xe7676e1007ec6033,0xc049b499f281431a,0xde0d0596c00fe3b1,
  0xea0ba0d1f224ea94,0xeaba8c04b931e2c3,0x99490292a0fb65ec,0x8096fe3b18503712,0xe276ba0deaaab6ec,0x80971d8c226cb7e0,0xe0c4ed741bd5556b,0x96de023b197089ef,0xcb630b764666e121,0xc78bab795dc01fc7,0xb3dfbb55d46025c9,0x9c67090808ec6193,0xc57e50186ce95664,0xef01263b1864f844,
  0x9232920520eab5cb,0xf0dc8c04b931d8ed,0xee82e2f5555b7615,0xc365c09190034daf,0xacd14258d00fe230,0x9d221935f650375c,0x8747038c58809fcd,0x917e6a68088ccf3c,0x8060cc915e5122a9,0xa73c50dbae6a4638,0xf1dcc0da6c868030,0x807f118334e4921b,0xf19a999f32f7c372,0x9435ce84eb848e80,
  0xa725c725a58021a7,0xe7e7cb8007f11843,0x80610d9a78253a71,0xc3e86f26e66c1373,0xa1e08f56d012e4c7,0xb986c570ce87a571,0x8c49d68309d1d22c,0xdc1675e5f00fd842,0xcb7ec2133ed1f0ce,0xb22bddde7eb80b00,0xe05cec632012d842,0xcb6109d9b5837c62,0x90237c8c05dbb100,0xc7d5548de011d93b,
  0x8dedd36ea46025c9,0xe0f1730cdb49bbe8,0xc588088802501ff5,0x8dba025bf649986d,0xc243c30da5fdf470,0xd0c2bf2e800c9331,0xc964998c277d2747,0xaa9cca3a4b585780,0xcb92ca11aeb483c0,0xe29d1d26dada9180,0x8780a9a0ebc11766,0xea46025c9650ba52,0x9bb8970f5e9c36d6,0x9a2854303817b741,
  0xbf64998a4ae7c293,0x8926520950ccb580,0xcb92cab853e6b457,0xaaaf2fa6dac8f500,0xc962976ee4902907,0xbb4aab3b3855c04b,0xb1481ce520f03024,0xbc26ce115d801fb3,0x9e586321c9814b1f,0xa255d223f8a19a25,0x984428041744d206,0x90001958e1ed0f37,0xa3d55c04b92c480f,0x8fe850e6d2acf642,
  0xbf6090a063919ba0,0xa6a0c2e0b3b76f80,0xc666c21a412026ce,0x9e18d14a0bf7403f,0xb59afc4bc2673886,0xea46025c920c0ca6,0x87c125de713d8857,0xe00e4004b6094323,0xb6b386d6896373bb,0xa320025b04a8c412,0xd995693681b9ddc9,0xc5d2088d65f865ee,0x809034db47f36253,0xe81a0183a655f759,
  0xd7b4018241a68a09,0x8b4ec04d042b3996,0x89697c0486090689,0xb3434102c5258632,0x89be8c80096c04e4,0xcb188e747b22cebc,0xc1a4ed53c2980480,0xe12a6c1e5977a067,0xba246829f344ed27,0xa8354ca80621d037,0xa320025a50a7c985,0xbd33960520ea84b4,0xde08bb3622cb00b5,0x85b73019a5f5aa8e,
  0x80961d79326a0f98,0x817a67289688c805,0x9a096b332d788b2c,0xb44640280961c98e,0xebc4596017b1c989,0xcb0a38d68096b332,0x86284c2b44624800,0xa12b92dac6708b32,0x938c184c66e807f4,0xb7403fa004491d41,0x86561400d62904c6,0xef58552db6708b32,0x801ac40c732f4481,0x99dd960520ea8485,
  0x9630b1401b0d5ea4,0xd3063af04839ade2,0xdf0f240ab0a00681,0xd06128b0be4c8e86,0x930eeaa4f9096e2c,0x8b3b7de010a01824,0xa9c6b65e18ed844e,0x9e94c21b963910a0,0x8060903d490eaecf,0x889cc059d797c085,0xa140a71ad9785b47,0x89a921d1c2fc83e4,0x8628427120200d85,0xe1b52ebe70e04030,
  0x804a1911b1024436,0xe9c23db0a1000481,0x80601820972c61ad,0x8a8e006087640385,0xcf98fa54871607a4,0x911e4d3124086357,0xa0431abcf9928030,0x900e140806018792,0xb81922c249c2443b,0xb31aea7d444f894a,0x8c201c28100c0309,0xa92522c249c2443b,0xcf2eea8d4155c68f,0xbb922438100c014a,
  0xaf9586d26975c6e7,0xbf9b129c5d2088d6,0xb7bd040820050787,0xbc04040144819e67,0xc10214100280ca06,0xe75418a830f996e3,0xd31c12d6137c2b55,0x8e0939200b13541a,0xbb64141010601906,0x80e02ab0fab2d508,0x9a0402c28486275b,0xe59c001050604006,0x8034b83283162da4,0x830401906011e701,
  0xc6717820854ed905,0xc89f62da4ca18500,0x8502081806401f4c,0xe1379605200aa5b2,0xc204000210961227,0x80801cd810800401,0xb3001003b016c184,0x805c192830000d84,0x8448182009210304,0x8401102d80a1003f,0x844e042005805402,0x8100902980e14002,0x8354082807808586,0x82004403b0614023,
  0x82a4041000e06300,0x80003c00a080c02a,0x11e040020001b81]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 7 7 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 7 7  c0 seg0

end PEqualNP.Outside.L_lib_26021

theorem PEqualNP.Outside.L_lib_26021 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26021.bridge PEqualNP.Outside.L_lib_26021.clList PEqualNP.Outside.L_lib_26021.unsat
