import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26010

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
def gapW0 : List Nat := [0x8000000000000000,0x8000000000000000,0x400]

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

def clList : List (List Nat) := [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32], [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10], [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64], [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81], [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0], [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2], [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18], [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46], [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13], [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65], [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37], [7, 13, 35], [80, 94, 49]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x15c005d55334288,0x10f528972466a7f,0x13100615f5b5957,0x1685f0b027f3660,0x1648170015b113c,0x1545333420d8a2e,0x113507c673e005f,0x18129171e4c7353,0x15333430d4a8b7e,0x1288c45172c8100,0x11350005f04152a,0x12a29358d73611e,0x173611e57005f15,0x15f5333432c0d8e,
  0x107297e8b673e00,0x18f210947798d8c,0x100615f5d565343,0x13b1a6a288e3687,0x1174c1e6609020b,0x10e905750442a55,0x16a28005f5d330c,0x1035d3b291e090b,0x14a013f7c658688,0x148746978854c4b,0x1420591151f5127,0x12800330c2f0f12,0x14b603f1a706635,0x1330c370f124291,
  0x19168291e092800,0x111813c706f014c,0x100615f5d335292,0x10290090b6a2831,0x14c23661a603691,0x15d330c8f786f4e,0x16a90289200615f,0x193608f36910b02,0x100615f33530d43,0x15f615d33888e36,0x18f8a88938f9200,0x13d0032520c424b,0x10c054a92015b70,0x16d353a82005d32,
  0x188626a4d0b6503,0x131878800615f5d,0x1085b8f3d922382,0x11311923b026a2e,0x1203f94023b0043,0x1323310003b2b29,0x1002b0722950d49,0x12902230f960d58,0x106197157004b55,0x15f5a4939635659,0x132520c432c4b92,0x101555b3d238200,0x1922a6d072e8308,0x1278696950c3818,
  0x1320c4392596306,0x192362382870061,0x13818863b83352c,0x15963952700060c,0x10c050e34232997,0x1597463270c005f,0x13428988601062b,0x11338005f3b0e36,0x15f3299741b272d,0x192238231870061,0x14d65036d353a8f,0x10d582700970c98,0x11e4a9a012b8305,0x1283e00333b4f29,
  0x1174c230c631281,0x10c4f29204b0e9b,0x10939570c790033,0x11e9a8606015a2b,0x13e0033223b4f29,0x10939576b9b9a05,0x1291f029b065a19,0x10939275700334f,0x1081d4b9c065a19,0x144002230030449,0x1251e472a557079,0x14f299a0d61040f,0x19a283e0033223b,0x117154c231f0c9b,
  0x10f4a9d819c4101,0x13581283e00333b,0x1281f039c174c23,0x13e38006133223b,0x1425d4a151f1328,0x11a02601836709d,0x19e9c17414c2366,0x1610c3054050f43,0x1661a0260183600,0x16133223b281f9c,0x127509c283e3800,0x10f9e91020b7f9e,0x1280061330c5405,0x10e9f91020b7f9e,
  0x1283e00333b5420,0x19c031e65091b2d,0x1889900615f223b,0x19c389a7b20283e,0x10ca0509e6b9f05,0x1600061330f1257,0x10f28a00b917f36,0x14c00615f220430,0x11e1f6b1350999c,0x131a01a224e2915,0x10f5542a181177e,0x15f430d935c7f00,0x10fa09331990061,0x14c00615f220430,
  0x1609336a17ca09c,0x1a0196f06784e1a,0x19c00615f220430,0x179a07b4c208899,0x1014e3115171281,0x1a2090b5d468622,0x126889900615f31,0x10f897f46937228,0x1a0a29c00615f22,0x19e7b2099883167,0x1784e1a3689a171,0x10e9b241f5f7415,0x13a0c0e2ca37754,0x14e1a60005f3022,
  0x109a4271f741578,0x1333005520c2d42,0x111295b4b013f00,0x12289130c006e1e,0x120a2998800615f,0x1a3893167a09c7b,0x109125d7086a436,0x1059c130c395a15,0x1300e0c42522d03,0x15d13860ca40033,0x10c423a522d039c,0x1014c9c0033300e,0x146060b13095d86,0x1423a522d9c224e,
  0x19c0033304f0e0c,0x1a0a47079126327,0x130230e26210305,0x15d6f1e130c0033,0x151483f69868503,0x130230e0c3a2ca3,0x1784e1a60005f33,0x1866f014ca02774,0x142333a2d9c0613,0x1679c00304f0e0c,0x1423a9c8117794c,0x15f33304f230e0c,0x10e3b04a59ca300,0x117794c23003330,
  0x10e0c3b05349781,0x1979809005f3323,0x1304f230e0c3b97,0x15d1e97a5005f33,0x151013f69658603,0x1970c394a5a8548,0x1888900615f0e0c,0x19ca3977b20a299,0x1a200615f0e9736,0x1794c673e319799,0x100615f0d8a8117,0x193a18a93319997,0x14c00300f262104,0x14388135006196f,
  0x188978a00615f3a,0x11a60367b20a299,0x15f719e9374784e,0x1919b0c54770e24,0x10b7f00330f0c42,0x1230f35049c9102,0x1506b496f4c0030,0x19900615f359c57,0x19ca28988918a97,0x1615f88570c389e,0x1918a9789a29900,0x118240b099c9d88,0x14c23490c6b9638,0x133294289551780,
  0x18a3e7c91a1000f,0x1005e0f33400a29,0x18a6b30576f0f89,0x12f005e0f333004,0x16f30136b508a4c,0x10f33363028350e,0x11e2f358a880061,0x13824369e917e29,0x16f784e691a2160,0x15877844854850e,0x1404b34971d516b,0x10e70420f19000f,0x18800610f333630,0x1570c0e97358a2f,
  0x10f330d354a2999,0x1456b2c5789005e,0x1610f33360e6f30,0x147213e280e8800,0x16b5099357e6229,0x1423f456f30441f,0x10d04995114154a,0x150005e0f333528,0x13f456f30441f6b,0x1239c5114154a42,0x1761451003a152a,0x12805154d459d40,0x19d1f0033405400,0x1005e0f33352831,
  0x1457e0835993e28,0x19d159c4a423f29,0x1289d1f6b005876,0x188090e00610f33,0x1917e29351e8a9d,0x11a5f607138369e,0x100610f330e4e78,0x10c6b579d090e88,0x17c3e71285f8a30,0x15e0f322959358a,0x18a306b5f574d00,0x10e00610f313a29,0x1628a36a1717c88,0x1349d8307426d19,
  0x11319000f0d3128,0x1350a9e08455042,0x16f08005e0f3128,0x1520d289e6b3050,0x19d646c005e0f32,0x15b459e37264f4d,0x17d5016354a3d42,0x1870e00610f0d8a,0x10835238a9e6c88,0x10e00610f0e5b3d,0x1358f2392828a87,0x1320c183440028a,0x10183631d27000e,0x18a85485951052b,
  0x1880e870061320c,0x1036d3a8f239282,0x10c8a2f624d6965,0x131054628349213,0x12892006e136200,0x1000e320d054246,0x1535d4d9264086c,0x185163c264a684f,0x16e051d00277d37,0x10d059269480351,0x145086c000e3252,0x1000c92112c3d5b,0x12e1e39a2626e57,0x14e5e000d313a15,
  0x1115c9c0507781c,0x115a25c3b000e55,0x16c000e320d3a39,0x11f27a26d4e1c5e,0x1043a10a29c1507,0x1464f6c000e320d,0x1613287624da222,0x192646c8a870e00,0x1507c375c26a223,0x18a4a165d4d7d13,0x1a3145100062a23,0x1790e00613a0454,0x15d4413502d7c87,0x11f12158a3f4a86,
  0x12303a51b16057d,0x1440e8700610426,0x1a313065d863f8a,0x1790e8700613a04,0x16a202272465ca3,0x16327a515127b4e,0x1613a0d022330a5,0x120888763270e00,0x13329769c511d2f,0x16a5c7b7c12547e,0x100613a0d0223a5,0x10872a587a3270e,0x176517c3f5c4546,0x1613a0d02a55433,
  0x16300270e87a300,0x1542933407658a5,0x16a625c12577c7e,0x1613a0320a67b20,0x15d130ca30e8700,0x14b3678674a3f86,0x15c5b4608721e29,0x122a7681b3c2d11,0x11f051500032621,0x187a300613a03a6,0x13f4a865d130c0e,0x1489c51a7856fa6,0x10c4d2a239c6903,0x15159000e3a051e,
  0x14854693303769c,0x1613a4001868506,0x127a6a3880e8700,0x19c1d2f2863a500,0x1604b2940765805,0x1611e22054e1a78,0x10e20283e408700,0x17b6a9a5c389f05,0x188400061262036,0x19f0e2823753e87,0x14886a406363878,0x14087880061020b,0x105270e1d2f283e,0x15b002375596351,
  0x10f6e1e03694885,0x187880061020511,0x1270e202f283e40,0x16f014836590563,0x17b126a700b0f09,0x140870e88006105,0x1130c052328753e,0x10ea0a74a9f5d38,0x14d82000c351632,0x10c092d35140e65,0x14b293f0e03000e,0x10e0c094240350e,0x173281e0e7a0500,0x10334128f3a756d,
  0x1790c13000e0c0b,0x1350e6d62283a4c,0x10e53000e0c0942,0x105000e0c09420e,0x17427122b0e7a01,0x1624b6d3a8f4375,0x1000b4b52362f1d,0x10c090e3d5b4305,0x1182c3b0e01000e,0x1570c3867753679,0x10c053a40742b27,0x143484367820500,0x13203183b000e54,0x186000e08283b2f,
  0x162036d1d83135d,0x10e0c2803982f65,0x150135d860e0500,0x143033a70483840,0x15f02051d987509,0x15d860e000e0c3b,0x1596306032b7427,0x19a902083950800,0x10e0c3b53021d7b,0x15d0603860e7500,0x11d172b59746327,0x10d95836d813a79,0x10e0c3b53123284,0x1121d5d860e0300,
  0x16d813a4479170c,0x13b120d14328483,0x103860e05000e0c,0x1270c8323431206,0x10e0c0359956300,0x17c120603860e00,0x1290e46225c4e40,0x17c06000e3a0425,0x104250e46225c4e,0x150130e5d000e3a,0x105000e3a041012,0x1817243a2460379,0x10d044a301d174c,0x11781434c6c0500,
  0x109580326063311,0x1118a813f2c004a,0x15d2811681b3ca7,0x100044a24095831,0x1644d1144134a50,0x10e3a040e7d3716,0x15c12860e790300,0x13a0e7c11261d2d,0x143670e0305000e,0x103000e052d1292,0x10a5e1c086c3e0e,0x1120c574a5d2b34,0x13e0e0305000e05,0x12c3b7a1245086c,
  0x1802b55244d3d4f,0x1120e000e21433c,0x1454f2c3b037923,0x10e213c55801724,0x13c6c3e0e030500,0x128480a5e341c7a,0x13f271350000434,0x13e0e033c000e29,0x17327303394106c,0x105000e3d421b61,0x17a6c3e0e03123c,0x15c222d5e1b1c68,0x1123c000e341b46,0x16d626c3e0e0379,
  0x1462c3b1b522748,0x10e031c5e072283,0x179126c3e0e0300,0x12c4f864d5d1b3c,0x12752112d68265c,0x10020043142350e,0x157506b30735303,0x120043f310d420e,0x1429d190ea10300,0x13734118983947c,0x1030020043f310d,0x10642092b629d19,0x104253341834710,0x1435d3529120d49,
  0x10300200431470d,0x12a49301f446b57,0x1410425470d8d15,0x1123764563f2c45,0x131470d43205d35,0x1446b5012030004,0x10d8c152a49301f,0x141450442254a47,0x15750000435021b,0x120043f323b021c,0x18319941b500300,0x120043f310c1342,0x11c236482280300,0x16149731f446b75,
  0x15384381332940d,0x12256373a266d18,0x1002004310d4328,0x149301f446b5003,0x10d42614a733115,0x12a255504174145,0x1043f3103172747,0x13310220e130020,0x11f940d61733049,0x12604114f252115,0x13d3f2c55451241,0x10020043f31030e,0x1303310220e1303,0x12a472761443173,
  0x10e3d3f2c451755,0x113030004203f31,0x13e214711621b0e,0x1030004300d111c,0x11e47297e3e1d6c,0x120043f150f0921,0x14701114c0e0300,0x14110064819251e,0x12091830d490433,0x1396a615a0b0f09,0x1043f301433107b,0x191434c11030500,0x11b50442a551720,0x17b6a9b0b330910,
  0x10e030020043f0e,0x18382100f01114c,0x10f187f3802942e,0x10020040c301432,0x1232e8382014c03,0x12a3855187f1702,0x1066319491b9544,0x120040c30140f59,0x191430f4c030500,0x11b50442a551720,0x1396a5a0b060919,0x13017342933107b,0x12006190300200c,0x19a7b6a215a0b09,
  0x1040c30016b4939,0x1470f014c030020,0x10441064819251e,0x1445949140d8310,0x104321929340f63,0x106422b19030020,0x15949140d044183,0x1040c1529106344,0x128012547030020,0x18d1b0f0e752382,0x12813320d77496b,0x16b54500300043e,0x1030020040c0177,0x17523822801130e,
  0x149616b1b621073,0x12b434810320d77,0x13f2c4517000d53,0x10300200403043d,0x11f446b130e1101,0x161733115774930,0x12a5510a17c320d,0x126414f04212547,0x10300200401122b,0x1621b041101130e,0x10421093e0f2547,0x135010300200d34,0x13e316c2f08972b,0x105000d28520e67,
  0x135280e9e433103,0x13e670e0300050d,0x14202454f084d6c,0x1050d350e0a4a66,0x1200d04570c0e00,0x15f310f0e040100,0x101030020350232,0x164350038574004,0x137662602185373,0x1839542594a560a,0x1187f0300541010,0x10300203502320f,0x102103857400401,0x1755b0f082e3d35,
  0x10103002035020f,0x102103857004004,0x1291a1e280f0a66,0x112635949954b60,0x104010300203533,0x1660210380c0f40,0x160291a1e28496b,0x1350f32840d954b,0x135400401030020,0x11056381f0c6b0f,0x1123726642e1202,0x10f350103002032,0x14004082b704219,0x1000c381802832e,
  0x101030020019596,0x1422b190f400435,0x1180b0920127008,0x104969a0c7b386a,0x103050033303b10,0x1209174753e4301,0x19b5f7b38716a18,0x10417554c800c24,0x13e01030033303b,0x1664c6f09020b04,0x133300460341a0a,0x167044301030500,0x1091a604e349311,0x14303010500332c,
  0x18b8e7a673e2804,0x171095f2147297e,0x1050033350b7c99,0x13e280443340901,0x13fa744451b6f67,0x10301050033048a,0x13409673e280443,0x13134060648190b,0x148190104030004,0x10734836d064262,0x103010500040d05,0x14d1b6f06641104,0x17d37264f1f6b45,0x111097a342c1656,
  0x182050403010004,0x106642e02747523,0x11f4437611b2673,0x1140d32846d3a56,0x103040100043b06,0x14d5f71187f0923,0x10517554c800624,0x106068205040004,0x14809350305004a,0x10034073d040600,0x119010504030906,0x15f248055708342,0x10862662e021071,0x1080a344007456d,
  0x10a090e0507000d,0x100360b6f010700,0x108003a0c4d0407,0x106090052094005,0x15f010b00590b36,0x109750809005e08,0x11e0171030b0055,0x100100874010800,0x103080013021009,0x12e040200300902,0x10b660502003902,0x15c08640409005b,0x100260226080900,0x108004f080a0c02,
  0x10608004c06370b,0x11f010600030156,0x100590206002306,0x129010005010006,0x1002b0057070100,0x101002401950600,0x104000008004a02,0x142030001000083]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26010

theorem PEqualNP.Outside.L_lib_26010 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32], [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10], [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64], [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81], [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0], [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2], [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18], [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46], [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13], [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65], [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37], [7, 13, 35], [80, 94, 49]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26010.bridge PEqualNP.Outside.L_lib_26010.clList PEqualNP.Outside.L_lib_26010.unsat
