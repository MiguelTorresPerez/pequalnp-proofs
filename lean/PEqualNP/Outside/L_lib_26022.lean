import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26022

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
def gapW0 : List Nat := [0x8000000000000000,0x8000000000000000,0x100]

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

def clList : List (List Nat) := [[1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x14f01000c310986,0x16f005d312f2587,0x12f0a1a880e087b,0x105560b6c000531,0x1000555183f8911,0x1310a8a60646340,0x13c86000c055955,0x148118089047188,0x157558b781b372a,0x1627227005d5b59,0x18a326122873c86,0x10023890d74703a,0x11b673748176c13,0x12f3e5044318c78,
  0x16c8780005d0c59,0x1321b6178485822,0x15954083e8d1767,0x18072273c005d5b,0x18c1d7c37201183,0x17b5182572a2b0c,0x13f308e1b78484b,0x156290c0005082f,0x111481a8f05110b,0x13c000559570831,0x1236874702e880b,0x11b5090671b1716,0x10559572f3f3148,0x1481173784a6400,
  0x18d172367741b56,0x18b005d5b595708,0x122878e8d3c7227,0x11137908f326153,0x171633a4a0d7300,0x1050a303f8f0460,0x14b6f112956005d,0x159578b380b5105,0x18d8b7227005d5b,0x11183808f862d01,0x15b59098d1d3720,0x1862d017227005d,0x1201d643711808f,0x18d005d5b593e8c,
  0x16437118072273c,0x1570c2b8c1d7c20,0x148784b7b51822a,0x127005d5b598a1b,0x11f8e8c3c8d8b72,0x1504d1b8b70898a,0x14d8c1b48780002,0x1000b18022f1150,0x18d161b680b2e8b,0x152000c5739413b,0x124115090322817,0x10c050b1802572f,0x1678c64117e7400,0x14a4b5b06261a8d,
  0x121161b91466855,0x14668554a00183d,0x15b083f310b2f92,0x11f89707227005d,0x1538711000d3a74,0x106265c7c636090,0x13b931668352e91,0x152000c1857392e,0x11f1a943e14288d,0x1534b6f005d083a,0x1083f310b92065b,0x1703a7227005d5b,0x17e74111f00890d,0x14e4894261a9392,
  0x1005d08510f1a95,0x13f31921653356f,0x172278a005d5b08,0x17195737a115692,0x1083f926063044a,0x10c927227005d5b,0x10c0802301b968f,0x10c11023072005b,0x14e04338b48712a,0x17b41827c57602b,0x108309717325861,0x180927227005d5b,0x14b6f96300c8a11,0x10a7c8238205107,
  0x17e3134662b5857,0x11b240a9828524c,0x153005808022b31,0x15c7c60048b712a,0x199465506662658,0x1311b1d24111844,0x15c4e33000c582b,0x155066166264158,0x11b166768174632,0x1278a005d5b0892,0x1486c9711809272,0x17c99709853874e,0x1005d5b27646020,0x186017f928a7227,
  0x15138100230808f,0x102592b8a4e484b,0x1928b2a37000a1b,0x14800090a331b02,0x1975043118a7f4e,0x11b0d2a59563843,0x15d0f6b81003319,0x108851849337969,0x10d5638403a9a22,0x1179b6b750f5a00,0x1188500331b593b,0x12a2f59565f0822,0x12f005a0a191b0d,0x19a573f973b317d,
  0x19c49339b5f695d,0x1202100193e0421,0x12a563c3843971d,0x197810033191b0d,0x138352e9b0f666b,0x1331b0e0d2a563c,0x15e5910384e0009,0x149699b665d9a24,0x15a09300a3e1b5f,0x1809225717d2d00,0x13b3162839c542f,0x13e925f7f9b3f97,0x1272d005d09300a,0x10b7f38514b6f5f,
  0x1111d9c20073005,0x1005d09300a8f37,0x16f50298f927d27,0x1920b380551434b,0x13d29005d300d3f,0x197380b51054b6f,0x100090b043e0e1a,0x109308f9c47072e,0x1922f018f27005d,0x17f4e4897305413,0x1331067598b7837,0x13a92585d197957,0x17423000b045927,0x15d093e970f6b3b,
  0x1134f2f868f2700,0x137877f4e48546c,0x15d925767618b22,0x15d092f9b84795c,0x1972f86274f8f00,0x12267877f6d543d,0x184795c5d926157,0x15a310d2e593b9d,0x1843822155c5d00,0x10b3f2e599d793f,0x1543d2f005a310d,0x19a1f3b7492239d,0x18f094d77636e40,0x14f868f27005d09,
  0x17a9d9b543d972f,0x10e3f146e606321,0x1312e3597086f38,0x19b086f380e005d,0x18f005d310d2e25,0x16f2f277770443c,0x1547309481e4e65,0x10d2e9b63134a4d,0x12770448f005d31,0x12e687345539b2f,0x1310d24449d484e,0x1310d9b5d585c00,0x170442f278f005d,0x13d68734553879b,
  0x17c9d3350132e43,0x1265d7957678b60,0x13b745561464206,0x1160b18040f0f6b,0x145002f112b3a1b,0x142555046436854,0x10b0f0f6b613b74,0x12f112b2d3a1b16,0x1640f6070000831,0x13a0f1f74899120,0x18f005d312f2b2d,0x10694261a9b5387,0x10a6b988a80560f,0x10008310c242b1b,
  0x1504146988a8056,0x12f24112b3b1b18,0x13279175733000c,0x191556622066126,0x13b1b4645686446,0x108310c2f242b2d,0x1674660706b5300,0x12d0f644a54738c,0x1878f005d312f2b,0x1560b6c460f9b53,0x1904568602e7005,0x1312f2b1a461f89,0x19b53878f0f005d,0x12e700563560b6c,
  0x1559095451f6840,0x1112b441b0b1802,0x1335800310c2f24,0x18c486717326141,0x15d312f2b0f3799,0x10a0f9b53878f00,0x1005455706b467c,0x100310c1b2c0346,0x11b2c404a637380,0x1005a310c2f242a,0x16d137d50431146,0x1747a1f21406763,0x104553217612322,0x173434500311106,
  0x10f005d312f1b40,0x14d40279b53878f,0x10460644a731155,0x1005d312f0f7170,0x10b400f5387278f,0x1707d5043451105,0x1310c2e3e40682e,0x12a6b484e806c00,0x127400f9b005d31,0x17a3c8f6e143f97,0x195467311216360,0x19b6b005d310387,0x1143f972756400f,0x10a890054738f6e,
  0x1934a7e6474601f,0x15d311a3f26941a,0x12756400f9b6b00,0x12e6f8f6e143f97,0x17e741f89456853,0x15d310f26941a93,0x133484e3f870f00,0x10c0f8f005d1b2b,0x104714e48802944,0x18b8a2a7d27302b,0x1413302507c0a60,0x11b331732586165,0x127440c0f8f005d,0x15043113380297d,
  0x10f6f33005d0427,0x18f27050b38514b,0x15d411750437d0c,0x138514b0f6f3300,0x18f07301127050b,0x117440c587c208e,0x18d7e3166226132,0x1440c0f8f005d0f,0x1050b38514b6f33,0x10a208e11270730,0x137341d2b17587c,0x11752287e31664c,0x1302f19280a3b1a,0x1071130050b0005,
  0x166374c1d0a2056,0x10a1b0452287e31,0x104712c0f000519,0x12f190a17021025,0x16a340f00050c30,0x111301a05170b04,0x10a7b2058560719,0x10b014161364c82,0x12f170c01000c30,0x16a010f00050c30,0x18280578e2b2d17,0x13018274b7b5196,0x12b2d011700050c,0x129807a112a243c,
  0x12e1a24325e3505,0x14a3351384b0030,0x141361900305342,0x100050a58263b34,0x1583352287e3166,0x127011700050c30,0x11a81341e653204,0x11a5910143a3833,0x1231a6a760f000c,0x101491c03821236,0x127170100050c30,0x17602103c333204,0x10d560500802530,0x1245e351d391538,
  0x11e038549693614,0x14b1752287e3112,0x1010f00050c593b,0x188222c155c3c86,0x12427793e708461,0x10f00050c2f0b50,0x1708601000d3a6a,0x117891f6c90532c,0x10f00050c593b0b,0x1703a6a3c860117,0x1157b273711000d,0x11b0e4161363e82,0x17b082c0f00312f,0x10100050c59170e,
  0x11770886c0e3c86,0x11f2527741f2389,0x1005b58322f1a4a,0x17606364282657b,0x158322b2f1a3a27,0x1261a6a0f000c08,0x12f1b065b534b27,0x13a6a0f00050c0b,0x11770860111000d,0x11f68890b2e6c0e,0x167288d52277e74,0x127537b16821b3e,0x14b00083a1f1a24,0x14a1f4f1c065b53,
  0x11a06821c36005b,0x1000858323a1f4e,0x10b064206657627,0x18601170f00050c,0x11b11000d703a6a,0x11a937e741f8940,0x11b1b484e061c26,0x10401170600050c,0x1467a48564e400e,0x1860100050c0160,0x11156886c1b0617,0x124165e3505737a,0x11a1e3665147653,0x100051a2a580634,
  0x10d002f010b0511,0x135657a324f443a,0x1065a2434755e1e,0x1010600051a2a17,0x12d443a0d00112f,0x1250210324f0b05,0x17e3123121e0385,0x100051a2a062852,0x10b0d0500112f01,0x1067610324f443a,0x11a2e0a0a1c6949,0x1562a4401060005,0x10030021032244f,0x16562378364200a,
  0x12e025a75661e31,0x13a0a2f0100051a,0x1300c326c3d000d,0x12f302c0b0a0210,0x12e30050b001a2b,0x11a02371d7f680c,0x1050b0206010005,0x1440a2007306c3d,0x1052f061d372d7f,0x10e2f012c020f00,0x17004672b57827b,0x18b00370d7f6d3a,0x106022f00050d00,0x104443a0d00484e,
  0x10100010005002d,0x1000f001b2e0a09,0x12d082c54484e71,0x19c80592925104f,0x19a3b316224835e,0x1000c024969185d,0x12e0a01726a000f,0x11804440102001b,0x10002002a0b2d3a,0x101927a0960774d,0x12c00020f001b2e,0x17329130154484e,0x15a6e041539634a,0x11b0b0465921e75,
  0x12c290e01000f00,0x13730107f540c13,0x10200251b017859,0x104297b0e010800,0x1255f102d7f4471,0x16278578359829c,0x169185d9a3b3137,0x1012c0f001b0149,0x1680102000e1804,0x1020002042d442e,0x19c07306c3d0001,0x1540004002b0604,0x105050104001d04,0x10e070b0104002f,
  0x10506040001000a,0x12d7610324f4402,0x139241d5e215907,0x15008751e5a8415,0x14401060205000a,0x11d10324f25072d,0x14923691519397a,0x102000a09070312,0x14f2d0004010605,0x121082507761032,0x149693614245e35,0x139638362311203,0x10a02751e5a8415,0x100150707440200,
  0x102004d082e0102,0x104080047046d06,0x13501040051045e,0x1097a0604005808,0x1180a3c05080008,0x1002c0447070900,0x10400440b1d040a,0x106040007043906,0x1020b090025024d,0x11006070a010800,0x103811292237615,0x102003003694936,0x102005302320105,0x100030011002208,
  0x10b02004f025504,0x176010200000084]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26022

theorem PEqualNP.Outside.L_lib_26022 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26022.bridge PEqualNP.Outside.L_lib_26022.clList PEqualNP.Outside.L_lib_26022.unsat
