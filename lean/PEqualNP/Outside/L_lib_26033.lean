import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26033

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
def gapW0 : List Nat := [0x8000000000000000,0x2000000000]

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x1610025102f2d64,0x14043350365083c,0x1063566185e4d00,0x165004043372825,0x16718460b4b6112,0x1003f2a3937252d,0x14e6046270b6157,0x13f3d393767642a,0x15709475a004043,0x139674d19126766,0x1004540433f3d3b,0x14f245c14602667,0x1613a2d021e3552,0x1433b050636680a,
  0x12165400f260040,0x125665c0324523f,0x140433f3d3b052c,0x14d661247685700,0x13f3d3b052c6619,0x12f09665a004043,0x1213d3240682647,0x1433f3d3b663f2d,0x16610675a004540,0x1270b6109476843,0x125672a64404e46,0x1115700403f2a3a,0x1392408644e2761,0x124293621300669,
  0x1440c0f11003f3a,0x1011a492140004b,0x1004024361c6a38,0x16624355c2d1426,0x154004745433f3d,0x15d26470967665a,0x1401027603d6a69,0x10040242a07366b,0x1401027603d6a26,0x10040243721196c,0x1186d35242d5c46,0x14d2c1800404334,0x1004043242a076b,0x107352d466d416b,
  0x137196e233c5b24,0x1352d4600243a05,0x1402d02186f203f,0x13a2a704b2c1800,0x109004740433f24,0x1266e6f0044116b,0x1243a2b0671695d,0x10c551100474043,0x10b6e466d26625d,0x1243a073772590e,0x16e6d410040433f,0x116354e2d0e6c46,0x1433f243a704920,0x171705466004745,
  0x12f603d156a2672,0x14f5c076f374413,0x14043243b07721e,0x16a3d592f6b4300,0x173422e0e6c6d41,0x146004024063719,0x12407352e2d0b6c,0x1740e4259233c5b,0x13f52003b180513,0x1004540270f7503,0x1243b1876244f50,0x11872004540433f,0x121742f004b4d6d,0x1433f2470024e75,
  0x176727054004745,0x103760065680f73,0x15e4d0043250619,0x11c770b6146190f,0x1040b0025061902,0x105385b233b1261,0x13f3c2519675c0a,0x177007657004043,0x13f66673b681546,0x170665400474543,0x1004b4d6d186757,0x1754f024e217411,0x1250618675f0b03,0x16d18004540433e,
  0x148177411004b4d,0x167035f4f04024c,0x166004745432506,0x126467700766754,0x155610c11405d68,0x1454007191d7027,0x11e245c26463d00,0x1004540262e784f,0x11c0226794f1e24,0x178040045402519,0x15b120864512e5c,0x125191c0279233b,0x112617904004540,0x15c050a385b233b,
  0x14540432507197a,0x1195e4d32797000,0x10d530e5c786143,0x1434525077a3520,0x14b4d6d187a0040,0x13d603b14261241,0x145432567401027,0x1187b7a67540047,0x16d180040432407,0x143663d6a2f414b,0x125676654004745,0x1356a2d707b726b,0x1593c0e24076e6c,0x14033240719672f,
  0x12407352d700045,0x1277c592f233c5b,0x13d310040422407,0x1077d4709286a59,0x167310045404224,0x1303c4b782f7c18,0x1402410267e3e29,0x17d3c08782f0045,0x17d310045404224,0x1280259757e4e25,0x17e402600475309,0x14033252c0e3d3f,0x112005302574e00,0x1273d027f264740,
  0x112610045403325,0x179143d00402647,0x17d004540422775,0x17e282359756131,0x13d11481702537f,0x1367f145e41303e,0x140260040332f2a,0x1072a806014105c,0x178756654004745,0x13e5d30417f2831,0x12e457005293c23,0x133250734221970,0x153797057004540,0x12006354c0d1732,
  0x142073470194333,0x13031577d004540,0x14c17532c18703e,0x100474507790633,0x180317d78756654,0x1185c402641703b,0x180530d125f4b14,0x10d000033061604,0x166540047455453,0x1805f0b79757d31,0x108390318462640,0x16f745317334e05,0x140060213186611,0x1197711746f0000,
  0x177460006250237,0x140334206250279,0x1126f7726400000,0x12f3d1c8128473b,0x12e0b0044062520,0x13d8239051d4550,0x133062503180d20,0x1365f81532a0044,0x11f174533053903,0x1120d3c1a38834e,0x14e171f33130033,0x1420625030d3c83,0x15f0b5928530033,0x12c2e8442808336,
  0x182390a24004025,0x147403342062518,0x182831854537900,0x1115f4b0d30405d,0x117487e0250840b,0x133420625201c85,0x18459610b004440,0x133420625828128,0x15e827954004740,0x11985460f855d30,0x126730040330624,0x1062186005e400f,0x185820047403342,0x1592f4b30405d18,
  0x1876a6047100928,0x10928004224372a,0x140334742068247,0x12686854e258200,0x1863c082f59872a,0x1292a002d202218,0x10040242d14883c,0x1242d19893c2407,0x12d358800474042,0x11b4b5e305d2646,0x10047404207247c,0x15d304b18892f7c,0x142072d1889863e,0x15d304b18004740,
  0x1252d3a1424863e,0x13420241d004440,0x1191e1611206464,0x12e462600403342,0x142530428514505,0x1403342262d640d,0x18943547c820047,0x15c406408353924,0x1252c3489341e0d,0x119305700334207,0x14c1753123b233e,0x14207252c8a0633,0x126418984004033,0x15f12143b5c407f,
  0x140473342640d53,0x17c64618a7c8200,0x100403325151236,0x17c14355f0d4026,0x140334307251512,0x16d417c4c175700,0x1257c32040d4635,0x100444033432d07,0x1537c0839246143,0x10446265c1e6f34,0x143442d077c512e,0x17b6b887c004033,0x14026462d35595a,0x13734131e0d605c,
  0x10040432d186f08,0x144432d7c4d6f18,0x176856f7c003340,0x137067626407700,0x182777600432519,0x1840040432c2519,0x14d19417646265c,0x105385b233b0412,0x12f020612201c8b,0x10250510b042e00,0x1004033432c257f,0x13b124d6d188284,0x15f8b406600417f,0x1024e1733053903,
  0x13340432c7f5008,0x185256b592f7f00,0x1024066004d184e,0x1404433437c502a,0x1474033647f7c00,0x124187b7c645400,0x14d7b1831004032,0x13b400636652166,0x16865000f680043,0x10040432c241906,0x1322c2468657311,0x172687b2f310040,0x12c660e6e6c6a3d,0x118826831004032,
  0x127663b21124d6d,0x12d36256814413d,0x13b5a2761003243,0x100403207360815,0x16b685c266f6631,0x1131e15603d5a6a,0x124153408213744,0x12d8800402d191c,0x1191c2611026b35,0x11e513404210032,0x144403207085c2e,0x14608436f663100,0x16b351c24576115,0x1241e345c0d0e32,
  0x173004043190637,0x164540047400876,0x1652624086f6631,0x164096925715d68,0x100323624190c06,0x14962211b5e250f,0x1070e6538011a0c,0x11d540800472419,0x1136c3d2d1e3556,0x1163449003a0f3f,0x1003219073a126e,0x1196f0d35322021,0x10800473236242d,0x16c346e6543644a,
  0x1002d181d2b061c,0x113063760298655,0x12d134b1b2c5a36,0x1146f0032364724,0x1212c3d44270906,0x162011a1b494b25,0x118063b02290c38,0x118387400210032,0x1142f003236242c,0x1491a362925113d,0x1132a60501f0248,0x113080047323624,0x1655e64194a382f,0x11c0a2d3450213d,
  0x12c5a37010e493f,0x14a080047322519,0x123273b125e1954,0x119651d50560a5b,0x14a081300473236,0x132300f5e1b685a,0x100473236130e5d,0x156035f14651308,0x118652706610a39,0x10e581308004732,0x12750031d562a54,0x12c5a2f065f2e42,0x108466513004732,0x12d5e5a190e584a,
  0x108004732133f21,0x1422e46650e5813,0x1443f092d615a27,0x11903122d072021,0x15a350d20324300,0x14a631308004719,0x1460f20195e531b,0x12d315d8761590b,0x1546313085a0047,0x1553e3c56862a5d,0x1060c815f280703,0x1135a5d00472d28,0x15f0b6109550c08,0x1030c2a56400380,
  0x15d63130800472d,0x141320c44535a30,0x12d0c09065f140d,0x1305d6313080047,0x14735070d1b4b0c,0x13d1441085a0c00,0x11d0a3956035f2f,0x108135a0c004702,0x1407400110d2c54,0x15f50031d8b562a,0x113004706241d2f,0x12f63085a0c531d,0x1501402874e5925,0x106161f601f2a36,
  0x1038008135a0047,0x10047061d2a5640,0x11f1d546313085a,0x1812a59580b145f,0x163130800470828,0x12f3e89300d1d0c,0x1072433200c5923,0x12f863e2b080018,0x1341807400d5923,0x12013706d220800,0x10c0e0018070424,0x100180704412413,0x1102f603d145813,0x118044125211d06,
  0x11003605f145800,0x118070d0a063956,0x1130d322c080034,0x186893e632b0e1d,0x12527390e0d331f,0x183534d00030620,0x117251f053a4502,0x12c0d2a00341820,0x14d1950612e0b5f,0x13a2802423f0e1f,0x1341820141f0545,0x11f032c0f0d2a00,0x13a504d2f193c07,0x1201f0e3f590287,
  0x11f2a2c08003418,0x17d314f6d182256,0x117334e05023953,0x10f0d080034180d,0x1757d316d22581f,0x142401f5f800b40,0x12c75782208002e,0x15c0d0034213342,0x120191b0f4a581f,0x100342125333053,0x17f22632c5c0d08,0x12e2543404d6178,0x161788222080019,0x13000342125434d,
  0x119684a584d5c0d,0x15c0d0034212530,0x11b0f4a58314d30,0x1341e1c61572019,0x1340032133a0f34,0x1003421421f1c6c,0x14a582c1f5c0d30,0x11e344320191b0f,0x1013a3707352d3d,0x12d32270715491c,0x16e3d4300192124,0x13a3707354a2d15,0x134210624491c01,0x11524580f0d1f00,
  0x100192124072d32,0x12c341e6e155c43,0x108001907244033,0x1244307334d2267,0x134211f2c630019,0x1154d241f300d00,0x13207241e4a1966,0x13f21320e1f0034,0x1432f263d462d0d,0x10c24073c561e34,0x11c571e00343207,0x161191b0d320e1f,0x13432071e466b68,0x1224a241e0d0800,
  0x100343225247a31,0x161760b460f0d1e,0x10034321e4a1931,0x12e460f1e0e0d1f,0x14a3f09732d2442,0x134062424441921,0x1590b460f0d1e00,0x10034060f638773,0x12e0b460f0d1f1e,0x145232861762459,0x125393a1b16055b,0x11c2d0416514c00,0x11e0f2e1f003425,0x11620530416430d,
  0x10d1e0f0034252c,0x13425044a7f8919,0x104160d1f1e0f00,0x120531b634a2646,0x1040f1e0d003404,0x12053191b4a2c4d,0x1040007242d190d,0x115624d1b5e4b08,0x10007242d330c2b,0x1400c13184b0d04,0x141040007242d0c,0x101273d06140c0d,0x10c410804000724,0x14a5e2d6a143d2f,
  0x1213a624d071b35,0x119070137491c2b,0x15e01080400072c,0x10a2b5b3e233b12,0x1080400072c075c,0x139035f14074101,0x10c7a8a6622560a,0x1014b0704000718,0x1275f1806144161,0x11d322a1b566303,0x101410804000701,0x1621b5e0c4b6107,0x10778225c632b68,0x108040100252d19,
  0x11b00465e4b0b61,0x1252d07402b6862,0x15f0b4b61040100,0x180562703180607,0x1251833160c2a40,0x103110701080400,0x1052b0a40523980,0x1834f7918226256,0x1331c200d177e33,0x10b040801002c18,0x162502e2b2a1459,0x13a530512454728,0x101002518330c02,0x10d0b145f0c0708,
  0x1411c05757f2258,0x1040801003b1832,0x12e0e2b2a580b14,0x145022842746250,0x10100251803053a,0x1035f05660c1107,0x1010025030a5639,0x112775e03070408,0x1262b5c0a5b233b,0x103003e071b4a62,0x1002c19320a2501,0x12166005e030104,0x1190a462d643f4a,0x10a5e010304002c,
  0x133050b1b634a85,0x10a4e070103002c,0x1502a0240742f11,0x1030107002c330b,0x110000b594e2f0a,0x18714602a500253,0x10301002c027f58,0x129387b0b0a112f,0x1501a0e2a365805,0x102000d05024874,0x10500182b064b04,0x158861455061802,0x108040502001802,0x144090618010307,
  0x1296963582b621b,0x1005e0402000306,0x142060001060004,0x10031041b050600,0x104002004620406,0x100040033002b08,0x105020000360040,0x100004001640301,0x100000073010302,0x1580401]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26033

theorem PEqualNP.Outside.L_lib_26033 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26033.bridge PEqualNP.Outside.L_lib_26033.clList PEqualNP.Outside.L_lib_26033.unsat
