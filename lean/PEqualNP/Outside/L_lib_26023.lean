import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26023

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
def gapW0 : List Nat := [0x8000000000000000,0x200000000000000]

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

def clList : List (List Nat) := [[0, 2, 4], [7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x104005741161578,0x1414f1618793439,0x122231e69054e00,0x150000d27103f11,0x15738140f11503f,0x108633637150059,0x1003308267a573a,0x141514f167b6217,0x11f0d7978005957,0x11e373f7a343d07,0x13a2f0e21584263,0x159554151177c0c,0x11f010740282900,0x17d6906055d4e60,
  0x15d6000554e340c,0x17e1458035f5a06,0x16942000d1c261e,0x100140d0b7f0921,0x141162c18800107,0x1236905594e0038,0x141517b4c3b2211,0x1787c0059575538,0x10d80347f7d2b7b,0x17c6337583f7a1f,0x159573850140608,0x13f7a3d0d075b00,0x132006f3e635037,0x13809331c27810b,
  0x17e3a0e36582600,0x10055380919331c,0x17e23217e600981,0x17e003809551933,0x1197e605d425f2d,0x17e0d0055381409,0x15957553841167d,0x1797e7c64787b00,0x1417b017d342b80,0x17d7b0057555938,0x14e017e407c2829,0x1537c06695d0560,0x16d2e005b595755,0x1600055180c827b,
  0x1501c50695f065d,0x15b00595738180d,0x123696f64404301,0x1000b3e32502211,0x1575238180d5050,0x1644043015b0059,0x111662237635061,0x1282900590d1783,0x1380d511d84407f,0x137336383005957,0x1763619221c3f6e,0x155523818504a17,0x184835082005957,0x12a1e3722112369,
  0x1713e08525c582b,0x152385049645400,0x112507b00595755,0x17b605d425f2d41,0x16860005955390c,0x125843d43046429,0x183005957390d19,0x11237783f640968,0x139590d19844163,0x12d234221840057,0x15957520d182485,0x163234221458300,0x1396461666b371c,0x1555250764a4849,
  0x184837b50005759,0x154434904646885,0x13747083c3e715b,0x15023691133226e,0x1507c00595b5755,0x100595754520d7c,0x1842d2342852124,0x104642900590c07,0x1000c1615853d43,0x1061914863d4304,0x10d61005754520c,0x1440b5202003518,0x1324b381241635c,0x10615873d072651,
  0x1181c888528000c,0x1527c062369000c,0x161847c00575954,0x106663763888687,0x18800410c18865f,0x15754410c89054e,0x18687842e7c0059,0x14457020035180d,0x13d078117363a63,0x17c50005b595750,0x178218324896d2e,0x17c802d34237f42,0x13475005641162d,0x1410d162c188004,
  0x1236905804e0053,0x18a2a2522681121,0x12d2342000d1920,0x15f2d0019211d8b,0x100410d53162c80,0x12a2f3f09218a80,0x10e3a588b250c4c,0x14f0b003e15530d,0x153410d8c3b1a19,0x18d807c83005956,0x1813d07000c1408,0x100590c331c3b27,0x17b2681188d8784,0x18132510b020035,
  0x1878400590c191c,0x109816f180d1f8d,0x1510b0200356017,0x1000c330e268e32,0x153418c14035117,0x18786848c005659,0x14d5d8b818d180d,0x119440b02003560,0x18f4b323651268e,0x18c6d50005b5953,0x100595239410c90,0x10d8187617b8684,0x10200373566188b,0x12c331991320b4b,
  0x13f098b218a000d,0x133923a0c0e2f58,0x1910039410d162c,0x16823696405494e,0x152410d16187921,0x1794e927c6a0056,0x121582369272b05,0x12a542268245c11,0x1524179083e5271,0x17c83906a005956,0x1533f09218a7992,0x1400d19900c722f,0x12193418b128a00,0x1830059390d1832,
  0x137542268241121,0x1322594083c3e71,0x142930059390d18,0x104546468248323,0x108475b3c3e4371,0x10d1832936e3733,0x142938300595239,0x172764a1c459423,0x100615764430162,0x1400d5208373e66,0x193908300595239,0x166452168616449,0x1033e000852375c,0x1141403000c2611,
  0x145000c49241618,0x15b590011226603,0x18452796a8f5000,0x14070756887617b,0x13566188b0d8114,0x114320b4b020037,0x164856500580c16,0x13d40000c170a3d,0x152400c17191243,0x15d8b4112703d00,0x1101d2c61665e4d,0x12d1810073f4177,0x15d77118810000c,0x1494a76481c6b45,
  0x141473c1302568e,0x1000c2d18100724,0x176481c6b458841,0x1063c47028e4a55,0x1415f06000c1d21,0x18800520c2d1810,0x10c126141665d06,0x1703d1400585240,0x10341455d068812,0x1000d2426170b41,0x17a7f011c234221,0x14172762c4a2862,0x14221000d182417,0x1284940411c4523,
  0x1417276622c4a43,0x1452100580d1824,0x12c6465411c2342,0x17276624a430449,0x15362003208444b,0x14100580d181642,0x154430449646524,0x1154b473c3e715b,0x150234233116e22,0x140000d1855170a,0x1714b5b54432849,0x10f6e4715083c3e,0x10f115523697233,0x101500018550d17,
  0x1714b5428495b7f,0x10f6e4715083c3e,0x10f115523697233,0x142244100580d18,0x11200585240120f,0x100584118410f90,0x14c0d0717420f86,0x1218b8a00412819,0x1715e46243f5809,0x1557f3a340e9154,0x12839190d0c4f1a,0x16809218a1d0041,0x143047864422f3f,0x1322f724b0c927c,
  0x100583919172127,0x14f721a530d1d8b,0x139271073775e55,0x1004c0e2137150b,0x127091f0b4f1b1a,0x1261f0019170e33,0x10e6f588b4d5e51,0x12715210b553a32,0x10b8b00194c0e33,0x1190c0e33070e58,0x18e1d3d14005839,0x173775e4d0b071f,0x1761b3972441051,0x14c170e153f0b27,
  0x15173775e005839,0x127761b39724410,0x1301200005b5207,0x10246140c1d4138,0x12f4f4d0b1a0d07,0x107210c51720355,0x16d002507005b0e,0x1162744732a8b41,0x10c150b092c202e,0x11400306d07005b,0x14d5d0c28410246,0x1005b0c0b1d0b2c,0x1461430416d0700,0x1008e1f0d8d0b02,
  0x10b416d0700005b,0x165252a3f09218a,0x1190d1407407f28,0x10791340d7f9000,0x1318a900000190d,0x12807252a3f0921,0x11748110b7c8078,0x1050c4d5e2a0019,0x102443c000c0723,0x18507001915530e,0x1160c730b252987,0x11c2d272e2c0920,0x1000019150e675a,0x112310e29878507,
  0x112310000585210,0x184070e00190709,0x1160c730b251064,0x11c2d272e2c0920,0x1090019550b675a,0x10c687e608d0e07,0x18900000c415459,0x107000019028c31,0x1350b18090d8d0e,0x10c6c650a1f8e02,0x10200000c061607,0x103455d86870688,0x11c135659746166,0x1181935220a826c,
  0x102000c06034a76,0x1666b03455d0688,0x1703d077461861c,0x10c03174a367648,0x1035d0688860200,0x100580674102c84,0x1060017070f0203,0x10200071d098303,0x143044964030700,0x10a6c4e33055b4b,0x107096e47153c3e,0x104496403070200,0x1212369094b4354,0x1013e1571222411,
  0x107020609001c0f,0x12b1e2211236903,0x162081568213758,0x11f0157433a0136,0x10203000607001c,0x122682411212309,0x16c0a3e014c3b59,0x16902001c017c7d,0x1050201001a0501,0x1004e0205004105,0x102006c00050028,0x1000e000a070000,0x1004415083e0300,0x100434b04490702,
  0x102010600001138,0x1594c7508156337,0x1051319113b5636,0x174520506030039,0x100590205004c06,0x100270300050011,0x100003e093f0300,0x1010300350a2207,0x111020900210b1c,0x10b090605004405,0x133031319563608,0x100370317030500,0x103002e034a0a03,0x10903002b037601,
  0x16e0003003a0019,0x100130b03004203,0x114013301000051,0x100080056060300,0x101000b025b0200,0x101000200000407,0x143]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26023

theorem PEqualNP.Outside.L_lib_26023 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26023.bridge PEqualNP.Outside.L_lib_26023.clList PEqualNP.Outside.L_lib_26023.unsat
