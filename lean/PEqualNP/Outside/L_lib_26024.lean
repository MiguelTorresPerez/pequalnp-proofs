import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26024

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
def gapW0 : List Nat := [0x8000000000000000,0x8000000000000000,0x100000]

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

def clList : List (List Nat) := [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x100032a191f2192,0x15d08074e352c87,0x15f2a5d5b937f4d,0x176398500656361,0x1920f8c1d6e8887,0x124403229914656,0x15d2e3b0619942f,0x1887487005f032a,0x137958c1d916e7b,0x1561d002a5d0620,0x13b060b0d96918c,0x19163014f000313,0x15f2a5d3126974c,0x12f8e2485006361,
  0x16e887596948d29,0x13b94918c4c1d6f,0x163615f2a5d3c27,0x18d782935078500,0x188756e96959471,0x1615f2a5d3c2794,0x194354007850063,0x13a36985f565332,0x199530d5f002a21,0x12a5d263021593a,0x198092f8e006103,0x14c6f88678c551d,0x13b06379a770b91,0x18c0e1d002a5d30,
  0x15d5a3c947b9159,0x194850063615f2a,0x18d29996a46978e,0x1938775886e9a96,0x1006563615f2a5d,0x16e1d8c0f949385,0x1535f8d01758788,0x163615f935b3432,0x16b938085006765,0x140343229910f81,0x146772b240b2f5b,0x1033a5c94766a92,0x1816b8000676563,0x12f5b403432910f,
  0x16a9246772b240b,0x1032a3a3c5b9776,0x15f927639006563,0x199242f40325646,0x161033a5d5a3414,0x18c2f86400b3200,0x15a3499776a9124,0x16f0061032a3a5d,0x107568e5f4c5399,0x1032a3a5d3c9935,0x19997006563615e,0x1105346575f9825,0x1032a653a5d9932,0x18c0f990063615e,
  0x1340b32535f1d86,0x1656361033a945b,0x199999493800067,0x19b7587002a0c53,0x161032a3b0b5d09,0x188991d86018c00,0x10c6d788e4c0b6f,0x12a3b0b08961e52,0x171910f29006103,0x10b9688996f964c,0x16b9600032a613b,0x16765636103949b,0x13e34968d948000,0x1275b5b34006535,
  0x10c6d78003b5236,0x1023b52369b1e52,0x10d7b7e89505b00,0x15e022a0b3b099c,0x13a1d9b99010067,0x10b81318c162584,0x14e087e89504515,0x19c4d2b7f695d6c,0x167615e022a0b3b,0x19d8191229c2900,0x1810067022a3a15,0x13a9e1d5f8c2253,0x19d00676561022a,0x1061a0b6f3f3432,
  0x12f6a2b39772c27,0x1181c8415574510,0x100676563612a9f,0x114a09c8d9e9394,0x10065022b3b060b,0x13f0d9b0116910a,0x1a0785074347e75,0x19f00676563613b,0x1227b81a08d2994,0x1a1753e74780189,0x13f0061022b3a34,0x16193062c1a3e6f,0x19f949300656763,0x189663425a1a030,
  0x164221381148632,0x1231a51277e4858,0x13675043e74208a,0x181006702071594,0x163022b3a9f2248,0x10a947293006765,0x1773e0b3f347632,0x12f45031a066a2c,0x165022b3b3ea024,0x19b163f0a347b00,0x100676563022b9f,0x1784589a08d9f93,0x1030126753f3e74,0x12a3b0b5da28122,
  0x1991d018c220002,0x160023b1412a39b,0x184263103150067,0x16563023ba29b3f,0x1a28d799f930067,0x17e5d895045a381,0x16c3a0b3f0d3408,0x126a47f4d2c2b69,0x100022a223a3e52,0x14d2c2b085d2f50,0x100676563029f7f,0x1329d72a2799f93,0x11545a4770b3f34,0x118391c2c061a03,
  0x10714a25710846a,0x132006563032a3a,0x124280b2f8e3440,0x1032a3a976a9777,0x153a27200656360,0x13d97561d0f5f48,0x19a242f6a077735,0x1006760033b1526,0x14f634c8e803c81,0x1563a1d6e889970,0x16c690824353d9a,0x1006760033b159a,0x1743578079a7b3c,0x14f6375265b6e56,
  0x10060033b2736a2,0x1265b6e3c747840,0x1033b27a54f6375,0x140078000676360,0x11da252746d3578,0x18b6c5c693d1b3a,0x137a5991e364b04,0x1809f9300676563,0x13a1d9a5da59779,0x1731b315c3d1684,0x16c9139086b9235,0x1656393246a6977,0x1973c809f930067,0x163758726886ea5,
  0x12a5f2214369f4f,0x1880d6e00656203,0x13b609f392d8705,0x13c938000676503,0x1392d161d9f9a79,0x17478405d5c1b92,0x1032a3b060a3795,0x187392d16006562,0x119a56b954a922c,0x19600032a3b6136,0x18e6f4a5b882c87,0x11a7c860b8c4c6b,0x142047c00620518,0x180006765033b95,
  0x1a5954996299f93,0x1056b0d91532d39,0x175880b3186738c,0x11424526068367c,0x165032a3a61369f,0x1343253575f9800,0x16b8c0f86460b10,0x10067033a0a5ca5,0x12f40324a816b80,0x14f0d14a62c872b,0x134733200653a5d,0x167650337a5181c,0x11d80a544939500,0x12d5653a64a8c84,
  0x100676503953992,0x1059f5f98a59580,0x167653a362a9f79,0x10579989e955f00,0x10067653a3607a5,0x1340d329495579f,0x1032c283e463f10,0x167653a369f1a06,0x17227a5669f9500,0x14589348630a11a,0x1517e648a137114,0x13675043e742023,0x100023a372b61a5,0x1653a2ba62585a1,
  0x19544933a9f0067,0x13e3f34329472a5,0x19e8a581a4a062c,0x1849f950067653a,0x13f3479329e9da6,0x11a1c031545a418,0x102192a22269f06,0x17f085d502c8700,0x16765192a60a44d,0x178459f79959e00,0x165372a9c7b74a3,0x1392d169e930067,0x1a42c871d953184,0x14515818c4a9c85,
  0x165379c4e7e9f50,0x12d1693959e0067,0x193787489a09c39,0x19c9e9593006765,0x16d784589343f9b,0x1422d0275390c74,0x171050014333604,0x1310d0e1e1b958f,0x114333645000227,0x13b089c8f710500,0x1a3812200670212,0x1183b09360c2991,0x145526d78000227,0x18d0102753f0c9b,
  0x100609533360442,0x195542e1521312d,0x14500670227183b,0x11531840c9c6d78,0x118069c8f715694,0x127459500670227,0x18125036f851a72,0x175143e308c229d,0x118517e04643613,0x195450067022718,0x11a2b031532949c,0x11884571c10066d,0x119143a11852625,0x11a320345000227,
  0x1a50a26873f2c06,0x16209116d471057,0x1670227071c0267,0x1a3291194451800,0x11c006702273b15,0x1746d7845821893,0x13186a3152e7b21,0x102271587669b84,0x11c821845930067,0x16f72111a157127,0x18c223a549d818a,0x1646d1321142e30,0x1063a1851237e20,0x17e501527006702,
  0x1856f2f721a9389,0x10d5f098225242b,0x122665481769864,0x1424d23208a5813,0x1023b1c672c027f,0x17b897e50150067,0x1081d4e0a163a0d,0x1850b3d6c692b9f,0x150150067021525,0x1242b182f1c7e89,0x155843a0d099400,0x1331a7f062c6717,0x14a5844088b8a4d,0x14d001c4a521918,
  0x167263c3a1c7f2c,0x146242f93801500,0x117558408983509,0x11c127d2b188867,0x1808e1500672607,0x1793c63291c2870,0x1166e0b5d41269a,0x10892351b5c1d0e,0x12127592b24696c,0x10d98002a132536,0x16726182f014c63,0x193808e491c1500,0x17588127d092b24,0x10f684627554f67,
  0x1535f328d7c0136,0x101006726184b27,0x15d808e491c152f,0x14a99367c8d9679,0x10b864c8c6f6b88,0x167062e3b4a141d,0x1738c6b91801500,0x1015268600d311d,0x18e151c00672618,0x14c9a1d272f0180,0x14a2799884f6f63,0x187018015006726,0x12f24683508181c,0x1006726017b1d74,
  0x18887011c8e8015,0x10b914c6f795d27,0x1671a3b1c868c6b,0x17d934001801500,0x12663874f998812,0x13a277c8d499629,0x140350701150067,0x167015f56533280,0x140070180159300,0x1274f9988127d35,0x12936266d1c6378,0x12d54058d1d1496,0x13b204e4a15212e,0x115247852606800,
  0x101002a153b1b20,0x1889936153b5637,0x1196f4c3c8e6e5b,0x17b01002a153b26,0x1994f634c8e3753,0x190590e6e3c6f88,0x1154b1e19525a24,0x17b3701002a153b,0x115567435780719,0x1157c8d499629a2,0x115533701002a15,0x12f8e079235565f,0x1886709552b244c,0x1192d39977d6f12,
  0x138153701002a3a,0x1242f4032910f6b,0x14a88922c87462b,0x126086a7677440b,0x13815371901002a,0x12663703c29916b,0x13d43410f160e6e,0x10892351b5c5d79,0x12a08592b24696c,0x1916b3815370100,0x13c63291970430f,0x1080e166e41263d,0x174591235784007,0x1395c6c7d1b6952,
  0x14b1e8b992d3604,0x108010027032e05,0x152746d40355107,0x10560143675043e,0x100270305560a3b,0x105513540070108,0x123206683563278,0x11520076e3c5486,0x17e080100022f3a,0x17a20663b835156,0x10f487222862a23,0x10100273a152136,0x1137a66643b0508,0x11272483022142a,
  0x13e08000452634a,0x11507338b7f182c,0x10705780800272f,0x12a22480072a50f,0x12c3e3f543d7a43,0x10709171f12444a,0x13207780500272f,0x1273a35600f2b11,0x154032672450500,0x13a180443223d48,0x13e056d07080027,0x1361f14300f753f,0x100273a0451047e,0x1741104056d0708,
  0x11f0f7256a55710,0x14a442c123f4800,0x10704080027520f,0x10a7b16749b3e05,0x10f050800271910,0x1a074456d07043f,0x1261621030a827b,0x12714112e862966,0x1043f0f05100800,0x1290c2616030a45,0x127183b02360c91,0x1044322660c0800,0x1046d0705080027,0x1250c5411103f0f,
  0x14322583d8f8556,0x150080400023b05,0x103160d0a7b897e,0x104003a600c1614,0x10a38242f720801,0x13d44434a582803,0x1000237006a7776,0x18909242f050804,0x12c00677255a52b,0x12a4a2248031a06,0x100020017127a44,0x1057e8950080104,0x13b8300092b242f,0x1137a20640d665f,
  0x13486a17248222a,0x102426776188223,0x1038e0400001202,0x100010208003a36,0x1436b385e7a663b,0x1080104003a1405,0x167550309242f00,0x16b0b0a38882c3e,0x103766a44774a91,0x12f02000804003a,0x13e674b55030924,0x17a6f5e4c052c88,0x1448b4a18481772,0x1753e08000c1805,
  0x101030402001502,0x1654f635e4c7b00,0x1613b0e59247405,0x102005d013c6f6e,0x10802001f023801,0x16b00010009000a,0x101430001004600,0x100001603020037,0x166080100]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26024

theorem PEqualNP.Outside.L_lib_26024 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26024.bridge PEqualNP.Outside.L_lib_26024.clList PEqualNP.Outside.L_lib_26024.unsat
