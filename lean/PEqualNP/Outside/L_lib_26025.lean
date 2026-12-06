import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26025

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
def gapW0 : List Nat := [0x8000000000000000,0x8000000000000000,0x4000]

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

def clList : List (List Nat) := [[1, 3, 5], [7, 9, 11], [13, 15, 16], [18, 20, 6], [23, 24, 11], [7, 27, 29], [15, 23, 30], [32, 9, 6], [33, 35, 37], [39, 30, 37], [41, 2, 42], [24, 19, 5], [19, 23, 44], [46, 48, 50], [53, 15, 54], [57, 59, 44], [61, 11, 63], [64, 16, 37], [55, 67, 18], [69, 70, 23], [67, 8, 71], [64, 37, 48], [2, 63, 26], [73, 57, 47], [6, 42, 63], [0, 23, 9], [75, 18, 15], [60, 77, 79], [54, 36, 81], [34, 23, 10], [18, 83, 26], [46, 63, 58], [70, 76, 12], [67, 23, 14], [84, 53, 87], [21, 56, 0], [72, 83, 88], [27, 63, 40], [85, 8, 53], [91, 87, 49], [67, 74, 13], [13, 78, 93], [48, 94, 34], [13, 92, 14], [40, 23, 96], [25, 40, 11], [33, 4, 75], [51, 19, 74], [5, 6, 53], [34, 46, 73], [82, 74, 28], [90, 70, 0], [1, 4, 85], [56, 53, 69], [82, 58, 74], [21, 98, 35], [12, 36, 78], [72, 43, 94], [36, 33, 48], [85, 88, 56], [58, 5, 6], [94, 70, 97], [84, 39, 36], [23, 84, 63], [82, 16, 58], [64, 44, 94], [26, 68, 83], [99, 81, 11], [63, 39, 52], [79, 23, 5]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x1850063572d188c,0x151198d16502572,0x12619344500570c,0x157550c188e7647,0x172854a00656361,0x1490b1e7f18258c,0x1550c8f771f7d82,0x18e006563615f57,0x111487138298d1d,0x151740c6e872108,0x1905c257346341e,0x1002b2e071d2440,0x131650f3c5e0a5c,0x1550d521950915d,
  0x1292d0400615f57,0x121118462487138,0x108741e516e8758,0x110920126304490,0x158542100191536,0x13257550d521991,0x145912d0400615f,0x187260c19514634,0x15c6b444f069215,0x163615f32575591,0x1856391438f0065,0x1491e18257d8c72,0x16563574a151893,0x1637d49188c8500,
  0x15094820b1f4a77,0x115953829005f26,0x16563615f32574a,0x115870c93649100,0x1192d3404458d94,0x1964f064492266b,0x13257544a14190d,0x12945510400615f,0x187401584487194,0x101263044655d0f,0x157544a61141996,0x1778d1d96005f32,0x1401548715d9429,0x15f571827970f87,
  0x17e29714c098400,0x157545f614a1496,0x13a975285960032,0x157980f1f5d774e,0x1006563615f5b32,0x1144a9996956a91,0x1775d0065563a0a,0x104651d3f5f237d,0x1199a906b512d55,0x15f560a144b552d,0x1455104475e3f00,0x1083174657c943c,0x1615f5b560a149a,0x17f6a9981006563,
  0x19b467a505f729a,0x1720063560a2d18,0x155199c467a505f,0x1920c005f3a3615,0x136189d02867155,0x17a5f6c0065563a,0x1599e63477d7623,0x1006563615f5d5b,0x19d9a6c22819827,0x15d656a559c0c3f,0x1615f5b5619369c,0x19a6c813f006563,0x19f5d656a559c0c,0x18700613a40272f,
  0x19a315d70651555,0x163615f5d5b5619,0x13e8a9c3f810065,0x1215a79199a0c9f,0x100562029a00e12,0x156182a10a1093e,0x14c359d8100655b,0x1506a1642258aa0,0x18b00237d77185d,0x17e4e482e403682,0x163615f5d5b569a,0x1359d729a810065,0x1127e290e6771a1,0x1506a1642258a3e,
  0x111a27d4977185d,0x11a6771005f1814,0x100414a2e30a328,0x1573318a40f1f5d,0x1857d7000656361,0x19316187f258c72,0x10f367553a31e52,0x1655d5b9a002382,0x1689a9e0063615f,0x1341d19a4702698,0x15d5719339e3001,0x126681d27700061,0x10803a530340119,0x13479005d573b19,
  0x1195408a57b3013,0x119a5005f5d573b,0x16b2d88047b4726,0x15106454f948444,0x1573b19090aa692,0x174767b4d26005f,0x154a56e29144513,0x1a5005d573b5f19,0x1295a8d790119a6,0x15f5d5719a57121,0x19e3b9a00656361,0x15f655d5791a591,0x17fa48ca5006361,0x1104a3ca5969591,
  0x14c005f56185432,0x14e3a7e294840a0,0x1475f6c8a1f7763,0x15432144aa6767a,0x1a200655f56182a,0x17d65775d0fa552,0x118825000162325,0x15f5618543214a6,0x14ca27200656361,0x18a6c509b7fa6a0,0x156181c2da71625,0x16c509b7200635f,0x14c3007a05e8a16,0x10636a82867712e,
  0x1a947766c00560c,0x1561832152c4a26,0x14a77634e3a3e00,0x1aa821f188aa80b,0x10065152c4a2e41,0x125ab7d497718a3,0x1185432154a272e,0x15d4a7763005f56,0x1a5717ea58b0f0b,0x11854324a27083c,0x18b713ca5005f56,0x15618655432a57e,0x1a764a60063615f,0x17dabaa8715a97f,
  0x13da65d650fa549,0x15d650f00404a2e,0x14e8000332422aa,0x160005f18154cab,0x1172315ac286771,0x12eab49005f5618,0x12807ad6c5f307a,0x1005f7a0056182a,0x11854a516258a6c,0x172006563615f56,0x1a252acaa7d70a5,0x10f82362eada04c,0x118aea718258a9d,0x191006563615f5d,
  0x1a79b7f24a5729a,0x1a03e308a5e256c,0x1270faf714c7e8b,0x12a0db07e29005f,0x14c09b12d040019,0x1825e00615a4006,0x1400627b224367f,0x171af00615f5a19,0x14704b151606e21,0x1561906b208071d,0x13eb23f00615f5a,0x1510492a8068a4f,0x1006163655f5d91,0x12945b23fae919a,
  0x1876e1121487194,0x19a906bb01d0874,0x100615f192b4007,0x12148719429456b,0x19c089074876e11,0x16563615f190d56,0x151b29a3f04b000,0x1ae3e9f8a0c819c,0x15c19521b2b5706,0x114461933513400,0x1444f0662925826,0x1615f190d9c5c6b,0x1b0044391006563,0x14484949a45ae9c,
  0x15f19578f013026,0x1701d9c00656361,0x1713b9429988d8f,0x1198f0f87401548,0x19c91006563615f,0x1a86c228f6d701d,0x16e7174294d4547,0x15f182a56509821,0x1a04cad718b2900,0x163615f0c56109c,0x1a14c72a58f0065,0x18aa7a87fad24a0,0x163615f0c569825,0x19891724a8f0065,
  0x10b287ea267719c,0x18e6d70224ea82e,0x18f006563615f0c,0x196957fa48c8e98,0x1006563615f5795,0x13a4ea497638e8f,0x1006563615f3698,0x1819b9d6ca5958f,0x16365615f8e247f,0x17d638e728f9100,0x1acaa6d2298a595,0x18f8aa0254c1ea2,0x13e001856375229,0x12306910e4c62a0,
  0x1286f2e8b005e18,0x12a56373395672b,0x1aa700065615e18,0x14c49a030ad917d,0x13715298f120e67,0x18f3e00655e1856,0x18f7e6f8b0b4a43,0x1615e182a563715,0x18b8aad8f950065,0x1a97f507e166f25,0x15e182a56553798,0x18a251e8f006561,0x15598120e674ca0,0x172006563611856,
  0x17f819b9d6c988e,0x1005e1856369c24,0x16f91a88b7a5f6c,0x118560a994e7e63,0x19c728e00656361,0x17f7a9b5f98528f,0x11a362b0f6f998b,0x15e1854140b069b,0x1822b076f918b00,0x1636118568f361a,0x1229c988e720065,0x1ad7a9b996d8f95,0x1950e124c5aa079,0x14036005e14543c,
  0x16361188f2b481a,0x18c858f728e0065,0x11e5293167f1825,0x123820f957d77a3,0x15724410d099300,0x1844e444d260100,0x15e19573d4a3a98,0x11d7d65775d0065,0x184443093453423,0x1080d99062b4f38,0x1005e195754143b,0x1887b304551b004,0x1062b4f3884446b,0x1195754143b089b,
  0x199870f9500615e,0x1a23a150770471d,0x1005e1442075032,0x19b1a742b3a3815,0x1615e195754143b,0x145829b870f9500,0x19b014d1daa70a2,0x165615e19575414,0x1a26a983b9b9500,0x157153d2d3b2609,0x1455e4982005e19,0x14406262b193869,0x15754153d4ba24f,0x164870c00615e19,
  0x1157031173b7f6a,0x1b092472607a23a,0x10832a4444f6b06,0x115001957151c42,0x106b0924726073a,0x1151c08a5444f6b,0x1870c0065611957,0x1b004431d9e70a4,0x18406449230ae6b,0x15e1957543da24f,0x164870c9b006561,0x198a215707d49a5,0x17b382619694582,0x144614f66061392,
  0x16557549bb06b56,0x1640c9b00615e19,0x1a215707d49a587,0x1927b7626196955,0x1614f6638061345,0x12640a2b06b5644,0x100611957091625,0x12619695d777f5e,0x161663813457b76,0x103a95c0a6bb056,0x1340057552f1622,0x11509b27c557469,0x10c006561195755,0x1a23a15707d4987,
  0x14f0644922619a9,0x1195508261107b3,0x1b40286383c4500,0x1575515081d2636,0x15c444f06920019,0x1570837b54634b3,0x19e341930260019,0x100656119575515,0x115b4b5a5b2870c,0x1433c1d869e7011,0x1570406a5aeb004,0x1083627b2463400,0x14484006157551d,0x111657c863ca55c,
  0x107b331a6088774,0x145005e19550826,0x1551408b22b38b3,0x1b51e00615e1957,0x14704195134b3b2,0x1340019570906b4,0x1504326b6261976,0x1b7022b5738005e,0x1211a005e19144d,0x157615514b26e2b,0x174b7b4b2005e19,0x19b3a08701d014d,0x19b005e19656157,0x1550723269eb29e,
  0x1b33e3f005e1956,0x1551d079e6c4d8a,0x13f00615e19564c,0x10ab01d089e745c,0x1b286113c875e90,0x1b10747000c2208,0x100611956144c06,0x13e8aa81d04513f,0x177817fb15eb208,0x15e195614279e5d,0x174007ab1b70061,0x1900a6bb01d083f,0x19e7b30889f5e9e,0x1b700615e195614,
  0x12b4f383e9e45b1,0x10019561526b806,0x19b06924f8a3e3f,0x13f9b0019655e61,0x181159fb8870c9e,0x11724646bb01d70,0x18e006563618e31,0x1195615388f9b8f,0x16c0e1421580049,0x14919560c2236b9,0x14514a86c563f00,0x13f0fba66616e74,0x1bb61667e004927,0x100654919275615,
  0x1561d43628f0c3f,0x1796d22b9b28008,0x1ba81551482197a,0x1bc17240d362f6e,0x149195e2756140c,0x1b280081d3fb700,0x179956d822274b9,0x15e2756bb5c461e,0x13f3d8e00656319,0x16b51b004bcb7bb,0x1315e390a085c74,0x1572b4c40bd653c,0x10aa55c6b006027,0x1653c31085e3974,
  0x1260019570d37be,0x15e27570dbf01b5,0x144beb084006019,0x1640aa5b75cbd6b,0x12f1603983c7c5e,0x1a90065195e5722,0x127bb6a98553b69,0x13d8e006563195e,0x1b4b2081dbf84bb,0x1261998490cb774,0x140c0ba566e4414,0x1b05e560019093e,0x1031d15c15c0a6b,0x15569490009132f,
  0x15e265709058664,0x13845b400604919,0x161064102662bb6,0x11600192644c04f,0x13239b70ac12505,0x1260e32171f5586,0x1080d99386f005e,0x1b50060195e2657,0x16bb0444f062b32,0x16a6439b30aa55c,0x1195e2657053b99,0x14f062b32006049,0x1568d9944b50566,0x1006563195e6161,
  0x14f062b32bb3d8e,0x119260656663e05,0x1a8518ab83e3f00,0x10065195f26a404,0x143b4a58d664594,0x19268ae51beb004,0x144574f02067127,0x1274c570cae5ca4,0x1b474b2081d0019,0x1006019274c57bb,0x1bd44bdbeb0ae84,0x1006019274c140d,0x1746b51b0043fbb,0x13c315e390a085c,
  0x18e006563196165,0x16e2171afa4613d,0x180081dbd3fbb60,0x16d36228274b9b2,0x10c5fc0465c791e,0x1613d8e00656327,0x1a14c71af977259,0x125358aa8ada048,0x12417401f8218a7,0x1275e07142e4195,0x1001e1625002a47,0x1954435840f7a95,0x1182a47271a5e07,0x1ad9c8595520b00,
  0x15e95120e674ca0,0x195002a4727181a,0x163270cc07e6f8b,0x17259613d8e0065,0x1280640c295c04a,0x152006518561412,0x140460f5f9d6c8a,0x100656327951e5c,0x163c07259613d8e,0x1af9795aa2a7d2d,0x12eada0484c71ac,0x18236181ea725c2,0x1006563061241a7,0x116257259613d8e,
  0x1401f3582761850,0x140aa7d49771e17,0x161950065635f06,0x17d63a88a3e858e,0x1a75241ac5b4e2a,0x18e950065635f06,0x1a725aa7259613d,0x176521841505716,0x177177d1f354982,0x12d4a00182a1b2d,0x107142e122541aa,0x140001e1625002a,0x1aa5d776a3b0f7a,0x12d0060182a2607,
  0x1aa2a575b41520b,0x1263740c0ad3e85,0x163613e8a850018,0x15972613d8e0065,0x1b2634e91a7aa95,0x177171fc0358276,0x118263c312c5e8e,0x1024e2b91320006,0x1575541177f5777,0x126373c311c2c4b,0x142413555177f00,0x12637092a954057,0x1251f8200650641,0x1494e7d77575016,
  0x1092b24a7361e2e,0x1494e7d00650626,0x13709957301514d,0x195006506184126,0x12b0ca7734a63a7,0x1370dc3734a0018,0x18b006506184126,0x1911b4e7d106361,0x1834152ab5b2e3a,0x10f235f265a2820,0x137952417361f81,0x195000618416526,0x1c3165025a7c318,0x116502500412d2a,
  0x100650618412695,0x1a7c3187695618b,0x13a911b4e7d1063,0x120834152ab5b2e,0x1270f33235f5a28,0x1c424811768361f,0x19d00651856473a,0x1650618410dc535,0x161976f7e8b9500,0x15983201b7d1063,0x10fc452ac2e802a,0x141951724361f81,0x17e958b00650618,0x125a7c59748716f,
  0x142401f8218a1c3,0x1061827a117c424,0x16f7e8b85950065,0x1c28a09114c4871,0x15f63ab9d6ca876,0x1874b2a5c80462e,0x165061895400f78,0x16ca8c0a1859500,0x1464e7d5f639c9d,0x1360f1e525cac2e,0x1a49500650626a1,0x1479919b4349b66,0x10619275e6057bb,0x1bf2eb2b4bbbf00,
  0x1b21d001927080c,0x1a10065065e1308,0x16b3fbb9b2c9561,0x10443bf395e0a5c,0x121648f0c585162,0x12f657c557b0e13,0x165061380080d31,0x1af13a12c956100,0x1730451606e2171,0x1af0019274d5f43,0x14d5e1021216e71,0x140586e2b210019,0x10a5c5e6b002b09,0x161006519270c5e,
  0x1437408bf1d132c,0x198843f58490cb7,0x1270d4162261944,0x18f44be843f0019,0x10007192b270d5f,0x1bd60719a43af62,0x12c61006519275e,0x13c5c586b625e13,0x10831399b8f650a,0x160409564b77c74,0x1450007192b265e,0x16b053e4f062b38,0x1b75a644799b358,0x161130065195e28,
  0x19bb638a45e452c,0x1053e4f0641022b,0x15a190e26304495,0x1265e1ac1161200,0x12b3261135e0065,0x1634a0b1a286702,0x19c3c303a494e7d,0x116186427858668,0x117313983233300,0x15e1a0065266098,0x12a4e7d63a7aa13,0x13cac49ab52415b,0x1176a3139187c85,0x10065264115493b,
  0x1ab135e1a839861,0x13a494e7d634a0b,0x164277c683c30ac,0x126410861001633,0x1986152495e0065,0x1183c3013941a83,0x1a73b239dc30f03,0x1203a1b5a07105f,0x193a36a537c7528,0x16300184109570d,0x100652641571a93,0x1131a9852495e61,0x17f1e16c325a793,0x17d75775396a300,
  0x16526411a0f2336,0x13e7a1a61135e00,0x165261aa701ad5f,0x17ac0851a135e00,0x15e006540495f6c,0x18a306c5f7a8513,0x10e670b4c2da058,0x15e490065566112,0x130166c005f7a13,0x113006513a70125,0x144098461491a5e,0x112010e6726304c,0x11d3d26151a0b4a,0x160ab867c640018,
  0x13e26480e493202,0x107031a1b203800,0x116005f00184157,0x13c300110a77225,0x1521a5b3a844407,0x128495a3b830f41,0x10d5ea36a537c75,0x10018415707265d,0x127683a304e9363,0x100180726450c61,0x17d120b1c4a8913,0x118415707264d0d,0x1183c5e93631a00,0x16a3139838c7c33,
  0x10718264d533b17,0x161a74a7d004157,0x1755267aac3250b,0x1962b6e53a37f1e,0x1184107264c0c1c,0x161a74a89741300,0x11e5267c3250b1c,0x1355a0f4d365418,0x118415707261a59,0x11c5b3a74531a00,0x141838c33185e93,0x10928673260ab52,0x1841a0041185707,0x1930e67304c4409,
  0x15751271a0b4a12,0x12a1c6f7e970018,0x10900184157370e,0x1c3254871321a8b,0x11e7757401f8218,0x157370e1c2eab4e,0x1321a8b09001841,0x1494e1063a7721c,0x152415bab833a2e,0x1184157375f0d1c,0x1631a8b09261c00,0x1288c3a2e184e93,0x11c4183525a5bab,0x10900184157375f,
  0x118c325a71c1a8b,0x1ab2e4e77571f82,0x118415737071e36,0x1911c261a8b0900,0x1c31fa78263074e,0x10900184157078e,0x1186876071a348b,0x12e914e63a7c38c,0x1413352275bab3a,0x141564c2e3b0983,0x12417361f0f8100,0x1014d000d23091a,0x1184126065f0d1c,0x13a2e4e10630700,
  0x1181a0941525bab,0x15a835f7223c303,0x14126065f1c2849,0x125a8a71c070018,0x14e77571f8218c3,0x126061c1e36ab2e,0x1634e911c004118,0x11c8e1f82c3b2a7,0x11c3e0700184126,0x130016ca75fad7a,0x17a001856080727,0x1410d08336c5f30,0x118071c63100018,0x16f1b7e8b2772c3,
  0x180312a39835920,0x15f036cab352e17,0x11c0018410d0123,0x15f1a0133106307,0x187768b152a7a80,0x16e351459201b7e,0x101001841060909,0x18b071c2518c3a7,0x148716f1f7e8276,0x101241781354240,0x125a70107001841,0x1180707007a0916,0x1585f277a850100,0x1674ca00bad2d6c,
  0x10700183709120e,0x1a07e8ac085018b,0x11812140b4c716f,0x15f6c0985070100,0x1231e0352765c46,0x1001810270b0f40,0x1465f6c09850107,0x163a84b76506b5c,0x1ab0b11487e8b9c,0x1877f2a4080782e,0x1070100184c0ea6,0x19c5c465f6c0985,0x136231e0352ab76,0x10785001840070f,
  0x12e0e63a89c098b,0x1001801710b7e4e,0x15f062226070701,0x18d944e66011300,0x19203beb037b4a5,0x122076b5c444f06,0x143af0701005f06,0x173045160487180,0x1b13f822ca8aebf,0x15c791e6d3d4022,0x113000623140346,0x10308371d045101,0x101005f0603b466,0x1af710660032e07,
  0x1beb0a58d4f6629,0x101005f035c6b44,0x11d087443944503,0x107234c10078fb0,0x138602b45010300,0x1bd62b01d110848,0x10723270990876b,0x11a62b01d080100,0x10a65905c3c306b,0x188117b875d3931,0x1000723290d0b86,0x11ab03a3e090301,0x1706544993cb3be,0x14c077b5d88316b,
  0x132090103000723,0x10b283e4f06073a,0x107474d5a05701d,0x13a090301000723,0x10c0206b72b0732,0x13d05701d0b4fb8,0x10019263044952c,0x1072609410216c1,0x132217407010300,0x1440cb8b74f0602,0x1090216c1001926,0x107010313000726,0x1a202b8b774374e,0x10726023d2c0595,
  0x106217407010300,0x16430b2b3024fb7,0x100070d056b44b0,0x1b0b77407020103,0x1057c3c64586b62,0x107011303000740,0x10cb7748002b205,0x12c5856372a8715,0x1796919146eba3d,0x13b6a5d7c656d55,0x1010007220022b9,0x180020cb7740313,0x1843f05372a8715,0x16416a900192644,
  0x141020007000700,0x1b4623f01000027,0x1010000275705bf,0x1b06bbf5cb4a502,0x1000100270d4d07,0x104465c6bb00213,0x155807c2e0c6451,0x132072a37876915,0x15104000100270d,0x10a5c6b02b02f07,0x1553965870d150c,0x100402f244b0917,0x1270d0455651731,0x1b0040205010000,
  0x1070a645c0c6b51,0x1819f2439090880,0x104010300276107,0x1879e051580081d,0x10103000027020c,0x1a856bf1d040502,0x16d2c8022588208,0x1190c79babc3d07,0x10d362f6e811455,0x101020056041724,0x10302000e056600,0x134000400030732,0x100a50004000408,0x103b40100040009,
  0x10b052b03050010,0x100370419010700,0x1002003b5010400,0x105000c00060103,0x102030028024700,0x1b00100002a004f,0x100440402004101,0x100006b0100001c,0x15c080100]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 8 8 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 8 8  c0 seg0

end PEqualNP.Outside.L_lib_26025

theorem PEqualNP.Outside.L_lib_26025 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 11], [13, 15, 16], [18, 20, 6], [23, 24, 11], [7, 27, 29], [15, 23, 30], [32, 9, 6], [33, 35, 37], [39, 30, 37], [41, 2, 42], [24, 19, 5], [19, 23, 44], [46, 48, 50], [53, 15, 54], [57, 59, 44], [61, 11, 63], [64, 16, 37], [55, 67, 18], [69, 70, 23], [67, 8, 71], [64, 37, 48], [2, 63, 26], [73, 57, 47], [6, 42, 63], [0, 23, 9], [75, 18, 15], [60, 77, 79], [54, 36, 81], [34, 23, 10], [18, 83, 26], [46, 63, 58], [70, 76, 12], [67, 23, 14], [84, 53, 87], [21, 56, 0], [72, 83, 88], [27, 63, 40], [85, 8, 53], [91, 87, 49], [67, 74, 13], [13, 78, 93], [48, 94, 34], [13, 92, 14], [40, 23, 96], [25, 40, 11], [33, 4, 75], [51, 19, 74], [5, 6, 53], [34, 46, 73], [82, 74, 28], [90, 70, 0], [1, 4, 85], [56, 53, 69], [82, 58, 74], [21, 98, 35], [12, 36, 78], [72, 43, 94], [36, 33, 48], [85, 88, 56], [58, 5, 6], [94, 70, 97], [84, 39, 36], [23, 84, 63], [82, 16, 58], [64, 44, 94], [26, 68, 83], [99, 81, 11], [63, 39, 52], [79, 23, 5]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26025.bridge PEqualNP.Outside.L_lib_26025.clList PEqualNP.Outside.L_lib_26025.unsat
