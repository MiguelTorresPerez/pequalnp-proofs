import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26029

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
def gapW0 : List Nat := [0x8000000000000000,0x800]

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

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x9a6a01aa056791ca,0xa05eb55a9963ddb1,0x9a7a8a52b8601ab3,0xa845301b20ab472c,0xc070902ba00dd9ad,0xad572c4c46ec01a1,0xb5992dd006ed59af,0xad54a268e6310d4a,0xb985303006ecd8af,0xc200c4f234f38247,0xb100d4f23133c247,0xa05eb549e47407bb,0x835a3961a9f24035,0xb76acd8af5b3591b,
  0xb220168439b2dd00,0xa058883d15a381ac,0xb24658d366214035,0xb5668162945489a7,0x934e49e0fa216180,0xac534d13d5668832,0xc9a50c03566818af,0xd45a6c8b2344e7ce,0xb560019b158a1185,0xb362bd1d59cb8312,0x8735529cd7401bb5,0x806ed59b15f3624f,0x8f883a8a4ab4e6ba,0xb340b912ca4493bc,
  0xcc8090452a214035,0xd20ae80376acd722,0xd2583883656521cc,0xb19b38a0062b919e,0xc4a5326ba00ddab3,0x8242b981a68c4743,0x806ed59a83f4aa38,0xb034d188e88726ba,0xa046b8f5570090ae,0xb0086a3cf2801ab3,0xc300ddab33f480be,0x806acd02d3c8e552,0xc7021985035567ca,0xcd7401bb5672823e,
  0xb258425cc0b2a91c,0x8040bcb1896b418e,0x9e408978598b418e,0x8f274564b6414035,0xb564790049a493bc,0x8545307bc622cd00,0xb6293190500d4f20,0xb23c826935900708,0xc731267cc9a78035,0x879eb4d91644e814,0x8366b5f805285785,0xd04e58949706d946,0xc824010850c3c62c,0xa942bc2d1644c8a7,
  0xbe02f07cf7e01a9e,0x9b70c81c53ab20d0,0x8b13340356478252,0xb5647a6b31e1de37,0xc828628bfa534f00,0x8310b229202f0b47,0x851040d8e0c6dc36,0x856a1a3b59258100,0x985cfe6806ac90ae,0xc5822090168f0329,0x871601ab2301289d,0xa16b0018d7009bbc,0x986afd74d00d5905,0xb5944a0bc3a194b9,
  0x8e6aba8c49b28037,0xb74014fcd0c61a31,0xb64ad118e5d12500,0xc232293188ec0297,0x8246010291c1c851,0xb4407948e2c164b6,0x85924dbd18c5c780,0x920ebe5a04cda016,0xac964d91b5a01005,0x804014f321e483c7,0x928e61dc70ad8a4b,0xc72c780344014f32,0xb22cc898558ec70c,0xa78e58f00688029e,
  0xac180db4064151c9,0x9e18423994d0891c,0xb64a396124601005,0x8796e019b8a2a705,0xb6292d2804014f12,0xb40a7820a8b38d85,0x8c969e3976058020,0x96847110458ede8e,0x8f7a126ca00dd005,0xab48413bb0010491,0x843cb49b78c2dea2,0xb72e3de893401a20,0xa02cb50148464e26,0xb40e3a22d2d28037,
  0x938e35c36048db97,0xc4800c6b80e00c04,0x8b94e8b4400dcf84,0x997698634051db87,0x806e7e22256a5210,0xb4303173f8929d16,0x804208c2748b6686,0xb70a0dc033714541,0xa518fe51e88e8b00,0x838c4a6b690527b3,0xba00dd0838428cc5,0x8726de309160cf44,0x890658037063d9a7,0x9a7a007890078206,
  0x8412757be02f240c,0xb134b59893e0c01e,0xb35824f83007838a,0xa00926a4c3810acb,0x9c08556093e0c01e,0x9f0600f04a752acc,0xbc1941f841e29609,0xb55cfc2000a85a89,0xb864fa0a1024a1b0,0xae08002a10d14d9d,0x8630c031768304bf,0xc3605432e080c005,0x8c12d010e70b1092,0xc32a101860081a10,
  0x8f0a91db82e8491a,0x9a86542030c0102e,0xb420160240a21db4,0xa612e519a0c10020,0xb68035c020a72119,0xbd0a6830040d0288,0xa84108c9c0e99b97,0x8600809a6130098d,0xaf7c8201100c429a,0x853418200404c49d,0x8a1b014087224731,0xc32a242030080896,0x840c0101416dc9a1,0xaf7c81c8800c429a,
  0x9a2a10303008019d,0xa8762d2091cc42c3,0x8406180152c14502,0xa282ac9a4210150d,0x8406180184c1d49d,0xb422a91293b1e087,0x9510040be625db82,0xc80f1d4050818180,0x952e05e0c0315a02,0x8105203c7500c300,0x810a00a81569083b,0x8800100860088300,0x800e08ea95e89039,0xc8041e3b3680c304,
  0x8044004010401701,0x8072100804e04002,0x81000002a0600025,0x4882]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 6 7 7 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 6 7 7  c0 seg0

end PEqualNP.Outside.L_lib_26029

theorem PEqualNP.Outside.L_lib_26029 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26029.bridge PEqualNP.Outside.L_lib_26029.clList PEqualNP.Outside.L_lib_26029.unsat
