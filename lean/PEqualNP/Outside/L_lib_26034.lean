import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker

namespace PEqualNP.Outside.L_lib_26034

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
def gapW0 : List Nat := [0x8000000000000000,0x800000000000]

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

def clList : List (List Nat) := [[0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]]

theorem soundS (F : List (List Nat)) (fk : List Nat) (B W1 W2 : Nat)  (c0 : List Nat)
    (h0 : feedL B W1 W2 1024 stop c0 (loadF F fk .nil) 0 false 0 0 0 = true)
    : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  have g0 := loadF_all a F fk (t := .nil) trivial ha
  exact feedL_good a B W1 W2 1024 (stop_good a False) c0 _ _ false 0 0 0 g0 (by simp) h0

set_option maxRecDepth 100000 in
def c00 : List Nat := [0x809b2e4c78a920ee,0x8b696f109d04ac5d,0xc075bed285d32bd6,0xe213a09009b2e2a4,0xc78b0f84530babb4,0xb3b3bf76c01365c9,0xba6e074af2335251,0x8ae30c99dbf4c787,0xb3b2023c58501da4,0x8f0ee9bbc02be689,0xd0545efd2270ced3,0xcd971e2c280ed272,0xcd96bc869d1c6c80,0x809b00706e79120f,
  0xc78b0a03be590124,0x819b039f2b2026cb,0xf4a0b0c65094c3b7,0xf58cc11808095014,0x80931e13a2e68a93,0x96ccf13d50c1ddd3,0x9678026c0745ccf6,0xcd97263c581cb373,0xaaaf59a5cdfcb800,0x9511053f63bd62f4,0xa0123faea07ce543,0xe44e6b36a0136125,0x809b0950def05803,0xc99b1e2ee742cd64,
  0xb4b9bac5de5c004b,0xf559b545a61debd6,0xaa0fc20a716f2d82,0xb4b78804d8f120ba,0xc783c1c3222f2b0b,0x96e162eee01365c9,0xb2cca6b209e6768d,0xc4801b975b9b0968,0x96b3939a401365c7,0xbaf1a819271a1966,0xf6698804d9712007,0xb948c027925a2032,0x8bf23e55f1054020,0xc0012e3c00e80739,
  0xdfa63c3ba6fe59e8,0xcb8f36240e50c99d,0xa0aca66d9f18b900,0xc3ca742530edc0f9,0xcd931f75f263dd33,0xc4801f872e1b804b,0xe565d2025c4026c6,0x98010043b35e103c,0xc4801878c15e682c,0x96079b5321290046,0x9fd77d823cbe06c2,0x808d0030f182d2fa,0xe5f034b42700f524,0xc6890381fd77d823,
  0xe8f3939a4e0026cb,0x8d2b7cfeb1e492fa,0xcd9711d2a1e27dc2,0xe4d42c938d0cb300,0xf0dc026cb9313803,0xa5736f116f68ac5d,0x87f69de41d82da30,0xe2457404d971a0b8,0xc98297e75d8452db,0xfbc1c115ddc026cb,0xf5efab658ae7f316,0x9ca8f86067f541a7,0xddddc004d97260fb,0xa4f9a0492f9ef022,
  0xa5ddc3d809b2e497,0x8f2e692c277f75ef,0xc90dc3af8d6026c0,0xe4e693770f6026cb,0x8d840f56cf95cfe0,0xa39704827ec5becc,0x8093003a02a693f6,0xc9dc761bb101a0d5,0xf44b8b87bdc026cb,0xf0f135a3c4fdb2ec,0xc4c4026c05696107,0xc168568453195b74,0x8080ae6a585c13bc,0xa5e00f542c9cd270,
  0xf3e1b10ee01365c0,0xa443bb8009b2e006,0xd92a487e885904f3,0x809b2e06ed67d2df,0xefe496262e7c10ee,0x8774dc0e95ece6d9,0x809b2d26f3b0e993,0xbc6897109d04aeee,0xed32a22da5d5d956,0xf70136120509d570,0xef0136587890580b,0xea7869a5bc57776c,0xb0b519444e159127,0x9689777009b2d070,
  0xd68d91102ead366f,0x809b2e20894e941a,0xa2b9c0b44d9beeee,0x8c7f041e44e6b36a,0xa50c8466e7c70254,0x9318fc1ea057004a,0xbe58736d4f4e18cc,0x9c0118a0f25bc265,0xa50c846a81fc1f04,0xd4de6b55c8d9d200,0xe0bd2540a2b29f8c,0xa50c8794e326c2e1,0xf0499f26eb91004d,0xa0d33c28e63ae4a2,
  0xca2a200201ac0273,0xca4a806a88318775,0xaf34e1d736325100,0xceda816651d87491,0xa540354411ec3b1b,0xe022e39b135a804a,0xf7373b6a05994761,0xe05001a0f86e8bae,0x8d51047f69c64de1,0xc9ec6b54601292a0,0x8d8ec7b88992bbb4,0xca5159a498c012a0,0xa01aa25411c6844c,0x9a70eb9b1efd4025,
  0x9aca39061ada48af,0x9aec012a01b29441,0xe489c804d4a186e1,0x801e6a0a8106cd24,0x899d38da0db81611,0xb164e3300943c2b4,0x8f2a682c136a2660,0xc2da6d64eb402506,0xe1e51004d4a18d8d,0xc9f098d83cba9802,0xe2371004d4a698b8,0xb234f2db44d258c0,0xa2c15946d336a2b0,0xe3325801b0cc9d1b,
  0xb5883cd009a320ac,0xebb26c14fc4b985a,0x869cfc50cbd502ef,0xb51e6932c880268c,0x9f7fac1a5a365202,0xb5351004d1846f93,0xd960966e29c9960f,0xbba676193be468b3,0x9a89908809b01607,0xaf6695ccdc491335,0x87774cec31422f3a,0xb934471009a1c44e,0xc7bcbdac459cdd33,0x9158026879d68a0a,
  0xce9421d334ae711a,0xe15d6aba85359a4d,0xb8373d64e0135d1b,0x9622b04ce34026ba,0xa89421a5acebb0b8,0xce34e004d2a2eb25,0xa5b59dac4c845609,0xa8956040b00e99d9,0x973cf501ed3782d6,0xa5afadc2e166804d,0xb5351004d16a6b59,0x8abc14f0b7139611,0x911951fef4b659ba,0xab16003461f05314,
  0xc61f0488c7f5056f,0xdd0bad58b0019da4,0xa92a007dace46f35,0xe7562c0064919c8f,0x8038f9d808436f8f,0xeb562c006769230f,0x8dbe8c024221449f,0xa48c01ae8bc54542,0x9f0bad589160033b,0xdd6b7853acecc100,0x800ced200be551e8,0x82b2034890bad58b,0xe8bad6f0a759d4b3,0xa1766528d1b7caa3,
  0xcfba391e78dae480,0xab160033b01a5031,0xe0dc0869fb8002eb,0x80430128d0bebcdd,0x800c3e0250a8f3c6,0xa7d9a95e62c9800b,0x90992c9a37f04185,0x890a980000c3e005,0xad16002431843412,0x9b00003413646883,0xe75c010c13490d4f,0xab160030f2a6c7da,0xeecf98b00d468885,0x8b00187854f07603,
  0x9bd570d110aacb00,0xc895c23037e32a6f,0x820a0158b0018028,0xa623a171213733a2,0xdf6c0071b80d5f02,0x8e28120052f4aba9,0x815f8c1235c28024,0x88125745f6aa6f69,0xde02bc0241c113b1,0x8000907140815ae8,0x99c73448e9e1452e,0xb70acc0004838a05,0x9344fe9b01e103ba,0xa48014fa3127efeb,
  0x85134d29d7f0c000,0xd15acc00b009070c,0x89789c3c16e147db,0x82e3a549f257e613,0xdb5a005804838633,0x8205e284d251428f,0xd11eb598b009070c,0xe82a06fc854084b5,0x87774c00e2b1c989,0xe704159800090702,0xda3a26543e6212ba,0xba0b1ca2f9ad2b28,0xdb5ae41001601215,0xcc038cc98d115312,
  0xa4762995778d1f93,0xeb4b6668f7208000,0xe86a540907e4ef9f,0x8514e4100009028c,0x8b00901137f30930,0x854c4855b5ae4100,0xd764db3630231768,0x8a80001001614bd2,0xea4526e020084631,0xc20524b8626fe603,0x86ab5d3b27814000,0x8200145804230286,0xbf84dee5b5bb188a,0xa091951df3e189a1,
  0x820a0108c028b078,0x814537501061ae00,0xcd44e40dc0400021,0x820214000761978d,0x961597c74bac64cd,0x801400c8a6804300,0x8502180000a3423c,0xb1a7dd10772dc502,0x8116002844f07604,0xc1b6c16840428300,0x8802100220bb13a6,0x80180e1800a01685,0xb05a18282001008b,0x801e004a23baad83,
  0x84020c03008e4003,0x8000883000118073,0x7b82020c200]

def c0 : List Nat := c00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : feedL 7 7 7 1024 stop c0 (loadF (naeF clList) (keyList 1 (unpack 1 gapW)) .nil) 0 false 0 0 0 = true := by
  decide +kernel

theorem unsat : ¬ FormulaSat (naeF clList) :=
  soundS _ (keyList 1 (unpack 1 gapW)) 7 7 7  c0 seg0

end PEqualNP.Outside.L_lib_26034

theorem PEqualNP.Outside.L_lib_26034 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl naeL bad
  subst hCl
  exact PEqualNP.Outside.L_lib_26034.bridge PEqualNP.Outside.L_lib_26034.clList PEqualNP.Outside.L_lib_26034.unsat
