module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kempen, Johan Pouwelse, "Offline
   Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs", arXiv:2407.13776,
   https://arxiv.org/abs/2407.13776. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13776.Protocol
public import Mathlib.Algebra.Algebra.Bilinear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Concrete Non-Degenerate Pairing Family and End-to-End Protocol Witnesses

Constructs an explicit polynomial-time `Cslib.Crypto.PairingGroupFamily` over `ZMod p` for all
primes `p`, and proves unconditional non-degenerate joint witnesses (at prime order `p = 7`) for:

* Blind Schnorr signature completeness, transcript validity, perfect blindness, and nonzero
  blinding support exclusion (`witness_blindSchnorr`);
* Groth–Sahai completeness, soundness, trapdoor extraction, and the symmetric-pairing public
  key-membership test (`witness_grothSahai_and_symmetric_test`);
* A complete multi-hop Offline Digital Euro lifecycle (withdrawal, Alice → Bob transfer,
  double-spend fork by Bob to Carol and Dave, full `ValidEuroChain` on both branches, unique first
  divergence at index `1`, and TTP extraction recovering Bob's public key)
  (`witness_digitalEuro_lifecycle_and_doubleSpend`).
-/

public section

namespace Papers.arxiv_2407_13776

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily
open Turing.MultiTapeTM

section PrimeModPairing

/-- Public parameter type selecting a prime modulus `p`. -/
abbrev PrimeDesc : Type := { p : ℕ // p.Prime }

/-- Binary encoding of a prime modulus descriptor `d : PrimeDesc`. -/
@[expose] def primeDescEnc : PrimeDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

/-- Extracting the underlying prime modulus `p` from `PrimeDesc` is polynomial-time. -/
theorem computableInPolyTime_primeDescVal :
    ComputableInPolyTime (Subtype.val : PrimeDesc → ℕ) primeDescEnc encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Binary-digit encoding of an element of `ZMod d.1`. -/
@[expose] def primeModEncode (d : PrimeDesc) (x : ZMod d.1) : List Bool :=
  x.val.bits

/-- Distinct residues modulo `d.1` have distinct binary encodings. -/
theorem primeModEncode_injective (d : PrimeDesc) :
    Function.Injective (primeModEncode d) := by
  intro x y h
  have : NeZero d.1 := ⟨d.2.ne_zero⟩
  exact ZMod.val_injective d.1 (encNat.injective h)

/-- Encoded addition modulo `d.1`. -/
@[expose] def primeModAdd (input : PrimeDesc × List Bool × List Bool) : List Bool :=
  ((ofBits input.2.1 + ofBits input.2.2) % input.1.1).bits

/-- `primeModAdd` implements addition on encoded residues modulo `d.1`. -/
theorem primeModAdd_encode (d : PrimeDesc) (x y : ZMod d.1) :
    primeModAdd (d, primeModEncode d x, primeModEncode d y) = primeModEncode d (x + y) := by
  have : NeZero d.1 := ⟨d.2.ne_zero⟩
  simp only [primeModAdd, primeModEncode, ofBits_bits, ZMod.val_add]

/-- Encoded scalar multiplication modulo `d.1`. -/
@[expose] def primeModSmul (input : PrimeDesc × ℕ × List Bool) : List Bool :=
  ((input.2.1 * ofBits input.2.2) % input.1.1).bits

/-- `primeModSmul` implements scalar multiplication on encoded residues modulo `d.1`. -/
theorem primeModSmul_encode (d : PrimeDesc) (a : ℕ) (x : ZMod d.1) :
    primeModSmul (d, a, primeModEncode d x) = primeModEncode d ((a : ZMod d.1) • x) := by
  have : NeZero d.1 := ⟨d.2.ne_zero⟩
  simp only [primeModSmul, primeModEncode, ofBits_bits, smul_eq_mul, ZMod.val_mul,
    ZMod.val_natCast, Nat.mod_mul_mod]

/-- Encoded bilinear multiplication modulo `d.1`. -/
@[expose] def primeModPairEncoded (input : PrimeDesc × List Bool × List Bool) : List Bool :=
  ((ofBits input.2.1 * ofBits input.2.2) % input.1.1).bits

/-- `primeModPairEncoded` implements multiplication on encoded residues modulo `d.1`. -/
theorem primeModPairEncoded_encode (d : PrimeDesc) (x y : ZMod d.1) :
    primeModPairEncoded (d, primeModEncode d x, primeModEncode d y) =
      primeModEncode d (x * y) := by
  have : NeZero d.1 := ⟨d.2.ne_zero⟩
  simp only [primeModPairEncoded, primeModEncode, ofBits_bits, ZMod.val_mul]

/-- The encoded generator `1 : ZMod d.1` is computable in polynomial time. -/
theorem computableInPolyTime_primeModGenerator :
    ComputableInPolyTime (fun d : PrimeDesc => primeModEncode d (1 : ZMod d.1))
      primeDescEnc encBits := by
  have hconst : (fun d : PrimeDesc => primeModEncode d (1 : ZMod d.1)) =
      fun _ => (1 : ℕ).bits := by
    funext d
    have : Fact d.1.Prime := ⟨d.2⟩
    simp [primeModEncode, ZMod.val_one]
  rw [hconst]
  exact ComputableInPolyTime.const _

/-- Encoded modular addition `primeModAdd` is computable in polynomial time. -/
theorem computableInPolyTime_primeModAdd :
    ComputableInPolyTime primeModAdd (encDescBitsPair primeDescEnc) encBits := by
  change ComputableInPolyTime (fun p => primeModAdd p) _ _
  have := computableInPolyTime_primeDescVal
  simpa only [primeModAdd, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encDescBitsPair primeDescEnc)
      (left := fun p => ofBits p.2.1 + ofBits p.2.2) (right := fun p => p.1.1)
      (by fun_prop) (by fun_prop)).encoding_comp

/-- Encoded modular scalar multiplication `primeModSmul` is computable in polynomial time. -/
theorem computableInPolyTime_primeModSmul :
    ComputableInPolyTime primeModSmul (encPair primeDescEnc (encPair encNat encBits)) encBits := by
  change ComputableInPolyTime (fun p => primeModSmul p) _ _
  have := computableInPolyTime_primeDescVal
  simpa only [primeModSmul, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encPair primeDescEnc (encPair encNat encBits))
      (left := fun p => p.2.1 * ofBits p.2.2) (right := fun p => p.1.1)
      (by fun_prop) (by fun_prop)).encoding_comp

/-- Encoded modular pairing multiplication `primeModPairEncoded` is computable in polynomial
time. -/
theorem computableInPolyTime_primeModPairEncoded :
    ComputableInPolyTime primeModPairEncoded (encDescBitsPair primeDescEnc) encBits := by
  change ComputableInPolyTime (fun p => primeModPairEncoded p) _ _
  have := computableInPolyTime_primeDescVal
  simpa only [primeModPairEncoded, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (input := encDescBitsPair primeDescEnc)
      (left := fun p => ofBits p.2.1 * ofBits p.2.2) (right := fun p => p.1.1)
      (by fun_prop) (by fun_prop)).encoding_comp

/-- Concrete prime-order group family over additive `ZMod p` for all primes `p`. -/
@[expose] def primeModGroupFamily : PrimeOrderGroupFamily where
  Desc := PrimeDesc
  encDesc := primeDescEnc
  order d := d.1
  prime_order d := d.2
  Carrier d := ZMod d.1
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator d := (1 : ZMod d.1)
  card_carrier d := Nat.card_zmod d.1
  generator_ne_zero d := by
    have : Fact d.1.Prime := ⟨d.2⟩
    exact one_ne_zero
  encode := primeModEncode
  encode_injective := primeModEncode_injective
  add := primeModAdd
  add_encode := primeModAdd_encode
  smul := primeModSmul
  smul_encode := primeModSmul_encode
  computableInPolyTime_order := computableInPolyTime_primeDescVal
  computableInPolyTime_generator := computableInPolyTime_primeModGenerator
  computableInPolyTime_add := computableInPolyTime_primeModAdd
  computableInPolyTime_smul := computableInPolyTime_primeModSmul

/-- Concrete symmetric `PairingGroupFamily` over `ZMod p` with bilinear multiplication pairing
`e(x, y) = x * y` for all primes `p`. -/
@[expose] def primeModPairingFamily : PairingGroupFamily where
  G₀ := primeModGroupFamily
  G₁ := primeModGroupFamily.self
  GT := primeModGroupFamily.self
  pair d := LinearMap.mul (ZMod d.1) (ZMod d.1)
  pair_generator d := by
    change (1 : ZMod d.1) * 1 = 1
    exact one_mul 1
  pairEncoded := primeModPairEncoded
  pairEncoded_encode := primeModPairEncoded_encode
  computableInPolyTime_pairEncoded := computableInPolyTime_primeModPairEncoded

/-- Concrete prime-order parameter `p = 7` for `primeModPairingFamily`. -/
@[expose] def desc7 : primeModPairingFamily.G₀.Desc := ⟨7, by decide⟩

end PrimeModPairing

section Witnesses

/-- **Non-degenerate Blind Schnorr witness (`p = 7`)**: exhibits a concrete prime-order group,
nontrivial secret key `x = 3`, nonce `k = 5`, nonzero blinding units `α = 2, β = 4`, and hash
function `H r m = r + m` satisfying verification completeness, transcript validity, perfect
blindness, and nonzero-blinding support exclusion simultaneously. -/
theorem witness_blindSchnorr :
    let H : primeModPairingFamily.G₀.Carrier desc7 → ZMod 7 → ZMod 7 :=
      fun (r m : ZMod 7) => r + m
    let x : ZMod (primeModPairingFamily.G₀.order desc7) := 3
    let k : ZMod (primeModPairingFamily.G₀.order desc7) := 5
    let α : (ZMod (primeModPairingFamily.G₀.order desc7))ˣ := Units.mk0 2 (by decide)
    let β : (ZMod (primeModPairingFamily.G₀.order desc7))ˣ := Units.mk0 4 (by decide)
    let m : ZMod 7 := 6
    let res := bssRun primeModPairingFamily.G₀ desc7 H x k α.val β.val m
    bssVerify primeModPairingFamily.G₀ desc7 H
        (x • primeModPairingFamily.G₀.generator desc7) m res.2 ∧
      bssTranscriptValid primeModPairingFamily.G₀ desc7
        (x • primeModPairingFamily.G₀.generator desc7) res.1 ∧
      res.2.sigma ≠ res.1.blindedResponse ∧
      res.2.challenge ≠ res.1.blindedChallenge ∧
      bssJointDist primeModPairingFamily.G₀ desc7 H x k m res =
        ((bssJointDist primeModPairingFamily.G₀ desc7 H x k m).map Prod.fst) res.1 *
          ((bssJointDist primeModPairingFamily.G₀ desc7 H x k m).map Prod.snd) res.2 := by
  dsimp only
  refine ⟨bss_complete _ _ _ _ _ _ _ _, bss_transcript_valid _ _ _ _ _ _ _ _, ?_, ?_,
    bss_perfect_blindness _ _ _ _ _ _ _ _⟩
  · exact (bss_units_blinding_support_exclusion _ _ _ _ _ _ _ _).1
  · exact (bss_units_blinding_support_exclusion _ _ _ _ _ _ _ _).2

/-- **Non-degenerate Groth–Sahai & symmetric-pairing witness (`p = 7`)**: on
`primeModPairingFamily` at `p = 7` with trapdoor `(α, β) = (3, 5)` and nonzero witness
`(X, Y) = (2, 4)` (`e(2, 4) = 1`), the proof verifies, trapdoor extraction recovers `(2, 4)`,
and the public symmetric-pairing check accepts `X' = 2` while rejecting `X' = 3`. -/
theorem witness_grothSahai_and_symmetric_test :
    let P := primeModPairingFamily
    let d := desc7
    let td : GSTrapdoor P d := ⟨3, 5⟩
    let X : P.G₀.Carrier d := (2 : ZMod (P.G₀.order d)) • P.G₀.generator d
    let Y : P.G₁.Carrier d := (4 : ZMod (P.G₀.order d)) • P.G₁.generator d
    let T : P.GT.Carrier d := P.pair d X Y
    let pf := gsProve P d (td.toCrs P d) X Y 4 6 2
    X ≠ 0 ∧ Y ≠ 0 ∧ T ≠ 0 ∧
      gsVerify P d (td.toCrs P d) T pf ∧
      gsExtractX P d td.α pf = X ∧
      gsExtractY P d td.β pf = Y ∧
      P.symmetricDDHCheck d (P.G₀.encode d pf.c₁) (P.G₀.encode d (td.toCrs P d).u)
          (P.G₀.encode d (pf.c₂ - X)) = true ∧
      P.symmetricDDHCheck d (P.G₀.encode d pf.c₁) (P.G₀.encode d (td.toCrs P d).u)
          (P.G₀.encode d (pf.c₂ - (3 : ZMod (P.G₀.order d)) • P.G₀.generator d)) = false := by
  dsimp only
  set P := primeModPairingFamily
  set d := desc7
  set td : GSTrapdoor P d := ⟨3, 5⟩
  set X : P.G₀.Carrier d := (2 : ZMod (P.G₀.order d)) • P.G₀.generator d
  set Y : P.G₁.Carrier d := (4 : ZMod (P.G₀.order d)) • P.G₁.generator d
  set T : P.GT.Carrier d := P.pair d X Y
  set pf := gsProve P d (td.toCrs P d) X Y 4 6 2
  have hXne : X ≠ 0 := by
    intro h
    have h2 : (2 : ZMod (P.G₀.order d)) = 0 :=
      P.G₀.smul_generator_injective d (by simpa [X] using h)
    exact absurd h2 (by decide)
  have hYne : Y ≠ 0 := by
    intro h
    have h4 : (4 : ZMod (P.G₀.order d)) = 0 :=
      P.G₁.toFamily.smul_generator_injective d (by simpa [Y] using h)
    exact absurd h4 (by decide)
  have hTne : T ≠ 0 := pair_nondegenerate_of_ne_zero P d hXne hYne
  have hsym : P.G₁ = P.G₀.self := rfl
  have hexX : gsExtractX P d td.α pf = X := gsExtractX_gsProve P d td X Y 4 6 2
  have hexY : gsExtractY P d td.β pf = Y := gsExtractY_gsProve P d td X Y 4 6 2
  have htestTrue : P.symmetricDDHCheck d (P.G₀.encode d pf.c₁) (P.G₀.encode d (td.toCrs P d).u)
      (P.G₀.encode d (pf.c₂ - X)) = true :=
    (symmetric_gsCommitX_public_test_iff P hsym d td pf X).mpr hexX.symm
  have htestFalse : P.symmetricDDHCheck d (P.G₀.encode d pf.c₁) (P.G₀.encode d (td.toCrs P d).u)
      (P.G₀.encode d (pf.c₂ - (3 : ZMod (P.G₀.order d)) • P.G₀.generator d)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have heq := (symmetric_gsCommitX_public_test_iff P hsym d td pf
      ((3 : ZMod (P.G₀.order d)) • P.G₀.generator d)).mp htrue
    rw [hexX] at heq
    have h32 : (3 : ZMod (P.G₀.order d)) = 2 := P.G₀.smul_generator_injective d heq
    exact absurd h32 (by decide)
  exact ⟨hXne, hYne, hTne, gsVerify_gsProve P d (td.toCrs P d) X Y T rfl 4 6 2,
    hexX, hexY, htestTrue, htestFalse⟩

/-- **End-to-end non-degenerate Offline Digital Euro & Double-Spending witness (`p = 7`)**:
executes withdrawal by Alice (`x_A = 2`), transfer Alice → Bob (`x_B = 3`), and a double-spend
fork by Bob to Carol (`t₂ = 4`) and Dave (`t₂' = 5`), proving that:
1. Both resulting 2-hop digital euros satisfy `ValidEuroChain` (full bank signature, Groth–Sahai
   Eq. 2, target chaining Eq. 4a, randomness linking Eq. 4b, and auxiliary Schnorr checks);
2. Both proof histories agree at hop `0` and diverge at exact minimal index `1`;
3. TTP knowledge extraction (`gsExtractX`, Eq. 3a) on both hop-`1` proofs returns Bob's public
   key `3 • g₁`. -/
theorem witness_digitalEuro_lifecycle_and_doubleSpend :
    let P := primeModPairingFamily
    let d := desc7
    let td : GSTrapdoor P d := ⟨3, 5⟩
    let crs := td.toCrs P d
    let H_bank : P.G₀.Carrier d → ℕ × P.G₀.Carrier d → ZMod (P.G₀.order d) :=
      fun (r : ZMod 7) (p : ℕ × ZMod 7) => (r + (p.1 : ZMod 7) + p.2 : ZMod 7)
    let H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d) :=
      fun (r m : ZMod 7) => (r + m : ZMod 7)
    let sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d) :=
      fun s => s.sigma + s.challenge + 1
    let targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d) :=
      fun (T : ZMod 7) => (T + 1 : ZMod 7)
    let xBank : ZMod (P.G₀.order d) := 6
    let xAlice : (ZMod (P.G₀.order d))ˣ := Units.mk0 (2 : ZMod (P.G₀.order d)) (by decide)
    let xBob : (ZMod (P.G₀.order d))ˣ := Units.mk0 (3 : ZMod (P.G₀.order d)) (by decide)
    let t0 : (ZMod (P.G₀.order d))ˣ := Units.mk0 (2 : ZMod (P.G₀.order d)) (by decide)
    let t1 : (ZMod (P.G₀.order d))ˣ := Units.mk0 (3 : ZMod (P.G₀.order d)) (by decide)
    let de0 := withdrawEuro P d H_bank xBank 5 2 4 (42 : ℕ) t0
    let pkgAB := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de0
      xAlice t0 4 1 (GSRandomization.ofScalar P d crs t1.val)
    let de1 := applyTransfer P d de0 pkgAB
    let pkgBC := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de1
      xBob t1 5 2 (GSRandomization.ofScalar P d crs 4)
    let pkgBD := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de1
      xBob t1 6 3 (GSRandomization.ofScalar P d crs 5)
    let deCarol := applyTransfer P d de1 pkgBC
    let deDave := applyTransfer P d de1 pkgBD
    ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
        (xBank • P.G₀.generator d) deCarol ∧
      ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
        (xBank • P.G₀.generator d) deDave ∧
      deCarol.proofs.length = 2 ∧
      deDave.proofs.length = 2 ∧
      (∃ (h₁ : 1 < deCarol.proofs.length) (h₂ : 1 < deDave.proofs.length),
        deCarol.proofs[0]'(Nat.lt_trans Nat.zero_lt_one h₁) =
          deDave.proofs[0]'(Nat.lt_trans Nat.zero_lt_one h₂) ∧
        deCarol.proofs[1]'h₁ ≠ deDave.proofs[1]'h₂ ∧
        gsExtractX P d td.α (deCarol.proofs[1]'h₁).proof = xBob.val • P.G₀.generator d ∧
        gsExtractX P d td.α (deDave.proofs[1]'h₂).proof = xBob.val • P.G₀.generator d) := by
  dsimp only
  set P := primeModPairingFamily
  set d := desc7
  set td : GSTrapdoor P d := ⟨3, 5⟩
  set crs := td.toCrs P d
  let H_bank : P.G₀.Carrier d → ℕ × P.G₀.Carrier d → ZMod (P.G₀.order d) :=
    fun (r : ZMod 7) (p : ℕ × ZMod 7) => (r + (p.1 : ZMod 7) + p.2 : ZMod 7)
  let H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d) :=
    fun (r m : ZMod 7) => (r + m : ZMod 7)
  let sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d) :=
    fun s => s.sigma + s.challenge + 1
  let targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d) :=
    fun (T : ZMod 7) => (T + 1 : ZMod 7)
  set xBank : ZMod (P.G₀.order d) := 6
  set xAlice : (ZMod (P.G₀.order d))ˣ := Units.mk0 (2 : ZMod (P.G₀.order d)) (by decide)
  set xBob : (ZMod (P.G₀.order d))ˣ := Units.mk0 (3 : ZMod (P.G₀.order d)) (by decide)
  set t0 : (ZMod (P.G₀.order d))ˣ := Units.mk0 (2 : ZMod (P.G₀.order d)) (by decide)
  set t1 : (ZMod (P.G₀.order d))ˣ := Units.mk0 (3 : ZMod (P.G₀.order d)) (by decide)
  set de0 := withdrawEuro P d H_bank xBank 5 2 4 (42 : ℕ) t0
  set pkgAB := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de0
    xAlice t0 4 1 (GSRandomization.ofScalar P d crs t1.val)
  set de1 := applyTransfer P d de0 pkgAB
  set pkgBC := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de1
    xBob t1 5 2 (GSRandomization.ofScalar P d crs 4)
  set pkgBD := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de1
    xBob t1 6 3 (GSRandomization.ofScalar P d crs 5)
  set deCarol := applyTransfer P d de1 pkgBC
  set deDave := applyTransfer P d de1 pkgBD
  have hval0 : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) de0 :=
    withdrawEuro_valid P d H_bank H_tx sigmaToScalar targetToScalar crs xBank 5 2 4 42 t0
  have hprev0 : lastTheta1 P d de0 = (-t0.val) • P.G₀.generator d :=
    withdrawEuro_lastTheta1 P d H_bank xBank 5 2 4 42 t0
  have hstep1 := transfer_preserves_valid P d H_bank H_tx sigmaToScalar targetToScalar crs
    (xBank • P.G₀.generator d) de0 xAlice t0 4 1 t1.val hval0 hprev0
  have hval1 : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) de1 := hstep1.1
  have hprev1 : lastTheta1 P d de1 = (-t1.val) • P.G₀.generator d := hstep1.2
  have hvalC : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) deCarol :=
    (transfer_preserves_valid P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) de1 xBob t1 5 2 4 hval1 hprev1).1
  have hvalD : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) deDave :=
    (transfer_preserves_valid P d H_bank H_tx sigmaToScalar targetToScalar crs
      (xBank • P.G₀.generator d) de1 xBob t1 6 3 5 hval1 hprev1).1
  have hlen1 : de1.proofs.length = 1 := by simp [de1, de0]
  have hlenC : deCarol.proofs.length = 2 := by simp [deCarol, hlen1]
  have hlenD : deDave.proofs.length = 2 := by simp [deDave, hlen1]
  have htNe : (4 : ZMod (P.G₀.order d)) ≠ 5 := by decide
  have hds := doubleSpend_ttp_identifies_cheater P d H_tx sigmaToScalar targetToScalar td de1
    xBob t1 5 6 2 3 4 5 htNe [] []
  rw [hlen1] at hds
  rcases hds with ⟨h₁, h₂, hpre, hne, hexC, hexD, _⟩
  refine ⟨hvalC, hvalD, hlenC, hlenD, ?_⟩
  simp only [deCarol, deDave, applyTransfer_proofs]
  exact ⟨h₁, h₂, hpre 0 Nat.zero_lt_one, hne, hexC, hexD⟩

end Witnesses

end Papers.arxiv_2407_13776

end
