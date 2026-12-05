module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shuriya, S. Vimal Kumar, K.
   Bagyalakshmi, "Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing
   in Health care Domain", arXiv:2412.11474, https://arxiv.org/abs/2412.11474. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_11474/README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import Papers.arxiv_2412_11474.Defs
import Mathlib.Tactic.NormNum

/-!
# Refutation of HIM Indistinguishability Security and PKE Correctness via `CslibFrontier`

This module instantiates the Homomorphic Integrity Model (HIM) as canonical public-key encryption
schemes (`Cslib.Crypto.PKE`) in `CslibFrontier` and formally evaluates the security and
correctness claims of `arXiv:2412.11474` (`main.tex`, Table 3 at
line 481, Equation (2) at line 160, Step 2 at lines 201–214, and Step 5 at line 273).

## Main definitions

* `Papers.arxiv_2412_11474.himScalarPKE` and `Papers.arxiv_2412_11474.himMatrixPKE`:
  canonical `Cslib.Crypto.PKE` instantiations of Equation (2) encryption and Step 5 decryption
  parameterized over arbitrary probabilistic key-generation and randomness/noise samplers.
* `Papers.arxiv_2412_11474.himScalarParityAdversary` and
  `Papers.arxiv_2412_11474.himMatrixParityAdversary`: deterministic two-stage chosen-plaintext
  adversaries (`Cslib.Crypto.TwoStage`) that test ciphertext parity modulo 2.
* `Papers.arxiv_2412_11474.himUnreducedPKE`: unreduced matrix PKE corresponding to Step 3 and
  Step 5's actual subtraction arithmetic (`main.tex:276-282`).

## Main results

* `Papers.arxiv_2412_11474.refute_table3_indistinguishability_scalar`,
  `Papers.arxiv_2412_11474.refute_table3_indistinguishability_matrix`, and
  `Papers.arxiv_2412_11474.refute_table3_not_indistinguishable_family`: for every probabilistic
  HIM key generator and every probabilistic integer randomness/noise distribution, the
  single-challenge CPA distinguishing advantage (`Cslib.Crypto.PKE.cpaExperiment`) of the parity
  adversary is identically `1`, refuting Table 3's indistinguishability claim (`main.tex:481`).
* `Papers.arxiv_2412_11474.refute_himScalarPKE_correct` and
  `Papers.arxiv_2412_11474.refute_himMatrixPKE_correct`: literal Step 5 decryption fails
  `Cslib.Crypto.PKE.Correct`, whereas `Papers.arxiv_2412_11474.himUnreducedPKE_correct` proves
  correctness when `mod 2` is removed.
* `Papers.arxiv_2412_11474.step2_public_key_exposes_private_key`: whenever `q₀ = 1` (as in
  Step 2, `main.tex:201-214`), `pb_k.a₀` equals the private key `r` verbatim.
-/

public section

namespace Papers.arxiv_2412_11474

open Cslib Cslib.Crypto
open scoped NNReal

/-- Canonical `Cslib.Crypto.PKE` instantiation of scalar HIM encryption (Equation (2),
`main.tex:160`) and literal Step 5 decryption (`main.tex:273`). Parameterized by an arbitrary
probabilistic key generator `keyGen` and an arbitrary per-encryption sampler `sampleCoins`
producing `(r_enc, nc)`, covering both fixed-key `r` (Step 3) and fresh random `r`
(`main.tex:162`). -/
def himScalarPKE {β : ℕ} (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    PKE HIMPublicKey ℕ ℤ ℤ where
  keyGen := keyGen
  encrypt pk d := do
    let coins ← sampleCoins pk
    pure (encryptScalar coins.1 coins.2 d)
  decrypt r ct := some (decryptStep5 r ct)

/-- Canonical `Cslib.Crypto.PKE` instantiation of `2 × 2` matrix HIM encryption (Step 3,
`main.tex:215-234`) and literal Step 5 decryption (`main.tex:273`). -/
def himMatrixPKE {β : ℕ} (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    PKE HIMPublicKey ℕ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) where
  keyGen := keyGen
  encrypt pk M := do
    let coins ← sampleCoins pk
    pure (encryptMatrix coins.1 coins.2 M)
  decrypt r CT := some (CT.map (decryptStep5 r))

/-- Deterministic two-stage CPA adversary (`Cslib.Crypto.TwoStage`) for scalar HIM: chooses the
paper's even/odd challenge pair `(10, 5)` from Step 1 (`main.tex:185-188`) and outputs whether
the challenge ciphertext is odd. -/
def himScalarParityAdversary :
    TwoStage HIMPublicKey (MessagePair ℤ) ℤ Bool Unit where
  choose _ := pure (⟨10, 5⟩, ())
  guess _ ct := pure (decide (ct % 2 = 1))

/-- A `2 × 2` plaintext matrix in `[1, 100]` whose `(0, 0)` entry is even (`6`), paired against
`workedPlaintext` (whose `(0, 0)` entry is `5`). -/
def evenWorkedPlaintext : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 6
    | 0, 1 => 10
    | 1, 0 => 15
    | _, _ => 20

/-- Deterministic two-stage CPA adversary (`Cslib.Crypto.TwoStage`) for `2 × 2` matrix HIM:
chooses the pair `(evenWorkedPlaintext, workedPlaintext)` (both with entries in `[1, 100]`) and
tests the parity modulo 2 of entry `(0, 0)`. -/
def himMatrixParityAdversary :
    TwoStage HIMPublicKey (MessagePair (Matrix (Fin 2) (Fin 2) ℤ))
      (Matrix (Fin 2) (Fin 2) ℤ) Bool Unit where
  choose _ := pure (⟨evenWorkedPlaintext, workedPlaintext⟩, ())
  guess _ CT := pure (decide (CT 0 0 % 2 = 1))

/-- Evaluating the scalar CPA experiment with challenge bit `b` deterministically outputs `b`
because `encryptScalar` preserves parity modulo 2 for every key and randomness sample. -/
private theorem eval_himScalarPKE_cpaExperiment {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) (b : Bool) :
    ProbComp.eval ((himScalarPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
      himScalarParityAdversary b) = PMF.pure b := by
  rw [PKE.eval_cpaExperiment]
  simp only [Game.withSetup, eval_lrExperiment, himScalarParityAdversary, himScalarPKE,
    ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
  have hinner : ∀ pk : HIMPublicKey,
      (ProbComp.eval (sampleCoins pk)).bind (fun coins ↦
        PMF.pure (decide (encryptScalar coins.1 coins.2 ((⟨10, 5⟩ : MessagePair ℤ).select b) % 2 =
          1))) = PMF.pure b := by
    intro pk
    have hfun : (fun coins : ℕ × HIMNoiseTable β ↦
        PMF.pure (decide (encryptScalar coins.1 coins.2 ((⟨10, 5⟩ : MessagePair ℤ).select b) % 2 =
          1))) = fun _ ↦ PMF.pure b := by
      funext coins
      rw [encryptScalar_mod_two]
      cases b <;> simp
    rw [hfun, PMF.bind_const]
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- Evaluating the matrix CPA experiment with challenge bit `b` deterministically outputs `b`. -/
private theorem eval_himMatrixPKE_cpaExperiment {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) (b : Bool) :
    ProbComp.eval ((himMatrixPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
      himMatrixParityAdversary b) = PMF.pure b := by
  rw [PKE.eval_cpaExperiment]
  simp only [Game.withSetup, eval_lrExperiment, himMatrixParityAdversary, himMatrixPKE,
    ProbComp.eval_pure, PMF.pure_bind, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
  have hinner : ∀ pk : HIMPublicKey,
      (ProbComp.eval (sampleCoins pk)).bind (fun coins ↦
        PMF.pure (decide ((encryptMatrix coins.1 coins.2
          ((⟨evenWorkedPlaintext, workedPlaintext⟩ :
            MessagePair (Matrix (Fin 2) (Fin 2) ℤ)).select b)) 0 0 % 2 = 1))) =
        PMF.pure b := by
    intro pk
    have hfun : (fun coins : ℕ × HIMNoiseTable β ↦
        PMF.pure (decide ((encryptMatrix coins.1 coins.2
          ((⟨evenWorkedPlaintext, workedPlaintext⟩ :
            MessagePair (Matrix (Fin 2) (Fin 2) ℤ)).select b)) 0 0 % 2 = 1))) =
        fun _ ↦ PMF.pure b := by
      funext coins
      rw [encryptMatrix_apply, encryptScalar_mod_two]
      cases b <;> simp [evenWorkedPlaintext]
    rw [hfun, PMF.bind_const]
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- The `Game.advantage` between `PMF.pure false` and `PMF.pure true` is `1`. -/
private theorem advantage_pure_false_pure_true :
    Game.advantage (PMF.pure false) (PMF.pure true) = 1 := by
  rw [Game.advantage_pure_true]
  apply NNReal.coe_injective
  rw [Game.coe_failProbability, NNReal.coe_one]
  simp

/-- **Refutation of Table 3 Indistinguishability (Scalar HIM, `main.tex:481`)**:
For every probabilistic key generator `keyGen` and every probabilistic integer randomness/noise
sampler `sampleCoins`, `himScalarParityAdversary` achieves distinguishing advantage `1` in
`Cslib.Crypto.PKE.cpaExperiment`. -/
theorem refute_table3_indistinguishability_scalar {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    Experiment.advantage
        ((himScalarPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
          himScalarParityAdversary false)
        ((himScalarPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
          himScalarParityAdversary true) = 1 := by
  simp only [Experiment.advantage, eval_himScalarPKE_cpaExperiment]
  exact advantage_pure_false_pure_true

/-- **Refutation of Table 3 Indistinguishability (`2 × 2` Matrix HIM, `main.tex:481`)**:
For every probabilistic key generator `keyGen` and every probabilistic integer randomness/noise
sampler `sampleCoins`, `himMatrixParityAdversary` distinguishes encryptions of two valid
`[1, 100]` matrices (`evenWorkedPlaintext` vs `workedPlaintext`) with exact advantage `1`. -/
theorem refute_table3_indistinguishability_matrix {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    Experiment.advantage
        ((himMatrixPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
          himMatrixParityAdversary false)
        ((himMatrixPKE keyGen sampleCoins).cpaExperiment (fun _ _ _ ↦ true)
          himMatrixParityAdversary true) = 1 := by
  simp only [Experiment.advantage, eval_himMatrixPKE_cpaExperiment]
  exact advantage_pure_false_pure_true

/-- **Asymptotic Non-Indistinguishability of Any HIM Scheme Family (`main.tex:481`)**:
For any family of HIM schemes indexed by security parameter `n : ℕ` and any adversary class
`Admissible` containing `himMatrixParityAdversary`, the left and right CPA experiments are NOT
`Game.Indistinguishable` (since constant advantage `1` is not `Cslib.Crypto.Negligible`). -/
theorem refute_table3_not_indistinguishable_family
    (β : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : (n : ℕ) → HIMPublicKey → ProbComp (ℕ × HIMNoiseTable (β n)))
    (Admissible : TwoStage HIMPublicKey (MessagePair (Matrix (Fin 2) (Fin 2) ℤ))
      (Matrix (Fin 2) (Fin 2) ℤ) Bool Unit → Prop)
    (hadm : Admissible himMatrixParityAdversary) :
    ¬ Game.Indistinguishable
      (fun A n ↦ ProbComp.eval ((himMatrixPKE (keyGen n) (sampleCoins n)).cpaExperiment
        (fun _ _ _ ↦ true) A false))
      (fun A n ↦ ProbComp.eval ((himMatrixPKE (keyGen n) (sampleCoins n)).cpaExperiment
        (fun _ _ _ ↦ true) A true))
      Admissible := by
  intro hind
  have hneg := hind himMatrixParityAdversary hadm
  have hconst : (fun n ↦ Game.advantage
      (ProbComp.eval ((himMatrixPKE (keyGen n) (sampleCoins n)).cpaExperiment
        (fun _ _ _ ↦ true) himMatrixParityAdversary false))
      (ProbComp.eval ((himMatrixPKE (keyGen n) (sampleCoins n)).cpaExperiment
        (fun _ _ _ ↦ true) himMatrixParityAdversary true))) = fun _ ↦ (1 : ℝ≥0) := by
    funext n
    exact refute_table3_indistinguishability_matrix (keyGen n) (sampleCoins n)
  rw [hconst, negligible_iff] at hneg
  obtain ⟨m, hm⟩ := hneg 0 (1 / 2 : ℝ≥0) (by norm_num)
  have hlt := hm m le_rfl
  norm_num at hlt

/-- **Refutation of `Cslib.Crypto.PKE.Correct` for Literal Scalar HIM (`main.tex:273`)**:
For every key generator and randomness sampler, literal Step 5 decryption fails `PKE.Correct`
on plaintext `d = 5`. -/
theorem refute_himScalarPKE_correct {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    ¬ (himScalarPKE keyGen sampleCoins).Correct := by
  intro hcorr
  obtain ⟨keys, hkeys⟩ := (ProbComp.eval keyGen).support_nonempty
  obtain ⟨coins, hcoins⟩ := (ProbComp.eval (sampleCoins keys.1)).support_nonempty
  have hmem : encryptScalar coins.1 coins.2 5 ∈
      (ProbComp.eval ((himScalarPKE keyGen sampleCoins).encrypt keys.1 5)).support := by
    simp only [himScalarPKE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨coins, hcoins, rfl⟩
  have hdec := hcorr keys hkeys 5 _ hmem
  simp only [himScalarPKE, Option.some.injEq] at hdec
  rcases decryptStep5_mem_zero_one keys.2 (encryptScalar coins.1 coins.2 5) with h0 | h1
  · omega
  · omega

/-- **Refutation of `Cslib.Crypto.PKE.Correct` for Literal Matrix HIM (`main.tex:273`)**:
For every key generator and randomness sampler, literal Step 5 matrix decryption fails
`PKE.Correct` on `workedPlaintext = [[5, 10], [15, 20]]`. -/
theorem refute_himMatrixPKE_correct {β : ℕ}
    (keyGen : ProbComp (HIMPublicKey × ℕ))
    (sampleCoins : HIMPublicKey → ProbComp (ℕ × HIMNoiseTable β)) :
    ¬ (himMatrixPKE keyGen sampleCoins).Correct := by
  intro hcorr
  obtain ⟨keys, hkeys⟩ := (ProbComp.eval keyGen).support_nonempty
  obtain ⟨coins, hcoins⟩ := (ProbComp.eval (sampleCoins keys.1)).support_nonempty
  have hmem : encryptMatrix coins.1 coins.2 workedPlaintext ∈
      (ProbComp.eval
        ((himMatrixPKE keyGen sampleCoins).encrypt keys.1 workedPlaintext)).support := by
    simp only [himMatrixPKE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨coins, hcoins, rfl⟩
  have hdec := hcorr keys hkeys workedPlaintext _ hmem
  simp only [himMatrixPKE, Option.some.injEq] at hdec
  have h00 := congrFun (congrFun hdec 0) 0
  simp only [Matrix.map_apply, workedPlaintext_00] at h00
  rcases decryptStep5_mem_zero_one keys.2 (encryptMatrix coins.1 coins.2 workedPlaintext 0 0) with
    h0 | h1
  · omega
  · omega

/-- Positive companion: when `mod 2` is omitted from decryption (as in Step 5's arithmetic,
`main.tex:276-282`) and the key/noise shift is subtracted directly, the resulting `Cslib.Crypto.PKE`
scheme satisfies `PKE.Correct` for every `2 × 2` integer plaintext matrix. -/
def himUnreducedPKE {β : ℕ} (k : HIMKey) (nc : HIMNoiseTable β) :
    PKE HIMPublicKey ℕ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) where
  keyGen := pure (k.publicKey, k.privateKey)
  encrypt _ M := pure (encryptMatrix k.r nc M)
  decrypt r CT := some (decryptMatrixUnreduced r nc CT)

/-- Unreduced HIM matrix encryption satisfies `Cslib.Crypto.PKE.Correct`. -/
theorem himUnreducedPKE_correct {β : ℕ} (k : HIMKey) (nc : HIMNoiseTable β) :
    (himUnreducedPKE k nc).Correct := by
  intro keys hkeys M ct hct
  simp only [himUnreducedPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hct
  subst hkeys
  subst hct
  simp [himUnreducedPKE]

/-- **Public-Key Exposure of the Private Key in Step 2 (`main.tex:201-214`)**:
Whenever `q₀ = 1` (as chosen in Step 2, `main.tex:201`), the first component `a₀` of the public
key `pb_k` equals the private key `pr_k = r` verbatim. -/
theorem step2_public_key_exposes_private_key {k : HIMKey} (hq : k.q₀ = 1) :
    k.publicKey.a₀ = k.privateKey := by
  simp [hq]

/-- Concrete worked instantiation of `step2_public_key_exposes_private_key` on `workedKey`. -/
theorem workedKey_public_exposes_private :
    workedKey.publicKey.a₀ = workedKey.privateKey :=
  step2_public_key_exposes_private_key workedKey_q₀

end Papers.arxiv_2412_11474
