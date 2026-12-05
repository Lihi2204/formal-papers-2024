module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import Papers.arxiv_2409_12744.Definitions
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.GeneratorPadding
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.GeneratorXor
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Sampling
import CslibFrontier.Crypto.Computational.Pseudoentropy.DenseMask
import CslibFrontier.Crypto.Computational.Pseudoentropy.EntropyGrid
import CslibFrontier.Crypto.Computational.Pseudoentropy.ExtractionSchedule
import CslibFrontier.Crypto.Computational.Pseudoentropy.LabelExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.MaskedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
import CslibFrontier.Crypto.Computational.Pseudoentropy.SeedSchedule
import CslibFrontier.Crypto.Computational.Pseudoentropy.Selection
import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Amplification
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Candidates
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Combined
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Padding
import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource.Seeded
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordSeedExtraction
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Infinitely-Often Pseudorandom Generators from Infinitely-Often One-Way Functions

This module lifts the public pointwise cryptographic primitives of `CslibFrontier`'s
pseudoentropy pipeline (`WordReduction`, `Selection`, `SequenceLearner`, `MaskedExtraction`,
`RepeatedExtraction`, `ExtractionSchedule`, `ThreeSource`, `EntropyGrid`, `GeneratorXor`,
`GeneratorPadding`, `GeneratorReindex`, and `PRGStretch`) from `atTop` (`∀ᶠ n in atTop`) to
infinitely-often schedules `atTop ⊓ 𝓟 I` (`∀ᶠ n in atTop, n ∈ I → ...`), yielding:

* `Papers.arxiv_2409_12744.IOOneWayAt`: fixed-set strong one-wayness over `I : Set ℕ`.
* `Papers.arxiv_2409_12744.IOOneWay.exists_ioprg_oneBit`: every infinitely-often one-way
  function yields a uniform deterministic polynomial-time 1-bit expanding generator `g` whose
  output is indistinguishable from uniform against all uniform strict PPT distinguishers along an
  infinite set `I ⊆ ℕ`.
* `Papers.arxiv_2409_12744.IOOneWay.exists_ioprg_stretch`: every infinitely-often one-way
  function yields an infinitely-often PRG for any positive polynomial-time stretch `count`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Probability Cslib.Probability.PMF
  Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Infinitely-often negligibility and `IOOneWayAt` normalization -/

/-- A nonnegative real sequence `f` is negligible on `I : Set ℕ` if for every degree `d`,
eventually for all `n ∈ I`, `f n ≤ 1 / (n + 1)^d`. -/
@[expose] def NegligibleOn (I : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n in atTop, n ∈ I → f n ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ d

theorem NegligibleOn.mono_of_le {I : Set ℕ} {f g : ℕ → ℝ} (hg : NegligibleOn I g)
    (hle : ∀ᶠ n in atTop, n ∈ I → f n ≤ g n) : NegligibleOn I f := by
  intro d
  filter_upwards [hg d, hle] with n hgn hfg hnI
  exact (hfg hnI).trans (hgn hnI)

theorem NegligibleOn.add {I : Set ℕ} {f g : ℕ → ℝ} (hf : NegligibleOn I f)
    (hg : NegligibleOn I g) (_hf_nn : ∀ n, 0 ≤ f n) (_hg_nn : ∀ n, 0 ≤ g n) :
    NegligibleOn I (fun n => f n + g n) := by
  intro d
  filter_upwards [hf (d + 1), hg (d + 1), eventually_ge_atTop 1] with n hfn hgn hn1 hnI
  have h1 : f n + g n ≤ 2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by
    calc f n + g n ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) + 1 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) :=
        add_le_add (hfn hnI) (hgn hnI)
      _ = 2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by ring
  have hpow : 2 * ((n + 1 : ℕ) : ℝ) ^ d ≤ ((n + 1 : ℕ) : ℝ) ^ (d + 1) := by
    exact_mod_cast (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega) :
      2 * (n + 1) ^ d ≤ (n + 1) ^ (d + 1))
  exact h1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hpow))

theorem NegligibleOn.polynomiallyBounded_mul {I : Set ℕ} {f : ℕ → ℝ} {p : ℕ → ℕ}
    (hf : NegligibleOn I f) (hf_nn : ∀ n, 0 ≤ f n) (hp : PolynomiallyBounded p) :
    NegligibleOn I (fun n => (p n : ℝ) * f n) := by
  obtain ⟨c, d_p, hcp⟩ := polynomiallyBounded_iff_le.mp hp
  intro d
  filter_upwards [hf (d + d_p + 1), eventually_ge_atTop c] with n hn hnc hnI
  have hp_le : (p n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (d_p + 1) := by
    have h1 := (hcp n).trans (Nat.mul_le_mul_right _ (by omega : c ≤ n + 1))
    rw [← pow_succ'] at h1
    exact_mod_cast h1
  have hmul : (p n : ℝ) * f n ≤
      ((n + 1 : ℕ) : ℝ) ^ (d_p + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ (d + d_p + 1)) :=
    mul_le_mul hp_le (hn hnI) (hf_nn n) (by positivity)
  refine hmul.trans_eq ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ^ (d + d_p + 1) =
      ((n + 1 : ℕ) : ℝ) ^ (d_p + 1) * ((n + 1 : ℕ) : ℝ) ^ d := by
    rw [← pow_add]; congr 1; omega
  rw [h1]; field_simp

theorem NegligibleOn.of_negligible {I : Set ℕ} {f : ℕ → ℝ≥0} (hf : Negligible f) :
    NegligibleOn I (fun n => (f n : ℝ)) := by
  intro d
  have hev := hf.eventually_le_inv_polynomial (p := fun n => (n + 1) ^ d) (by fun_prop)
    (fun _ => by positivity)
  filter_upwards [hev] with n hn _
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hn

theorem NegligibleOn.eventually_le_inv_polynomial {I : Set ℕ} {f : ℕ → ℝ} (hf : NegligibleOn I f)
    {p : ℕ → ℕ} (hp : PolynomiallyBounded p) (hpos : ∀ n, 0 < p n) :
    ∀ᶠ n in atTop, n ∈ I → f n ≤ 1 / (p n : ℝ) := by
  obtain ⟨c, d_p, hcp⟩ := polynomiallyBounded_iff_le.mp hp
  filter_upwards [hf (d_p + 1), eventually_ge_atTop c] with n hn hnc hnI
  have hp_le : (p n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (d_p + 1) := by
    have h1 := (hcp n).trans (Nat.mul_le_mul_right _ (by omega : c ≤ n + 1))
    rw [← pow_succ'] at h1
    exact_mod_cast h1
  exact (hn hnI).trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hpos n)) hp_le)

/-- Strong one-wayness restricted to an infinite set `I ⊆ ℕ`. -/
structure IOOneWayAt (f : List Bool → List Bool) (I : Set ℕ) : Prop where
  infinite : I.Infinite
  polyTime : ComputableInPolyTime f encBits encBits
  hard : ∀ adversary : Inverter, IsPPT encBits adversary →
    NegligibleOn I (fun n => (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) :
      ℝ))

theorem IOOneWayAt.normalize {f : List Bool → List Bool} {I : Set ℕ} (hf : IOOneWayAt f I)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encUnary) :
    IOOneWayAt (OneWayNormalization.normalize f bound) I := by
  refine ⟨hf.infinite, OneWayNormalization.computableInPolyTime_normalize hf.polyTime hbound,
    fun adversary hPPT => ?_⟩
  have hreduce : IsPPT encBits (fun n image =>
      adversary n (BitString.padWord (bound n) image)) := by ppt
  refine (hf.hard _ hreduce).mono_of_le (Eventually.of_forall fun n _ => ?_)
  exact_mod_cast OneWayNormalization.inversion_le f bound adversary n

theorem IOOneWay.exists_fixedOutputLength {f : List Bool → List Bool} (hf : IOOneWay f) :
    ∃ (g : List Bool → List Bool) (outLen : ℕ → ℕ) (I : Set ℕ),
      ComputableInPolyTime outLen encUnary encUnary ∧
      (∀ input, (g input).length = outLen input.length) ∧
      IOOneWayAt g I := by
  obtain ⟨c, d, hsize⟩ := hf.polyTime.polyBounded_length.exists_le
  obtain ⟨I, hI_inf, hhard⟩ := hf.infinite_secure
  let bound (n : ℕ) := c * (n + 1) ^ d
  have hbound : ComputableInPolyTime bound encUnary encUnary := by dsimp [bound]; fun_prop
  have hf_at : IOOneWayAt f I := ⟨hI_inf, hf.polyTime, hhard⟩
  exact ⟨OneWayNormalization.normalize f bound, fun n => 2 * bound n + 1, I,
    by fun_prop, fun input => BitString.length_padWord (hsize input), hf_at.normalize bound hbound⟩

/-! ### Section 2: Prediction gap on `I : Set ℕ` from `IOOneWayAt` -/

/-- Conditional-entropy prediction gap at word level restricted to `n ∈ I`. -/
private def HasGapWithAdviceOn (pair : SamplablePair) (gap : ℕ → ℝ) (advice : ℕ → List Bool)
    (I : Set ℕ) : Prop :=
  ∀ adversary : (ℕ × List Bool) × List Bool → ProbComp Bool,
    IsPPTOn encAdvisedInput encBool adversary →
    ∀ᶠ n in atTop, n ∈ I →
      2 * Pr[predictionGame pair.sample (fun n word => adversary ((n, advice n), word)) n] - 1 ≤
        1 - PMF.conditionalEntropy (pair.joint n) - gap n

private theorem HasGapWithAdviceOn.eventually_entropy_add_gap_le_one {pair : SamplablePair}
    {gap : ℕ → ℝ} {advice : ℕ → List Bool} {I : Set ℕ}
    (hgap : HasGapWithAdviceOn pair gap advice I) :
    ∀ᶠ n in atTop, n ∈ I → PMF.conditionalEntropy (pair.joint n) + gap n ≤ 1 := by
  filter_upwards [hgap (fun _ => ProbComp.uniform Bool) (isPPTOn_uniform_bool _)] with
    n hn hnI
  have hfair : Pr[predictionGame pair.sample (fun _ _ => ProbComp.uniform Bool) n] = 1 / 2 := by
    simp [predictionGame, predictionExperiment, ProbComp.eval_bind, PMF.bind_apply,
      PMF.uniformOfFintype_apply, ENNReal.tsum_mul_right, PMF.tsum_coe]
  linarith only [hn hnI, hfair]

private theorem exists_pseudoentropyPair_hasGapOn {g : List Bool → List Bool}
    {outLen : ℕ → ℕ} {I : Set ℕ} (hg : IOOneWayAt g I)
    (houtLen : ∀ input, (g input).length = outLen input.length) :
    ∃ pair : SamplablePair,
      HasGapWithAdviceOn pair (fun n => 1 / (2 * ((n : ℝ) + 7))) (fun _ => []) I := by
  let finiteFunction (n : ℕ) (x : BitString n) := BitString.ofList (outLen n) (g (List.ofFn x))
  let encodeImage (n : ℕ) : BitString (outLen n) ↪ List Bool :=
    ⟨List.ofFn, fun _ _ h => List.ofFn_inj.mp h⟩
  have hencode (n : ℕ) (x : BitString n) :
      g (List.ofFn x) = encodeImage n (finiteFunction n x) :=
    (BitString.ofFn_ofList (by simp [houtLen])).symm
  let pair := HashPair.pair g hg.polyTime finiteFunction encodeImage hencode
  refine ⟨pair, fun adversary hadv => ?_⟩
  obtain ⟨c, d, evaluate, hefficient, _, hrealize⟩ := hadv.exists_total_seeded_evaluator
  let c' := c * 2 ^ d
  let invEval : (ℕ × List Bool) × List Bool → ℕ × List Bool → List Bool → Bool :=
    fun _ (m, observation) coins => evaluate ((m, []), observation) coins
  have hevalInv : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool =>
        invEval p.1.1 p.1.2 p.2)
      (encPair (encPair encAdvisedInput (encPair encUnary encBits)) encBits) encBool := by
    dsimp [invEval]
    have hm_obs := (ComputableInPolyTime.fst
      (encPair encAdvisedInput (encPair encUnary encBits)) encBits).snd'
    exact hefficient.comp
      (((hm_obs.fst'.prod (.const ([] : List Bool))).prod hm_obs.snd').prod (.snd _ encBits))
  have hinvPPT : IsPPT encBits (fun n image =>
      HashPair.wordInverter g (invEval ((n, []), image)) c' d 3 n image) := by
    refine IsPPTOn.isPPT (HashPair.isPPTOn_wordInverter hg.polyTime ?_
      (ComputableInPolyTime.fst encUnary encBits) (ComputableInPolyTime.snd encUnary encBits)
      c' d 3)
    have hp := ComputableInPolyTime.fst
      (encPair (encPair encUnary encBits) (encPair encUnary encBits)) encBits
    exact hevalInv.comp
      ((((hp.fst'.fst'.prod (.const ([] : List Bool))).prod hp.fst'.snd').prod hp.snd').prod
        (.snd _ encBits))
  have hloss : NegligibleOn I (fun n => 128 * ((dyadicSize (16 * HashPair.hashCount n) : ℝ) ^ 2) *
      (Game.succProbability (ProbComp.eval (inversionGame g (fun n image =>
        HashPair.wordInverter g (invEval ((n, []), image)) c' d 3 n image) n)) : ℝ)) := by
    have hpoly : PolynomiallyBounded (fun n => 128 * dyadicSize (16 * HashPair.hashCount n) ^ 2) :=
      by fun_prop
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (hg.hard _ hinvPPT).polynomiallyBounded_mul (fun _ => NNReal.coe_nonneg _) hpoly
  have hsmall := hloss.eventually_le_inv_polynomial HashPair.hashCount_polynomiallyBounded
    (fun n => Nat.pos_of_ne_zero (NeZero.ne (HashPair.hashCount n)))
  filter_upwards [hsmall, eventually_ge_atTop 8] with n hn_small hn8 hnI
  have h := HashPair.word_prediction_entropy_le g (finiteFunction n) (encodeImage n)
    (hencode n) (fun _ => List.length_ofFn)
    (fun m word => adversary ((m, []), word))
    (fun (m, word) coins => evaluate ((m, []), word) coins) c' d
    (fun m word budget hle => by
      have hlen : (encAdvisedInput ((m, []), word)).length + 1 ≤
          2 * ((encPair encUnary encBits (m, word)).length + 1) := by
        simp [encAdvisedInput, encUnary_apply, encBits_apply]; omega
      have hbud : c * ((encAdvisedInput ((m, []), word)).length + 1) ^ d ≤ budget := by
        calc c * ((encAdvisedInput ((m, []), word)).length + 1) ^ d
            ≤ c * (2 * ((encPair encUnary encBits (m, word)).length + 1)) ^ d :=
              Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
          _ = c' * ((encPair encUnary encBits (m, word)).length + 1) ^ d := by
              rw [mul_pow]; ring
          _ ≤ budget := hle
      exact hrealize ((m, []), word) budget hbud)
    3 (HashPair.precision_three_ge hn8)
  have hinv_eq : Pr[inversionGame g (HashPair.wordInverter g
      (fun (m, word) coins => evaluate ((m, []), word) coins) c' d 3) n] =
      Pr[inversionGame g (fun n image =>
        HashPair.wordInverter g (invEval ((n, []), image)) c' d 3 n image) n] := rfl
  have hgap_mono : 1 / (2 * ((n : ℝ) + 7)) ≤ 1 / (HashPair.hashCount n : ℝ) :=
    one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (HashPair.hashCount n))))
      (by exact_mod_cast HashPair.hashCount_le n)
  have hsm := hn_small hnI
  simp only [Game.coe_succProbability] at hsm
  rw [div_eq_mul_one_div (2 : ℝ), hinv_eq] at h
  change 2 * Pr[predictionGame (HashPair.sample g)
      (fun m word => adversary ((m, []), word)) n] - 1 ≤
    1 - PMF.conditionalEntropy (HashPair.joint (finiteFunction n)) - 1 / (2 * ((n : ℝ) + 7))
  linarith only [h, hsm, hgap_mono]

/-! ### Section 3: Selection and Dense Masks on `I : Set ℕ` -/

private theorem eventually_indexed_error_ge_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} {I : Set ℕ} (hgap : HasGapWithAdviceOn pair gap advice I)
    (predict : ℕ × List Bool → ℕ → List Bool → ProbComp Bool)
    (hpredict : IsPPTOn
      (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBool
      (fun ((a, i), word) => predict a i word))
    {count inverseTolerance : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (htolerance : ComputableInPolyTime inverseTolerance encUnary encUnary)
    (hpos : ∀ n, 0 < inverseTolerance n) :
    ∀ᶠ n in atTop, n ∈ I → ∀ i < count n,
      (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤
        (ProbComp.eval
          (predictionGame pair.sample (fun n => predict (n, advice n) i) n) false).toReal +
          1 / inverseTolerance n := by
  have hefficient : IsPPTOn encAdvisedInput encBool
      (fun ((n, word), observation) => selectPredictor (count n)
        ((n + 1) * (4 * inverseTolerance n) ^ 2) (pair.sample n)
        (predict (n, word)) observation) :=
    isPPTOn_selectPredictor (by fun_prop) (by fun_prop)
      (pair.efficient.preprocess (by fun_prop))
      (hpredict.preprocess
        (prepare := fun x : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool =>
          ((x.1.1.1, x.1.2), x.2)) (by fun_prop)) (by fun_prop)
  have hselected := hgap _ hefficient
  have hdecay := (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num))
    |>.polynomiallyBounded_mul hcount.polynomiallyBounded
  have hsmall := hdecay.eventually_le_inv_polynomial
    ((PolynomiallyBounded.const 2).mul htolerance.polynomiallyBounded)
    (fun n => Nat.mul_pos (by decide) (hpos n))
  filter_upwards [hselected, hsmall] with n hn hsmall hnI
  have hn' := hn hnI
  rw [PMF.toReal_true_eq_one_sub] at hn'
  intro i hi
  have herror := selectPredictor_error_le pair.sample (fun n => predict (n, advice n)) count id
    (fun n => 4 * inverseTolerance n) n i hi (by have := hpos n; positivity)
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hsmall herror
  dsimp only [id_eq] at herror
  linarith [show 2 / (4 * (inverseTolerance n : ℝ)) +
    1 / (2 * inverseTolerance n) = 1 / inverseTolerance n by ring]

private theorem eventually_exists_indexed_mask_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap advice I)
    (test : ℕ × List Bool → ℕ → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encPair (encPair (encPair encUnary encBits) encUnary)
      encLabeledSamples) encBool
        (fun ((a, i), samples) => test a i samples))
    {candidates count densityBound inverseGap : ℕ → ℕ} {numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n) :
    ∀ᶠ n in atTop, n ∈ I → ∀ i < candidates n,
      0 < numerator n i → numerator n i ≤ dyadicSize (densityBound n) →
      (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n →
      ∃ mask : pair.Observation n × Bool → ProbComp Bool,
        (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
          Pr[pair.latentSample n >>= mask] ∧
        (∀ value, 0 < Pr[mask value] →
          1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
            Pr[mask value]) ∧
        (Game.advantage
          (ProbComp.eval
            (OracleComp.replicate (count n) (pair.sample n) >>= test (n, advice n) i))
          (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd mask) >>= test (n, advice n) i)) : ℝ) <
              (dyadicSize (count n) : ℝ) / inverseGap n := by
  classical
  let source : ℕ → ProbComp (List Bool × Bool) := fun n => (fun value : pair.Observation n × Bool =>
    (pair.encode n value.1, value.2)) <$> pair.latentSample n
  have hsource : IsPPTOn encUnary (encPair encBits encBool) source :=
    pair.efficient.congr fun n => by
      simp only [source, pair.eval_sample, ProbComp.eval_map, pair.eval_latentSample]
  obtain ⟨sizeCoeff, sizeDegree, hsize⟩ := hsource.length_le
  let width := fun n => sizeCoeff * (n + 1) ^ sizeDegree
  have hwidth : ComputableInPolyTime width encUnary encUnary :=
    (ComputableInPolyTime.const sizeCoeff).unary_mul'
      ((ComputableInPolyTime.id'.unary_add' (.const 1)).trans (.unary_pow sizeDegree))
  have hsize' (n : ℕ) (value : pair.Observation n × Bool)
      (hvalue : value ∈ (pair.joint n).support) : (pair.encode n value.1).length ≤ width n := by
    have h := hsize n (pair.encode n value.1, value.2)
      (by simpa only [source, ProbComp.eval_map, pair.eval_latentSample] using
        (PMF.mem_support_map_iff _ _ _).mpr ⟨value, hvalue, rfl⟩)
    simp only [length_encPair, encBits, Function.Embedding.refl_apply,
      encBool_apply, List.length_singleton,
      encUnary_apply, List.length_replicate] at h
    dsimp only [width]
    lia
  obtain ⟨c, d, evaluate, hevaluate, hrealize⟩ :=
    SequenceLearner.exists_evaluator
      (test := fun input : (ℕ × List Bool) × ℕ => test input.1 input.2) htest
  let base := encPair (encPair encUnary encBits) encUnary
  let params := fun (a : ℕ × List Bool) (i : ℕ) =>
    SequenceLearner.parameters a.1 (numerator a.1 i) (densityBound a.1) (inverseGap a.1)
      (SavedPrediction.codeBound (base (a, i)).length (count a.1) c d (width a.1) + 1)
  have hn_base := (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).fst'
  have hparams : ComputableInPolyTime (fun input : (ℕ × List Bool) × ℕ =>
      params input.1 input.2) base Boosting.Parameters.encoding :=
    SequenceLearner.isPolyTime_parameters hn_base
      ((hn_base.prod (.snd _ _)).trans hnumerator)
      (hn_base.trans hdensity)
      (hn_base.trans hinverseGap)
      ((SavedPrediction.isPolyTime_codeBound c d
        (ComputableInPolyTime.encoding_length base)
        (hn_base.trans hcount) (hn_base.trans hwidth)).unary_add' (.const 1))
  have hrate : ComputableInPolyTime (fun n => (params (n, []) 0).rateBound)
      encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hinverseGap).unary_mul'
      (hdensity.trans .unary_dyadicSize)
  let adversary := fun (a : ℕ × List Bool) (i : ℕ) (observation : List Bool) =>
    SequenceLearner.predict evaluate (source a.1) (base (a, i)) (count a.1) c d (width a.1)
      (inverseGap a.1) (params a i) observation
  have h1 := ComputableInPolyTime.fst base encBits
  have hn_adv := h1.fst'.fst'
  have hadversary : IsPPTOn (encPair base encBits) encBool
      (fun input => adversary input.1.1 input.1.2 input.2) :=
    SequenceLearner.isPPTOn_predict c d hevaluate (hsource.preprocess hn_adv)
      (h1.trans (.of_eq fun _ => rfl)) (.snd base encBits) (hn_adv.trans hcount)
      (hn_adv.trans hwidth) (hn_adv.trans hinverseGap) (h1.trans hparams)
  have htolerance : ComputableInPolyTime
      (fun n => 4 * (params (n, []) 0).predictionInverseTolerance) encUnary encUnary :=
    (ComputableInPolyTime.const 4).unary_mul'
      (((ComputableInPolyTime.const 128).unary_mul'
        (hrate.trans .unary_dyadicSize)).unary_mul'
        ((hdensity.trans .unary_dyadicSize).trans (.unary_pow 2)))
  have hhard := eventually_indexed_error_ge_on hpair adversary hadversary hcandidates
    htolerance (fun n => Nat.mul_pos (by decide) (params (n, []) 0).predictionInverseTolerance_pos)
  have hsmall := SequenceLearner.failureBound_eventually_le (params := fun n => params (n, []) 0)
    (inverseGap := inverseGap) (by change PolynomiallyBounded id; exact .id)
    hdensity.polynomiallyBounded hrate.polynomiallyBounded
    hinverseGap.polynomiallyBounded (fun _ => le_rfl)
  filter_upwards [hsmall, hhard] with n hsmall hhard hnI
  specialize hhard hnI
  intro i hi hnum hnumBound hthreshold
  specialize hhard i hi
  let := Fintype.ofFinite (pair.Observation n)
  have hvalid : (params (n, advice n) i).Valid := ⟨hnum, hnumBound⟩
  by_contra hnone
  have hdistinguish (state : Boosting.State)
      (hdense : (params (n, advice n) i).delta ≤
        Boosting.density (pair.joint n) (params (n, advice n) i).rate
          (fun value => state.margin (fun code value =>
            Boosting.signedPredict evaluate code (pair.encode n value.1)) Prod.snd value -
              state.threshold)) :
      (dyadicSize (count n) : ℝ) / inverseGap n ≤
        (Game.advantage
          (ProbComp.eval (OracleComp.replicate (count n) (source n) >>= test (n, advice n) i))
          (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd (fun value =>
              SequenceLearner.mask (Boosting.signedPredict evaluate) (params (n, advice n) i) state
                (pair.encode n value.1, value.2))) >>= test (n, advice n) i)) : ℝ) := by
    let mask := fun value : pair.Observation n × Bool =>
      SequenceLearner.mask (Boosting.signedPredict evaluate) (params (n, advice n) i) state
        (pair.encode n value.1, value.2)
    have hmass (value) (hpositive : 0 < Pr[mask value]) :
        1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
          Pr[mask value] :=
      ProbComp.inv_dyadicSize_le_eval_sampleDyadicCoin (params (n, advice n) i).rateBound _
        hpositive
    have hdense' : (numerator n i : ℝ) / dyadicSize (densityBound n) ≤
        Pr[pair.latentSample n >>= mask] := by
      change (params (n, advice n) i).delta ≤ _
      rw [ProbComp.eval_bind, pair.eval_latentSample, bind_apply_toReal]
      simpa only [mask, SequenceLearner.mask_probability, Boosting.density,
        Boosting.State.margin, Boosting.State.votes] using hdense
    have hsourceEq : ProbComp.eval (source n) = ProbComp.eval (pair.sample n) := by
      simp only [source, ProbComp.eval_map, pair.eval_latentSample, pair.eval_sample]
    refine le_of_not_gt fun hgap => hnone ⟨mask, hdense', hmass, ?_⟩
    simpa only [ProbComp.eval_bind,
      ProbComp.eval_replicate_congr hsourceEq (count n)] using hgap
  have hprediction := SequenceLearner.predict_error (pair.latentSample n)
    (fun value => pair.encode n value.1) Prod.snd evaluate (base ((n, advice n), i))
    (count n) c d (width n) (inverseGap n) (params (n, advice n) i) (test (n, advice n) i)
    hvalid (hgap n)
    (SequenceLearner.parameters_gamma_le _ _ _ _ _ hvalid (hgap n))
    (by simpa only [pair.eval_latentSample] using hsize' n)
    le_rfl
    (fun state value hvalue => hrealize ((n, advice n), i) (pair.latentSample n)
      (fun value => pair.encode n value.1) Prod.snd (count n) (width n)
      (params (n, advice n) i) state (pair.encode n value.1)
      (hsize' n value (by simpa only [pair.eval_latentSample] using hvalue)))
    (by simpa only [source, pair.eval_latentSample, Game.coe_advantage, Game.coe_succProbability]
      using hdistinguish)
  have hlaw : ProbComp.eval (predictionGame pair.sample (fun n => adversary (n, advice n) i) n) =
      ProbComp.eval (do
        let value ← pair.latentSample n
        (fun answer => answer == value.2) <$>
          adversary (n, advice n) i (pair.encode n value.1)) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, pair.eval_sample,
      pair.eval_latentSample]
    rfl
  rw [hlaw] at hhard
  change (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤ _ +
    1 / ↑(4 * (params (n, advice n) i).predictionInverseTolerance) at hhard
  change (params (n, advice n) i).delta ≤ _ at hthreshold
  change _ ≤ (params (n, advice n) i).delta / 2 -
    1 / ((params (n, advice n) i).predictionInverseTolerance : ℝ) +
    (SequenceLearner.failureBound (params (n, advice n) i) (inverseGap n) : ℝ) at hprediction
  change (SequenceLearner.failureBound (params (n, advice n) i) (inverseGap n) : ℝ) ≤
    1 / (2 * ((params (n, advice n) i).predictionInverseTolerance : ℝ)) at hsmall
  simp only [Nat.cast_mul, Nat.cast_ofNat, one_div, mul_inv_rev] at hhard hprediction hsmall
  have hinv_pos : (0 : ℝ) < ((params (n, advice n) i).predictionInverseTolerance : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (params (n, advice n) i).predictionInverseTolerance_pos)
  linarith

/-! ### Section 4: Pointwise statistical extraction bounds & ThreeSource extraction on `I` -/

private theorem extractLabels_advantage_le_at {Observation Label Seed : Type}
    [Finite Observation] [Finite Label] [Finite Seed]
    (source : ProbComp (Observation × Label)) (sourceBits inverseSlack outputBits n : ℕ)
    (hmass : ∀ value ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(sourceBits : ℝ)) ≤ (ProbComp.eval source value).toReal)
    (seed : ProbComp Seed) (hash : Seed → List Label → BitString outputBits)
    (hhash : IsTwoUniversal (ProbComp.eval seed)
      (fun key (values : Fin (ExtractionSchedule.count n sourceBits inverseSlack) → Label) =>
        hash key (List.ofFn values)))
    (hbudget : outputBits = 0 ∨
      outputBits + 2 * (ExtractionSchedule.slack n sourceBits inverseSlack : ℝ) ≤
        ExtractionSchedule.count n sourceBits inverseSlack *
          conditionalEntropy (ProbComp.eval source))
    (test : List Observation × Seed × BitString outputBits → Game) :
    (Game.advantage
      ((ProbComp.eval (extractLabelsReal source
        (ExtractionSchedule.count n sourceBits inverseSlack) seed hash)).bind test)
      ((extractLabelsIdeal (Output := BitString outputBits) (Prod.fst <$> source)
        (ExtractionSchedule.count n sourceBits inverseSlack) seed).bind test) : ℝ) ≤
      (ExtractionSchedule.error n : ℝ) := by
  rw [Game.advantage_eq_nndist, coe_nndist]
  rcases hbudget with hzero | hbd
  · have : Subsingleton (BitString outputBits) := by rw [hzero]; infer_instance
    rw [eval_extractLabels_of_subsingleton, dist_self]
    exact (ExtractionSchedule.error n).coe_nonneg
  · have hmass' (value) (hvalue : value ∈ (ProbComp.eval source).support) :
        (2 : ℝ) ^ (-((sourceBits + n + 2 : ℕ) : ℝ)) ≤ (ProbComp.eval source value).toReal :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (by exact_mod_cast (by lia : sourceBits ≤ sourceBits + n + 2)))).trans
          (hmass value hvalue)
    have h := extractLabels_dist_bind_le source
      (ExtractionSchedule.count n sourceBits inverseSlack) (sourceBits + n + 2)
      hmass' seed hash hhash le_rfl
      (Nat.cast_nonneg (ExtractionSchedule.slack n sourceBits inverseSlack)) test
    apply h.trans
    simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using ExtractionSchedule.error_le n sourceBits inverseSlack outputBits
        (conditionalEntropy (ProbComp.eval source)) hbd

private theorem seededHash_advantage_le_at {Label Seed : Type}
    [Finite Label] [Finite Seed]
    (source : ProbComp Label) (sourceBits inverseSlack outputBits n : ℕ)
    (hmass : ∀ value ∈ (ProbComp.eval source).support,
      (2 : ℝ) ^ (-(sourceBits : ℝ)) ≤ (ProbComp.eval source value).toReal)
    (seed : ProbComp Seed) (hash : Seed → List Label → BitString outputBits)
    (hhash : IsTwoUniversal (ProbComp.eval seed)
      (fun key (values : Fin (ExtractionSchedule.count n sourceBits inverseSlack) → Label) =>
        hash key (List.ofFn values)))
    (hbudget : outputBits = 0 ∨
      outputBits + 2 * (ExtractionSchedule.slack n sourceBits inverseSlack : ℝ) ≤
        ExtractionSchedule.count n sourceBits inverseSlack * entropy (ProbComp.eval source))
    (test : Seed × BitString outputBits → Game) :
    (Game.advantage
      ((seededHash (ProbComp.eval seed) (ProbComp.eval (OracleComp.replicate
        (ExtractionSchedule.count n sourceBits inverseSlack) source)) hash).bind test)
      ((do
        let key ← ProbComp.eval seed
        (PMF.uniformOfFintype (BitString outputBits)).map (key, ·)).bind test) : ℝ) ≤
      (ExtractionSchedule.error n : ℝ) := by
  have h := extractLabels_advantage_le_at (((), ·) <$> source) sourceBits inverseSlack outputBits n
    (fun value hvalue => by
      simp only [ProbComp.eval_map] at hvalue ⊢
      obtain ⟨label, hlabel, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hvalue
      exact (hmass label hlabel).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (le_map_apply (ProbComp.eval source) ((), ·) label)))
    seed hash hhash (by simpa only [ProbComp.eval_map, conditionalEntropy_map_const] using hbudget)
    (fun result => test result.2)
  have hideal := congrArg (·.bind test) (extractLabelsIdeal_map_snd (Output := BitString outputBits)
    (Prod.fst <$> (((), ·) <$> source)) (ExtractionSchedule.count n sourceBits inverseSlack) seed)
  have hreal :
      (ProbComp.eval (extractLabelsReal (((), ·) <$> source)
        (ExtractionSchedule.count n sourceBits inverseSlack) seed hash)).bind (·.2 |> test) =
      (seededHash (ProbComp.eval seed) (ProbComp.eval (OracleComp.replicate
        (ExtractionSchedule.count n sourceBits inverseSlack) source)) hash).bind test := by
    simp only [pmf_norm, OracleComp.replicate_map, extractLabels, bind_pure_comp, List.map_map,
      List.map_id_fun', id_eq, seededHash_eq_bind]
  have hid2 :
      (extractLabelsIdeal (Output := BitString outputBits) (Prod.fst <$> (((), ·) <$> source))
        (ExtractionSchedule.count n sourceBits inverseSlack) seed).bind (·.2 |> test) =
      (do let key ← ProbComp.eval seed; (PMF.uniformOfFintype (BitString outputBits)).map (key,
        ·)).bind test := by
    simp only [PMF.bind_map, Function.comp_def] at hideal; rw [hideal]
    simp only [monad_bind_eq_bind, PMF.bind_bind]
  rw [← hreal, ← hid2]; exact h

private theorem isTwoUniversal_hash_flatten_blocksIO (count width outputBits : ℕ) :
    IsTwoUniversal (ProbComp.eval (ProbComp.uniform (BitString (outputBits * (count * width)))))
      (fun key (values : Fin count → BitString width) =>
        LinearHash.hash (blocksEquiv (m := outputBits) (k := count * width) key)
          (ofList (count * width) ((List.ofFn values).map List.ofFn).flatten)) := by
  simpa only [ProbComp.eval_uniform, List.map_ofFn, Function.comp_def, ← ofFn_blocksEquiv_symm,
    ofList_ofFn] using
    (LinearHash.isTwoUniversal_flat (count * width) outputBits).precompose
      (blocksEquiv (m := count) (k := width)).symm.injective

private theorem replace_remaining_at {pair : SamplablePair} (saved : pair.SeedRealization)
    (bound inverseSlack observationBits labelBits remainingBits : ℕ → ℕ) (n : ℕ)
    (hbudget : remainingBits n = 0 ∨
      remainingBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n)))
    (test : List Bool → Game) :
    let count := saved.sampleCount inverseSlack
    (Game.advantage
      ((ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (saved.sampleWithSeed n))).bind test)
      ((ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (pair.sample n))).bind test) : ℝ) ≤
      (ExtractionSchedule.error n : ℝ) := by
  dsimp only
  let count := saved.sampleCount inverseSlack
  have hcond : conditionalEntropy (saved.jointWithSeed n) =
      saved.length n - entropy ((pair.joint n).map Prod.fst) -
        conditionalEntropy (pair.joint n) := by
    linarith [saved.entropy_chain_rule n]
  let keyComp := ProbComp.uniform (BitString (remainingBits n * (count n * saved.length n)))
  let hashFn (key : BitString (remainingBits n * (count n * saved.length n)))
      (values : List (BitString (saved.length n))) : BitString (remainingBits n) :=
    LinearHash.hash (blocksEquiv (m := remainingBits n) (k := count n * saved.length n) key)
      (ofList (count n * saved.length n) (values.map List.ofFn).flatten)
  let cont1 : List (pair.Observation n × Bool) ×
      BitString (remainingBits n * (count n * saved.length n)) × BitString (remainingBits n) →
      Game := fun result =>
    let obs := result.1.map (fun v => (pair.encode n v.1, v.2))
    (ProbComp.eval (do
      let middle ← extractWordLabels (count n) (labelBits n) obs
      let front ← ThreeSource.finish (bound n) (observationBits n) middle
      return front ++ (List.ofFn result.2.1 ++ List.ofFn result.2.2))).bind test
  have h1 := extractLabels_advantage_le_at (saved.latentSampleWithSeed n) (saved.length n)
    (inverseSlack n) (remainingBits n) n
    (by simpa only [saved.eval_latentSampleWithSeed] using saved.jointWithSeed_mass_ge n)
    keyComp hashFn
    (isTwoUniversal_hash_flatten_blocksIO (count n) (saved.length n) (remainingBits n))
    (by simpa only [saved.eval_latentSampleWithSeed, hcond] using hbudget) cont1
  let observe (v : pair.Observation n × Bool) := (pair.encode n v.1, v.2)
  have hreal := eval_replicate_extractLabels_map_pair observe List.ofFn
    (saved.latentSampleWithSeed n) (count n) keyComp
    (fun k vals => LinearHash.hash
      (blocksEquiv (m := remainingBits n) (k := count n * saved.length n) k)
      (ofList (count n * saved.length n) vals.flatten))
    (by simpa only [saved.eval_latentSampleWithSeed] using saved.eval_sampleWithSeed n)
  have hpub1 : ProbComp.eval (Prod.fst <$> saved.latentSampleWithSeed n) =
      ProbComp.eval (pair.latentSample n) := by
    simp only [ProbComp.eval_map, pair.eval_latentSample, saved.eval_latentSampleWithSeed,
      saved.jointWithSeed_map_fst]
  have hpub2 : ProbComp.eval (pair.sample n) =
    (ProbComp.eval (pair.latentSample n)).map observe := by
    simp only [pair.eval_latentSample, pair.eval_sample, observe]
  have hideal := extractLabelsIdeal_map_observation (Output := BitString (remainingBits n))
    observe (pair.latentSample n) (count n) keyComp hpub2
  have hL :
      (ProbComp.eval
        (extractLabelsReal (saved.latentSampleWithSeed n) (count n) keyComp hashFn)).bind cont1 =
      (ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n)
          (saved.sampleWithSeed n))).bind test := by
    have hl : (ProbComp.eval (extractLabelsReal (saved.latentSampleWithSeed n) (count n)
        keyComp hashFn)).bind cont1 =
        (ProbComp.eval (extractLabelsReal (saved.sampleWithSeed n) (count n) keyComp
          (fun k vals => LinearHash.hash
            (blocksEquiv (m := remainingBits n) (k := count n * saved.length n) k)
            (ofList (count n * saved.length n) vals.flatten)))).bind (fun third =>
          (ProbComp.eval (do
            let middle ← extractWordLabels (count n) (labelBits n) third.1
            let front ← ThreeSource.finish (bound n) (observationBits n) middle
            return front ++ (List.ofFn third.2.1 ++ List.ofFn third.2.2))).bind test) := by
      rw [hreal, PMF.bind_map]; rfl
    have hseed_eq : ∀ samples, ProbComp.eval (extractWordSeeds (count n) (saved.length n)
        (remainingBits n) samples) =
        (ProbComp.eval (extractLabels keyComp
          (fun k vals => LinearHash.hash
            (blocksEquiv (m := remainingBits n) (k := count n * saved.length n) k)
            (ofList (count n * saved.length n) vals.flatten)) samples)).map
          (fun res => (res.1, List.ofFn (extractedSeed res), List.ofFn (extractedDigest res))) :=
      fun samples => eval_extractMatrixLabels (count n * saved.length n) (remainingBits n)
        List.flatten samples
    rw [hl]
    simp only [ThreeSource.extract, extractLabelsReal, ProbComp.eval_bind, PMF.bind_bind]
    congr 1 with samples : 1
    rw [hseed_eq samples, PMF.bind_map]
    congr 1 with third : 1
  have hR :
      (extractLabelsIdeal (Output := BitString (remainingBits n))
        (Prod.fst <$> saved.latentSampleWithSeed n) (count n) keyComp).bind cont1 =
      (ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (pair.sample n))).bind test := by
    rw [show extractLabelsIdeal (Output := BitString (remainingBits n))
        (Prod.fst <$> saved.latentSampleWithSeed n) (count n) keyComp =
        extractLabelsIdeal (Output := BitString (remainingBits n))
          (pair.latentSample n) (count n) keyComp by
      simp only [extractLabelsIdeal, ProbComp.eval_replicate_congr hpub1 (count n)],
      show (extractLabelsIdeal (Output := BitString (remainingBits n))
        (pair.latentSample n) (count n) keyComp).bind cont1 =
        (extractLabelsIdeal (Output := BitString (remainingBits n))
          (pair.sample n) (count n) keyComp).bind (fun third => (ProbComp.eval (do
            let middle ← extractWordLabels (count n) (labelBits n) third.1
            let front ← ThreeSource.finish (bound n) (observationBits n) middle
            return front ++ (List.ofFn third.2.1 ++ List.ofFn third.2.2))).bind test) by
      rw [← hideal, PMF.bind_map]; rfl,
      ← ThreeSource.eval_ideal_remaining (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (pair.sample n)]
    have himg := eval_extractMatrixLabelsIdeal (pair.sample n) (count n)
      (count n * saved.length n) (remainingBits n)
    simp only [ProbComp.eval_bind, himg, PMF.bind_map, PMF.bind_bind, Function.comp_def,
      extractedSeed, extractedDigest, keyComp]
  rw [← hL, ← hR]; exact h1

private theorem replace_observations_at {pair : SamplablePair} (saved : pair.SeedRealization)
    (bound inverseSlack observationBits labelBits remainingBits : ℕ → ℕ) (n : ℕ)
    (hbound : ∀ observation ∈ ((pair.joint n).map Prod.fst).support,
      (pair.encode n observation).length ≤ bound n)
    (hbudget : observationBits n = 0 ∨
      observationBits n + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n * entropy ((pair.joint n).map Prod.fst))
    (test : List Bool → Game) :
    let count := saved.sampleCount inverseSlack
    (Game.advantage
      ((ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n) (Prod.fst <$> pair.sample n))).bind
        test)
      ((uniformList (ThreeSource.outputLength (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n))).bind test) : ℝ) ≤
      (ExtractionSchedule.error n : ℝ) := by
  dsimp only
  let count := saved.sampleCount inverseSlack
  let observe (value : pair.Observation n) : BitString (2 * bound n + 1) :=
    ofList (2 * bound n + 1) (padWord (bound n) (pair.encode n value))
  let src := (fun value => observe value.1) <$> pair.latentSample n
  have hsrc_eq : ProbComp.eval src = ((pair.joint n).map Prod.fst).map observe := by
    simp only [pmf_norm, src, pair.eval_latentSample]
  have hentropy : entropy (ProbComp.eval src) = entropy ((pair.joint n).map Prod.fst) := by
    rw [hsrc_eq]
    apply entropy_map_of_injOn
    intro x hx y hy hxy
    exact (pair.encode n).injective
      (word_eq_of_paddedBits_eq (hbound x hx) (hbound y hy) hxy)
  let keyComp := ProbComp.uniform
    (BitString (observationBits n * (count n * (2 * bound n + 1))))
  let hashFn (key : BitString (observationBits n * (count n * (2 * bound n + 1))))
      (values : List (BitString (2 * bound n + 1))) : BitString (observationBits n) :=
    LinearHash.hash
      (blocksEquiv (m := observationBits n) (k := count n * (2 * bound n + 1)) key)
      (ofList (count n * (2 * bound n + 1)) (values.map List.ofFn).flatten)
  let tail (first : List Bool) : Game :=
    (ProbComp.eval (do
      let middle ← BitString.sampleList (labelBits n * count n + labelBits n)
      let third ← BitString.sampleList
        (remainingBits n * (count n * saved.length n) + remainingBits n)
      return (first ++ middle) ++ third)).bind test
  have hmass : ∀ val ∈ (ProbComp.eval src).support,
      (2 : ℝ) ^ (-(saved.length n : ℝ)) ≤ (ProbComp.eval src val).toReal := by
    intro value hvalue
    simp only [pmf_norm, src, pair.eval_latentSample, ← saved.output_distribution] at hvalue ⊢
    simpa [BitString, Real.logb_pow] using
      uniform_map_mass_ge (fun bits => observe (saved.output n bits).1) value hvalue
  have h1 := seededHash_advantage_le_at src (saved.length n) (inverseSlack n) (observationBits n) n
    hmass keyComp hashFn
    (isTwoUniversal_hash_flatten_blocksIO (count n) (2 * bound n + 1) (observationBits n))
    (by simpa only [hentropy] using hbudget)
    (fun res => tail (List.ofFn res.1 ++ List.ofFn res.2))
  have hpublic : ProbComp.eval (padWord (bound n) <$> (Prod.fst <$> pair.sample n)) =
      ProbComp.eval (List.ofFn <$> src) := by
    simp only [pmf_norm, pair.eval_sample, src, pair.eval_latentSample]
    apply map_congr_on_support
    intro result hresult
    exact (ofFn_ofList (length_padWord (hbound result.1
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨result, hresult, rfl⟩)))).symm
  have hreal := LinearHash.eval_extract_replicate src (count n) (observationBits n)
  rw [ProbComp.eval_bind, ← ProbComp.eval_replicate_congr hpublic] at hreal
  simp only [pmf_norm, OracleComp.replicate_map] at hreal
  have hrealTest := congrArg (PMF.bind · tail) hreal
  simp only [PMF.bind_map, Function.comp_def] at hrealTest
  have hL :
      (seededHash (ProbComp.eval keyComp)
        (ProbComp.eval (OracleComp.replicate (count n) src)) hashFn).bind
        (fun res => tail (List.ofFn res.1 ++ List.ofFn res.2)) =
      (ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n)
        (Prod.fst <$> pair.sample n))).bind test := by
    simp only [keyComp, ProbComp.eval_uniform]; rw [← hrealTest]
    simp only [count, ThreeSource.withoutLabels, extractWordObservations,
      OracleComp.replicate_map, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, tail, ProbComp.eval_pure, PMF.pure_bind]
  have hR :
      (do
        let key ← ProbComp.eval keyComp
        (PMF.uniformOfFintype (BitString (observationBits n))).map (key, ·)).bind
        (fun res => tail (List.ofFn res.1 ++ List.ofFn res.2)) =
      (uniformList (ThreeSource.outputLength (count n) (saved.length n) (bound n)
        (observationBits n) (labelBits n) (remainingBits n))).bind test := by
    rw [ThreeSource.outputLength, uniformList_add, uniformList_add, uniformList_add]
    simp only [tail, ProbComp.eval_uniform, keyComp, BitString, BitString.eval_sampleList,
      ProbComp.eval_bind, ProbComp.eval_pure, uniformList, PMF.monad_bind_eq_bind, PMF.bind_bind,
      PMF.map, PMF.pure_bind, Function.comp_def, List.append_assoc]
  rw [hL, hR] at h1; exact h1

private theorem extract_indexed_labels_on_sharp {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap advice I)
    (realization : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates inverseSlack densityBound : ℕ → ℕ} {outputBits numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (houtput : ComputableInPolyTime (fun input => outputBits input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hchoose : ∀ᶠ n in atTop, n ∈ I → choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, n ∈ I → 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hbudget : ∀ᶠ n in atTop, n ∈ I →
      outputBits n (choose n) +
        2 * (realization.sampleSlack inverseSlack n : ℝ) ≤
        realization.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (test : ℕ × List Bool → ℕ → List (List Bool) × List Bool × List Bool → ProbComp Bool)
    (htest : IsPPTOn (encPair (encPair (encPair encUnary encBits) encUnary)
      encWordExtractionOutput) encBool (fun ((a, i), result) => test a i result)) :
    let count := realization.sampleCount inverseSlack
    NegligibleOn I (fun n => (Game.advantage
      (ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        let result ← extractWordLabels (count n) (outputBits n (choose n)) samples
        test (n, advice n) (choose n) result))
      (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n (choose n)) >>= test (n, advice n) (choose n))) : ℝ)) := by
  classical
  dsimp only
  let count := realization.sampleCount inverseSlack
  have hcount := realization.isPolyTime_sampleCount hslack
  have hn := (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary).fst'
  let reduced := fun (a : ℕ × List Bool) i samples => do
    let result ← extractLabels (ProbComp.uniform (BitString (outputBits a.1 i * count a.1)))
      (fun seed bits => LinearHash.hash
        (blocksEquiv (m := outputBits a.1 i) (k := count a.1) seed)
        (ofList (count a.1) bits)) samples
    test a i (result.1, List.ofFn result.2.1, List.ofFn result.2.2)
  have hreduced_ppt : IsPPTOn (encPair (encPair (encPair encUnary encBits) encUnary)
      encLabeledSamples) encBool (fun ((a, i), samples) => reduced a i samples) :=
    isPPTOn_extractedWordTest
      (count := fun input : (ℕ × List Bool) × ℕ => count input.1.1)
      (outputBits := fun input : (ℕ × List Bool) × ℕ => outputBits input.1.1 input.2)
      (fun input : (ℕ × List Bool) × ℕ => test input.1 input.2) htest
      (hcount.comp hn) (houtput.comp (hn.prod (.snd _ encUnary)))
  have herror_neg : NegligibleOn I (fun n => (ExtractionSchedule.error n : ℝ)) :=
    NegligibleOn.of_negligible ExtractionSchedule.error_negligible
  intro degree
  let inverseGap := fun n => 2 * dyadicSize (count n) * (n + 1) ^ degree
  have hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' (hcount.trans .unary_dyadicSize)).unary_mul'
      (ComputableInPolyTime.unary_succ.trans (.unary_pow degree))
  have hgap_pos (n : ℕ) : 0 < inverseGap n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (dyadicSize_pos _)) (Nat.pow_pos (by lia))
  have hmasks := eventually_exists_indexed_mask_on hpair reduced hreduced_ppt hcandidates hcount
    hnumerator hdensity hinverseGap hgap_pos
  have hbound : PolynomiallyBounded
      (fun n => 2 * inverseGap n * dyadicSize (densityBound n)) :=
    ((PolynomiallyBounded.const 2).mul hinverseGap.polynomiallyBounded).mul
      (hdensity.trans .unary_dyadicSize).polynomiallyBounded
  have hmass := maskedSample_dyadic_mass_ge_eventually
    (fun n => pair.latentSample n) (fun _ => id) (fun _ => Prod.snd)
    realization.length (fun n => 2 * inverseGap n * dyadicSize (densityBound n)) hbound
    (by simpa only [pair.eval_latentSample] using realization.mass_ge)
  filter_upwards [hmasks, hmass, hchoose, hvalid, hbudget, herror_neg (degree + 1),
    eventually_ge_atTop 1] with n hmask hmass hindex hval hbud hsmall hn1 hnI
  have ⟨hnumPos, hnumLe, hnumRatio⟩ := hval hnI
  obtain ⟨mask, hdense, hpositive, hdistinguish⟩ :=
    hmask hnI (choose n) (hindex hnI) hnumPos hnumLe hnumRatio
  let seedComp := ProbComp.uniform (BitString (outputBits n (choose n) * count n))
  let hashFn := fun seed bits => LinearHash.hash
    (blocksEquiv (m := outputBits n (choose n)) (k := count n) seed)
    (ofList (count n) bits)
  have hclose := maskedSample_extract_dist_bind_le (pair.latentSample n)
    (fun value => pair.encode n value.1) Prod.snd mask (count n) (realization.length n + n + 2)
    (hmass mask (fun value _ => hpositive value)) seedComp hashFn
    (by simpa only [hashFn, seedComp, ProbComp.eval_uniform, ofList_ofFn] using
      LinearHash.isTwoUniversal_flat (count n) (outputBits n (choose n)))
    hdense (Nat.cast_nonneg (realization.sampleSlack inverseSlack n))
    (fun output => ProbComp.eval (test (n, advice n) (choose n)
      (output.1, List.ofFn output.2.1, List.ofFn output.2.2)))
  rw [← coe_nndist, ← Game.advantage_eq_nndist] at hclose
  have herr_le :
      2 * Real.exp (-2 * (realization.sampleSlack inverseSlack n : ℝ) ^ 2 /
        (count n * (realization.length n + n + 2 : ℕ) ^ 2)) +
      Real.sqrt (Fintype.card (BitString (outputBits n (choose n))) * (2 * (2 : ℝ) ^
        (-(count n * ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) -
          realization.sampleSlack inverseSlack n)))) / 2 ≤
      (ExtractionSchedule.error n : ℝ) := by
    simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using ExtractionSchedule.error_le n (realization.length n) (inverseSlack n)
        (outputBits n (choose n)) ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n))
        (hbud hnI)
  have hcompare := extractLabels_sequence_gap_of_extraction_le (pair.sample n)
    (maskedSample (pair.latentSample n) (fun value => pair.encode n value.1) Prod.snd mask)
    (count n) seedComp hashFn
    (fun output => test (n, advice n) (choose n)
      (output.1, List.ofFn output.2.1, List.ofFn output.2.2))
    _ (hclose.trans herr_le)
  have hprec : (dyadicSize (count n) : ℝ) / inverseGap n =
      1 / (2 * ((n + 1 : ℕ) : ℝ) ^ degree) := by
    have hdy : (dyadicSize (count n) : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos _).ne'
    simp only [inverseGap, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    field_simp [hdy]
  have herr_deg : (ExtractionSchedule.error n : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (degree + 1) :=
    hsmall hnI
  have herr_half : (ExtractionSchedule.error n : ℝ) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ degree) := by
    refine herr_deg.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have h2_le : (2 : ℕ) ≤ n + 1 := by omega
    have hnat : 2 * (n + 1) ^ degree ≤ (n + 1) ^ (degree + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h2_le
    exact_mod_cast hnat
  have hpublic : ProbComp.eval ((fun value => pair.encode n value.1) <$>
      pair.latentSample n) = ProbComp.eval (Prod.fst <$> pair.sample n) := by
    simp only [pmf_norm, pair.eval_latentSample, pair.eval_sample]
  have hLHS_eq :
      ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        let result ← extractWordLabels (count n) (outputBits n (choose n)) samples
        test (n, advice n) (choose n) result) =
      ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>=
        reduced (n, advice n) (choose n)) := by
    simp only [ProbComp.eval_bind, eval_extractWordLabels, PMF.bind_map, reduced,
      Function.comp_def]
  have hRHS_eq :
      ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n (choose n)) >>= test (n, advice n) (choose n)) =
      (extractLabelsIdeal (Output := BitString (outputBits n (choose n)))
        ((fun value => pair.encode n value.1) <$> pair.latentSample n)
        (count n) seedComp).bind
        (fun output => ProbComp.eval (test (n, advice n) (choose n)
          (output.1, List.ofFn output.2.1, List.ofFn output.2.2))) := by
    simp only [ProbComp.eval_bind, eval_extractWordLabelsIdeal, PMF.bind_map, Function.comp_def,
      extractLabelsIdeal, ProbComp.eval_replicate_congr hpublic (count n), seedComp]
  rw [hLHS_eq, hRHS_eq]
  have hdist' : (Game.advantage
      (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>=
        reduced (n, advice n) (choose n)))
      (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
        (fun value => pair.encode n value.1) Prod.snd mask) >>=
          reduced (n, advice n) (choose n))) : ℝ) <
      (dyadicSize (count n) : ℝ) / inverseGap n := hdistinguish
  change _ - (ExtractionSchedule.error n : ℝ) ≤ _ at hcompare
  linarith only [hcompare, hdist', hprec, herr_half,
    show 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ degree) + 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ degree) =
      1 / ((n + 1 : ℕ) : ℝ) ^ degree by ring]

private theorem extract_indexed_three_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap advice I)
    (saved : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates bound inverseSlack densityBound : ℕ → ℕ}
    {observationBits labelBits remainingBits numerator : ℕ → ℕ → ℕ}
    (efficient : ThreeSource.Efficient candidates bound inverseSlack densityBound
      observationBits labelBits remainingBits numerator)
    (hfits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hchoose : ∀ᶠ n in atTop, n ∈ I → choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, n ∈ I → 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        conditionalEntropy (pair.joint n) + gap n)
    (hfirst : ∀ᶠ n in atTop, n ∈ I → observationBits n (choose n) = 0 ∨
      observationBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          entropy ((pair.joint n).map Prod.fst))
    (hmiddle : ∀ᶠ n in atTop, n ∈ I →
      labelBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (hlast : ∀ᶠ n in atTop, n ∈ I → remainingBits n (choose n) = 0 ∨
      remainingBits n (choose n) +
        2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n)))
    (test : ℕ × List Bool → ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encPair (encPair (encPair encUnary encBits) encUnary) encBits)
      encBool (fun ((a, i), word) => test a i word)) :
    let count := saved.sampleCount inverseSlack
    NegligibleOn I (fun n => (Game.advantage
      (ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n (choose n))
        (labelBits n (choose n)) (remainingBits n (choose n)) (saved.sampleWithSeed n) >>=
          test (n, advice n) (choose n)))
      (ProbComp.eval (BitString.sampleList (ThreeSource.outputLength
        (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))) >>=
          test (n, advice n) (choose n))) : ℝ)) := by
  let count := saved.sampleCount inverseSlack
  have hcount := saved.isPolyTime_sampleCount efficient.slack_isPolyTime
  let cont (n : ℕ) (word : List Bool) := ProbComp.eval (test (n, advice n) (choose n) word)
  let middleTest (a : ℕ × List Bool) (i : ℕ)
      (middle : List (List Bool) × List Bool × List Bool) : ProbComp Bool := do
    let front ← ThreeSource.finish (bound a.1) (observationBits a.1 i) middle
    let suffix ← BitString.sampleList
      (remainingBits a.1 i * (count a.1 * saved.length a.1) + remainingBits a.1 i)
    test a i (front ++ suffix)
  let eAI := encPair (encPair encUnary encBits) encUnary
  let eMid := encPair (encList encBits) (encPair encBits encBits)
  let eIn := encPair eAI eMid
  have hni := (ComputableInPolyTime.fst eAI eMid).fst'.fst'.prod
    (ComputableInPolyTime.fst eAI eMid).snd'
  have hfinish := ThreeSource.isPPTOn_finish
    ((ComputableInPolyTime.fst eAI eMid).fst'.fst'.trans efficient.bound_isPolyTime)
    (hni.trans efficient.observation_isPolyTime) (.snd eAI eMid)
  have hrem := ((ComputableInPolyTime.fst eIn encBits).trans hni).trans
    efficient.remaining_isPolyTime
  have hcs := (ComputableInPolyTime.fst eIn encBits).fst'.fst'.fst'.trans
    (hcount.unary_mul' saved.length_isPolyTime)
  have hsuffix := ((hrem.unary_mul' hcs).unary_add' hrem).sampleList
  have hp1 := ComputableInPolyTime.fst (encPair eIn encBits) encBits
  have hadv := htest.preprocess
    (hp1.fst'.fst'.prod (ComputableInPolyTime.bitsAppend hp1.snd' (.snd _ encBits)))
  have hmidTest : IsPPTOn eIn encBool (fun ((a, i), middle) => middleTest a i middle) :=
    hfinish.bind_with (hsuffix.bind_with hadv)
  have hmid_neg := extract_indexed_labels_on_sharp hpair saved choose
    efficient.candidates_isPolyTime efficient.label_isPolyTime efficient.slack_isPolyTime
    efficient.numerator_isPolyTime efficient.density_isPolyTime hchoose hvalid hmiddle
    middleTest hmidTest
  have herr_neg : NegligibleOn I (fun n => (ExtractionSchedule.error n : ℝ)) :=
    NegligibleOn.of_negligible ExtractionSchedule.error_negligible
  have hthird_neg : NegligibleOn I (fun n => (Game.advantage
      (ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (saved.sampleWithSeed n) >>= test (n, advice n) (choose n)))
      (ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (pair.sample n) >>= test (n, advice n) (choose n))) : ℝ)) :=
    herr_neg.mono_of_le (by
      filter_upwards [hlast] with n hn hnI
      simpa only [ProbComp.eval_bind, cont] using replace_remaining_at saved bound inverseSlack
        (fun n => observationBits n (choose n)) (fun n => labelBits n (choose n))
        (fun n => remainingBits n (choose n)) n (hn hnI) (cont n))
  have hfirst_neg : NegligibleOn I (fun n => (Game.advantage
      (ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (Prod.fst <$> pair.sample n) >>= test (n, advice n) (choose n)))
      (ProbComp.eval (BitString.sampleList (ThreeSource.outputLength (count n) (saved.length n)
        (bound n) (observationBits n (choose n)) (labelBits n (choose n))
        (remainingBits n (choose n))) >>= test (n, advice n) (choose n))) : ℝ)) :=
    herr_neg.mono_of_le (by
      filter_upwards [hfirst] with n hn hnI
      simpa only [ProbComp.eval_bind, BitString.eval_sampleList, cont] using replace_observations_at
        saved bound inverseSlack (fun n => observationBits n (choose n))
        (fun n => labelBits n (choose n)) (fun n => remainingBits n (choose n))
        n (hfits n) (hn hnI) (cont n))
  have hmid_neg' : NegligibleOn I (fun n => (Game.advantage
      (ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (pair.sample n) >>= test (n, advice n) (choose n)))
      (ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (Prod.fst <$> pair.sample n) >>= test (n, advice n) (choose n))) : ℝ)) := by
    refine hmid_neg.mono_of_le (Eventually.of_forall fun n _ => ?_)
    have hideal : ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
          (labelBits n (choose n)) >>= middleTest (n, advice n) (choose n)) =
        ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
          (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
          (Prod.fst <$> pair.sample n) >>= test (n, advice n) (choose n)) := by
      simpa only [pmf_norm, middleTest, ThreeSource.withoutLabels] using
        congrArg (fun d : PMF (List Bool) => d.bind fun front => ProbComp.eval (do
          let suffix ← BitString.sampleList
            (remainingBits n (choose n) * (count n * saved.length n) + remainingBits n (choose n))
          test (n, advice n) (choose n) (front ++ suffix)))
          (ThreeSource.eval_ideal_labels (count n) (bound n) (observationBits n (choose n))
            (labelBits n (choose n)) (Prod.fst <$> pair.sample n))
    have hreal_eq : ProbComp.eval (do
          let samples ← OracleComp.replicate (count n) (pair.sample n)
          let result ← extractWordLabels (count n) (labelBits n (choose n)) samples
          middleTest (n, advice n) (choose n) result) =
        ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
          (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
          (pair.sample n) >>= test (n, advice n) (choose n)) := by
      simp only [pmf_norm, count, middleTest, ThreeSource.withoutSeeds]
    rw [hreal_eq, hideal]
  refine (hthird_neg.add (hmid_neg'.add hfirst_neg (fun _ => NNReal.coe_nonneg _)
    (fun _ => NNReal.coe_nonneg _)) (fun _ => NNReal.coe_nonneg _)
    (fun _ => add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))).mono_of_le
      (Eventually.of_forall fun n _ => ?_)
  exact_mod_cast (Game.advantage_triangle _ _ _).trans
    (add_le_add le_rfl (Game.advantage_triangle _ _ _))

/-! ### Section 5: EntropyGrid choice, combination, reindexing, and stretch on `I : Set ℕ` -/

private theorem exists_valid_choice_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap advice I)
    (saved : pair.SeedRealization) {densityBound : ℕ → ℕ}
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ, ∀ᶠ n in atTop, n ∈ I →
      EntropyGrid.Valid n (saved.length n) (densityBound n) (choose n)
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n) := by
  classical
  let validPred (n index : ℕ) : Prop :=
    EntropyGrid.Valid n (saved.length n) (densityBound n) index
      (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n)
  have hexists : ∀ᶠ n in atTop, n ∈ I → ∃ index, validPred n index := by
    filter_upwards [hgap, hpair.eventually_entropy_add_gap_le_one] with n hgap hone hnI
    apply EntropyGrid.exists_valid n (saved.length n) (densityBound n)
      (entropy_nonneg _) (conditionalEntropy_nonneg _) _ hgap (hone hnI)
    linarith [saved.entropy_chain_rule n, conditionalEntropy_nonneg (saved.jointWithSeed n)]
  refine ⟨fun n => Classical.epsilon (validPred n), ?_⟩
  filter_upwards [hexists] with n hn hnI
  exact Classical.epsilon_spec (hn hnI)

private theorem isPolyTime_prepareGenIO :
    ComputableInPolyTime
      (fun p : (ℕ × (List Bool × ℕ)) × List Bool => ((p.1.1, p.1.2.2), p.2))
      (encPair (encPair encUnary (encPair encBits encUnary)) encBits)
      (encPair (encPair encUnary encUnary) encBits) :=
  let h1 := ComputableInPolyTime.fst (encPair encUnary (encPair encBits encUnary)) encBits
  (h1.fst'.prod h1.snd'.snd').prod (ComputableInPolyTime.snd _ encBits)

private theorem isPolyTime_pairToCtx :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => ((p.1.1.1, (p.1.1.2, p.1.2)), p.2))
      (encPair (encPair (encPair encUnary encBits) encUnary) encBits)
      (encPair (encPair encUnary (encPair encBits encUnary)) encBits) :=
  let h1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnary) encBits
  (h1.fst'.fst'.prod (h1.fst'.snd'.prod h1.snd')).prod (ComputableInPolyTime.snd _ encBits)

private theorem paddedGenerate_indistinguishable_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap (fun _ => []) I)
    (saved : pair.SeedRealization) {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    {choose : ℕ → ℕ}
    (hvalid : ∀ᶠ n in atTop, n ∈ I →
      EntropyGrid.Valid n (saved.length n) (densityBound n) (choose n)
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n)) :
    ∀ test : (ℕ × (List Bool × ℕ)) × List Bool → ProbComp Bool,
      IsPPTOn (encPair (encPair encUnary (encPair encBits encUnary)) encBits) encBool test →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (common n)).map
          (EntropyGrid.paddedGenerate n (saved.length n) (observationBound n)
            (densityBound n) (common n) (choose n) (saved.evaluate n))).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word)))
        ((uniformList (common n + 1)).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word))) : ℝ)) := by
  obtain ⟨hobservation, hdensity, hcommon, hfits, hbound⟩ := bounds
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hi := ComputableInPolyTime.snd encUnary encUnary
  let eCtx := encPair encUnary (encPair encBits encUnary)
  have hsecure_raw : ∀ test : (ℕ × (List Bool × ℕ)) × List Bool → ProbComp Bool,
      IsPPTOn (encPair eCtx encBits) encBool test →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (EntropyGrid.seedLength n (saved.length n) (observationBound n)
          (densityBound n) (choose n))).map
            (EntropyGrid.generate n (saved.length n) (observationBound n)
              (densityBound n) (choose n) (saved.evaluate n))).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word)))
        ((uniformList (EntropyGrid.outputLength n (saved.length n) (observationBound n)
          (densityBound n) (choose n))).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word))) : ℝ)) := by
    intro test htest
    have h := extract_indexed_three_on hpair saved choose
      (inverseSlack := fun n => dyadicSize (densityBound n) - 1)
      (observationBits := fun n i => EntropyGrid.observationBits n (saved.length n)
        (densityBound n) i)
      (labelBits := fun n i => EntropyGrid.labelBits n (saved.length n) (densityBound n) i)
      (remainingBits := fun n i => EntropyGrid.remainingBits n (saved.length n)
        (densityBound n) i)
      (numerator := fun n i => EntropyGrid.numerator (densityBound n) i)
      ⟨EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity, hobservation,
        EntropyGrid.isPolyTime_observationBits hn (saved.length_isPolyTime.comp hn)
          (hdensity.comp hn) hi,
        EntropyGrid.isPolyTime_labelBits hn (saved.length_isPolyTime.comp hn)
          (hdensity.comp hn) hi,
        EntropyGrid.isPolyTime_remainingBits hn (saved.length_isPolyTime.comp hn)
          (hdensity.comp hn) hi,
        (ComputableInPolyTime.unary_dyadicSize.comp hdensity).unary_sub' (.const 1),
        EntropyGrid.isPolyTime_numerator (hdensity.comp hn) hi, hdensity⟩
      hfits (hvalid.mono fun _ h hnI => (h hnI).index_lt)
      (hvalid.mono fun n h hnI =>
        ⟨EntropyGrid.numerator_pos _ _, (h hnI).numerator_le, (h hnI).density_le⟩)
      (hvalid.mono fun _ h hnI => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using
          (h hnI).observation_budget)
      (Eventually.of_forall fun n _ => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using
          (EntropyGrid.label_budget ..).le)
      (hvalid.mono fun _ h hnI => by
        simpa only [EntropyGrid.scale, Nat.cast_mul, Nat.cast_ofNat] using
          (h hnI).remaining_budget)
      (fun a i word => test ((a.1, (a.2, i)), word))
      (htest.preprocess isPolyTime_pairToCtx)
    refine h.mono_of_le (Eventually.of_forall fun n _ => ?_)
    unfold EntropyGrid.seedLength EntropyGrid.outputLength EntropyGrid.generate
    simp_rw [ThreeSource.eval_generate_of_realization saved _ _ _ _ _ _ (hfits _)]
    simp only [ProbComp.eval_bind, BitString.eval_sampleList]
    exact le_rfl
  intro test htest
  have hp1 := ComputableInPolyTime.fst eCtx encBits
  have hn1 := hp1.fst'
  have hraw := hsecure_raw (fun p => GeneratorPadding.test
      (EntropyGrid.seedLength p.1.1 (saved.length p.1.1) (observationBound p.1.1)
        (densityBound p.1.1) p.1.2.2)
      (common p.1.1) (fun word => test (p.1, word)) p.2)
    (GeneratorPadding.isPPTOn_test
      (EntropyGrid.isPolyTime_seedLength hn1 (hn1.trans saved.length_isPolyTime)
        (hn1.trans hobservation) (hn1.trans hdensity) hp1.snd'.snd')
      (hn1.trans hcommon) (htest.preprocess ((hp1.comp (.fst _ _)).prod (.snd _ _)))
      (.snd _ encBits))
  refine hraw.mono_of_le ?_
  filter_upwards [hvalid] with n hv hnI
  exact_mod_cast (GeneratorPadding.advantage_eq
    (EntropyGrid.generate n (saved.length n) (observationBound n) (densityBound n)
      (choose n) (saved.evaluate n))
    (fun word => test ((n, ([], choose n)), word))
    (hbound n (choose n) (hv hnI).index_lt)
    (EntropyGrid.seedLength_lt_outputLength n (saved.length n) (observationBound n)
      (densityBound n) (choose n))).le

private theorem amplifiedGenerate_indistinguishable_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap (fun _ => []) I)
    (saved : pair.SeedRealization) {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    {choose : ℕ → ℕ}
    (hvalid : ∀ᶠ n in atTop, n ∈ I →
      EntropyGrid.Valid n (saved.length n) (densityBound n) (choose n)
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n)) :
    ∀ test : (ℕ × (List Bool × ℕ)) × List Bool → ProbComp Bool,
      IsPPTOn (encPair (encPair encUnary (encPair encBits encUnary)) encBits) encBool test →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (common n)).map
          (EntropyGrid.amplifiedGenerate n (saved.length n) (observationBound n)
            (densityBound n) (common n) (choose n) (saved.evaluate n))).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word)))
        ((uniformList (EntropyGrid.size (saved.length n) (densityBound n) * common n + 1)).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word))) : ℝ)) := by
  have hsecure_padded := paddedGenerate_indistinguishable_on hpair saved bounds hvalid
  obtain ⟨hobservation, hdensity, hcommon, _hfits, _hbound⟩ := bounds
  let eCtx := encPair encUnary (encPair encBits encUnary)
  have hgen : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × ℕ)) × List Bool =>
        EntropyGrid.paddedGenerate p.1.1 (saved.length p.1.1) (observationBound p.1.1)
          (densityBound p.1.1) (common p.1.1) p.1.2.2 (saved.evaluate p.1.1) p.2)
      (encPair eCtx encBits) encBits := by
    simpa only [Function.comp_def] using
      (EntropyGrid.isPolyTime_paddedGenerate saved hobservation hdensity hcommon).comp
        isPolyTime_prepareGenIO
  let ampCount n := EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 - common n
  have hampCount : ComputableInPolyTime ampCount encUnary encUnary :=
    (((EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity).unary_mul'
      hcommon).unary_add' (.const 1)).unary_sub' hcommon
  have hamp_len (n : ℕ) : common n + ampCount n =
      EntropyGrid.size (saved.length n) (densityBound n) * common n + 1 := by
    have := Nat.le_mul_of_pos_left (common n)
      (EntropyGrid.size_pos (saved.length n) (densityBound n))
    dsimp [ampCount]; omega
  intro test htest
  let eRed := encPair eCtx encBits
  have hprep : ComputableInPolyTime
      (fun p : ((ℕ × (List Bool × ℕ)) × List Bool) × List Bool => (p.1.1, p.2))
      (encPair eRed encBits) eRed :=
    (ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _)
  have hparam : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × ℕ)) × List Bool => p.1.1) eRed encUnary :=
    (ComputableInPolyTime.fst _ _).fst'
  have hgenRed : ComputableInPolyTime
      (fun p : ((ℕ × (List Bool × ℕ)) × List Bool) × List Bool =>
        EntropyGrid.paddedGenerate p.1.1.1 (saved.length p.1.1.1)
          (observationBound p.1.1.1) (densityBound p.1.1.1) (common p.1.1.1)
          p.1.1.2.2 (saved.evaluate p.1.1.1) p.2)
      (encPair eRed encBits) encBits := by
    simpa only [Function.comp_def] using hgen.comp hprep
  have hcommonRed : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × ℕ)) × List Bool => common p.1.1) eRed encUnary := by
    simpa only [Function.comp_def] using hcommon.comp hparam
  have hampRed : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × ℕ)) × List Bool => ampCount p.1.1) eRed encUnary := by
    simpa only [Function.comp_def] using hampCount.comp hparam
  have htestRed : IsPPTOn (encPair eRed encBits) encBool
      (fun p : ((ℕ × (List Bool × ℕ)) × List Bool) × List Bool => test (p.1.1, p.2)) := by
    simpa only [Function.comp_def] using htest.preprocess hprep
  have hpad := hsecure_padded (fun p => PRGStretch.test
      (EntropyGrid.paddedGenerate p.1.1 (saved.length p.1.1) (observationBound p.1.1)
        (densityBound p.1.1) (common p.1.1) p.1.2.2 (saved.evaluate p.1.1))
      (common p.1.1) (ampCount p.1.1) (fun w => test (p.1, w)) p.2)
    (PRGStretch.isPPT_test
      (generator := fun p : (ℕ × (List Bool × ℕ)) × List Bool =>
        EntropyGrid.paddedGenerate p.1.1 (saved.length p.1.1) (observationBound p.1.1)
          (densityBound p.1.1) (common p.1.1) p.1.2.2 (saved.evaluate p.1.1))
      (seedBits := fun p => common p.1.1) (count := fun p => ampCount p.1.1)
      (adversary := fun p w => test (p.1, w)) (challenge := Prod.snd)
      hgenRed hcommonRed hampRed htestRed (.snd _ _))
  have hmul := hpad.polynomiallyBounded_mul (fun _ => NNReal.coe_nonneg _)
    (PRGStretch.loss_polynomial hampCount)
  refine hmul.mono_of_le (Eventually.of_forall fun n _ => ?_)
  have heq := PRGStretch.test_advantage_eq
    (EntropyGrid.paddedGenerate n (saved.length n) (observationBound n) (densityBound n)
      (common n) (choose n) (saved.evaluate n))
    (common n) (ampCount n) (fun w => test ((n, ([], choose n)), w))
  rw [hamp_len n] at heq
  change _ ≤ ((2 ^ (Nat.log 2 (ampCount n) + 1) : ℕ) : ℝ) * _
  exact_mod_cast heq.le

private theorem xorCombine_on {generator : ℕ → ℕ → List Bool → List Bool}
    {count seedBits outputBits choose : ℕ → ℕ} {I : Set ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hseedBits : ComputableInPolyTime seedBits encUnary encUnary)
    (houtputBits : ComputableInPolyTime outputBits encUnary encUnary)
    (hgenerator : ComputableInPolyTime (fun input => generator input.1.1 input.1.2 input.2)
      (encPair (encPair encUnary encUnary) encBits) encBits)
    (hchoose : ∀ᶠ n in atTop, n ∈ I → choose n < count n)
    (hsecure : ∀ test : (ℕ × (List Bool × ℕ)) × List Bool → ProbComp Bool,
      IsPPTOn (encPair (encPair encUnary (encPair encBits encUnary)) encBits) encBool test →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (seedBits n)).map (generator n (choose n))).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word)))
        ((uniformList (outputBits n)).bind
          fun word => ProbComp.eval (test ((n, ([], choose n)), word))) : ℝ))) :
    ∀ adversary : ℕ → List Bool → ProbComp Bool, IsPPT encBool adversary →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (count n * seedBits n)).map
          (GeneratorXor.generate (count n) (seedBits n) (outputBits n) (generator n))).bind
          fun w => ProbComp.eval (adversary n w))
        ((uniformList (outputBits n)).bind
          fun w => ProbComp.eval (adversary n w)) : ℝ)) := by
  intro adversary hadv
  have h1 := ComputableInPolyTime.fst (encPair encUnary (encPair encBits encUnary)) encBits
  have hp1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary (encPair encBits encUnary)) encBits) encUnary) encBits
  have htest := hsecure (fun p => GeneratorXor.test (count p.1.1) (seedBits p.1.1)
      (outputBits p.1.1) (generator p.1.1) p.1.2.2 (fun w => adversary p.1.1 w) p.2)
    (GeneratorXor.isPPTOn_test (hcount.comp h1.fst') (hseedBits.comp h1.fst')
      (houtputBits.comp h1.fst') h1.snd'.snd'
      (hgenerator.comp (((h1.fst'.comp hp1.fst').prod hp1.snd').prod (.snd _ _)))
      (hadv.on.preprocess
        ((h1.fst'.comp (ComputableInPolyTime.fst _ encBits)).prod (.snd _ encBits)))
      (.snd _ _))
  refine htest.mono_of_le ?_
  filter_upwards [hchoose] with n hn hnI
  exact_mod_cast (GeneratorXor.advantage_eq (count n) (seedBits n) (outputBits n) (generator n)
    ⟨choose n, hn hnI⟩ (fun w => adversary n w)).le

private theorem combinedGenerate_indistinguishable_on {pair : SamplablePair} {gap : ℕ → ℝ}
    {I : Set ℕ} (hpair : HasGapWithAdviceOn pair gap (fun _ => []) I)
    (saved : pair.SeedRealization) {observationBound densityBound common : ℕ → ℕ}
    (bounds : EntropyGrid.PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∀ adversary : ℕ → List Bool → ProbComp Bool,
      IsPPT encBool adversary →
      NegligibleOn I (fun n => (Game.advantage
        (((uniformList (EntropyGrid.size (saved.length n) (densityBound n) * common n)).map
          (EntropyGrid.combinedGenerate n (saved.length n) (observationBound n)
            (densityBound n) (common n) (saved.evaluate n))).bind
          fun w => ProbComp.eval (adversary n w))
        ((uniformList (EntropyGrid.size (saved.length n) (densityBound n) * common n + 1)).bind
          fun w => ProbComp.eval (adversary n w)) : ℝ)) := by
  obtain ⟨choose, hvalid⟩ := exists_valid_choice_on hpair saved hgap
  have hsecure_amp := amplifiedGenerate_indistinguishable_on hpair saved bounds hvalid
  obtain ⟨hobservation, hdensity, hcommon, _hfits, _hbound⟩ := bounds
  have hsize := EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity
  exact xorCombine_on hsize hcommon ((hsize.unary_mul' hcommon).unary_add' (.const 1))
    (EntropyGrid.isPolyTime_amplifiedGenerate saved hobservation hdensity hcommon)
    (hvalid.mono fun _ h hnI => (h hnI).index_lt) hsecure_amp

/-- Every infinitely-often strong one-way function yields a 1-bit expanding infinitely-often
pseudorandom generator over an infinite set `I ⊆ ℕ`. -/
theorem IOOneWay.exists_ioprg_oneBit {f : List Bool → List Bool} (hf : IOOneWay f) :
    ∃ (g : List Bool → List Bool) (I : Set ℕ),
      I.Infinite ∧
      ComputableInPolyTime g encBits encBits ∧
      (∀ seed : List Bool, (g seed).length = seed.length + 1) ∧
      ∀ adversary : Distinguisher, IsPPT encBool adversary →
        NegligibleOn I (fun m => (Game.advantage
          (ProbComp.eval (prgRealGame g adversary m))
          (ProbComp.eval (prgIdealGame (fun s => s + 1) adversary m)) : ℝ)) := by
  obtain ⟨g₀, outLen, I₀, _houtLen, hlen₀, hg₀⟩ := hf.exists_fixedOutputLength
  obtain ⟨pair, hpair⟩ := exists_pseudoentropyPair_hasGapOn hg₀ hlen₀
  obtain ⟨saved⟩ := pair.exists_seedRealization
  obtain ⟨bound, hbound, hfits⟩ := pair.exists_observationBound
  let densityBound : ℕ → ℕ := fun n => 16 * (n + 7)
  have hdensity : ComputableInPolyTime densityBound encUnary encUnary := by
    dsimp [densityBound]; fun_prop
  obtain ⟨common, hcommon, _, hge_common, hsize⟩ := EntropyGrid.exists_common_seedLength
    (sourceBits := saved.length) (observationBound := bound) (densityBound := densityBound)
    saved.length_isPolyTime hbound hdensity
  let len₀ : ℕ → ℕ := fun n => EntropyGrid.size (saved.length n) (densityBound n) * common n
  have hlen₀_poly : ComputableInPolyTime len₀ encUnary encUnary :=
    (EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity).unary_mul' hcommon
  obtain ⟨C, D, hlen₀_bd⟩ := polynomiallyBounded_iff_le.mp hlen₀_poly.polynomiallyBounded
  let L : ℕ → ℕ := fun n => n + 1 + C * (n + 1) ^ D
  have hL_poly : ComputableInPolyTime L encUnary encUnary := by dsimp [L]; fun_prop
  have hL_strict : StrictMono L := fun a b hab => by
    have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : a + 1 ≤ b + 1) D)
    dsimp [L]; omega
  have hlen_le_L : ∀ n, len₀ n ≤ L n := fun n => (hlen₀_bd n).trans (by dsimp [L]; omega)
  let famGen (n : ℕ) (seed : List Bool) : List Bool :=
    GeneratorPadding.generate (len₀ n) (L n)
      (EntropyGrid.combinedGenerate n (saved.length n) (bound n) (densityBound n) (common n)
        (saved.evaluate n)) seed
  have hcomb_poly := EntropyGrid.isPolyTime_combinedGenerate saved hbound hdensity hcommon
  have hfam_poly : ComputableInPolyTime (fun p : ℕ × List Bool => famGen p.1 p.2)
      (encPair encUnary encBits) encBits := by
    have hfst := ComputableInPolyTime.fst encUnary encBits
    have hgenArg :=
      ((ComputableInPolyTime.fst (encPair encUnary encBits) encBits).fst'.prod
        (.snd _ encBits)).trans hcomb_poly
    exact GeneratorPadding.isPolyTime_generate (hlen₀_poly.comp hfst) (hL_poly.comp hfst)
      hgenArg (.snd encUnary encBits)
  have hfam_len : ∀ n seed, seed.length = L n → (famGen n seed).length = L n + 1 := by
    intro n seed hseed
    refine GeneratorPadding.length_generate (hlen_le_L n) (fun w hw => ?_) hseed
    rw [EntropyGrid.length_combinedGenerate]
    change len₀ n < len₀ n + 1
    exact Nat.lt_succ_self _
  let prg := GeneratorReindex.generate L famGen
  let I_out : Set ℕ := L '' I₀
  have hI_inf : I_out.Infinite := hg₀.infinite.image hL_strict.injective.injOn
  refine ⟨prg, I_out, hI_inf, GeneratorReindex.isPolyTime_generate hL_poly hfam_poly,
    GeneratorReindex.length_generate hfam_len, fun adversary hadv d => ?_⟩
  let testL : ℕ → List Bool → ProbComp Bool := fun n w =>
    GeneratorPadding.test (len₀ n) (L n)
      (GeneratorPadding.test (L n) (L n) (adversary (L n))) w
  have htestL : IsPPT encBool testL := by
    have h1 := ComputableInPolyTime.fst encUnary encBits
    let advL (p : ℕ × List Bool) (w : List Bool) : ProbComp Bool := adversary (L p.1) w
    have hadv_L : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool
        (fun x => advL x.1 x.2) :=
      hadv.on.preprocess
        ((hL_poly.comp (ComputableInPolyTime.fst _ _).fst').prod (.snd _ encBits))
    have hpad1 : IsPPTOn (encPair encUnary encBits) encBool
        (fun x => GeneratorPadding.test (L x.1) (L x.1) (adversary (L x.1)) x.2) :=
      GeneratorPadding.isPPTOn_test (hL_poly.comp h1) (hL_poly.comp h1) hadv_L
        (.snd encUnary encBits)
    have hpad1' : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool
        (fun x => GeneratorPadding.test (L x.1.1) (L x.1.1) (adversary (L x.1.1)) x.2) :=
      hpad1.preprocess (((ComputableInPolyTime.fst _ _).fst').prod (.snd _ encBits))
    exact IsPPTOn.isPPT (GeneratorPadding.isPPTOn_test (hlen₀_poly.comp h1) (hL_poly.comp h1)
      hpad1' (.snd encUnary encBits))
  have hcomb_sec := combinedGenerate_indistinguishable_on hpair saved
    ⟨hbound, hdensity, hcommon, hfits, hsize⟩
    (Eventually.of_forall EntropyGrid.four_steps_le_owf_gap) testL htestL
  have hL_deg := hcomb_sec ((D + 2) * d)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hL_deg
  refine eventually_atTop.mpr ⟨L (max N₀ (C + 2)), fun M hM hMI => ?_⟩
  rcases hMI with ⟨n, hnI, rfl⟩
  have hn_max : max N₀ (C + 2) ≤ n := by
    by_contra hlt
    exact (hL_strict (Nat.lt_of_not_ge hlt)).not_ge hM
  have hn_ge : N₀ ≤ n := (le_max_left _ _).trans hn_max
  have hn_C : C + 2 ≤ n + 1 := by omega
  have hM0 : L 0 ≤ L n := hL_strict.monotone (Nat.zero_le n)
  have hadv : Game.advantage (ProbComp.eval (prgRealGame prg adversary (L n)))
      (ProbComp.eval (prgIdealGame (fun s => s + 1) adversary (L n))) =
      Game.advantage
        (((uniformList (len₀ n)).map
          (EntropyGrid.combinedGenerate n (saved.length n) (bound n) (densityBound n)
            (common n) (saved.evaluate n))).bind fun w => ProbComp.eval (testL n w))
        ((uniformList (len₀ n + 1)).bind fun w => ProbComp.eval (testL n w)) := by
    refine Eq.trans ?_ (GeneratorPadding.advantage_eq (outputBits := len₀ n + 1)
      (EntropyGrid.combinedGenerate n (saved.length n) (bound n) (densityBound n) (common n)
        (saved.evaluate n))
      (GeneratorPadding.test (L n) (L n) (adversary (L n))) (hlen_le_L n) (Nat.lt_succ_self _))
    simp only [eval_prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
      PMF.monad_bind_eq_bind]
    rw [GeneratorReindex.generate_distribution L famGen hM0,
      GeneratorReindex.parameter_apply_of_strictMono hL_strict n]
    exact GeneratorPadding.advantage_eq (outputBits := L n + 1) (famGen n) (adversary (L n))
      le_rfl (Nat.lt_succ_self _)
  have hmain : (Game.advantage (ProbComp.eval (prgRealGame prg adversary (L n)))
      (ProbComp.eval (prgIdealGame (fun s => s + 1) adversary (L n))) : ℝ) ≤
      1 / ((n + 1 : ℕ) : ℝ) ^ ((D + 2) * d) := hadv ▸ hN₀ n hn_ge hnI
  refine hmain.trans (one_div_le_one_div_of_le (by positivity) ?_)
  have hL_bd : L n + 1 ≤ (C + 2) * (n + 1) ^ (D + 1) := by
    have := Nat.one_le_pow (D + 1) (n + 1) (by omega)
    have : n + 1 ≤ (n + 1) ^ (D + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : 1 ≤ D + 1)
    have := Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : D ≤ D + 1)
    dsimp [L]; nlinarith
  have hL_bd2 : L n + 1 ≤ (n + 1) ^ (D + 2) := by
    simpa only [pow_succ'] using hL_bd.trans (Nat.mul_le_mul_right _ hn_C)
  exact_mod_cast (by simpa only [pow_mul] using Nat.pow_le_pow_left hL_bd2 d :
    (L n + 1) ^ d ≤ (n + 1) ^ ((D + 2) * d))

/-- Every infinitely-often strong one-way function yields an infinitely-often pseudorandom
generator with arbitrary positive polynomial-time stretch `count` on the same infinite set `I`. -/
theorem IOOneWay.exists_ioprg_stretch {f : List Bool → List Bool} (hf : IOOneWay f)
    (count : ℕ → ℕ) (hcount : ComputableInPolyTime count encUnary encUnary)
    (_hpos : ∀ m, 0 < count m) :
    ∃ (G : List Bool → List Bool) (I : Set ℕ),
      I.Infinite ∧
      ComputableInPolyTime G encBits encBits ∧
      (∀ seed : List Bool, (G seed).length = seed.length + count seed.length) ∧
      ∀ adversary : Distinguisher, IsPPT encBool adversary →
        NegligibleOn I (fun m => (Game.advantage
          (ProbComp.eval (prgRealGame G adversary m))
          (ProbComp.eval (prgIdealGame (fun s => s + count s) adversary m)) : ℝ)) := by
  obtain ⟨g, I, hI, hg, hlen, hsec⟩ := hf.exists_ioprg_oneBit
  let G := PRGStretch.stretch g count
  refine ⟨G, I, hI, PRGStretch.polyTime_stretch hg hcount,
    fun _ => PRGStretch.length_iterate hlen _ _ _,
    fun adversary hadv => ?_⟩
  have h1 := ComputableInPolyTime.fst encUnary encBits
  have hred : IsPPT encBool (PRGStretch.reduction g count adversary) :=
    IsPPTOn.isPPT (PRGStretch.isPPT_test (hg.comp (.snd _ encBits)) h1 (hcount.comp h1)
      (hadv.on.preprocess ((h1.comp (.fst _ encBits)).prod (.snd _ encBits)))
        (.snd encUnary encBits))
  refine ((hsec _ hred).polynomiallyBounded_mul (fun _ => NNReal.coe_nonneg _)
    (PRGStretch.loss_polynomial hcount)).mono_of_le (Eventually.of_forall fun m _ => ?_)
  exact_mod_cast (PRGStretch.advantage_eq g count adversary m).le

end Papers.arxiv_2409_12744
