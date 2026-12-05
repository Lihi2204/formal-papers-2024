module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojie Hu, Qingqing Wu, Donghui Xu, Kui Xu,
   Jiangbo Si, Yunlong Cai, Naofal Al-Dhahir, "Movable Antennas-Assisted Secure Transmission
   Without Eavesdroppers' Instantaneous CSI", arXiv:2404.03395 (v1),
   https://arxiv.org/abs/2404.03395. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03395.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.NoncentralChi.Basic

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Statistical Distribution, Moment Matching, and Outage Probability Analysis

This module formalizes Section III-A and the outage expression of Section III-B from
`arXiv:2404.03395v1` (*Movable Antennas-Assisted Secure Transmission Without Eavesdroppers'
Instantaneous CSI*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03395.wiretapNoiseMeasure`: canonical product probability measure of the
  i.i.d. $\mathcal{CN}(0, \mathbf{I}_N)$ NLoS wiretap channels $\widetilde{\mathbf{h}}_i$, with
  coordinate independence `iIndepFun_wiretapNoise`.
- `Papers.arxiv_2404_03395.hasLaw_wiretapChannel_dotProduct_unit`,
  `Papers.arxiv_2404_03395.hasLaw_wiretapChannel_dotProduct`,
  `Papers.arxiv_2404_03395.hasLaw_norm_wiretapChannel_dotProduct`: exact 1D proper complex
  Gaussian law and Rician (noncentral chi of degree 2) modulus law of
  $\mathbf{h}_i(\mathbf{x})\mathbf{w}$ (Eqs. (12)–(13)).
- `Papers.arxiv_2404_03395.integral_wiretapPower_eq`,
  `Papers.arxiv_2404_03395.variance_wiretapPower_eq`,
  `Papers.arxiv_2404_03395.integral_sum_wiretapPower_eq`,
  `Papers.arxiv_2404_03395.variance_sum_wiretapPower_eq`: exact expectations and variances of
  individual and summed wiretap power gains (Eqs. (13), (17)).
- `Papers.arxiv_2404_03395.nakagamiMeasure_map_sq_wiretap`,
  `Papers.arxiv_2404_03395.integral_sq_nakagami_wiretap`,
  `Papers.arxiv_2404_03395.variance_sq_nakagami_wiretap`: Nakagami-to-Gamma squared-magnitude
  correspondence matching mean $\widetilde{Z}_i$ and variance $\widetilde{Z}_i^2/\widetilde{m}_i$
  (Eq. (14)).
- `Papers.arxiv_2404_03395.laguerreGammaRate`,
  `Papers.arxiv_2404_03395.laguerreGammaApproxMeasure`,
  `Papers.arxiv_2404_03395.integral_id_laguerreGammaApproxMeasure`,
  `Papers.arxiv_2404_03395.variance_id_laguerreGammaApproxMeasure`,
  `Papers.arxiv_2404_03395.cdf_laguerreGammaApproxMeasure_eq`,
  `Papers.arxiv_2404_03395.one_sub_cdf_laguerreGammaApproxMeasure_eq_approxOutageProb`:
  Laguerre-series Gamma approximation matching the exact sum moments, its closed-form CDF
  (Eq. (18)), and the secrecy outage probability formula (Eq. (19)).

## Source correspondence

- `sourcefile_two_column_revised_v1.tex` (`arXiv:2404.03395v1`):
  - Section III-A, Eqs. (12)–(18): Gaussian/Rician channel projections, Nakagami correspondence,
    Laguerre Gamma approximation, and CDF.
  - Section III-B, Eq. (19): closed-form approximate secrecy outage probability
    `approxOutageProb`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03395

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix NNReal

private theorem eavesTotalPower_eq {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (i : Fin M) :
    eavesTotalPower K beta lam theta w x i =
      beta i / (K i + 1) * (K i * beamGain (steeringVec lam (theta i) x) w + 1) := rfl

private theorem eavesEffectiveK_eq {N M : ℕ} (K : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    eavesEffectiveK K lam theta w x i = K i * beamGain (steeringVec lam (theta i) x) w := rfl

private theorem nakagamiShape_eq {N M : ℕ} (K : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    nakagamiShape K lam theta w x i =
      (eavesEffectiveK K lam theta w x i + 1) ^ 2 /
        (2 * eavesEffectiveK K lam theta w x i + 1) := rfl

private theorem gammaShape_eq {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaShape K beta lam theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) ^ 2 /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

private theorem gammaArg_eq {N M : ℕ} (Pa sigmaSq Rs beta0 theta0 lam : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    gammaArg Pa sigmaSq Rs beta0 theta0 lam K beta theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) *
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x := rfl

/-! ### Canonical wiretap noise space and independence -/

/-- Canonical product probability measure for the $M$ i.i.d. wiretap NLoS channel vectors
$\widetilde{\mathbf{h}}_i \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$, $i = 1, \dots, M$. -/
def wiretapNoiseMeasure (M N : ℕ) : Measure (Fin M → Fin N → ℂ) :=
  Measure.pi fun _ : Fin M ↦
    properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Unfolding lemma for `wiretapNoiseMeasure`. -/
theorem wiretapNoiseMeasure_def (M N : ℕ) :
    wiretapNoiseMeasure M N = Measure.pi fun _ : Fin M ↦
      properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

instance isProbabilityMeasure_wiretapNoiseMeasure (M N : ℕ) :
    IsProbabilityMeasure (wiretapNoiseMeasure M N) := by
  rw [wiretapNoiseMeasure_def]; infer_instance

/-- Marginal law of each eavesdropper's NLoS channel vector $\widetilde{\mathbf{h}}_i$. -/
theorem hasLaw_wiretapNoise_eval (M N : ℕ) (i : Fin M) :
    HasLaw (fun ω : Fin M → Fin N → ℂ ↦ ω i)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ))
      (wiretapNoiseMeasure M N) :=
  ⟨(measurable_pi_apply i).aemeasurable,
    by rw [wiretapNoiseMeasure_def]; exact (measurePreserving_eval _ i).map_eq⟩

/-- Mutual independence of the $M$ wiretap NLoS channel vectors $\widetilde{\mathbf{h}}_i$. -/
theorem iIndepFun_wiretapNoise (M N : ℕ) :
    iIndepFun (fun i (ω : Fin M → Fin N → ℂ) ↦ ω i) (wiretapNoiseMeasure M N) := by
  rw [wiretapNoiseMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Measurability of the Rician wiretap channel vector in its NLoS noise input. -/
theorem measurable_ricianChannel {N : ℕ} (K beta lam theta : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Measurable (fun hTilde : Fin N → ℂ ↦ ricianChannel K beta lam theta x hTilde) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  simp_rw [ricianChannel_apply]
  exact measurable_const.add (measurable_const.mul (measurable_pi_apply n))

/-- Measurability of the beamforming power gain in the channel vector. -/
theorem measurable_beamGain {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    Measurable (fun h : Fin N → ℂ ↦ beamGain h w) := by
  simp_rw [beamGain_def, dotProduct]; fun_prop

/-- Mutual independence of the $M$ instantaneous wiretap power gains
$|\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2$. -/
theorem iIndepFun_wiretapPower {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    iIndepFun (fun i (ω : Fin M → Fin N → ℂ) ↦
        beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
      (wiretapNoiseMeasure M N) :=
  (iIndepFun_wiretapNoise M N).comp
    (fun i hTilde ↦ beamGain (ricianChannel (K i) (beta i) lam (theta i) x hTilde) w)
    fun i ↦ (measurable_beamGain w).comp (measurable_ricianChannel (K i) (beta i) lam (theta i) x)

/-! ### Exact 1D Gaussian and Rician laws of $\mathbf{h}_i(\mathbf{x})\mathbf{w}$ -/

/-- Decomposition $\mathbf{h}_i(\mathbf{x})\mathbf{w} = \mathrm{X}_i + \mathrm{Y}_i$ into
deterministic LoS and random NLoS projections (Eq. (12)). -/
theorem ricianChannel_dotProduct_eq {N : ℕ} (K beta lam theta : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) (hTilde : Fin N → ℂ) :
    ricianChannel K beta lam theta x hTilde ⬝ᵥ (w : Fin N → ℂ) =
      (Real.sqrt (K * beta / (K + 1)) : ℂ) * (steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ)) +
        (Real.sqrt (beta / (K + 1)) : ℂ) * (hTilde ⬝ᵥ (w : Fin N → ℂ)) := by
  simp only [dotProduct, ricianChannel_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ ?_ <;> ring

private theorem unitMatrix_cov_eq {N : ℕ} (r : ℝ) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ = 1) :
    let L : Matrix Unit (Fin N) ℂ := Matrix.of fun _ n ↦ (r : ℂ) * w n
    L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  intro L
  ext u v; rcases u with ⟨⟩; rcases v with ⟨⟩
  simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hterm : ∀ n : Fin N, ((r : ℂ) * w n) * star ((r : ℂ) * w n) =
      ((r ^ 2 : ℝ) : ℂ) * ((‖w n‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    have hr2 : (r : ℂ) * (r : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← sq]
    have hwn : w n * (starRingEnd ℂ) (w n) = ((‖w n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (r : ℂ) * w n * ((starRingEnd ℂ) (w n) * (r : ℂ)) =
          ((r : ℂ) * (r : ℂ)) * (w n * (starRingEnd ℂ) (w n)) := by ring
      _ = ((r ^ 2 : ℝ) : ℂ) * ((‖w n‖ ^ 2 : ℝ) : ℂ) := by rw [hr2, hwn]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [← EuclideanSpace.norm_sq_eq (𝕜 := ℂ) w, hw, one_pow, Complex.ofReal_one, mul_one]

private theorem unitMatrix_cov_posSemidef {N : ℕ} (r : ℝ) {w : EuclideanSpace ℂ (Fin N)}
    (hw : ‖w‖ = 1) : (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef := by
  let L : Matrix Unit (Fin N) ℂ := Matrix.of fun _ n ↦ (r : ℂ) * w n
  rw [← unitMatrix_cov_eq r hw]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same L

private theorem hasLaw_affine_dotProduct_gaussian {N : ℕ} (r : ℝ) (c0 : ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) :
    HasLaw
      (fun (hTilde : Fin N → ℂ) (_ : Unit) ↦ c0 + (r : ℂ) * (hTilde ⬝ᵥ (w : Fin N → ℂ)))
      (properComplexGaussianMeasure (fun _ : Unit ↦ c0)
        (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  let L : Matrix Unit (Fin N) ℂ := Matrix.of fun _ n ↦ (r : ℂ) * w n
  let c : Unit → ℂ := fun _ ↦ c0
  have haff := (HasLaw.id (μ := properComplexGaussianMeasure (0 : Fin N → ℂ)
    (1 : Matrix (Fin N) (Fin N) ℂ))).affine_properComplexGaussianMeasure
    (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)) L c
  have hfun : (fun hTilde : Fin N → ℂ ↦ L *ᵥ id hTilde + c) =
      fun hTilde (_ : Unit) ↦ c0 + (r : ℂ) * (hTilde ⬝ᵥ (w : Fin N → ℂ)) := by
    ext hTilde u; rcases u with ⟨⟩
    rw [Pi.add_apply, Matrix.mulVec, add_comm]
    simp only [dotProduct, L, c, Matrix.of_apply, id_eq]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hmean : L *ᵥ (0 : Fin N → ℂ) + c = c := by rw [Matrix.mulVec_zero, zero_add]
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := unitMatrix_cov_eq r hw
  simpa only [hfun, hmean, hcov] using haff

private theorem hasLaw_ricianChannel_dotProduct_gaussian {N : ℕ} {K beta : ℝ}
    (hK : 0 ≤ K) (hb : 0 ≤ beta) (lam theta : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun (hTilde : Fin N → ℂ) (_ : Unit) ↦
        ricianChannel K beta lam theta x hTilde ⬝ᵥ (w : Fin N → ℂ))
      (properComplexGaussianMeasure (fun _ : Unit ↦ (Real.sqrt (K * beta / (K + 1)) : ℂ) *
          (steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ)))
        (((beta / (K + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have h := hasLaw_affine_dotProduct_gaussian (Real.sqrt (beta / (K + 1)))
    ((Real.sqrt (K * beta / (K + 1)) : ℂ) * (steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ))) w hw
  have hsq : Real.sqrt (beta / (K + 1)) ^ 2 = beta / (K + 1) :=
    Real.sq_sqrt (div_nonneg hb (by linarith))
  have hfun : (fun (hTilde : Fin N → ℂ) (_ : Unit) ↦
      (Real.sqrt (K * beta / (K + 1)) : ℂ) * (steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ)) +
        (Real.sqrt (beta / (K + 1)) : ℂ) * (hTilde ⬝ᵥ (w : Fin N → ℂ))) =
      fun hTilde _ ↦ ricianChannel K beta lam theta x hTilde ⬝ᵥ (w : Fin N → ℂ) := by
    ext hTilde _; exact (ricianChannel_dotProduct_eq K beta lam theta x w hTilde).symm
  simpa only [hfun, hsq] using h

private theorem hasLaw_norm_ricianChannel_dotProduct_gaussian {N : ℕ} {K beta : ℝ}
    (hK : 0 ≤ K) (hb : 0 < beta) (lam theta : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun hTilde : Fin N → ℂ ↦
        ‖ricianChannel K beta lam theta x hTilde ⬝ᵥ (w : Fin N → ℂ)‖)
      (noncentralChiMeasure 2
        (Real.sqrt (2 * (K * beamGain (steeringVec lam theta x) w))).toNNReal
        (Real.sqrt (beta / (2 * (K + 1)))))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hZ := hasLaw_ricianChannel_dotProduct_gaussian hK hb.le lam theta w hw x
  have hC : (((beta / (K + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef := by
    rw [← Real.sq_sqrt (div_nonneg hb.le (by linarith : 0 ≤ K + 1))]
    exact unitMatrix_cov_posSemidef _ hw
  have hKp : 0 < K + 1 := by linarith
  have hre : ((((beta / (K + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) () ()).re / 2 =
      beta / (2 * (K + 1)) := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    field_simp [hKp.ne']
  have hvar : 0 < ((((beta / (K + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) () ()).re := by
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re]
    exact div_pos hb hKp
  have hrice := hZ.norm_eval_properComplexGaussianMeasure hC () hvar
  rw [show Real.sqrt (((((beta / (K + 1) : ℝ) : ℂ) •
      (1 : Matrix Unit Unit ℂ)) () ()).re / 2) = Real.sqrt (beta / (2 * (K + 1)))
    from by rw [hre]] at hrice
  have hdelta :
      ‖(Real.sqrt (K * beta / (K + 1)) : ℂ) *
          (steeringVec lam theta x ⬝ᵥ (w : Fin N → ℂ))‖₊ /
        (Real.sqrt (beta / (2 * (K + 1)))).toNNReal =
        (Real.sqrt (2 * (K * beamGain (steeringVec lam theta x) w))).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have hden : 0 < Real.sqrt (beta / (2 * (K + 1))) :=
      Real.sqrt_pos.2 (div_pos hb (by linarith))
    symm
    rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by norm_num) (mul_nonneg hK (beamGain_nonneg _ _)))
      (div_nonneg (norm_nonneg _) hden.le), div_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (mul_nonneg hK hb.le) hKp.le),
      Real.sq_sqrt (div_nonneg hb.le (by linarith)), ← beamGain_def]
    field_simp [hb.ne', hKp.ne']
  rwa [hdelta] at hrice

private theorem hasLaw_beamGain_ricianChannel_gaussian {N : ℕ} {K beta : ℝ}
    (hK : 0 ≤ K) (hb : 0 < beta) (lam theta : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun hTilde : Fin N → ℂ ↦ beamGain (ricianChannel K beta lam theta x hTilde) w)
      ((noncentralChiSquaredMeasure 2
        (2 * (K * beamGain (steeringVec lam theta x) w)).toNNReal).map
        (fun u : ℝ ↦ (beta / (2 * (K + 1))) * u))
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hs : 0 < Real.sqrt (beta / (2 * (K + 1))) :=
    Real.sqrt_pos.2 (div_pos hb (by linarith))
  have hsq := (hasLaw_map (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2).aemeasurable).fun_comp
    (hasLaw_norm_ricianChannel_dotProduct_gaussian hK hb lam theta w hw x)
  have hmap :
      (noncentralChiMeasure 2
          (Real.sqrt (2 * (K * beamGain (steeringVec lam theta x) w))).toNNReal
          (Real.sqrt (beta / (2 * (K + 1))))).map (fun r : ℝ ↦ r ^ 2) =
        (noncentralChiSquaredMeasure 2
          (2 * (K * beamGain (steeringVec lam theta x) w)).toNNReal).map
          (fun u : ℝ ↦ (beta / (2 * (K + 1))) * u) := by
    rw [noncentralChiMeasure_map_sq hs, Real.sq_sqrt (div_nonneg hb.le (by linarith))]
    congr 2; apply NNReal.eq
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg hK (beamGain_nonneg _ _))),
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (mul_nonneg hK (beamGain_nonneg _ _)))]
  simp_rw [← beamGain_def] at hsq
  simpa only [hmap] using hsq

/-- Expectation of the NLoS component power:
$\mathbb{E}[|\mathrm{Y}_i|^2] = \frac{\beta_i}{K_i + 1}$ (step $(a)$ in Eq. (13)). -/
theorem integral_nlosPower_eq {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) :
    ∫ ω : Fin M → Fin N → ℂ,
        ‖(Real.sqrt (beta i / (K i + 1)) : ℂ) * (ω i ⬝ᵥ (w : Fin N → ℂ))‖ ^ 2
        ∂wiretapNoiseMeasure M N = beta i / (K i + 1) := by
  have hlaw :=
    (hasLaw_affine_dotProduct_gaussian (Real.sqrt (beta i / (K i + 1))) 0 w hw).fun_comp
      (hasLaw_wiretapNoise_eval M N i)
  have hC := unitMatrix_cov_posSemidef (Real.sqrt (beta i / (K i + 1))) hw
  have hint := hlaw.integral_comp (f := fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)
    (by fun_prop : Continuous (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)).aestronglyMeasurable
  have hmom := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
  simp only [Pi.zero_apply, sub_zero, zero_add, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Complex.ofReal_re,
    Real.sq_sqrt (div_nonneg hb (by linarith : 0 ≤ K i + 1))] at hmom hint
  change _ = ∫ z : Unit → ℂ, ‖z ()‖ ^ 2 ∂properComplexGaussianMeasure (0 : Unit → ℂ)
    (((beta i / (K i + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) at hint
  simpa only [Function.comp_def, hmom] using hint

/-- Eq. (13) decomposition $\widetilde{Z}_i = |\mathrm{X}_i|^2 + \mathbb{E}[|\mathrm{Y}_i|^2]$. -/
theorem eavesTotalPower_eq_los_add_nlos {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ‖(Real.sqrt (K i * beta i / (K i + 1)) : ℂ) *
        (steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ))‖ ^ 2 +
      ∫ ω : Fin M → Fin N → ℂ,
        ‖(Real.sqrt (beta i / (K i + 1)) : ℂ) * (ω i ⬝ᵥ (w : Fin N → ℂ))‖ ^ 2
        ∂wiretapNoiseMeasure M N = eavesTotalPower K beta lam theta w x i := by
  rw [integral_nlosPower_eq hK hb w hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg hK hb) (by linarith)),
    ← beamGain_def, eavesTotalPower_eq]
  ring

/-- Eq. (13) Rician K-factor ratio $\widetilde{K}_i = |\mathrm{X}_i|^2 /
\mathbb{E}[|\mathrm{Y}_i|^2]$ for $\beta_i > 0$. -/
theorem eavesEffectiveK_eq_los_div_nlos {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ‖(Real.sqrt (K i * beta i / (K i + 1)) : ℂ) *
        (steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ))‖ ^ 2 /
      (∫ ω : Fin M → Fin N → ℂ,
        ‖(Real.sqrt (beta i / (K i + 1)) : ℂ) * (ω i ⬝ᵥ (w : Fin N → ℂ))‖ ^ 2
        ∂wiretapNoiseMeasure M N) = eavesEffectiveK K lam theta w x i := by
  have hKp : 0 < K i + 1 := by linarith
  rw [integral_nlosPower_eq hK hb.le w hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg hK hb.le) hKp.le),
    ← beamGain_def, eavesEffectiveK_eq]
  field_simp [hb.ne', hKp.ne']

/-- Exact 1D proper complex Gaussian law (on `Unit → ℂ`) of the wiretap channel inner product
$\mathbf{h}_i(\mathbf{x})\mathbf{w}$ under `wiretapNoiseMeasure`. -/
theorem hasLaw_wiretapChannel_dotProduct_unit {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun (ω : Fin M → Fin N → ℂ) (_ : Unit) ↦
        ricianChannel (K i) (beta i) lam (theta i) x (ω i) ⬝ᵥ (w : Fin N → ℂ))
      (properComplexGaussianMeasure (fun _ : Unit ↦
          (Real.sqrt (K i * beta i / (K i + 1)) : ℂ) *
            (steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ)))
        (((beta i / (K i + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)))
      (wiretapNoiseMeasure M N) :=
  (hasLaw_ricianChannel_dotProduct_gaussian hK hb lam (theta i) w hw x).fun_comp
    (hasLaw_wiretapNoise_eval M N i)

/-- Exact scalar complex law of $\mathbf{h}_i(\mathbf{x})\mathbf{w}$ under
`wiretapNoiseMeasure`. -/
theorem hasLaw_wiretapChannel_dotProduct {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun ω : Fin M → Fin N → ℂ ↦
        ricianChannel (K i) (beta i) lam (theta i) x (ω i) ⬝ᵥ (w : Fin N → ℂ))
      ((properComplexGaussianMeasure (fun _ : Unit ↦
          (Real.sqrt (K i * beta i / (K i + 1)) : ℂ) *
            (steeringVec lam (theta i) x ⬝ᵥ (w : Fin N → ℂ)))
        (((beta i / (K i + 1) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ))).map
        (fun z : Unit → ℂ ↦ z ()))
      (wiretapNoiseMeasure M N) :=
  (hasLaw_map (measurable_pi_apply ()).aemeasurable).fun_comp
    (hasLaw_wiretapChannel_dotProduct_unit hK hb lam theta w hw x)

/-- Exact Rice (noncentral chi of degree 2) modulus law of
$|\mathbf{h}_i(\mathbf{x})\mathbf{w}|$ for $\beta_i > 0$ (Eqs. (12)–(13)). -/
theorem hasLaw_norm_wiretapChannel_dotProduct {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun ω : Fin M → Fin N → ℂ ↦
        ‖ricianChannel (K i) (beta i) lam (theta i) x (ω i) ⬝ᵥ (w : Fin N → ℂ)‖)
      (noncentralChiMeasure 2 (Real.sqrt (2 * eavesEffectiveK K lam theta w x i)).toNNReal
        (Real.sqrt (beta i / (2 * (K i + 1)))))
      (wiretapNoiseMeasure M N) := by
  rw [eavesEffectiveK_eq]
  exact (hasLaw_norm_ricianChannel_dotProduct_gaussian hK hb lam (theta i) w hw x).fun_comp
    (hasLaw_wiretapNoise_eval M N i)

/-! ### Exact moments of wiretap power gains (Eqs. (13), (17)) -/

/-- Exact scaled noncentral chi-squared law of $|\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2$
for $\beta_i > 0$. -/
theorem hasLaw_wiretapPower_of_pos {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw
      (fun ω : Fin M → Fin N → ℂ ↦
        beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
      ((noncentralChiSquaredMeasure 2 (2 * eavesEffectiveK K lam theta w x i).toNNReal).map
        (fun u : ℝ ↦ (beta i / (2 * (K i + 1))) * u))
      (wiretapNoiseMeasure M N) := by
  rw [eavesEffectiveK_eq]
  exact (hasLaw_beamGain_ricianChannel_gaussian hK hb lam (theta i) w hw x).fun_comp
    (hasLaw_wiretapNoise_eval M N i)

private theorem beamGain_ricianChannel_beta_zero {N : ℕ} (K lam theta : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) (hTilde : Fin N → ℂ) :
    beamGain (ricianChannel K 0 lam theta x hTilde) w = 0 := by
  have hzero : ricianChannel K 0 lam theta x hTilde = 0 := by ext n; simp [ricianChannel_apply]
  rw [beamGain_def, hzero, zero_dotProduct, norm_zero, sq, mul_zero]

private theorem memLp_beamGain_ricianChannel_gaussian {N : ℕ} {K beta : ℝ}
    (hK : 0 ≤ K) (hb : 0 ≤ beta) (lam theta : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    MemLp (fun hTilde : Fin N → ℂ ↦ beamGain (ricianChannel K beta lam theta x hTilde) w) 2
      (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · simp_rw [beamGain_ricianChannel_beta_zero]; exact memLp_const (0 : ℝ)
  · have hlaw := hasLaw_beamGain_ricianChannel_gaussian hK hbpos lam theta w hw x
    have hLp_id : MemLp id 2 (noncentralChiSquaredMeasure 2
        (2 * (K * beamGain (steeringVec lam theta x) w)).toNNReal) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
        (integrable_pow_noncentralChiSquaredMeasure 2 _ 2)
    exact hlaw.memLp ((memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
      (hLp_id.const_mul (beta / (2 * (K + 1)))))

private theorem variance_beamGain_ricianChannel_gaussian {N : ℕ} {K beta : ℝ}
    (hK : 0 ≤ K) (hb : 0 ≤ beta) (lam theta : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    variance (fun hTilde : Fin N → ℂ ↦ beamGain (ricianChannel K beta lam theta x hTilde) w)
        (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (beta / (K + 1)) ^ 2 * (2 * K * beamGain (steeringVec lam theta x) w + 1) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · simp_rw [beamGain_ricianChannel_beta_zero]
    rw [show (fun _ : Fin N → ℂ ↦ (0 : ℝ)) = 0 from rfl, variance_zero]; ring
  · have hlaw := hasLaw_beamGain_ricianChannel_gaussian hK hbpos lam theta w hw x
    have hKp : 0 < K + 1 := by linarith
    have hl : 0 ≤ 2 * (K * beamGain (steeringVec lam theta x) w) :=
      mul_nonneg (by norm_num) (mul_nonneg hK (beamGain_nonneg _ _))
    rw [hlaw.variance_eq, variance_map aemeasurable_id (by fun_prop), Function.id_comp,
      variance_const_mul (beta / (2 * (K + 1))) (fun u : ℝ ↦ u) _,
      show (fun u : ℝ ↦ u) = id from rfl,
      variance_id_noncentralChiSquaredMeasure (by norm_num) _, Real.coe_toNNReal _ hl]
    field_simp [hKp.ne']; ring

/-- Square-integrability (`MemLp ... 2`) of each instantaneous wiretap power gain under
`wiretapNoiseMeasure`. -/
theorem memLp_wiretapPower {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    MemLp (fun ω : Fin M → Fin N → ℂ ↦
        beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
      2 (wiretapNoiseMeasure M N) :=
  (memLp_beamGain_ricianChannel_gaussian hK hb lam (theta i) w hw x).comp_measurePreserving
    (by rw [wiretapNoiseMeasure_def]; exact measurePreserving_eval _ i)

/-- Integrability of each instantaneous wiretap power gain under `wiretapNoiseMeasure`. -/
theorem integrable_wiretapPower {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun ω : Fin M → Fin N → ℂ ↦
        beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
      (wiretapNoiseMeasure M N) :=
  (memLp_wiretapPower hK hb lam theta w hw x).integrable one_le_two

/-- Exact expectation of an individual wiretap power gain (Eq. (13)):
$\mathbb{E}[|\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2] = \widetilde{Z}_i$. -/
theorem integral_wiretapPower_eq {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ ω : Fin M → Fin N → ℂ,
        beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w
        ∂wiretapNoiseMeasure M N = eavesTotalPower K beta lam theta w x i := by
  rcases hb.eq_or_lt with h0 | hbpos
  · simp_rw [← h0, beamGain_ricianChannel_beta_zero]; rw [eavesTotalPower_eq, ← h0]; simp
  · have hlaw := hasLaw_wiretapPower_of_pos hK hbpos lam theta w hw x
    have hl : 0 ≤ 2 * eavesEffectiveK K lam theta w x i :=
      mul_nonneg (by norm_num) (mul_nonneg hK (beamGain_nonneg _ _))
    let f : ℝ → ℝ := fun u ↦ (beta i / (2 * (K i + 1))) * u
    have hm : AEMeasurable f (noncentralChiSquaredMeasure 2
        (2 * eavesEffectiveK K lam theta w x i).toNNReal) :=
      (by fun_prop : Measurable f).aemeasurable
    rw [hlaw.integral_eq,
      show (∫ y : ℝ, y ∂(noncentralChiSquaredMeasure 2
        (2 * eavesEffectiveK K lam theta w x i).toNNReal).map f) =
        ∫ y : ℝ, id y ∂(noncentralChiSquaredMeasure 2
          (2 * eavesEffectiveK K lam theta w x i).toNNReal).map f from rfl,
      integral_map hm aestronglyMeasurable_id]
    dsimp only [id_eq, f]
    rw [integral_const_mul, integral_id_noncentralChiSquaredMeasure (by norm_num) _,
      Real.coe_toNNReal _ hl, eavesEffectiveK_eq, eavesTotalPower_eq]
    have hKp : 0 < K i + 1 := by linarith
    field_simp [hKp.ne']; ring

/-- Exact variance of an individual wiretap power gain in expanded form:
$\mathbb{V}[|\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2] = \left(\frac{\beta_i}{K_i+1}\right)^2
(2 K_i |\overline{\mathbf{h}}_i(\mathbf{x})\mathbf{w}|^2 + 1)$. -/
theorem variance_wiretapPower_eq_expanded {N M : ℕ} {K beta : Fin M → ℝ} {i : Fin M}
    (hK : 0 ≤ K i) (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    variance (fun ω : Fin M → Fin N → ℂ ↦
          beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
        (wiretapNoiseMeasure M N) =
      (beta i / (K i + 1)) ^ 2 *
        (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) := by
  have heval := hasLaw_wiretapNoise_eval M N i
  have hmeas : Measurable (fun hTilde : Fin N → ℂ ↦
      beamGain (ricianChannel (K i) (beta i) lam (theta i) x hTilde) w) :=
    (measurable_beamGain w).comp (measurable_ricianChannel (K i) (beta i) lam (theta i) x)
  rw [← variance_beamGain_ricianChannel_gaussian hK hb lam (theta i) w hw x, ← heval.map_eq,
    variance_map hmeas.aemeasurable heval.aemeasurable]
  rfl

/-- Exact variance of an individual wiretap power gain:
$\mathbb{V}[|\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2] = \widetilde{Z}_i^2 / \widetilde{m}_i$. -/
theorem variance_wiretapPower_eq {N M : ℕ} {K : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i)
    {beta : Fin M → ℝ} {i : Fin M} (hb : 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    variance (fun ω : Fin M → Fin N → ℂ ↦
          beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
        (wiretapNoiseMeasure M N) =
      eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i := by
  rw [variance_wiretapPower_eq_expanded (hK i) hb lam theta w hw x,
    eavesTotalPower_sq_div_nakagamiShape hK]

/-- Exact expectation of the summed wiretap power gain (Eq. (17)):
$\mathbb{E}\left[\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2\right] =
\sum_{i=1}^M \widetilde{Z}_i$. -/
theorem integral_sum_wiretapPower_eq {N M : ℕ} {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ ω : Fin M → Fin N → ℂ,
        ∑ i : Fin M, beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w
        ∂wiretapNoiseMeasure M N =
      ∑ i : Fin M, eavesTotalPower K beta lam theta w x i := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_wiretapPower (hK i) (hb i) lam theta w hw x]
  exact Finset.sum_congr rfl fun i _ ↦ integral_wiretapPower_eq (hK i) (hb i) lam theta w hw x

/-- Exact variance of the summed wiretap power gain (Eq. (17)):
$\mathbb{V}\left[\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2\right] =
\sum_{i=1}^M \frac{\widetilde{Z}_i^2}{\widetilde{m}_i}$. -/
theorem variance_sum_wiretapPower_eq {N M : ℕ} {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 ≤ beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin N)) :
    variance (fun ω : Fin M → Fin N → ℂ ↦
          ∑ i : Fin M, beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)
        (wiretapNoiseMeasure M N) =
      ∑ i : Fin M,
        eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i := by
  let X : Fin M → (Fin N → ℂ) → ℝ := fun i hTilde ↦
    beamGain (ricianChannel (K i) (beta i) lam (theta i) x hTilde) w
  have hfun : (fun ω : Fin M → Fin N → ℂ ↦ ∑ i : Fin M, X i (ω i)) =
      ∑ i : Fin M, fun ω : Fin M → Fin N → ℂ ↦ X i (ω i) := by ext ω; simp
  rw [show (fun ω : Fin M → Fin N → ℂ ↦
      ∑ i : Fin M, beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w) =
      ∑ i : Fin M, fun ω : Fin M → Fin N → ℂ ↦ X i (ω i) from hfun,
    wiretapNoiseMeasure_def,
    variance_sum_pi (fun i ↦ memLp_beamGain_ricianChannel_gaussian (hK i) (hb i) lam (theta i)
      w hw x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_beamGain_ricianChannel_gaussian (hK i) (hb i) lam (theta i) w hw x]
  exact (eavesTotalPower_sq_div_nakagamiShape hK beta lam theta w x i).symm

/-! ### Nakagami-to-Gamma squared-magnitude correspondence (Eq. (14)) -/

/-- Lower bound $\widetilde{m}_i \ge 1$ on the Nakagami shape parameter when $K_i \ge 0$. -/
theorem one_le_nakagamiShape {N M : ℕ} {K : Fin M → ℝ} (i : Fin M) (hK : 0 ≤ K i)
    (lam : ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    1 ≤ nakagamiShape K lam theta w x i := by
  rw [nakagamiShape_eq]
  have hKe : 0 ≤ eavesEffectiveK K lam theta w x i := mul_nonneg hK (beamGain_nonneg _ _)
  rw [one_le_div (by linarith)]
  nlinarith [sq_nonneg (eavesEffectiveK K lam theta w x i)]

/-- Positivity of the Nakagami shape parameter $\widetilde{m}_i > 0$ when $K_i \ge 0$. -/
theorem nakagamiShape_pos {N M : ℕ} {K : Fin M → ℝ} (i : Fin M) (hK : 0 ≤ K i)
    (lam : ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < nakagamiShape K lam theta w x i :=
  lt_of_lt_of_le zero_lt_one (one_le_nakagamiShape i hK lam theta w x)

/-- Strict positivity of $\widetilde{Z}_i > 0$ when $K_i \ge 0$ and $\beta_i > 0$. -/
theorem eavesTotalPower_pos {N M : ℕ} {K beta : Fin M → ℝ} (i : Fin M)
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < eavesTotalPower K beta lam theta w x i := by
  rw [eavesTotalPower_eq]
  exact mul_pos (div_pos hb (by linarith))
    (by linarith [mul_nonneg hK (beamGain_nonneg (steeringVec lam (theta i) x) w)])

/-- Nakagami-to-Gamma squaring law (Eq. (14)): squaring a $\mathrm{Nakagami}(\widetilde{m}_i,
\widetilde{Z}_i)$ variable yields $\mathrm{Gamma}(\widetilde{m}_i,
\widetilde{m}_i / \widetilde{Z}_i)$. -/
theorem nakagamiMeasure_map_sq_wiretap {N M : ℕ} {K beta : Fin M → ℝ} (i : Fin M)
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    (nakagamiMeasure (nakagamiShape K lam theta w x i)
        (eavesTotalPower K beta lam theta w x i)).map (fun r : ℝ ↦ r ^ 2) =
      gammaMeasure (nakagamiShape K lam theta w x i)
        (nakagamiShape K lam theta w x i / eavesTotalPower K beta lam theta w x i) :=
  nakagamiMeasure_map_sq
    (nakagamiShape_pos i hK lam theta w x) (eavesTotalPower_pos i hK hb lam theta w x)

/-- Mean of the squared Nakagami variable equals $\widetilde{Z}_i$. -/
theorem integral_sq_nakagami_wiretap {N M : ℕ} {K beta : Fin M → ℝ} (i : Fin M)
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ r : ℝ, r ^ 2 ∂nakagamiMeasure (nakagamiShape K lam theta w x i)
        (eavesTotalPower K beta lam theta w x i) =
      eavesTotalPower K beta lam theta w x i :=
  integral_sq_nakagamiMeasure
    (nakagamiShape_pos i hK lam theta w x) (eavesTotalPower_pos i hK hb lam theta w x)

/-- Mean of the matched Gamma law $\mathrm{Gamma}(\widetilde{m}_i,
\widetilde{m}_i / \widetilde{Z}_i)$ equals $\widetilde{Z}_i$. -/
theorem integral_id_gamma_wiretap {N M : ℕ} {K beta : Fin M → ℝ} (i : Fin M)
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y : ℝ, y ∂gammaMeasure (nakagamiShape K lam theta w x i)
        (nakagamiShape K lam theta w x i / eavesTotalPower K beta lam theta w x i) =
      eavesTotalPower K beta lam theta w x i := by
  have hm := nakagamiShape_pos i hK lam theta w x
  have hZ := eavesTotalPower_pos i hK hb lam theta w x
  rw [integral_id_gammaMeasure hm (div_pos hm hZ)]
  field_simp [hm.ne', hZ.ne']

/-- Variance of the squared Nakagami variable equals $\widetilde{Z}_i^2 / \widetilde{m}_i$. -/
theorem variance_sq_nakagami_wiretap {N M : ℕ} {K beta : Fin M → ℝ} (i : Fin M)
    (hK : 0 ≤ K i) (hb : 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    variance (fun r : ℝ ↦ r ^ 2)
        (nakagamiMeasure (nakagamiShape K lam theta w x i)
          (eavesTotalPower K beta lam theta w x i)) =
      eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i := by
  have hm := nakagamiShape_pos i hK lam theta w x
  have hZ := eavesTotalPower_pos i hK hb lam theta w x
  have hmap : variance (fun r : ℝ ↦ r ^ 2)
      (nakagamiMeasure (nakagamiShape K lam theta w x i)
        (eavesTotalPower K beta lam theta w x i)) =
      variance id ((nakagamiMeasure (nakagamiShape K lam theta w x i)
        (eavesTotalPower K beta lam theta w x i)).map (fun r : ℝ ↦ r ^ 2)) := by
    rw [variance_map aemeasurable_id (by fun_prop), Function.id_comp]
  rw [hmap, nakagamiMeasure_map_sq_wiretap i hK hb lam theta w x,
    variance_id_gammaMeasure hm (div_pos hm hZ)]
  field_simp [hm.ne', hZ.ne']

/-! ### Laguerre Gamma approximation and secrecy outage probability (Eqs. (15)–(19)) -/

/-- Gamma rate parameter $1/\vartheta = (\sum_i \widetilde{Z}_i) /
(\sum_i \widetilde{Z}_i^2 / \widetilde{m}_i)$ for the Laguerre-series Gamma approximation
(Eqs. (16)–(18)). -/
def laguerreGammaRate {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
    (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1))

/-- Definitional unfolding of `laguerreGammaRate`. -/
theorem laguerreGammaRate_def {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    laguerreGammaRate K beta lam theta w x =
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
        (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) := rfl

/-- Positivity of `laguerreGammaRate` for $M \ge 1$, $K_i \ge 0$, and $\beta_i > 0$. -/
theorem laguerreGammaRate_pos {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    0 < laguerreGammaRate K beta lam theta w x := by
  rw [laguerreGammaRate_def]
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine div_pos
    (Finset.sum_pos (fun i _ ↦ eavesTotalPower_pos i (hK i) (hb i) lam theta w x)
      Finset.univ_nonempty)
    (gammaDenom_pos hM hK hb lam theta w x)

/-- Laguerre-series Gamma approximating measure for the total wiretap gain
$\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2$ (Eqs. (15)–(18)). -/
def laguerreGammaApproxMeasure {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : Measure ℝ :=
  gammaMeasure (gammaShape K beta lam theta w x) (laguerreGammaRate K beta lam theta w x)

/-- Definitional unfolding of `laguerreGammaApproxMeasure`. -/
theorem laguerreGammaApproxMeasure_def {N M : ℕ} (K beta : Fin M → ℝ) (lam : ℝ)
    (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    laguerreGammaApproxMeasure K beta lam theta w x =
      gammaMeasure (gammaShape K beta lam theta w x)
        (laguerreGammaRate K beta lam theta w x) := rfl

/-- `laguerreGammaApproxMeasure` is a probability measure for $M \ge 1$, $K_i \ge 0$, and
$\beta_i > 0$. -/
theorem isProbabilityMeasure_laguerreGammaApproxMeasure {N M : ℕ} (hM : 0 < M)
    {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (lam : ℝ) (theta : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    IsProbabilityMeasure (laguerreGammaApproxMeasure K beta lam theta w x) := by
  rw [laguerreGammaApproxMeasure_def]
  exact isProbabilityMeasure_gammaMeasure
    (gammaShape_pos hM hK hb lam theta w x) (laguerreGammaRate_pos hM hK hb lam theta w x)

/-- First-moment matching (Eqs. (16)–(17)): the mean of `laguerreGammaApproxMeasure` equals
$\sum_{i=1}^M \widetilde{Z}_i$. -/
theorem integral_id_laguerreGammaApproxMeasure {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y : ℝ, y ∂laguerreGammaApproxMeasure K beta lam theta w x =
      ∑ i : Fin M, eavesTotalPower K beta lam theta w x i := by
  have ha := gammaShape_pos hM hK hb lam theta w x
  have hr := laguerreGammaRate_pos hM hK hb lam theta w x
  have hden := (gammaDenom_pos hM hK hb lam theta w x).ne'
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsum : ∑ i : Fin M, eavesTotalPower K beta lam theta w x i ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ eavesTotalPower_pos i (hK i) (hb i) lam theta w x)
      Finset.univ_nonempty).ne'
  rw [laguerreGammaApproxMeasure_def, integral_id_gammaMeasure ha hr,
    gammaShape_eq, laguerreGammaRate_def]
  generalize ∑ i : Fin M, eavesTotalPower K beta lam theta w x i = S at hsum ⊢
  generalize ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
    (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) = D at hden ⊢
  field_simp [hden, hsum]

/-- Second-moment (variance) matching (Eqs. (16)–(17)): the variance of
`laguerreGammaApproxMeasure` equals $\sum_{i=1}^M \widetilde{Z}_i^2 / \widetilde{m}_i$. -/
theorem variance_id_laguerreGammaApproxMeasure {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    variance id (laguerreGammaApproxMeasure K beta lam theta w x) =
      ∑ i : Fin M,
        eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i := by
  have ha := gammaShape_pos hM hK hb lam theta w x
  have hr := laguerreGammaRate_pos hM hK hb lam theta w x
  have hden := (gammaDenom_pos hM hK hb lam theta w x).ne'
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsum : ∑ i : Fin M, eavesTotalPower K beta lam theta w x i ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ eavesTotalPower_pos i (hK i) (hb i) lam theta w x)
      Finset.univ_nonempty).ne'
  rw [laguerreGammaApproxMeasure_def, variance_id_gammaMeasure ha hr,
    gammaShape_eq, laguerreGammaRate_def]
  have hval :
      (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) ^ 2 /
          (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
            (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1)) /
          ((∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
            (∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
              (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1))) ^ 2 =
        ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
          (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) := by
    generalize ∑ i : Fin M, eavesTotalPower K beta lam theta w x i = S at hsum ⊢
    generalize ∑ i : Fin M, (beta i / (K i + 1)) ^ 2 *
      (2 * K i * beamGain (steeringVec lam (theta i) x) w + 1) = D at hden ⊢
    field_simp [hden, hsum]
  rw [hval]
  exact Finset.sum_congr rfl fun i _ ↦
    (eavesTotalPower_sq_div_nakagamiShape hK beta lam theta w x i).symm

/-- Closed-form CDF of the Laguerre Gamma approximation (Eq. (18)). -/
theorem cdf_laguerreGammaApproxMeasure_eq {N M : ℕ} (hM : 0 < M) {K beta : Fin M → ℝ}
    (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i) (lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) :
    cdf (laguerreGammaApproxMeasure K beta lam theta w x) y =
      TauCeti.regularizedGamma (gammaShape K beta lam theta w x)
        (y * (∑ i : Fin M, eavesTotalPower K beta lam theta w x i) /
          (∑ i : Fin M,
            eavesTotalPower K beta lam theta w x i ^ 2 / nakagamiShape K lam theta w x i)) := by
  rw [laguerreGammaApproxMeasure_def,
    cdf_gammaMeasure_eq (gammaShape_pos hM hK hb lam theta w x)
      (laguerreGammaRate_pos hM hK hb lam theta w x) y,
    laguerreGammaRate_def]
  simp_rw [← eavesTotalPower_sq_div_nakagamiShape hK]
  congr 1; ring

/-- Approximate secrecy outage probability formula (Eq. (19)):
$1 - F_{\mathrm{Gamma}}(\theta_{\mathrm{th}}) = \mathrm{P}_{\mathrm{out}}(\mathbf{w},
\mathbf{x}) = 1 - \gamma(f_1(\mathbf{w},\mathbf{x}), f_2(\mathbf{w},\mathbf{x}))$. -/
theorem one_sub_cdf_laguerreGammaApproxMeasure_eq_approxOutageProb {N M : ℕ} (hM : 0 < M)
    {K beta : Fin M → ℝ} (hK : ∀ i, 0 ≤ K i) (hb : ∀ i, 0 < beta i)
    (Pa sigmaSq Rs beta0 theta0 lam : ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    1 - cdf (laguerreGammaApproxMeasure K beta lam theta w x)
        (outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x) =
      approxOutageProb Pa sigmaSq Rs beta0 theta0 lam K beta theta w x := by
  rw [cdf_laguerreGammaApproxMeasure_eq hM hK hb lam theta w x, approxOutageProb_def, gammaArg_eq]
  simp_rw [eavesTotalPower_sq_div_nakagamiShape hK]
  congr 2; ring

/-- Exact secrecy outage probability equality under `wiretapNoiseMeasure` connecting Eq. (9) to
the threshold event on $\sum_{i=1}^M |\mathbf{h}_i(\mathbf{x})\mathbf{w}|^2$. -/
theorem wiretapOutageEvent_eq_sum_beamGain_ge {N M : ℕ} {Pa sigmaSq Rs : ℝ}
    (hPa : 0 < Pa) (hsig : 0 < sigmaSq) (hRs : 0 ≤ Rs) (beta0 lam theta0 : ℝ)
    (K beta : Fin M → ℝ) (theta : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    (wiretapNoiseMeasure M N).real {ω : Fin M → Fin N → ℂ |
        secrecyRate (channelCapacity (mainSNR Pa sigmaSq beta0 lam theta0 w x))
          (channelCapacity (wiretapSNR Pa sigmaSq
            (fun i ↦ ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w)) ≤ Rs} =
      (wiretapNoiseMeasure M N).real {ω : Fin M → Fin N → ℂ |
        outageThreshold Pa sigmaSq Rs beta0 lam theta0 w x ≤
          ∑ i : Fin M, beamGain (ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w} := by
  congr 1; ext ω
  exact secrecyRate_le_iff_sum_wiretapGain_ge hPa hsig hRs beta0 lam theta0
    (fun i ↦ ricianChannel (K i) (beta i) lam (theta i) x (ω i)) w x

end Papers.arxiv_2404_03395

end

end
