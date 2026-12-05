module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hibatallah Alwazani, Anas Chaaban,
   "Disruptive RIS for Enhancing Key Generation and Secret Transmission in Low-Entropy
   Environments", arXiv:2409.15303 (v1), https://arxiv.org/abs/2409.15303. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.ProperComplexGaussian
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2409_15303.ChannelModel

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Secret Key Rate Lower Bounds and Secrecy Leakage

This module formalizes the theoretical secret key rate (SKR) lower bounds and secrecy leakage
analysis for the reconfigurable intelligent surface (RIS) wireless system studied in H. Alwazani
and A. Chaaban (`arXiv:2409.15303v1`), Sections III.C and III.D. All results are proved under
standard Lean axioms.

## Main declarations

* `noiselessChannelCov`, `noiselessChannelCov_posSemidef`, `noiselessChannelCov_posDef`, `covAB`,
  `covAB_det`, `covAB_posDef`, `covABE`, `covABE_det`, `covABE_posDef`, `estimateJointCov`,
  `estimateJointCov_posDef`, `law_noisyChannelEstimates`, `map_pair01_estimateJointCov`,
  `map_pair02_estimateJointCov`, `map_pair12_estimateJointCov`: joint proper complex Gaussian
  covariances of the noiseless and least-squares estimated aggregate channels, positive
  semidefiniteness/definiteness, generative pushforward law, and pair marginals.
* `skrLowerBoundPerEstimateRV`, `skrLowerBoundRV`, `complexCondDiffEntropy`,
  `complexCondDiffEntropy_scalarPairLaw`, `skrLowerBoundPerEstimateRV_eq_condDiffEntropy`,
  `skrLowerBound_eq_det`, `skrLowerBoundClosedForm`, `theorem1_skrLowerBound`,
  `theorem1_skrLowerBound_frobenius`: Maurer secret key rate lower bound, conditional differential
  entropy representation, determinant ratio identity, and closed-form Gaussian SKR lower bound.
* `corollary1_skrLowerBound_uncorrelated`, `corollary2_skrLowerBound_noRIS`,
  `corollary2_condDiffEntropy_noRIS`, `skrLowerBound_le_uncorrelated`,
  `skrLowerBound_uncorrelated_mono_risFactor`: uncorrelated (`ρ = 0`) and no-RIS (`β_ar = 0`)
  specializations and monotonicity properties.
* `corollary3_secrecyLeakage`, `corollary3_secrecyLeakage_diffEntropy`,
  `remark1_secrecyLeakage_zero_of_uncorrelated`, `corollary4_tendsto_secrecyLeakage_atTop`,
  `corollary5_noiseless_directLeakage`, `corollary5_noisy_directLeakage`,
  `erratum3b_corollary5_noisy_lt_noiseless`: secrecy leakage formulas, zero leakage at `ρ = 0`,
  infinite-pilot-length limit, and noiseless vs. noisy direct-channel leakage.
* `covE1`, `covE2`, `covE2_schur_identity`, `erratum3a_corollary6_haeOnly_counterexample`,
  `dedicatedCEAggregateCov`, `corollary6_dedicatedCE_aggregate_strict_leakage`,
  `corollary6_dedicatedCE_strict_leakage`, `corollary6_dedicatedCE_strict_leakage_bits`: dedicated
  channel-estimation covariances, Sylvester–Schur identity, `h_ae`-only counterexample, and strict
  secrecy-leakage inequality under `(h_ae, h_ar, h_re)`.

## Source correspondence

Mapping to `main.tex` (`arXiv:2409.15303v1`):

* Section III.C (`main.tex:405–575`): Maurer SKR lower bound `\eqref{SKR_lb}`
  (`skrLowerBoundPerEstimateRV`, `skrLowerBoundRV`, `complexCondDiffEntropy`,
  `skrLowerBoundPerEstimateRV_eq_condDiffEntropy`), estimate covariances `\eqref{Covab}`,
  `\eqref{Covabe}` (`noiselessChannelCov`, `covAB`, `covABE`, `estimateJointCov`,
  `law_noisyChannelEstimates`), determinant identity `\eqref{rklbcorr}` (`skrLowerBound_eq_det`),
  Theorem 1 `\label{theorrkmlb}` `\eqref{rkmlb}` (`theorem1_skrLowerBound`,
  `theorem1_skrLowerBound_frobenius`), Corollary 1 `\label{corrlskr}` `\eqref{rkmlbuncor}`
  (`corollary1_skrLowerBound_uncorrelated`), Corollary 2 `\label{rkmlbNoRIS}`
  (`corollary2_skrLowerBound_noRIS`, `corollary2_condDiffEntropy_noRIS`), and monotonicity
  (`skrLowerBound_le_uncorrelated`, `skrLowerBound_uncorrelated_mono_risFactor`).
* Section III.D (`main.tex:576–704`): Corollary 3 `\label{corrSecrecy}` `\eqref{Secrecy}`
  (`corollary3_secrecyLeakage`, `corollary3_secrecyLeakage_diffEntropy`), Remark 1
  (`remark1_secrecyLeakage_zero_of_uncorrelated`), Corollary 4
  (`corollary4_tendsto_secrecyLeakage_atTop`), Corollary 5 (`corollary5_noiseless_directLeakage`,
  `corollary5_noisy_directLeakage`), and Corollary 6 `\label{SecrecyCE}` `\eqref{SecrecyCE}`
  (`covE1`, `covE2`, `dedicatedCEAggregateCov`, `corollary6_dedicatedCE_aggregate_strict_leakage`,
  `corollary6_dedicatedCE_strict_leakage`, `corollary6_dedicatedCE_strict_leakage_bits`).

## Formalization Notes

3. **Dedicated channel-estimation intermediate step and noisy direct-channel secrecy leakage
   (`main.tex:633, 663, 687–702`, Corollaries 5 and 6)**:
   (a) In Corollary 6 (`main.tex:663, 687–690`), reducing
   `h(Ḡ_ab | Ḡ_ae) > h(Ḡ_ab | h_ae, h_ar, h_re, Ḡ_ae)` to the `h_ae`-only inequality
   `h(Ḡ_ab | Ḡ_ae) > h(Ḡ_ab | h_ae, Ḡ_ae)` via `β_rb = 0` fails whenever
   `ρ √(β_ab β_ae) ρ̃_ae = ρ_ab^ae β_ae` (`covE2_schur_identity`), witnessed at
   `β_ab = β_ae = β_ar = β_re = risFactor = σ̄² = 1, β_rb = 4, ρ = 1 / 2`
   (`erratum3a_corollary6_haeOnly_counterexample`). Retaining `G_ae = h_ae + h_arᴴ Φ h_re` gives
   residual `ρ_ab^ae σ̄² ≠ 0`, proving `\eqref{SecrecyCE}` for `ρ_ab^ae ≠ 0` and `σ̄² > 0`
   (`corollary6_dedicatedCE_strict_leakage`).
   (b) In Corollary 5 (`main.tex:633`), factoring `(1 - ρ²)` out of
   `(β_ab + σ̄²)(β_ae + σ̄²) - ρ² β_ab β_ae` holds only at `σ̄² = 0`
   (`corollary5_noiseless_directLeakage`); for `σ̄² > 0`, `0 < |ρ| < 1`, and `β_ab, β_ae > 0`,
   noisy direct-channel leakage (`corollary5_noisy_directLeakage`) is strictly below
   `-log₂(1 - ρ²)` (`erratum3b_corollary5_noisy_lt_noiseless`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_15303

/-! ### 1. Joint Proper Complex Gaussian Estimation Model and Covariance Matrices -/

section EstimationCovariances

private theorem isHermitian_fin2_ofReal (a b c : ℝ) :
    (Matrix.of ![![(a : ℂ), (c : ℂ)], ![(c : ℂ), (b : ℂ)]]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private theorem quadForm_fin2_ofReal (a b c : ℝ) (z : Fin 2 → ℂ) :
    star z ⬝ᵥ (Matrix.of ![![(a : ℂ), (c : ℂ)], ![(c : ℂ), (b : ℂ)]]) *ᵥ z =
      (((a * (z 0).re ^ 2 + 2 * c * (z 0).re * (z 1).re + b * (z 1).re ^ 2) +
        (a * (z 0).im ^ 2 + 2 * c * (z 0).im * (z 1).im + b * (z 1).im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, sq] <;>
    ring

private theorem posSemidef_fin2_ofReal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdet : c ^ 2 ≤ a * b) :
    (Matrix.of ![![(a : ℂ), (c : ℂ)], ![(c : ℂ), (b : ℂ)]]).PosSemidef := by
  have hq : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * c * u * v + b * v ^ 2 := fun u v ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [show c = 0 by nlinarith [sq_nonneg c]]; nlinarith [sq_nonneg v]
    · exact nonneg_of_mul_nonneg_right (by nlinarith [sq_nonneg (a * u + c * v), sq_nonneg v])
        ha_pos
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fin2_ofReal a b c, fun z ↦ ?_⟩
  rw [quadForm_fin2_ofReal, Complex.zero_le_real]; exact add_nonneg (hq _ _) (hq _ _)

private theorem posDef_fin2_ofReal {a b c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * b) :
    (Matrix.of ![![(a : ℂ), (c : ℂ)], ![(c : ℂ), (b : ℂ)]]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fin2_ofReal a b c, fun z hz ↦ ?_⟩
  rw [quadForm_fin2_ofReal, Complex.pos_iff]; refine ⟨?_, (Complex.ofReal_im _).symm⟩
  rw [Complex.ofReal_re]; refine pos_of_mul_pos_right ?_ ha.le
  rw [show a * ((a * (z 0).re ^ 2 + 2 * c * (z 0).re * (z 1).re + b * (z 1).re ^ 2) +
      (a * (z 0).im ^ 2 + 2 * c * (z 0).im * (z 1).im + b * (z 1).im ^ 2)) =
      (a * (z 0).re + c * (z 1).re) ^ 2 + (a * (z 0).im + c * (z 1).im) ^ 2 +
      (a * b - c ^ 2) * ((z 1).re ^ 2 + (z 1).im ^ 2) by ring]
  have h1 := sq_nonneg (a * (z 0).re + c * (z 1).re)
  have h2 := sq_nonneg (a * (z 0).im + c * (z 1).im)
  by_cases hz1 : z 1 = 0
  · have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (funext fun i ↦ by fin_cases i <;> [exact h0; exact hz1])
    have hns : 0 < (z 0).re ^ 2 + (z 0).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hz0
    rw [hz1, Complex.zero_re, Complex.zero_im]; nlinarith [sq_pos_of_pos ha]
  · have hns1 : 0 < (z 1).re ^ 2 + (z 1).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hz1
    nlinarith

/-- Covariance matrix of the noiseless aggregate channel pair `(G_ab, G_ae)`. -/
noncomputable def noiselessChannelCov (ρ βab βae βar βrb βre risFactor : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(rhoAB βab βar βrb risFactor : ℂ), (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ), (rhoAE βae βar βre risFactor : ℂ)]]

/-- Definitional unfolding of `noiselessChannelCov`. -/
theorem noiselessChannelCov_def (ρ βab βae βar βrb βre risFactor : ℝ) :
    noiselessChannelCov ρ βab βae βar βrb βre risFactor =
      Matrix.of ![![(rhoAB βab βar βrb risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAE βae βar βre risFactor : ℂ)]] := by rfl

/-- Entrywise evaluation of `noiselessChannelCov`. -/
@[simp, grind =]
theorem noiselessChannelCov_apply (ρ βab βae βar βrb βre risFactor : ℝ) (i j : Fin 2) :
    noiselessChannelCov ρ βab βae βar βrb βre risFactor i j =
      ![![(rhoAB βab βar βrb risFactor : ℂ), (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAE βae βar βre risFactor : ℂ)]] i j := by rfl

/-- Determinant of `noiselessChannelCov`. -/
theorem noiselessChannelCov_det (ρ βab βae βar βrb βre risFactor : ℝ) :
    (noiselessChannelCov ρ βab βae βar βrb βre risFactor).det =
      ((rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor -
        (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [noiselessChannelCov_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast; ring

private theorem rhoABAE_sq_le_mul_of_abs_le_one {ρ βab βae βar βrb βre risFactor : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) :
    (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 ≤
      rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor := by
  have ha := rhoAB_nonneg hβab hβar hβrb hris; have hb := rhoAE_nonneg hβae hβar hβre hris
  have hρ2 : ρ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  have hle : (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 ≤
      ρ ^ 2 * (rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor) := by
    simpa [mul_assoc] using rhoABAE_sq_le ρ hβab hβae hβar hβrb hβre hris
  exact hle.trans (by simpa using mul_le_mul_of_nonneg_right hρ2 (mul_nonneg ha hb))

/-- Positive semidefiniteness of `noiselessChannelCov` for `|ρ| ≤ 1` and nonnegative gains. -/
theorem noiselessChannelCov_posSemidef {ρ βab βae βar βrb βre risFactor : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) :
    (noiselessChannelCov ρ βab βae βar βrb βre risFactor).PosSemidef :=
  posSemidef_fin2_ofReal (rhoAB_nonneg hβab hβar hβrb hris) (rhoAE_nonneg hβae hβar hβre hris)
    (rhoABAE_sq_le_mul_of_abs_le_one hρ hβab hβae hβar hβrb hβre hris)

/-- Positive definiteness of `noiselessChannelCov` when `rhoABAE ^ 2 < rhoAB * rhoAE`. -/
theorem noiselessChannelCov_posDef {ρ βab βae βar βrb βre risFactor : ℝ}
    (ha : 0 < rhoAB βab βar βrb risFactor)
    (hdet : (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 <
      rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor) :
    (noiselessChannelCov ρ βab βae βar βrb βre risFactor).PosDef :=
  posDef_fin2_ofReal ha hdet

/-- Covariance matrix of the noisy Alice–Bob reciprocal channel estimate pair `(Ḡ_ab, Ḡ_ba)`. -/
def covAB (βab βar βrb risFactor σBarSq : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ), (rhoAB βab βar βrb risFactor : ℂ)],
    ![(rhoAB βab βar βrb risFactor : ℂ), (rhoABTilde βab βar βrb risFactor σBarSq : ℂ)]]

/-- Definitional unfolding of `covAB`. -/
theorem covAB_def (βab βar βrb risFactor σBarSq : ℝ) :
    covAB βab βar βrb risFactor σBarSq =
      Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoAB βab βar βrb risFactor : ℂ)],
        ![(rhoAB βab βar βrb risFactor : ℂ),
          (rhoABTilde βab βar βrb risFactor σBarSq : ℂ)]] := by rfl

/-- Entrywise evaluation of `covAB`. -/
@[simp, grind =]
theorem covAB_apply (βab βar βrb risFactor σBarSq : ℝ) (i j : Fin 2) :
    covAB βab βar βrb risFactor σBarSq i j =
      ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ), (rhoAB βab βar βrb risFactor : ℂ)],
        ![(rhoAB βab βar βrb risFactor : ℂ),
          (rhoABTilde βab βar βrb risFactor σBarSq : ℂ)]] i j := by rfl

/-- Determinant of `covAB`. -/
theorem covAB_det (βab βar βrb risFactor σBarSq : ℝ) :
    (covAB βab βar βrb risFactor σBarSq).det =
      ((σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [covAB_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rhoABTilde_def]
  push_cast; ring

/-- Positive definiteness of `covAB` for `0 ≤ rhoAB` and `0 < σBarSq`. -/
theorem covAB_posDef {βab βar βrb risFactor σBarSq : ℝ}
    (hrho : 0 ≤ rhoAB βab βar βrb risFactor) (hσ : 0 < σBarSq) :
    (covAB βab βar βrb risFactor σBarSq).PosDef :=
  posDef_fin2_ofReal (by rw [rhoABTilde_def]; linarith) (by rw [rhoABTilde_def]; nlinarith)

/-- Covariance matrix of the noisy Alice–Bob and Alice–Eve channel estimate pair `(Ḡ_ab, Ḡ_ae)`
(equivalently `(Ḡ_ba, Ḡ_ae)`). -/
noncomputable def covABE (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]]

/-- Definitional unfolding of `covABE`. -/
theorem covABE_def (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    covABE ρ βab βae βar βrb βre risFactor σBarSq =
      Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]] := by rfl

/-- Entrywise evaluation of `covABE`. -/
@[simp, grind =]
theorem covABE_apply (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) (i j : Fin 2) :
    covABE ρ βab βae βar βrb βre risFactor σBarSq i j =
      ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]] i j := by rfl

/-- Determinant of `covABE`. -/
theorem covABE_det (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    (covABE ρ βab βae βar βrb βre risFactor σBarSq).det =
      ((rhoABTilde βab βar βrb risFactor σBarSq * rhoAETilde βae βar βre risFactor σBarSq -
        (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [covABE_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

/-- At `ρ = 0`, `covABE` is diagonal with entries `rhoABTilde` and `rhoAETilde`. -/
theorem covABE_zero_corr (βab βae βar βrb βre risFactor σBarSq : ℝ) :
    covABE 0 βab βae βar βrb βre risFactor σBarSq =
      Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ), 0],
        ![0, (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [covABE_apply, rhoABAE_def]

/-- Positivity of `rhoABTilde * rhoAETilde - rhoABAE ^ 2` for `|ρ| ≤ 1` and `0 < σBarSq`. -/
theorem covABE_det_re_pos {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    0 < rhoABTilde βab βar βrb risFactor σBarSq * rhoAETilde βae βar βre risFactor σBarSq -
      (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 := by
  have ha := rhoAB_nonneg hβab hβar hβrb hris; have hb := rhoAE_nonneg hβae hβar hβre hris
  have hle := rhoABAE_sq_le_mul_of_abs_le_one hρ hβab hβae hβar hβrb hβre hris
  rw [rhoABTilde_def, rhoAETilde_def]; nlinarith

/-- Positive definiteness of `covABE` for nonnegative gains, `|ρ| ≤ 1`, and `0 < σBarSq`. -/
theorem covABE_posDef {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    (covABE ρ βab βae βar βrb βre risFactor σBarSq).PosDef :=
  posDef_fin2_ofReal (rhoABTilde_pos hβab hβar hβrb hris hσ)
    (sub_pos.mp (covABE_det_re_pos hρ hβab hβae hβar hβrb hβre hris hσ))

/-- Joint `3 × 3` covariance of the noisy channel estimate triple `(Ḡ_ab, Ḡ_ba, Ḡ_ae)`. -/
noncomputable def estimateJointCov (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ), (rhoAB βab βar βrb risFactor : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
    ![(rhoAB βab βar βrb risFactor : ℂ), (rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]]

/-- Definitional unfolding of `estimateJointCov`. -/
theorem estimateJointCov_def (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq =
      Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoAB βab βar βrb risFactor : ℂ), (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoAB βab βar βrb risFactor : ℂ), (rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]] := by rfl

/-- Entrywise evaluation of `estimateJointCov`. -/
@[simp, grind =]
theorem estimateJointCov_apply (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) (i j : Fin 3) :
    estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq i j =
      ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ), (rhoAB βab βar βrb risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoAB βab βar βrb risFactor : ℂ), (rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ)]] i j := by rfl

private def channelReplicationMatrix : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![1, 0], ![0, 1]]

private theorem estimateJointCov_eq_add_smul_one (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq =
      channelReplicationMatrix * noiselessChannelCov ρ βab βae βar βrb βre risFactor *
        channelReplicationMatrixᴴ + (σBarSq : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [estimateJointCov_apply, noiselessChannelCov_def, channelReplicationMatrix,
      rhoABTilde_def, rhoAETilde_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

private theorem posSemidef_mul_conjTranspose_same {m n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (L : Matrix (Fin m) (Fin n) ℂ) : (L * C * Lᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC.isHermitian.eq, Matrix.mul_assoc], fun z ↦ ?_⟩
  rw [show star z ⬝ᵥ (L * C * Lᴴ) *ᵥ z = star (Lᴴ *ᵥ z) ⬝ᵥ C *ᵥ (Lᴴ *ᵥ z) by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (Lᴴ *ᵥ z)

private theorem normSq_sum_pos_of_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < ∑ i : Fin n, Complex.normSq (z i) := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra h; push Not at h; exact hz (funext h)
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (z j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

private theorem star_dotProduct_smul_one {n : ℕ} (σSq : ℝ) (v : Fin n → ℂ) :
    star v ⬝ᵥ (((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v) =
      ((σSq * ∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm _ (σSq : ℂ), mul_assoc, Complex.conj_mul',
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem posSemidef_smul_one_fin {n : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.star_def, eq_comm]; split_ifs <;> simp
  · rw [star_dotProduct_smul_one, Complex.zero_le_real]
    exact mul_nonneg hσ (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i))

/-- Positive semidefiniteness of `estimateJointCov` for `|ρ| ≤ 1` and `0 ≤ σBarSq`. -/
theorem estimateJointCov_posSemidef {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq) :
    (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq).PosSemidef := by
  rw [estimateJointCov_eq_add_smul_one]
  exact (posSemidef_mul_conjTranspose_same
    (noiselessChannelCov_posSemidef hρ hβab hβae hβar hβrb hβre hris)
    channelReplicationMatrix).add (posSemidef_smul_one_fin hσ)

/-- Positive definiteness of `estimateJointCov` for `|ρ| ≤ 1` and `0 < σBarSq`. -/
theorem estimateJointCov_posDef {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq).PosDef := by
  have hL := posSemidef_mul_conjTranspose_same
    (noiselessChannelCov_posSemidef hρ hβab hβae hβar hβrb hβre hris) channelReplicationMatrix
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(estimateJointCov_posSemidef hρ hβab hβae hβar hβrb hβre hris hσ.le).isHermitian,
    fun z hz ↦ ?_⟩
  rw [estimateJointCov_eq_add_smul_one, Matrix.add_mulVec, dotProduct_add]
  refine add_pos_of_nonneg_of_pos ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).2 z) ?_
  rw [star_dotProduct_smul_one, Complex.pos_iff]
  exact ⟨mul_pos hσ (normSq_sum_pos_of_ne_zero hz), (Complex.ofReal_im _).symm⟩

private lemma posSemidef_fromBlocks_zero_fin {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun z ↦ ?_⟩
  · ext (i | i) (j | j) <;>
      [simpa [Matrix.conjTranspose_apply] using hA.isHermitian.apply i j;
       simp [Matrix.conjTranspose_apply]; simp [Matrix.conjTranspose_apply];
       simpa [Matrix.conjTranspose_apply] using hB.isHermitian.apply i j]
  · rw [show star z ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ z =
        star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) + star (z ∘ Sum.inr) ⬝ᵥ B *ᵥ (z ∘ Sum.inr) by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Pi.star_apply, Function.comp_apply]]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (z ∘ Sum.inl))
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (z ∘ Sum.inr))

/-- Pushing the product of `CN(0, noiselessChannelCov)` and independent estimation noise
`CN(0, σBarSq • I₃)` forward along `(g, z) ↦ ![g 0 + z 0, g 0 + z 1, g 1 + z 2]` yields
`CN(0, estimateJointCov)`. -/
theorem law_noisyChannelEstimates {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq) :
    ((properComplexGaussianMeasure (0 : Fin 2 → ℂ)
          (noiselessChannelCov ρ βab βae βar βrb βre risFactor)).prod
        (properComplexGaussianMeasure (0 : Fin 3 → ℂ)
          ((σBarSq : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))).map
      (fun gz : (Fin 2 → ℂ) × (Fin 3 → ℂ) ↦
        ![gz.1 0 + gz.2 0, gz.1 0 + gz.2 1, gz.1 1 + gz.2 2]) =
      properComplexGaussianMeasure 0
        (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq) := by
  set C₁ := noiselessChannelCov ρ βab βae βar βrb βre risFactor
  set C₂ := (σBarSq : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  set D : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℂ := Matrix.fromBlocks C₁ 0 0 C₂
  have hC₁ : C₁.PosSemidef := noiselessChannelCov_posSemidef hρ hβab hβae hβar hβrb hβre hris
  have hC₂ : C₂.PosSemidef := posSemidef_smul_one_fin hσ
  have hD : D.PosSemidef := posSemidef_fromBlocks_zero_fin hC₁ hC₂
  let L : Matrix (Fin 3) (Fin 2 ⊕ Fin 3) ℂ :=
    Matrix.of fun i k ↦ Sum.elim (channelReplicationMatrix i) ((1 : Matrix (Fin 3) (Fin 3) ℂ) i) k
  have hprod : (properComplexGaussianMeasure (0 : Fin 2 → ℂ) C₁).prod
      (properComplexGaussianMeasure (0 : Fin 3 → ℂ) C₂) =
      properComplexGaussianPairLaw (0 : Fin 2 ⊕ Fin 3 → ℂ) D := by
    simpa using properComplexGaussianMeasure_prod_eq_pairLaw_fromBlocks
      (0 : Fin 2 ⊕ Fin 3 → ℂ) hC₁ hC₂
  have hm_out : Measurable (fun gz : (Fin 2 → ℂ) × (Fin 3 → ℂ) ↦
      ![gz.1 0 + gz.2 0, gz.1 0 + gz.2 1, gz.1 1 + gz.2 2]) :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact ((measurable_pi_apply 0).comp measurable_fst).add
          ((measurable_pi_apply 0).comp measurable_snd)
      · exact ((measurable_pi_apply 0).comp measurable_fst).add
          ((measurable_pi_apply 1).comp measurable_snd)
      · exact ((measurable_pi_apply 1).comp measurable_fst).add
          ((measurable_pi_apply 2).comp measurable_snd)
  have hm_sp : Measurable (fun w : Fin 2 ⊕ Fin 3 → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
  have hcomp : ((fun gz : (Fin 2 → ℂ) × (Fin 3 → ℂ) ↦
        ![gz.1 0 + gz.2 0, gz.1 0 + gz.2 1, gz.1 1 + gz.2 2]) ∘
      fun w : Fin 2 ⊕ Fin 3 → ℂ ↦ (w ∘ Sum.inl, w ∘ Sum.inr)) =
      fun w : Fin 2 ⊕ Fin 3 → ℂ ↦ L *ᵥ w + 0 := by
    ext w i; fin_cases i <;> simp [L, channelReplicationMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hprod, properComplexGaussianPairLaw_def, Measure.map_map hm_out hm_sp, hcomp,
    map_affine_properComplexGaussianMeasure 0 hD L 0]
  congr 1
  · ext i; simp
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, D, C₁, C₂, channelReplicationMatrix, estimateJointCov_apply,
        noiselessChannelCov_apply, rhoABTilde_def, rhoAETilde_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.conjTranspose_apply]

private theorem map_pair_properComplexGaussianMeasure_zero {C : Matrix (Fin 3) (Fin 3) ℂ}
    (hC : C.PosSemidef) (i j : Fin 3) :
    (properComplexGaussianMeasure (0 : Fin 3 → ℂ) C).map (fun g ↦ (g i, g j)) =
      properComplexGaussianScalarPairLaw 0 0 (C.submatrix ![i, j] ![i, j]) := by
  have hm1 : Measurable (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm2 : Measurable (fun g : Fin 3 → ℂ ↦ g ∘ ![i, j]) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (![i, j] k)
  rw [show (fun g : Fin 3 → ℂ ↦ (g i, g j)) =
      (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) ∘ (fun g : Fin 3 → ℂ ↦ g ∘ ![i, j]) from rfl,
    ← Measure.map_map hm1 hm2, map_comp_properComplexGaussianMeasure 0 hC ![i, j],
    show (0 : Fin 3 → ℂ) ∘ ![i, j] = ![(0 : ℂ), 0] from funext fun k ↦ by fin_cases k <;> rfl,
    properComplexGaussianScalarPairLaw_def]

/-- The `(0, 1)` marginal `(Ḡ_ab, Ḡ_ba)` of the joint channel-estimate Gaussian law. -/
theorem map_pair01_estimateJointCov {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq) :
    (properComplexGaussianMeasure (0 : Fin 3 → ℂ)
        (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq)).map (fun g ↦ (g 0, g 1)) =
      properComplexGaussianScalarPairLaw 0 0 (covAB βab βar βrb risFactor σBarSq) := by
  rw [map_pair_properComplexGaussianMeasure_zero
    (estimateJointCov_posSemidef hρ hβab hβae hβar hβrb hβre hris hσ)]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The `(0, 2)` marginal `(Ḡ_ab, Ḡ_ae)` of the joint channel-estimate Gaussian law. -/
theorem map_pair02_estimateJointCov {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq) :
    (properComplexGaussianMeasure (0 : Fin 3 → ℂ)
        (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq)).map (fun g ↦ (g 0, g 2)) =
      properComplexGaussianScalarPairLaw 0 0 (covABE ρ βab βae βar βrb βre risFactor σBarSq) := by
  rw [map_pair_properComplexGaussianMeasure_zero
    (estimateJointCov_posSemidef hρ hβab hβae hβar hβrb hβre hris hσ)]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The `(1, 2)` marginal `(Ḡ_ba, Ḡ_ae)` of the joint channel-estimate Gaussian law. -/
theorem map_pair12_estimateJointCov {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq) :
    (properComplexGaussianMeasure (0 : Fin 3 → ℂ)
        (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq)).map (fun g ↦ (g 1, g 2)) =
      properComplexGaussianScalarPairLaw 0 0 (covABE ρ βab βae βar βrb βre risFactor σBarSq) := by
  rw [map_pair_properComplexGaussianMeasure_zero
    (estimateJointCov_posSemidef hρ hβab hβae hβar hβrb hβre hris hσ)]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

end EstimationCovariances

/-! ### 2. Maurer SKR Lower Bound, Conditional Differential Entropy, and Closed-Form Theorem -/

section MaurerSKRLowerBound

/-- Per-estimate Maurer secret key rate lower bound (in bits per channel estimate) for complex
channel estimates `(G_ab, G_ba, G_ae)` under probability measure `P`. -/
noncomputable def skrLowerBoundPerEstimateRV {Ω : Type*} [MeasurableSpace Ω]
    (G_ab G_ba G_ae : Ω → ℂ) (P : Measure Ω) : ℝ :=
  (mutualInfoRV G_ab G_ba P).toReal / Real.log 2 -
    min ((mutualInfoRV G_ab G_ae P).toReal / Real.log 2)
      ((mutualInfoRV G_ba G_ae P).toReal / Real.log 2)

/-- Definitional unfolding of `skrLowerBoundPerEstimateRV`. -/
theorem skrLowerBoundPerEstimateRV_def {Ω : Type*} [MeasurableSpace Ω]
    (G_ab G_ba G_ae : Ω → ℂ) (P : Measure Ω) :
    skrLowerBoundPerEstimateRV G_ab G_ba G_ae P =
      (mutualInfoRV G_ab G_ba P).toReal / Real.log 2 -
        min ((mutualInfoRV G_ab G_ae P).toReal / Real.log 2)
          ((mutualInfoRV G_ba G_ae P).toReal / Real.log 2) := by rfl

/-- Normalized Maurer secret key rate lower bound (in bits per symbol) over pilot coherence
interval `Ts` (`Ts / 2` symbols per reciprocal pair of channel estimates). -/
noncomputable def skrLowerBoundRV {Ω : Type*} [MeasurableSpace Ω]
    (Ts : ℝ) (G_ab G_ba G_ae : Ω → ℂ) (P : Measure Ω) : ℝ :=
  skrLowerBoundPerEstimateRV G_ab G_ba G_ae P / (Ts / 2)

/-- Definitional unfolding of `skrLowerBoundRV`. -/
theorem skrLowerBoundRV_def {Ω : Type*} [MeasurableSpace Ω]
    (Ts : ℝ) (G_ab G_ba G_ae : Ω → ℂ) (P : Measure Ω) :
    skrLowerBoundRV Ts G_ab G_ba G_ae P =
      skrLowerBoundPerEstimateRV G_ab G_ba G_ae P / (Ts / 2) := by rfl

/-- Complex conditional Lebesgue differential entropy `h(X | Y) = h(X, Y) - h(Y)` (in nats) of a
joint measure `μ` on `ℂ × ℂ`. -/
noncomputable def complexCondDiffEntropy (μ : Measure (ℂ × ℂ)) : EReal :=
  complexDiffEntropy (μ.map fun p : ℂ × ℂ ↦ ![p.1, p.2]) - complexDiffEntropy1D μ.snd

/-- Definitional unfolding of `complexCondDiffEntropy`. -/
theorem complexCondDiffEntropy_def (μ : Measure (ℂ × ℂ)) :
    complexCondDiffEntropy μ =
      complexDiffEntropy (μ.map fun p : ℂ × ℂ ↦ ![p.1, p.2]) -
        complexDiffEntropy1D μ.snd := by rfl

private theorem map_pair_to_vec_scalarPairLaw (m₁ m₂ : ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (properComplexGaussianScalarPairLaw m₁ m₂ C).map (fun p : ℂ × ℂ ↦ ![p.1, p.2]) =
      properComplexGaussianMeasure ![m₁, m₂] C := by
  have hm1 : Measurable (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  have hm2 : Measurable (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hid : (fun p : ℂ × ℂ ↦ ![p.1, p.2]) ∘ (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) = id := by
    ext z i; fin_cases i <;> rfl
  rw [properComplexGaussianScalarPairLaw_def, Measure.map_map hm1 hm2, hid, Measure.map_id]

private theorem map_eval_properComplexGaussianMeasure_fin2 (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosSemidef) (k : Fin 2) :
    (properComplexGaussianMeasure ![m₁, m₂] C).map (fun z : Fin 2 → ℂ ↦ z k) =
      complexGaussian1D (![m₁, m₂] k) (C k k).re := by
  have him : (C k k).im = 0 := Complex.conj_eq_iff_im.mp (hC.isHermitian.apply k k)
  let idx : Unit → Fin 2 := fun _ ↦ k
  have hidx : Measurable (fun z : Fin 2 → ℂ ↦ z ∘ idx) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply k
  have hmap := Measure.map_map (μ := properComplexGaussianMeasure ![m₁, m₂] C)
    (measurable_pi_apply ()) hidx
  have hcomp : ((fun u : Unit → ℂ ↦ u ()) ∘ fun z : Fin 2 → ℂ ↦ z ∘ idx) =
      fun z : Fin 2 → ℂ ↦ z k := rfl
  rw [← hcomp, ← hmap, map_comp_properComplexGaussianMeasure ![m₁, m₂] hC idx,
    complexGaussian1D_def]
  have hmat : C.submatrix idx idx = Matrix.of fun _ _ : Unit ↦ ((C k k).re : ℂ) := by
    ext ⟨⟩ ⟨⟩; exact Complex.ext rfl (by simp [idx, him])
  rw [hmat]; rfl

private theorem fst_properComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianScalarPairLaw m₁ m₂ C).fst = complexGaussian1D m₁ (C 0 0).re := by
  have hm : Measurable (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [Measure.fst, properComplexGaussianScalarPairLaw_def, Measure.map_map measurable_fst hm]
  exact map_eval_properComplexGaussianMeasure_fin2 m₁ m₂ hC 0

private theorem snd_properComplexGaussianScalarPairLaw (m₁ m₂ : ℂ)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianScalarPairLaw m₁ m₂ C).snd = complexGaussian1D m₂ (C 1 1).re := by
  have hm : Measurable (fun z : Fin 2 → ℂ ↦ (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [Measure.snd, properComplexGaussianScalarPairLaw_def, Measure.map_map measurable_snd hm]
  exact map_eval_properComplexGaussianMeasure_fin2 m₁ m₂ hC 1

private theorem diag_re_pos_of_posDef_fin2 {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef)
    (i : Fin 2) : 0 < (C i i).re := by
  simpa [Matrix.det_unique] using
    det_re_pos_of_posDef (hC.submatrix (e := fun _ : Unit ↦ i) fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Closed-form conditional differential entropy `log (π e * C.det.re / (C 1 1).re)` for a
nondegenerate bivariate scalar proper complex Gaussian pair law. -/
theorem complexCondDiffEntropy_scalarPairLaw (m₁ m₂ : ℂ) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.PosDef) :
    complexCondDiffEntropy (properComplexGaussianScalarPairLaw m₁ m₂ C) =
      ((Real.log (Real.pi * Real.exp 1 * C.det.re / (C 1 1).re) : ℝ) : EReal) := by
  have hd := det_re_pos_of_posDef hC; have h11 := diag_re_pos_of_posDef_fin2 hC 1
  rw [complexCondDiffEntropy_def, map_pair_to_vec_scalarPairLaw,
    snd_properComplexGaussianScalarPairLaw m₁ m₂ hC.posSemidef,
    complexDiffEntropy_properComplexGaussianMeasure ![m₁, m₂] hC,
    complexDiffEntropy1D_complexGaussian1D m₂ h11, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  simp only [Fintype.card_fin]
  rw [Real.log_div (by positivity) h11.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul (by positivity) h11.ne']; ring

private theorem map_pair_rv_estimateJointCov {Ω : Type*} [MeasurableSpace Ω]
    {G_ab G_ba G_ae : Ω → ℂ} {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 ≤ σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq))
      P) :
    P.map (fun ω ↦ (G_ab ω, G_ba ω)) =
        properComplexGaussianScalarPairLaw 0 0 (covAB βab βar βrb risFactor σBarSq) ∧
      P.map (fun ω ↦ (G_ab ω, G_ae ω)) =
        properComplexGaussianScalarPairLaw 0 0 (covABE ρ βab βae βar βrb βre risFactor σBarSq) ∧
      P.map (fun ω ↦ (G_ba ω, G_ae ω)) =
        properComplexGaussianScalarPairLaw 0 0
          (covABE ρ βab βae βar βrb βre risFactor σBarSq) := by
  have hp : ∀ i j : Fin 3,
      P.map (fun ω ↦ (![G_ab ω, G_ba ω, G_ae ω] i, ![G_ab ω, G_ba ω, G_ae ω] j)) =
      (properComplexGaussianMeasure 0
        (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq)).map (fun g ↦ (g i, g j)) := by
    intro i j
    rw [show (fun ω ↦ (![G_ab ω, G_ba ω, G_ae ω] i, ![G_ab ω, G_ba ω, G_ae ω] j)) =
          (fun g : Fin 3 → ℂ ↦ (g i, g j)) ∘ fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω] from rfl,
      ← AEMeasurable.map_map_of_aemeasurable
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hLaw.aemeasurable,
      hLaw.map_eq]
  exact ⟨(hp 0 1).trans (map_pair01_estimateJointCov hρ hβab hβae hβar hβrb hβre hris hσ),
    (hp 0 2).trans (map_pair02_estimateJointCov hρ hβab hβae hβar hβrb hβre hris hσ),
    (hp 1 2).trans (map_pair12_estimateJointCov hρ hβab hβae hβar hβrb hβre hris hσ)⟩

/-- Conditional differential-entropy identity (in nats) for the per-estimate Maurer secret key
rate lower bound under joint Gaussian channel estimates `(G_ab, G_ba, G_ae)`:
`I(G_ab; G_ba) - min(I(G_ab; G_ae), I(G_ba; G_ae)) =
  -h(G_ab | G_ba) + max(h(G_ab | G_ae), h(G_ba | G_ae))`. -/
theorem skrLowerBoundPerEstimateRV_eq_condDiffEntropy {Ω : Type*} [MeasurableSpace Ω]
    {G_ab G_ba G_ae : Ω → ℂ} {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq))
      P) :
    (((mutualInfoRV G_ab G_ba P).toReal -
        min (mutualInfoRV G_ab G_ae P).toReal (mutualInfoRV G_ba G_ae P).toReal : ℝ) : EReal) =
      -complexCondDiffEntropy (P.map fun ω ↦ (G_ab ω, G_ba ω)) +
        max (complexCondDiffEntropy (P.map fun ω ↦ (G_ab ω, G_ae ω)))
          (complexCondDiffEntropy (P.map fun ω ↦ (G_ba ω, G_ae ω))) := by
  obtain ⟨h01, h02, h12⟩ :=
    map_pair_rv_estimateJointCov hρ hβab hβae hβar hβrb hβre hris hσ.le hLaw
  have hpdAB := covAB_posDef (rhoAB_nonneg hβab hβar hβrb hris) hσ
  have hpdABE := covABE_posDef hρ hβab hβae hβar hβrb hβre hris hσ
  have hab_pos := rhoABTilde_pos hβab hβar hβrb hris hσ
  have hae_pos := rhoAETilde_pos hβae hβar hβre hris hσ
  have hdAB := det_re_pos_of_posDef hpdAB; have hdABE := det_re_pos_of_posDef hpdABE
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfoRV_def, h01, h02, h12, min_self, max_self,
    toReal_mutualInfo_properComplexGaussianScalarPairLaw 0 0 hpdAB,
    toReal_mutualInfo_properComplexGaussianScalarPairLaw 0 0 hpdABE,
    complexCondDiffEntropy_scalarPairLaw 0 0 hpdAB,
    complexCondDiffEntropy_scalarPairLaw 0 0 hpdABE,
    ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [covAB_apply, covABE_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_re]
  rw [Real.log_div (mul_pos hab_pos hab_pos).ne' hdAB.ne', Real.log_mul hab_pos.ne' hab_pos.ne',
    Real.log_div (mul_pos hab_pos hae_pos).ne' hdABE.ne', Real.log_mul hab_pos.ne' hae_pos.ne',
    Real.log_div (by positivity) hab_pos.ne', Real.log_mul (by positivity) hdAB.ne',
    Real.log_div (by positivity) hae_pos.ne', Real.log_mul (by positivity) hdABE.ne']; ring

/-- Determinant-ratio representation of the Gaussian secret key rate lower bound in terms of
`covABE.det`, `covAB.det`, `rhoABTilde`, and `rhoAETilde`. -/
theorem skrLowerBound_eq_det {Ω : Type*} [MeasurableSpace Ω] (Ts : ℝ) {G_ab G_ba G_ae : Ω → ℂ}
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq))
      P) :
    skrLowerBoundRV Ts G_ab G_ba G_ae P =
      (1 / (Ts / 2)) *
        Real.logb 2 (((covABE ρ βab βae βar βrb βre risFactor σBarSq).det.re *
          rhoABTilde βab βar βrb risFactor σBarSq) /
          ((covAB βab βar βrb risFactor σBarSq).det.re *
            rhoAETilde βae βar βre risFactor σBarSq)) := by
  obtain ⟨h01, h02, h12⟩ :=
    map_pair_rv_estimateJointCov hρ hβab hβae hβar hβrb hβre hris hσ.le hLaw
  have hpdAB := covAB_posDef (rhoAB_nonneg hβab hβar hβrb hris) hσ
  have hpdABE := covABE_posDef hρ hβab hβae hβar hβrb hβre hris hσ
  have hab_pos := rhoABTilde_pos hβab hβar hβrb hris hσ
  have hae_pos := rhoAETilde_pos hβae hβar hβre hris hσ
  have hdAB := det_re_pos_of_posDef hpdAB; have hdABE := det_re_pos_of_posDef hpdABE
  rw [skrLowerBoundRV_def, skrLowerBoundPerEstimateRV_def, mutualInfoRV_def, mutualInfoRV_def,
    mutualInfoRV_def, h01, h02, h12, min_self,
    toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two 0 0 hpdAB,
    toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two 0 0 hpdABE]
  simp only [covAB_apply, covABE_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_re]
  rw [← Real.logb_div (by positivity) (by positivity), show
    rhoABTilde βab βar βrb risFactor σBarSq * rhoABTilde βab βar βrb risFactor σBarSq /
        (covAB βab βar βrb risFactor σBarSq).det.re /
      (rhoABTilde βab βar βrb risFactor σBarSq * rhoAETilde βae βar βre risFactor σBarSq /
        (covABE ρ βab βae βar βrb βre risFactor σBarSq).det.re) =
    (covABE ρ βab βae βar βrb βre risFactor σBarSq).det.re *
        rhoABTilde βab βar βrb risFactor σBarSq /
      ((covAB βab βar βrb risFactor σBarSq).det.re *
        rhoAETilde βae βar βre risFactor σBarSq) by
      field_simp [hab_pos.ne', hae_pos.ne', hdAB.ne', hdABE.ne']]; ring

/-- Closed-form scalar Gaussian secret key rate lower bound (in bits per symbol). -/
noncomputable def skrLowerBoundClosedForm (Ts ρ βab βae βar βrb βre risFactor σBarSq : ℝ) : ℝ :=
  (1 / (Ts / 2)) *
    Real.logb 2 (((rhoABTilde βab βar βrb risFactor σBarSq *
        rhoAETilde βae βar βre risFactor σBarSq - (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2) *
      rhoABTilde βab βar βrb risFactor σBarSq) /
      (σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) *
        rhoAETilde βae βar βre risFactor σBarSq))

/-- Definitional unfolding of `skrLowerBoundClosedForm`. -/
theorem skrLowerBoundClosedForm_def (Ts ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    skrLowerBoundClosedForm Ts ρ βab βae βar βrb βre risFactor σBarSq =
      (1 / (Ts / 2)) *
        Real.logb 2 (((rhoABTilde βab βar βrb risFactor σBarSq *
            rhoAETilde βae βar βre risFactor σBarSq -
              (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2) *
          rhoABTilde βab βar βrb risFactor σBarSq) /
          (σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) *
            rhoAETilde βae βar βre risFactor σBarSq)) := by rfl

/-- Closed-form secret key rate lower bound for circularly symmetric complex Gaussian channel
estimates `(G_ab, G_ba, G_ae)` with joint covariance `estimateJointCov`. -/
theorem theorem1_skrLowerBound {Ω : Type*} [MeasurableSpace Ω] (Ts : ℝ) {G_ab G_ba G_ae : Ω → ℂ}
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae βar βrb βre risFactor σBarSq))
      P) :
    skrLowerBoundRV Ts G_ab G_ba G_ae P =
      (1 / (Ts / 2)) *
        Real.logb 2 (((rhoABTilde βab βar βrb risFactor σBarSq *
            rhoAETilde βae βar βre risFactor σBarSq -
              (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2) *
          rhoABTilde βab βar βrb risFactor σBarSq) /
          (σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) *
            rhoAETilde βae βar βre risFactor σBarSq)) := by
  rw [skrLowerBound_eq_det Ts hρ hβab hβae hβar hβrb hβre hris hσ hLaw, covABE_det, covAB_det,
    Complex.ofReal_re, Complex.ofReal_re]

/-- Specialization of the closed-form Gaussian secret key rate lower bound to the RIS spatial
correlation Frobenius factor `frobeniusNormSq R`. -/
theorem theorem1_skrLowerBound_frobenius {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℝ) (Ts : ℝ) {G_ab G_ba G_ae : Ω → ℂ} {P : Measure Ω}
    {ρ βab βae βar βrb βre σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0
        (estimateJointCov ρ βab βae βar βrb βre (frobeniusNormSq R) σBarSq)) P) :
    skrLowerBoundRV Ts G_ab G_ba G_ae P =
      skrLowerBoundClosedForm Ts ρ βab βae βar βrb βre (frobeniusNormSq R) σBarSq := by
  rw [skrLowerBoundClosedForm_def]
  exact theorem1_skrLowerBound Ts hρ hβab hβae hβar hβrb hβre (frobeniusNormSq_nonneg R) hσ hLaw

end MaurerSKRLowerBound

/-! ### 3. Uncorrelated and No-RIS SKR Specializations and Monotonicity -/

section SKRSpecializations

/-- Closed-form identity for `skrLowerBoundClosedForm` at `ρ = 0`. -/
theorem skrLowerBoundClosedForm_uncorrelated (Ts βab βae βar βrb βre risFactor σBarSq : ℝ)
    (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    skrLowerBoundClosedForm Ts 0 βab βae βar βrb βre risFactor σBarSq =
      (1 / (Ts / 2)) * Real.logb 2 (1 + (rhoAB βab βar βrb risFactor) ^ 2 /
        (σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq))) := by
  have hr : 0 ≤ rhoAB βab βar βrb risFactor := rhoAB_nonneg hβab hβar hβrb hris
  have hae := rhoAETilde_pos hβae hβar hβre hris hσ
  have hden : 0 < σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) := by nlinarith
  rw [skrLowerBoundClosedForm_def]; congr 2
  rw [show rhoABAE 0 βab βae βar βrb βre risFactor = 0 by simp [rhoABAE_def], rhoABTilde_def]
  field_simp [hae.ne', hden.ne']; ring

/-- Secret key rate lower bound under uncorrelated Bob and Eve channels (`ρ = 0`). -/
theorem corollary1_skrLowerBound_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (Ts : ℝ)
    {G_ab G_ba G_ae : Ω → ℂ} {P : Measure Ω} {βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![G_ab ω, G_ba ω, G_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov 0 βab βae βar βrb βre risFactor σBarSq))
      P) :
    skrLowerBoundRV Ts G_ab G_ba G_ae P =
      (1 / (Ts / 2)) * Real.logb 2 (1 + (rhoAB βab βar βrb risFactor) ^ 2 /
        (σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq))) := by
  rw [theorem1_skrLowerBound Ts (by norm_num) hβab hβae hβar hβrb hβre hris hσ hLaw,
    ← skrLowerBoundClosedForm_def,
    skrLowerBoundClosedForm_uncorrelated Ts βab βae βar βrb βre risFactor σBarSq
      hβab hβae hβar hβrb hβre hris hσ]

/-- Secret key rate lower bound without an RIS (`β_ar = 0`), expressed in terms of direct-link
variances `β_ab`, `β_ae` and noisy estimate variances `β_ab + σBarSq`, `β_ae + σBarSq`. -/
theorem corollary2_skrLowerBound_noRIS {Ω : Type*} [MeasurableSpace Ω] (Ts : ℝ)
    {H_ab H_ba H_ae : Ω → ℂ} {P : Measure Ω} {ρ βab βae βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![H_ab ω, H_ba ω, H_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae 0 βrb βre risFactor σBarSq))
      P) :
    skrLowerBoundRV Ts H_ab H_ba H_ae P =
      (1 / (Ts / 2)) * Real.logb 2
        ((((βab + σBarSq) * (βae + σBarSq) - ρ ^ 2 * βab * βae) * (βab + σBarSq)) /
          ((2 * βab + σBarSq) * σBarSq * (βae + σBarSq))) := by
  rw [theorem1_skrLowerBound Ts hρ hβab hβae le_rfl hβrb hβre hris hσ hLaw]; congr 2
  have hcross : (rhoABAE ρ βab βae 0 βrb βre risFactor) ^ 2 = ρ ^ 2 * βab * βae := by
    rw [rhoABAE_def, zero_mul, zero_mul, add_zero, mul_pow, Real.sq_sqrt (mul_nonneg hβab hβae)]
    ring
  rw [show rhoAB βab 0 βrb risFactor = βab by simp [rhoAB_def],
    show rhoABTilde βab 0 βrb risFactor σBarSq = βab + σBarSq by simp [rhoABTilde_def, rhoAB_def],
    show rhoAETilde βae 0 βre risFactor σBarSq = βae + σBarSq by simp [rhoAETilde_def, rhoAE_def],
    hcross]; ring

/-- Conditional differential-entropy difference (in nats) for the per-estimate secret key rate
lower bound without an RIS (`β_ar = 0`): `h(H_ab | H_ae) - h(H_ab | H_ba)`. -/
theorem corollary2_condDiffEntropy_noRIS {Ω : Type*} [MeasurableSpace Ω] {H_ab H_ba H_ae : Ω → ℂ}
    {P : Measure Ω} {ρ βab βae βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ ![H_ab ω, H_ba ω, H_ae ω])
      (properComplexGaussianMeasure 0 (estimateJointCov ρ βab βae 0 βrb βre risFactor σBarSq))
      P) :
    (((mutualInfoRV H_ab H_ba P).toReal -
        min (mutualInfoRV H_ab H_ae P).toReal (mutualInfoRV H_ba H_ae P).toReal : ℝ) : EReal) =
      complexCondDiffEntropy (P.map fun ω ↦ (H_ab ω, H_ae ω)) -
        complexCondDiffEntropy (P.map fun ω ↦ (H_ab ω, H_ba ω)) := by
  have h := skrLowerBoundPerEstimateRV_eq_condDiffEntropy
    hρ hβab hβae le_rfl hβrb hβre hris hσ hLaw
  obtain ⟨_, h02, h12⟩ :=
    map_pair_rv_estimateJointCov hρ hβab hβae le_rfl hβrb hβre hris hσ.le hLaw
  rw [show complexCondDiffEntropy (P.map fun ω ↦ (H_ba ω, H_ae ω)) =
      complexCondDiffEntropy (P.map fun ω ↦ (H_ab ω, H_ae ω)) by rw [h02, h12], max_self] at h
  rw [h, sub_eq_add_neg, add_comm]

/-- Spatial correlation between Bob and Eve degrades the Gaussian secret key rate lower bound
relative to the uncorrelated benchmark (`ρ = 0`). -/
theorem skrLowerBound_le_uncorrelated {Ts ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hTs : 0 < Ts) (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    skrLowerBoundClosedForm Ts ρ βab βae βar βrb βre risFactor σBarSq ≤
      skrLowerBoundClosedForm Ts 0 βab βae βar βrb βre risFactor σBarSq := by
  have hdet_pos := covABE_det_re_pos hρ hβab hβae hβar hβrb hβre hris hσ
  have hab_pos := rhoABTilde_pos hβab hβar hβrb hris hσ
  have hae_pos := rhoAETilde_pos hβae hβar hβre hris hσ
  have hr_nonneg := rhoAB_nonneg hβab hβar hβrb hris
  have hden_pos : 0 < σBarSq * (2 * rhoAB βab βar βrb risFactor + σBarSq) *
      rhoAETilde βae βar βre risFactor σBarSq := by positivity
  rw [skrLowerBoundClosedForm_def, skrLowerBoundClosedForm_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.logb, Real.logb]
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
    (Real.log_nonneg (by norm_num))
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  rw [show rhoABAE 0 βab βae βar βrb βre risFactor = 0 by simp [rhoABAE_def]]
  exact mul_le_mul_of_nonneg_right
    (by linarith [sq_nonneg (rhoABAE ρ βab βae βar βrb βre risFactor)]) hab_pos.le

/-- Under uncorrelated Bob–Eve channels (`ρ = 0`), increasing the RIS spatial correlation trace
factor monotonically increases the Gaussian secret key rate lower bound. -/
theorem skrLowerBound_uncorrelated_mono_risFactor {Ts βab βae βar βrb βre ris₁ ris₂ σBarSq : ℝ}
    (hTs : 0 < Ts) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris₁ : 0 ≤ ris₁) (hle : ris₁ ≤ ris₂) (hσ : 0 < σBarSq) :
    skrLowerBoundClosedForm Ts 0 βab βae βar βrb βre ris₁ σBarSq ≤
      skrLowerBoundClosedForm Ts 0 βab βae βar βrb βre ris₂ σBarSq := by
  have hris₂ : 0 ≤ ris₂ := hris₁.trans hle
  rw [skrLowerBoundClosedForm_uncorrelated Ts βab βae βar βrb βre ris₁ σBarSq
      hβab hβae hβar hβrb hβre hris₁ hσ,
    skrLowerBoundClosedForm_uncorrelated Ts βab βae βar βrb βre ris₂ σBarSq
      hβab hβae hβar hβrb hβre hris₂ hσ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set r₁ := rhoAB βab βar βrb ris₁; set r₂ := rhoAB βab βar βrb ris₂
  have hr₁ : 0 ≤ r₁ := rhoAB_nonneg hβab hβar hβrb hris₁
  have hr_le : r₁ ≤ r₂ := by
    dsimp [r₁, r₂]; rw [rhoAB_def, rhoAB_def]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hle (mul_nonneg hβar hβrb)) βab
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr_le
  have hd₁ : 0 < σBarSq * (2 * r₁ + σBarSq) := by positivity
  have hd₂ : 0 < σBarSq * (2 * r₂ + σBarSq) := by positivity
  rw [Real.logb, Real.logb]
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
    (Real.log_nonneg (by norm_num))
  refine add_le_add_right ?_ 1; rw [div_le_div_iff₀ hd₁ hd₂]
  have hdiff : 0 ≤ σBarSq * (r₂ - r₁) * (2 * r₁ * r₂ + σBarSq * (r₁ + r₂)) :=
    mul_nonneg (mul_nonneg hσ.le (sub_nonneg.mpr hr_le)) (by positivity)
  nlinarith

end SKRSpecializations

/-! ### 4. Secrecy Leakage, Pilot-Length Asymptotics, and Dedicated Channel Estimation -/

section SecrecyLeakage

/-- Differential-entropy decomposition (in nats) of the secrecy leakage between Bob's and Eve's
channel estimates `(G_ab, G_ae)`: `I(G_ab; G_ae) = h(G_ab) + h(G_ae) - h(G_ab, G_ae)`. -/
theorem corollary3_secrecyLeakage_diffEntropy {Ω : Type*} [MeasurableSpace Ω] {G_ab G_ae : Ω → ℂ}
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ (G_ab ω, G_ae ω))
      (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor σBarSq)) P) :
    (mutualInfoRV G_ab G_ae P : EReal) =
      complexDiffEntropy1D (P.map G_ab) + complexDiffEntropy1D (P.map G_ae) -
        complexDiffEntropy (P.map fun ω ↦ ![G_ab ω, G_ae ω]) := by
  set C := covABE ρ βab βae βar βrb βre risFactor σBarSq
  have hpd : C.PosDef := covABE_posDef hρ hβab hβae hβar hβrb hβre hris hσ
  have hd := det_re_pos_of_posDef hpd
  have h00 := diag_re_pos_of_posDef_fin2 hpd 0; have h11 := diag_re_pos_of_posDef_fin2 hpd 1
  have hfst : P.map G_ab = complexGaussian1D 0 (C 0 0).re := by
    rw [show G_ab = Prod.fst ∘ fun ω ↦ (G_ab ω, G_ae ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hLaw.aemeasurable,
      hLaw.map_eq, ← Measure.fst, fst_properComplexGaussianScalarPairLaw 0 0 hpd.posSemidef]
  have hsnd : P.map G_ae = complexGaussian1D 0 (C 1 1).re := by
    rw [show G_ae = Prod.snd ∘ fun ω ↦ (G_ab ω, G_ae ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hLaw.aemeasurable,
      hLaw.map_eq, ← Measure.snd, snd_properComplexGaussianScalarPairLaw 0 0 hpd.posSemidef]
  have hvec : P.map (fun ω ↦ ![G_ab ω, G_ae ω]) = properComplexGaussianMeasure ![0, 0] C := by
    have hm : Measurable (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_fst; exact measurable_snd]
    rw [show (fun ω ↦ ![G_ab ω, G_ae ω]) = (fun p : ℂ × ℂ ↦ ![p.1, p.2]) ∘
          fun ω ↦ (G_ab ω, G_ae ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hLaw.aemeasurable,
      hLaw.map_eq, map_pair_to_vec_scalarPairLaw]
  rw [mutualInfoRV_def, hLaw.map_eq,
    ← EReal.coe_ennreal_toReal (mutualInfo_properComplexGaussianScalarPairLaw_ne_top 0 0 hpd),
    toReal_mutualInfo_properComplexGaussianScalarPairLaw 0 0 hpd, hfst, hsnd, hvec,
    complexDiffEntropy1D_complexGaussian1D 0 h00, complexDiffEntropy1D_complexGaussian1D 0 h11,
    complexDiffEntropy_properComplexGaussianMeasure ![0, 0] hpd, ← EReal.coe_add, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff]
  simp only [Fintype.card_fin]
  rw [Real.log_div (mul_pos h00 h11).ne' hd.ne', Real.log_mul h00.ne' h11.ne',
    Real.log_mul (by positivity) h00.ne', Real.log_mul (by positivity) h11.ne']; ring

/-- Closed-form secrecy leakage (in bits) between Bob's and Eve's noisy channel estimates
`(G_ab, G_ae)` as a function of their squared normalized cross-covariance. -/
theorem corollary3_secrecyLeakage {Ω : Type*} [MeasurableSpace Ω] {G_ab G_ae : Ω → ℂ}
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ (G_ab ω, G_ae ω))
      (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor σBarSq)) P) :
    (mutualInfoRV G_ab G_ae P).toReal / Real.log 2 =
      -Real.logb 2 (1 - (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 /
        (rhoABTilde βab βar βrb risFactor σBarSq * rhoAETilde βae βar βre risFactor σBarSq)) := by
  have hpd := covABE_posDef hρ hβab hβae hβar hβrb hβre hris hσ
  have hab := rhoABTilde_pos hβab hβar hβrb hris hσ
  have hae := rhoAETilde_pos hβae hβar hβre hris hσ
  have hdet := covABE_det_re_pos hρ hβab hβae hβar hβrb hβre hris hσ
  rw [mutualInfoRV_def, hLaw.map_eq,
    toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two 0 0 hpd,
    covABE_det, ← Real.logb_inv]
  simp only [covABE_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_re]
  congr 1; field_simp [hab.ne', hae.ne', hdet.ne']

/-- When Bob's and Eve's channels are spatially uncorrelated (`ρ = 0`), the secrecy leakage
`I(G_ab; G_ae)` vanishes identically. -/
theorem remark1_secrecyLeakage_zero_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    {G_ab G_ae : Ω → ℂ} {P : Measure Ω} {βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq)
    (hLaw : HasLaw (fun ω ↦ (G_ab ω, G_ae ω))
      (properComplexGaussianScalarPairLaw 0 0
        (covABE 0 βab βae βar βrb βre risFactor σBarSq)) P) :
    mutualInfoRV G_ab G_ae P = 0 := by
  have hpd := covABE_posDef (ρ := 0) (by norm_num) hβab hβae hβar hβrb hβre hris hσ
  have hab := rhoABTilde_pos hβab hβar hβrb hris hσ
  have hae := rhoAETilde_pos hβae hβar hβre hris hσ
  rw [mutualInfoRV_def, hLaw.map_eq, mutualInfo_properComplexGaussianScalarPairLaw 0 0 hpd,
    covABE_det]
  simp only [covABE_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_re, rhoABAE_def, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, div_self (mul_ne_zero hab.ne' hae.ne'), Real.log_one, ENNReal.ofReal_zero]

/-- As `Ts → ∞`, `estNoiseVar σSq Ts P_tx → 0` and secrecy leakage (in bits) converges to the
noiseless aggregate-channel leakage. -/
theorem corollary4_tendsto_secrecyLeakage_atTop {ρ βab βae βar βrb βre risFactor σSq P_tx : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hab : 0 < rhoAB βab βar βrb risFactor) (hae : 0 < rhoAE βae βar βre risFactor)
    (hcs : (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 <
      rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor)
    (hσSq : 0 < σSq) (hP : 0 < P_tx) :
    Tendsto (fun Ts : ℝ ↦ (mutualInfo (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor (estNoiseVar σSq Ts P_tx)))).toReal / Real.log 2)
      atTop (𝓝 (-Real.logb 2 (1 - (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 /
        (rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor)))) := by
  have hev : (fun Ts : ℝ ↦ (mutualInfo (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor (estNoiseVar σSq Ts P_tx)))).toReal / Real.log 2)
      =ᶠ[atTop] fun Ts : ℝ ↦ -Real.logb 2 (1 - (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 /
        ((rhoAB βab βar βrb risFactor + estNoiseVar σSq Ts P_tx) *
          (rhoAE βae βar βre risFactor + estNoiseVar σSq Ts P_tx))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ts hTs
    simpa [mutualInfoRV_def, Measure.map_id, rhoABTilde_def, rhoAETilde_def] using
      corollary3_secrecyLeakage hρ hβab hβae hβar hβrb hβre hris (estNoiseVar_pos hσSq hTs hP)
        (HasLaw.id (μ := properComplexGaussianScalarPairLaw 0 0
          (covABE ρ βab βae βar βrb βre risFactor (estNoiseVar σSq Ts P_tx))))
  rw [tendsto_congr' hev]
  have hnoise : Tendsto (fun Ts : ℝ ↦ estNoiseVar σSq Ts P_tx) atTop (𝓝 0) := by
    rw [show (fun Ts : ℝ ↦ estNoiseVar σSq Ts P_tx) = fun Ts : ℝ ↦ (2 * σSq / P_tx) * Ts⁻¹ from
      funext fun Ts ↦ by rw [estNoiseVar_def]; ring, ← mul_zero (2 * σSq / P_tx)]
    exact tendsto_inv_atTop_zero.const_mul _
  have hden : Tendsto (fun Ts : ℝ ↦ (rhoAB βab βar βrb risFactor + estNoiseVar σSq Ts P_tx) *
        (rhoAE βae βar βre risFactor + estNoiseVar σSq Ts P_tx))
      atTop (𝓝 (rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor)) := by
    simpa using (tendsto_const_nhds.add hnoise).mul (tendsto_const_nhds.add hnoise)
  have harg := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2)).div
      hden (mul_pos hab hae).ne')
  have hpos : 0 < 1 - (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 /
      (rhoAB βab βar βrb risFactor * rhoAE βae βar βre risFactor) :=
    sub_pos.mpr ((div_lt_one (mul_pos hab hae)).mpr hcs)
  simp only [Real.logb]
  exact ((Real.continuousAt_log hpos.ne').tendsto.comp harg).div_const (Real.log 2) |>.neg

/-- Without an RIS (`β_ar = 0`), the mutual information (in bits) of the noiseless direct channels
`(h_ab, h_ae)` equals `-log₂(1 - ρ²)`. -/
theorem corollary5_noiseless_directLeakage {ρ βab βae βrb βre risFactor : ℝ}
    (hρ : |ρ| < 1) (hβab : 0 < βab) (hβae : 0 < βae) :
    (mutualInfo (properComplexGaussianScalarPairLaw 0 0
      (noiselessChannelCov ρ βab βae 0 βrb βre risFactor))).toReal / Real.log 2 =
      -Real.logb 2 (1 - ρ ^ 2) := by
  have hρ2 : ρ ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hρ (abs_nonneg ρ) (by norm_num : 2 ≠ 0)
  have hcross : (rhoABAE ρ βab βae 0 βrb βre risFactor) ^ 2 = ρ ^ 2 * (βab * βae) := by
    rw [rhoABAE_def, zero_mul, zero_mul, add_zero, mul_pow,
      Real.sq_sqrt (mul_nonneg hβab.le hβae.le)]
  have hab : rhoAB βab 0 βrb risFactor = βab := by simp [rhoAB_def]
  have hae : rhoAE βae 0 βre risFactor = βae := by simp [rhoAE_def]
  have hpd := noiselessChannelCov_posDef (ρ := ρ) (βar := 0) (βrb := βrb) (βre := βre)
    (risFactor := risFactor) (hab.symm ▸ hβab)
    (by rw [hcross, hab, hae]; simpa using mul_lt_mul_of_pos_right hρ2 (mul_pos hβab hβae))
  rw [toReal_mutualInfo_properComplexGaussianScalarPairLaw_div_log_two 0 0 hpd,
    noiselessChannelCov_det, ← Real.logb_inv]
  simp only [noiselessChannelCov_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_re, hab, hae, hcross]
  have h1m : 1 - ρ ^ 2 ≠ 0 := by linarith
  congr 1; field_simp [hβab.ne', hβae.ne', h1m]

/-- Without an RIS (`β_ar = 0`), the mutual information (in bits) of the noisy direct channel
estimates `(H_ab, H_ae)` equals `-log₂(1 - ρ² β_ab β_ae / ((β_ab + σBarSq)(β_ae + σBarSq)))`. -/
theorem corollary5_noisy_directLeakage {ρ βab βae βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    (mutualInfo (properComplexGaussianScalarPairLaw 0 0
      (covABE ρ βab βae 0 βrb βre risFactor σBarSq))).toReal / Real.log 2 =
      -Real.logb 2 (1 - ρ ^ 2 * βab * βae / ((βab + σBarSq) * (βae + σBarSq))) := by
  have hcross : (rhoABAE ρ βab βae 0 βrb βre risFactor) ^ 2 = ρ ^ 2 * βab * βae := by
    rw [rhoABAE_def, zero_mul, zero_mul, add_zero, mul_pow, Real.sq_sqrt (mul_nonneg hβab hβae)]
    ring
  simpa [mutualInfoRV_def, Measure.map_id, rhoABTilde_def, rhoAETilde_def, rhoAB_def, rhoAE_def,
    hcross] using corollary3_secrecyLeakage hρ hβab hβae le_rfl hβrb hβre hris hσ
      (HasLaw.id (μ := properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae 0 βrb βre risFactor σBarSq)))

/-- For `0 < σBarSq`, `0 < β_ab, β_ae`, and `0 < |ρ| < 1`, the noisy direct-channel mutual
information is strictly smaller than `-log₂(1 - ρ²)`. -/
theorem erratum3b_corollary5_noisy_lt_noiseless {ρ βab βae βrb βre risFactor σBarSq : ℝ}
    (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) (hβab : 0 < βab) (hβae : 0 < βae)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    (mutualInfo (properComplexGaussianScalarPairLaw 0 0
      (covABE ρ βab βae 0 βrb βre risFactor σBarSq))).toReal / Real.log 2 <
      -Real.logb 2 (1 - ρ ^ 2) := by
  rw [corollary5_noisy_directLeakage hρ_lt.le hβab.le hβae.le hβrb hβre hris hσ, neg_lt_neg_iff,
    Real.logb, Real.logb, div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  have hρ2_pos : 0 < ρ ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hρ_pos
  have hρ2_lt : ρ ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hρ_lt (abs_nonneg ρ) (by norm_num : 2 ≠ 0)
  refine Real.log_lt_log (by linarith) ?_
  have hfrac : ρ ^ 2 * βab * βae / ((βab + σBarSq) * (βae + σBarSq)) < ρ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    simpa [mul_assoc] using mul_lt_mul_of_pos_left
      (show βab * βae < (βab + σBarSq) * (βae + σBarSq) by nlinarith) hρ2_pos
  linarith

/-- Equivalence `Unit ⊕ Fin 2 ≃ Fin 3` sending `Sum.inl ()` to `0` and `Sum.inr i` to `i.succ`. -/
def unitSumFin2EquivFin3 : Unit ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by cases x with | inl u => cases u; rfl | inr i => simp
  right_inv i := by fin_cases i <;> rfl

/-- Evaluation of `unitSumFin2EquivFin3` on `Sum.inl ()` and `Sum.inr i`. -/
@[simp, grind =]
theorem unitSumFin2EquivFin3_apply (x : Unit ⊕ Fin 2) :
    unitSumFin2EquivFin3 x = Sum.elim (fun _ ↦ 0) Fin.succ x := by rfl

/-- Joint `2 × 2` covariance matrix of `(Ḡ_ae, h_ae)`. -/
def covE1 (βae βar βre risFactor σBarSq : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
    ![(βae : ℂ), (βae : ℂ)]]

/-- Definitional unfolding of `covE1`. -/
theorem covE1_def (βae βar βre risFactor σBarSq : ℝ) :
    covE1 βae βar βre risFactor σBarSq =
      Matrix.of ![![(rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
        ![(βae : ℂ), (βae : ℂ)]] := by rfl

/-- Entrywise evaluation of `covE1`. -/
@[simp, grind =]
theorem covE1_apply (βae βar βre risFactor σBarSq : ℝ) (i j : Fin 2) :
    covE1 βae βar βre risFactor σBarSq i j =
      ![![(rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
        ![(βae : ℂ), (βae : ℂ)]] i j := by rfl

/-- Determinant of `covE1`. -/
theorem covE1_det (βae βar βre risFactor σBarSq : ℝ) :
    (covE1 βae βar βre risFactor σBarSq).det =
      ((βae * (βar * βre * risFactor + σBarSq) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [covE1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rhoAETilde_def, rhoAE_def]
  push_cast; ring

/-- Positive definiteness of `covE1` when `0 < β_ae` and `0 < σBarSq`. -/
theorem covE1_posDef {βae βar βre risFactor σBarSq : ℝ}
    (hβae : 0 < βae) (hβar : 0 ≤ βar) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor) (hσ : 0 < σBarSq) :
    (covE1 βae βar βre risFactor σBarSq).PosDef := by
  refine posDef_fin2_ofReal (rhoAETilde_pos hβae.le hβar hβre hris hσ) ?_
  rw [rhoAETilde_def, rhoAE_def]
  have : 0 ≤ βar * βre * risFactor := by positivity
  nlinarith

/-- Joint `3 × 3` covariance matrix of `(Ḡ_ab, Ḡ_ae, h_ae)`. -/
noncomputable def covE2 (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ), (ρ * Real.sqrt (βab * βae) : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
    ![(ρ * Real.sqrt (βab * βae) : ℂ), (βae : ℂ), (βae : ℂ)]]

/-- Definitional unfolding of `covE2`. -/
theorem covE2_def (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    covE2 ρ βab βae βar βrb βre risFactor σBarSq =
      Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ), (ρ * Real.sqrt (βab * βae) : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
        ![(ρ * Real.sqrt (βab * βae) : ℂ), (βae : ℂ), (βae : ℂ)]] := by rfl

/-- Entrywise evaluation of `covE2`. -/
@[simp, grind =]
theorem covE2_apply (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) (i j : Fin 3) :
    covE2 ρ βab βae βar βrb βre risFactor σBarSq i j =
      ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ), (ρ * Real.sqrt (βab * βae) : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (βae : ℂ)],
        ![(ρ * Real.sqrt (βab * βae) : ℂ), (βae : ℂ), (βae : ℂ)]] i j := by rfl

/-- Sylvester–Schur determinant identity for a real symmetric `3 × 3` matrix in `ℂ`:
`(a d - b²)(d f - e²) - d * det.re = (c d - b e)²`. -/
theorem covE2_schur_identity (a b c d e f : ℝ) :
    (a * d - b ^ 2) * (d * f - e ^ 2) -
      d * (Matrix.of ![![(a : ℂ), (b : ℂ), (c : ℂ)],
        ![(b : ℂ), (d : ℂ), (e : ℂ)], ![(c : ℂ), (e : ℂ), (f : ℂ)]]).det.re =
      (c * d - b * e) ^ 2 := by
  rw [Matrix.det_fin_three]; simp [Complex.mul_re, Complex.mul_im]; ring

/-- Counterexample showing that conditioning on `(Ḡ_ae, h_ae)` alone need not strictly increase
mutual information over `Ḡ_ae`: at `ρ = 1 / 2`, `β_rb = 4`, and unit remaining parameters, both
`covE1` and `covE2` are positive definite, yet `I(Ḡ_ab; (Ḡ_ae, h_ae)) = I(Ḡ_ab; Ḡ_ae)`. -/
theorem erratum3a_corollary6_haeOnly_counterexample :
    (covE1 1 1 1 1 1).PosDef ∧ (covE2 (1 / 2) 1 1 1 4 1 1 1).PosDef ∧
      (covABE (1 / 2) 1 1 1 4 1 1 1).det.re / rhoAETilde 1 1 1 1 1 =
        (covE2 (1 / 2) 1 1 1 4 1 1 1).det.re / (covE1 1 1 1 1 1).det.re ∧
      mutualInfo (properComplexGaussianScalarVecPairLaw 0
        ((covE2 (1 / 2) 1 1 1 4 1 1 1).submatrix unitSumFin2EquivFin3 unitSumFin2EquivFin3)) =
        mutualInfo (properComplexGaussianScalarPairLaw 0 0 (covABE (1 / 2) 1 1 1 4 1 1 1)) := by
  have hE1 := covE1_posDef zero_lt_one zero_le_one zero_le_one zero_le_one zero_lt_one
  have hABE : (covABE (1 / 2) 1 1 1 4 1 1 1).PosDef := covABE_posDef (by norm_num) zero_le_one
    zero_le_one zero_le_one (by norm_num) zero_le_one zero_le_one zero_lt_one
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hE2_eq : covE2 (1 / 2) 1 1 1 4 1 1 1 =
      Matrix.of ![![(6 : ℂ), (3 / 2 : ℂ), (1 / 2 : ℂ)],
        ![(3 / 2 : ℂ), (3 : ℂ), (1 : ℂ)], ![(1 / 2 : ℂ), (1 : ℂ), (1 : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [covE2_apply, rhoABTilde_def, rhoAETilde_def, rhoAB_def, rhoAE_def, rhoABAE_def,
        hsqrt4] <;> norm_num
  have hE2 : (covE2 (1 / 2) 1 1 1 4 1 1 1).PosDef := by
    rw [hE2_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
      fun z hz ↦ ?_⟩
    rw [show star z ⬝ᵥ (Matrix.of ![![(6 : ℂ), (3 / 2 : ℂ), (1 / 2 : ℂ)],
        ![(3 / 2 : ℂ), (3 : ℂ), (1 : ℂ)], ![(1 / 2 : ℂ), (1 : ℂ), (1 : ℂ)]]) *ᵥ z =
        ((3 * Complex.normSq (z 1 + z 0 / 2 + z 2 / 3) + 21 / 4 * Complex.normSq (z 0) +
          2 / 3 * Complex.normSq (z 2) : ℝ) : ℂ) by
      apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Complex.mul_re,
        Complex.mul_im, Complex.normSq_apply] <;> ring, Complex.pos_iff]
    refine ⟨?_, (Complex.ofReal_im _).symm⟩; rw [Complex.ofReal_re]
    have hs := Complex.normSq_nonneg (z 1 + z 0 / 2 + z 2 / 3)
    have h0 := Complex.normSq_nonneg (z 0); have h2 := Complex.normSq_nonneg (z 2)
    by_cases h02 : z 0 = 0 ∧ z 2 = 0
    · have hz1 : z 1 + z 0 / 2 + z 2 / 3 ≠ 0 := by
        rw [h02.1, h02.2]; simp only [zero_div, add_zero]
        exact fun h1 ↦ hz (funext fun i ↦ by fin_cases i <;> [exact h02.1; exact h1; exact h02.2])
      linarith [Complex.normSq_pos.mpr hz1]
    · rcases not_and_or.mp h02 with hz0 | hz2 <;>
        [linarith [Complex.normSq_pos.mpr hz0]; linarith [Complex.normSq_pos.mpr hz2]]
  have hdE2 : (covE2 (1 / 2) 1 1 1 4 1 1 1).det.re = 21 / 2 := by
    rw [hE2_eq, Matrix.det_fin_three]; simp; norm_num
  have hdE1 : (covE1 1 1 1 1 1).det.re = 2 := by rw [covE1_det]; norm_num
  have hdABE : (covABE (1 / 2) 1 1 1 4 1 1 1).det.re = 63 / 4 := by
    rw [covABE_det]
    simp [rhoABTilde_def, rhoAETilde_def, rhoAB_def, rhoAE_def, rhoABAE_def, hsqrt4]; norm_num
  refine ⟨hE1, hE2, by rw [hdABE, hdE2, hdE1]; norm_num [rhoAETilde_def, rhoAE_def], ?_⟩
  have hsub_inr : ((covE2 (1 / 2) 1 1 1 4 1 1 1).submatrix
      unitSumFin2EquivFin3 unitSumFin2EquivFin3).submatrix Sum.inr Sum.inr = covE1 1 1 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [mutualInfo_properComplexGaussianScalarVecPairLaw 0
      (hE2.submatrix unitSumFin2EquivFin3.injective),
    mutualInfo_properComplexGaussianScalarPairLaw 0 0 hABE,
    Matrix.det_submatrix_equiv_self unitSumFin2EquivFin3, hsub_inr, hdE1, hdE2, hdABE]
  simp [covE2_apply, covABE_apply, rhoABTilde_def, rhoAETilde_def, rhoAB_def, rhoAE_def]; norm_num

private noncomputable def dedicatedCEAggregateCovFin3
    (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (rhoAE βae βar βre risFactor : ℂ)],
    ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
      (rhoAE βae βar βre risFactor : ℂ), (rhoAE βae βar βre risFactor : ℂ)]]

/-- Joint covariance on `Unit ⊕ Fin 2` of `(Ḡ_ab, ![Ḡ_ae, G_ae])` with noiseless `G_ae`. -/
noncomputable def dedicatedCEAggregateCov (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ :=
  (dedicatedCEAggregateCovFin3 ρ βab βae βar βrb βre risFactor σBarSq).submatrix
    unitSumFin2EquivFin3 unitSumFin2EquivFin3

/-- Definitional unfolding of `dedicatedCEAggregateCov`. -/
theorem dedicatedCEAggregateCov_def (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq =
      (Matrix.of ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (rhoAE βae βar βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAE βae βar βre risFactor : ℂ), (rhoAE βae βar βre risFactor : ℂ)]]).submatrix
        unitSumFin2EquivFin3 unitSumFin2EquivFin3 := by rfl

/-- Entrywise evaluation of `dedicatedCEAggregateCov`. -/
@[simp, grind =]
theorem dedicatedCEAggregateCov_apply (ρ βab βae βar βrb βre risFactor σBarSq : ℝ)
    (i j : Unit ⊕ Fin 2) :
    dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq i j =
      ![![(rhoABTilde βab βar βrb risFactor σBarSq : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoABAE ρ βab βae βar βrb βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAETilde βae βar βre risFactor σBarSq : ℂ), (rhoAE βae βar βre risFactor : ℂ)],
        ![(rhoABAE ρ βab βae βar βrb βre risFactor : ℂ),
          (rhoAE βae βar βre risFactor : ℂ), (rhoAE βae βar βre risFactor : ℂ)]]
        (unitSumFin2EquivFin3 i) (unitSumFin2EquivFin3 j) := by rfl

/-- Determinant real part of `dedicatedCEAggregateCov`. -/
theorem dedicatedCEAggregateCov_det_re (ρ βab βae βar βrb βre risFactor σBarSq : ℝ) :
    (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq).det.re =
      σBarSq * (rhoABTilde βab βar βrb risFactor σBarSq * rhoAE βae βar βre risFactor -
        (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2) := by
  rw [dedicatedCEAggregateCov_def, Matrix.det_submatrix_equiv_self unitSumFin2EquivFin3,
    Matrix.det_fin_three]
  simp [rhoAETilde_def, Complex.mul_re, Complex.mul_im]; ring

/-- Positive-definite `dedicatedCEAggregateCov` for `0 < rhoAE`, `0 < σBarSq`, and `|ρ| ≤ 1`. -/
theorem dedicatedCEAggregateCov_posDef {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hae_pos : 0 < rhoAE βae βar βre risFactor) (hσ : 0 < σBarSq) :
    (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq).PosDef := by
  have hC := noiselessChannelCov_posSemidef hρ hβab hβae hβar hβrb hβre hris
  refine Matrix.PosDef.submatrix ?_ unitSumFin2EquivFin3.injective
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [dedicatedCEAggregateCovFin3, Matrix.conjTranspose_apply], fun z hz ↦ ?_⟩
  rw [show star z ⬝ᵥ (dedicatedCEAggregateCovFin3 ρ βab βae βar βrb βre risFactor σBarSq) *ᵥ z =
      star ![z 0, z 1 + z 2] ⬝ᵥ
        (noiselessChannelCov ρ βab βae βar βrb βre risFactor) *ᵥ ![z 0, z 1 + z 2] +
        ((σBarSq * (Complex.normSq (z 0) + Complex.normSq (z 1)) : ℝ) : ℂ) by
    apply Complex.ext <;> simp [dedicatedCEAggregateCovFin3, rhoABTilde_def, rhoAETilde_def,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three, Complex.mul_re,
      Complex.mul_im, Complex.normSq_apply] <;> ring]
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 ![z 0, z 1 + z 2]
  by_cases h01 : z 0 = 0 ∧ z 1 = 0
  · have hz2 : z 2 ≠ 0 := fun h2 ↦ hz (funext fun i ↦ by
      fin_cases i <;> [exact h01.1; exact h01.2; exact h2])
    rw [show star ![z 0, z 1 + z 2] ⬝ᵥ
        (noiselessChannelCov ρ βab βae βar βrb βre risFactor) *ᵥ ![z 0, z 1 + z 2] +
        ((σBarSq * (Complex.normSq (z 0) + Complex.normSq (z 1)) : ℝ) : ℂ) =
        ((rhoAE βae βar βre risFactor * Complex.normSq (z 2) : ℝ) : ℂ) by
      rw [h01.1, h01.2]; apply Complex.ext <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring, Complex.pos_iff]
    exact ⟨mul_pos hae_pos (Complex.normSq_pos.mpr hz2), (Complex.ofReal_im _).symm⟩
  · have hnsq : 0 < Complex.normSq (z 0) + Complex.normSq (z 1) := by
      rcases not_and_or.mp h01 with h0 | h1 <;>
        [exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _);
         exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)]
    refine add_pos_of_nonneg_of_pos h1 ?_
    rw [Complex.pos_iff]; exact ⟨mul_pos hσ hnsq, (Complex.ofReal_im _).symm⟩

/-- Strict secrecy-leakage increase (in `ℝ≥0∞` and in bits) when Eve observes her noiseless
aggregate channel `G_ae` alongside `Ḡ_ae`, whenever `rhoABAE ≠ 0` and `0 < σBarSq`. -/
theorem corollary6_dedicatedCE_aggregate_strict_leakage
    {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hae_pos : 0 < rhoAE βae βar βre risFactor) (hσ : 0 < σBarSq)
    (hcorr : rhoABAE ρ βab βae βar βrb βre risFactor ≠ 0) :
    mutualInfo (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor σBarSq)) <
      mutualInfo (properComplexGaussianScalarVecPairLaw 0
        (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq)) ∧
    (mutualInfo (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor σBarSq))).toReal / Real.log 2 <
      (mutualInfo (properComplexGaussianScalarVecPairLaw 0
        (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq))).toReal /
        Real.log 2 := by
  have hpdABE := covABE_posDef hρ hβab hβae hβar hβrb hβre hris hσ
  have hpdCE := dedicatedCEAggregateCov_posDef hρ hβab hβae hβar hβrb hβre hris hae_pos hσ
  have habT := rhoABTilde_pos hβab hβar hβrb hris hσ
  have haeT := rhoAETilde_pos hβae hβar hβre hris hσ
  have hdABE := covABE_det_re_pos hρ hβab hβae hβar hβrb hβre hris hσ
  have hcs := rhoABAE_sq_le_mul_of_abs_le_one hρ hβab hβae hβar hβrb hβre hris
  have hdCE_inner : 0 < rhoABTilde βab βar βrb risFactor σBarSq * rhoAE βae βar βre risFactor -
      (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 := by rw [rhoABTilde_def]; nlinarith
  have hsub_det : ((dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq).submatrix
      Sum.inr Sum.inr).det.re = σBarSq * rhoAE βae βar βre risFactor := by
    rw [Matrix.det_fin_two]; simp [rhoAETilde_def, Complex.mul_re]; ring
  have hlt_real : (mutualInfo (properComplexGaussianScalarPairLaw 0 0
        (covABE ρ βab βae βar βrb βre risFactor σBarSq))).toReal <
      (mutualInfo (properComplexGaussianScalarVecPairLaw 0
        (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq))).toReal := by
    rw [toReal_mutualInfo_properComplexGaussianScalarPairLaw 0 0 hpdABE,
      toReal_mutualInfo_properComplexGaussianScalarVecPairLaw 0 hpdCE,
      covABE_det, dedicatedCEAggregateCov_det_re, hsub_det]
    simp only [covABE_apply, dedicatedCEAggregateCov_apply, unitSumFin2EquivFin3_apply,
      Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_re]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ hdABE (mul_pos hσ hdCE_inner)]
    have hb2 : 0 < (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 := sq_pos_of_ne_zero hcorr
    have hdiff : σBarSq * (rhoABTilde βab βar βrb risFactor σBarSq *
        (rhoABAE ρ βab βae βar βrb βre risFactor) ^ 2 * σBarSq) > 0 := by positivity
    rw [rhoAETilde_def] at *; nlinarith
  exact ⟨(ENNReal.toReal_lt_toReal
      (mutualInfo_properComplexGaussianScalarPairLaw_ne_top 0 0 hpdABE)
      (mutualInfo_properComplexGaussianScalarVecPairLaw_ne_top 0 hpdCE)).mp hlt_real,
    div_lt_div_of_pos_right hlt_real (Real.log_pos (by norm_num))⟩

/-- Strict secrecy-leakage inequality when Eve obtains individual channel knowledge
`(h_ae, h_ar, h_re)` from dedicated channel estimation alongside `Ḡ_ae`. -/
theorem corollary6_dedicatedCE_strict_leakage {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {G_ab G_ae h_ae : Ω → ℂ} {h_ar h_re : Ω → Fin N → ℂ} (θ : Fin N → ℝ)
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hae_pos : 0 < rhoAE βae βar βre risFactor) (hσ : 0 < σBarSq)
    (hcorr : rhoABAE ρ βab βae βar βrb βre risFactor ≠ 0)
    (hhae : AEMeasurable h_ae P) (hhar : AEMeasurable h_ar P) (hhre : AEMeasurable h_re P)
    (hLaw : HasLaw (fun ω ↦ (G_ab ω, ![G_ae ω, aggregateChannel (h_ae ω) (h_ar ω) (h_re ω) θ]))
      (properComplexGaussianScalarVecPairLaw 0
        (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq)) P) :
    mutualInfoRV G_ab G_ae P <
      mutualInfoRV G_ab (fun ω ↦ (G_ae ω, h_ae ω, h_ar ω, h_re ω)) P := by
  have : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hpdCE := dedicatedCEAggregateCov_posDef hρ hβab hβae hβar hβrb hβre hris hae_pos hσ
  have hGab : AEMeasurable G_ab P := measurable_fst.comp_aemeasurable hLaw.aemeasurable
  have hGae : AEMeasurable G_ae P :=
    ((measurable_pi_apply 0).comp measurable_snd).comp_aemeasurable hLaw.aemeasurable
  have hmap_abe : P.map (fun ω ↦ (G_ab ω, G_ae ω)) =
      properComplexGaussianScalarPairLaw 0 0 (covABE ρ βab βae βar βrb βre risFactor σBarSq) := by
    have hm1 : Measurable (Prod.map (id : ℂ → ℂ) (fun v : Fin 2 → ℂ ↦ v 0)) :=
      measurable_id.prodMap (measurable_pi_apply 0)
    have hm2 : Measurable (fun z : Unit ⊕ Fin 2 → ℂ ↦ (z (Sum.inl ()), z ∘ Sum.inr)) :=
      (measurable_pi_apply (Sum.inl ())).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inr j))
    have hm3 : Measurable (fun w : Fin 2 → ℂ ↦ (w 0, w 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hm4 : Measurable (fun z : Unit ⊕ Fin 2 → ℂ ↦ z ∘ ![Sum.inl (), Sum.inr 0]) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (![Sum.inl (), Sum.inr 0] k)
    rw [show (fun ω ↦ (G_ab ω, G_ae ω)) = Prod.map id (fun v : Fin 2 → ℂ ↦ v 0) ∘
          fun ω ↦ (G_ab ω, ![G_ae ω, aggregateChannel (h_ae ω) (h_ar ω) (h_re ω) θ]) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm1.aemeasurable hLaw.aemeasurable,
      hLaw.map_eq, properComplexGaussianScalarVecPairLaw_def, Measure.map_map hm1 hm2,
      show (Prod.map (id : ℂ → ℂ) (fun v : Fin 2 → ℂ ↦ v 0)) ∘
          (fun z : Unit ⊕ Fin 2 → ℂ ↦ (z (Sum.inl ()), z ∘ Sum.inr)) =
          (fun w : Fin 2 → ℂ ↦ (w 0, w 1)) ∘
            (fun z : Unit ⊕ Fin 2 → ℂ ↦ z ∘ ![Sum.inl (), Sum.inr 0]) from rfl,
      ← Measure.map_map hm3 hm4, map_comp_properComplexGaussianMeasure 0 hpdCE.posSemidef,
      show (0 : Unit ⊕ Fin 2 → ℂ) ∘ ![Sum.inl (), Sum.inr 0] = ![(0 : ℂ), 0] from
        funext fun k ↦ by fin_cases k <;> rfl, properComplexGaussianScalarPairLaw_def]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> rfl
  let g : ℂ × ℂ × (Fin N → ℂ) × (Fin N → ℂ) → (Fin 2 → ℂ) :=
    fun q ↦ ![q.1, aggregateChannel q.2.1 q.2.2.1 q.2.2.2 θ]
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · simp only [g, aggregateChannel_eq_sum]
      refine (measurable_fst.comp measurable_snd).add (Finset.measurable_sum _ fun n _ ↦ ?_)
      have hm_ar : Measurable (fun q : ℂ × ℂ × (Fin N → ℂ) × (Fin N → ℂ) ↦ q.2.2.1 n) :=
        (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hm_re : Measurable (fun q : ℂ × ℂ × (Fin N → ℂ) × (Fin N → ℂ) ↦ q.2.2.2 n) :=
        (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact ((Complex.continuous_conj.measurable.comp hm_ar).mul measurable_const).mul hm_re
  have hlt := (corollary6_dedicatedCE_aggregate_strict_leakage hρ hβab hβae hβar hβrb hβre hris
    hae_pos hσ hcorr).1
  rw [← hmap_abe, ← mutualInfoRV_def, ← hLaw.map_eq, ← mutualInfoRV_def] at hlt
  exact hlt.trans_le (mutualInfoRV_comp_le hGab (hGae.prodMk (hhae.prodMk (hhar.prodMk hhre)))
    measurable_id hg)

/-- Base-2 (bits) form of `corollary6_dedicatedCE_strict_leakage` when finite. -/
theorem corollary6_dedicatedCE_strict_leakage_bits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {G_ab G_ae h_ae : Ω → ℂ} {h_ar h_re : Ω → Fin N → ℂ} (θ : Fin N → ℝ)
    {P : Measure Ω} {ρ βab βae βar βrb βre risFactor σBarSq : ℝ}
    (hρ : |ρ| ≤ 1) (hβab : 0 ≤ βab) (hβae : 0 ≤ βae) (hβar : 0 ≤ βar)
    (hβrb : 0 ≤ βrb) (hβre : 0 ≤ βre) (hris : 0 ≤ risFactor)
    (hae_pos : 0 < rhoAE βae βar βre risFactor) (hσ : 0 < σBarSq)
    (hcorr : rhoABAE ρ βab βae βar βrb βre risFactor ≠ 0)
    (hhae : AEMeasurable h_ae P) (hhar : AEMeasurable h_ar P) (hhre : AEMeasurable h_re P)
    (hLaw : HasLaw (fun ω ↦ (G_ab ω, ![G_ae ω, aggregateChannel (h_ae ω) (h_ar ω) (h_re ω) θ]))
      (properComplexGaussianScalarVecPairLaw 0
        (dedicatedCEAggregateCov ρ βab βae βar βrb βre risFactor σBarSq)) P)
    (hfin : mutualInfoRV G_ab (fun ω ↦ (G_ae ω, h_ae ω, h_ar ω, h_re ω)) P ≠ ∞) :
    (mutualInfoRV G_ab G_ae P).toReal / Real.log 2 <
      (mutualInfoRV G_ab (fun ω ↦ (G_ae ω, h_ae ω, h_ar ω, h_re ω)) P).toReal / Real.log 2 := by
  have hlt := corollary6_dedicatedCE_strict_leakage θ hρ hβab hβae hβar hβrb hβre hris hae_pos hσ
    hcorr hhae hhar hhre hLaw
  exact div_lt_div_of_pos_right ((ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) hfin).mpr hlt)
    (Real.log_pos (by norm_num))

end SecrecyLeakage

end Papers.arxiv_2409_15303
