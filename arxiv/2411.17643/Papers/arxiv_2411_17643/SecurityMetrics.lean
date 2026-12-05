module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehia Lalili, Toufik Bouden, Morad Grimes,
   Abderrazek Lachouri, "A robust image encryption scheme based on new 4-D hyperchaotic system
   and elliptic curve", arXiv:2411.17643, https://arxiv.org/abs/2411.17643. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17643/README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Cslib.Probability.PMF
public import Papers.arxiv_2411_17643.EllipticCurveCrypto
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Security Metrics & Confusion–Diffusion Architecture (arXiv:2411.17643, §§3, 4.3–4.5)

This module formalizes the mathematical security metrics and two-stage confusion–diffusion
structure used in Lalili–Bouden–Grimes–Lachouri (`arXiv:2411.17643`):

1. **Pearson correlation coefficient** (Section 4.4, `main.tex:250–261`, Eqs. (17)–(19)):
   empirical mean `E(x)`, variance `D(x)`, covariance, and correlation `r_{x,y}`, bridged
   directly to Mathlib's `ProbabilityTheory.variance` / `ProbabilityTheory.covariance` under
   `Cslib.Probability.PMF.uniformOfFintype (Fin N)`.
2. **Differential-attack metrics NPCR and UACI** (Section 4.5, `main.tex:271–325`,
   Eqs. (20)–(23)): including the compiling counterexample for the literal Eq. (22) typo
   (`main.tex:308–312`, where both branches of `D_{R,G,B}(i, j)` are printed as `0`), the
   standard repaired `0`/`1` indicator, exact bounds, sharp coupling `NPCR / 255 ≤ UACI ≤ NPCR`,
   single-pixel perturbation formulas (Eq. (23)), and exact uniform-random ideal expectations
   (`E[NPCR] = 6375 / 64 = 99.609375%`, `E[UACI] = 6425 / 192 ≈ 33.46354%`).
3. **Two-stage confusion–diffusion architecture & histogram invariance** (Sections 3 & 4.3,
   `main.tex:200–202, 247–248`): pixel-permutation confusion preserves exact pixel histograms,
   and composing permutation confusion with per-pixel ECC ElGamal diffusion (Section 2.5)
   yields a lossless invertible cryptosystem, instantiated unconditionally on Table 1's own
   elliptic curve `E_{123457}(5376, 2438)`.

## Main definitions

* `sampleMean`, `sampleVar`, `sampleCov`, `pearsonCorr`: Eqs. (17)–(19).
* `ImageChannel`: 8-bit `W × H` image color channel `Fin W → Fin H → Fin 256`.
* `pixelDiffLiteral`, `npcrLiteral`: literal printed Eq. (22) and resulting NPCR.
* `pixelDiff`, `npcr`, `uaci`: repaired standard NPCR and UACI metrics (Eqs. (20)–(22)).
* `pixelHistogram`, `confuseImage`, `twoStageEncrypt`, `twoStageDecrypt`, `paperPixelEncode`:
  histogram, permutation confusion, and two-stage ECC confusion–diffusion scheme.

## Main results

* `sampleMean_eq_integral`, `sampleCov_eq_covariance`, `sampleVar_eq_variance`: bridge to
  Mathlib `ProbabilityTheory` and `Cslib.Probability.PMF.uniformOfFintype`.
* `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `pearsonCorr_affine_left`,
  `abs_pearsonCorr_eq_one_iff`: Cauchy–Schwarz bound, affine invariance, and equality
  characterization for Eq. (17).
* `npcrLiteral_eq_zero`, `npcrLiteral_refutes_distinct_nonzero`: formal refutation of the
  literal Eq. (22) typo (`main.tex:308–312`).
* `npcr_nonneg`, `npcr_le_hundred`, `npcr_eq_zero_iff`, `npcr_eq_hundred_iff`,
  `uaci_nonneg`, `uaci_le_hundred`, `uaci_eq_zero_iff`, `uaci_eq_hundred_iff`,
  `npcr_div_255_le_uaci`, `uaci_le_npcr`: complete range and coupling theory of Eqs. (20)–(21).
* `npcr_perturbPixel`, `uaci_perturbPixel_succ`, `expected_npcr_uniform`,
  `expected_uaci_uniform`: single-pixel differential values (Eq. (23)) and exact ideal
  expectations behind `main.tex:314` and Table 3.
* `pixelHistogram_confuseImage`, `twoStageDecrypt_twoStageEncrypt`,
  `paperTwoStage_roundtrip_witness`: histogram invariance of confusion and lossless
  end-to-end two-stage decryption on Table 1's curve `E_{123457}(5376, 2438)`.
-/

public section

namespace Papers.arxiv_2411_17643

open Finset MeasureTheory ProbabilityTheory

/-! ### Section 4.4: Empirical Mean, Variance, Covariance & Pearson Correlation (Eqs. (17)–(19)) -/

/-- Empirical mean `E(x) = (1 / N) ∑ᵢ xᵢ` (Eq. (18), `main.tex:256`). -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i

/-- Empirical variance `D(x) = (1 / N) ∑ᵢ (xᵢ - E(x))²` (Eq. (19), `main.tex:259`). -/
noncomputable def sampleVar {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) ^ 2

/-- Empirical covariance `E((x - E(x))(y - E(y)))` (numerator of Eq. (17), `main.tex:253`). -/
noncomputable def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Pearson correlation coefficient `r_{x,y} = E((x - E(x))(y - E(y))) / √(D(x) D(y))`
(Eq. (17), `main.tex:253`). -/
noncomputable def pearsonCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleVar x * sampleVar y)

section EmpiricalBridge

/-- Discrete measurable space on `Fin N` for finite uniform empirical averages. -/
local instance instMeasurableSpaceFin (N : ℕ) : MeasurableSpace (Fin N) := ⊤

/-- Every subset of `Fin N` is measurable under `instMeasurableSpaceFin`. -/
local instance instDiscreteMeasurableSpaceFin (N : ℕ) : DiscreteMeasurableSpace (Fin N) :=
  ⟨fun _ ↦ trivial⟩

private lemma uniform_measure_real_singleton {N : ℕ} [NeZero N] (i : Fin N) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure.real {i} = (1 / (N : ℝ)) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- Bridge to Mathlib `MeasureTheory.integral` and `Cslib.Probability.PMF.uniformOfFintype`:
Eq. (18)'s `sampleMean x` equals the expectation `∫ i, x i` under the uniform probability
measure on `Fin N`. -/
theorem sampleMean_eq_integral {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    sampleMean x =
      ∫ i, x i ∂(Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure := by
  have hint : Integrable x (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure :=
    Integrable.of_finite
  rw [MeasureTheory.integral_fintype hint]
  simp only [uniform_measure_real_singleton, smul_eq_mul, ← mul_sum, sampleMean]

/-- Bridge to Mathlib `ProbabilityTheory.covariance`: the numerator of Eq. (17) equals
`cov[x, y; μ]` under `μ = (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure`. -/
theorem sampleCov_eq_covariance {N : ℕ} [NeZero N] (x y : Fin N → ℝ) :
    sampleCov x y =
      cov[x, y; (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure] := by
  have hint : Integrable
      (fun i ↦
        (x i - ∫ j, x j ∂(Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure) *
        (y i - ∫ j, y j ∂(Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure))
      (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure :=
    Integrable.of_finite
  rw [ProbabilityTheory.covariance, MeasureTheory.integral_fintype hint]
  simp only [uniform_measure_real_singleton, smul_eq_mul, ← mul_sum, ← sampleMean_eq_integral,
    sampleCov]

/-- Bridge to Mathlib `ProbabilityTheory.variance`: Eq. (19)'s `sampleVar x` equals
`Var[x; μ]` under `μ = (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure`. -/
theorem sampleVar_eq_variance {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    sampleVar x =
      Var[x; (Cslib.Probability.PMF.uniformOfFintype (Fin N)).toMeasure] := by
  rw [← ProbabilityTheory.covariance_self (Measurable.of_discrete.aemeasurable),
    ← sampleCov_eq_covariance, sampleCov, sampleVar]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end EmpiricalBridge

/-- Symmetry of empirical covariance. -/
theorem sampleCov_comm {N : ℕ} (x y : Fin N → ℝ) : sampleCov x y = sampleCov y x := by
  simp only [sampleCov, mul_comm (x _ - sampleMean x)]

/-- Empirical self-covariance equals empirical variance. -/
theorem sampleCov_self {N : ℕ} (x : Fin N → ℝ) : sampleCov x x = sampleVar x := by
  simp only [sampleCov, sampleVar, sq]

/-- Empirical variance `D(x)` is always nonnegative. -/
theorem sampleVar_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleVar x := by
  unfold sampleVar
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Centered deviations sum to zero when `0 < N`. -/
private lemma sum_sub_sampleMean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    ∑ i : Fin N, (x i - sampleMean x) = 0 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sampleMean]
  field_simp [hNr]
  ring

/-- Standard algebraic variance identity `D(x) = E(x²) - E(x)²` for `0 < N`. -/
theorem sampleVar_eq_mean_sq_sub_sq_mean {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    sampleVar x = sampleMean (fun i ↦ x i ^ 2) - (sampleMean x) ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hsum :
      ∑ i : Fin N, (x i - sampleMean x) ^ 2 =
        (∑ i : Fin N, x i ^ 2) - (N : ℝ) * (sampleMean x) ^ 2 := by
    calc
      ∑ i : Fin N, (x i - sampleMean x) ^ 2
          = ∑ i : Fin N, (x i ^ 2 - 2 * sampleMean x * x i + (sampleMean x) ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (∑ i : Fin N, x i ^ 2) - 2 * sampleMean x * (∑ i : Fin N, x i) +
            (N : ℝ) * (sampleMean x) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin N, x i ^ 2) - (N : ℝ) * (sampleMean x) ^ 2 := by
        have hmean : ∑ i : Fin N, x i = (N : ℝ) * sampleMean x := by
          simp only [sampleMean]
          field_simp [hNr]
        rw [hmean]
        ring
  rw [sampleVar, hsum]
  simp only [sampleMean]
  field_simp [hNr]

/-- Empirical variance vanishes if and only if the sample is constant (for `0 < N`).
This guards the denominator `√(D(x) D(y))` in Eq. (17). -/
theorem sampleVar_eq_zero_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    sampleVar x = 0 ↔ ∀ i j : Fin N, x i = x j := by
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  constructor
  · intro hvar
    have hsum : ∑ i : Fin N, (x i - sampleMean x) ^ 2 = 0 :=
      (mul_eq_zero.mp hvar).resolve_left (ne_of_gt hpos)
    have hterm : ∀ i : Fin N, x i = sampleMean x := by
      intro i
      have hsq : (x i - sampleMean x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hsq]
    intro i j
    rw [hterm i, hterm j]
  · intro hconst
    let i0 : Fin N := ⟨0, hN⟩
    have hmean : sampleMean x = x i0 := by
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      simp only [sampleMean, Finset.sum_congr rfl fun i _ ↦ hconst i i0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNr]
    have hzero : ∀ i : Fin N, (x i - x i0) ^ 2 = 0 := fun i ↦ by
      rw [hconst i i0, sub_self, zero_pow (by norm_num)]
    simp only [sampleVar, hmean, hzero, Finset.sum_const_zero, mul_zero]

/-- Cauchy–Schwarz inequality for empirical covariance:
`|sampleCov x y| ≤ √(sampleVar x * sampleVar y)`. -/
theorem abs_sampleCov_le_sqrt_mul {N : ℕ} (x y : Fin N → ℝ) :
    |sampleCov x y| ≤ Real.sqrt (sampleVar x * sampleVar y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ x i - sampleMean x) (fun i ↦ y i - sampleMean y)
  have hsq : (sampleCov x y) ^ 2 ≤ sampleVar x * sampleVar y := by
    simp only [sampleCov, sampleVar]
    calc
      ((1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2
          = (1 / (N : ℝ)) ^ 2 *
              (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ)) ^ 2 *
            ((∑ i : Fin N, (x i - sampleMean x) ^ 2) *
              (∑ i : Fin N, (y i - sampleMean y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) ^ 2) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - sampleMean y) ^ 2) := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Boundedness of Pearson correlation** (Eq. (17)): `|r_{x,y}| ≤ 1` for all non-degenerate
(and even general) sample vectors `x, y : Fin N → ℝ`. -/
theorem abs_pearsonCorr_le_one {N : ℕ} (x y : Fin N → ℝ) :
    |pearsonCorr x y| ≤ 1 := by
  rw [pearsonCorr, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hden : Real.sqrt (sampleVar x * sampleVar y) = 0
  · rw [hden, div_zero]
    norm_num
  · have hpos : 0 < Real.sqrt (sampleVar x * sampleVar y) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
    exact (div_le_one hpos).mpr (abs_sampleCov_le_sqrt_mul x y)

/-- Symmetry of Pearson correlation: `r_{x,y} = r_{y,x}`. -/
theorem pearsonCorr_comm {N : ℕ} (x y : Fin N → ℝ) :
    pearsonCorr x y = pearsonCorr y x := by
  simp only [pearsonCorr, sampleCov_comm, mul_comm (sampleVar x)]

/-- Self-correlation equals `1` for any non-constant sample (`0 < sampleVar x`). -/
theorem pearsonCorr_self {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVar x) :
    pearsonCorr x x = 1 := by
  rw [pearsonCorr, sampleCov_self, Real.sqrt_mul_self (le_of_lt hx), div_self (ne_of_gt hx)]

/-- Sign reversal under negation: `r_{x, -y} = -r_{x, y}`. -/
theorem pearsonCorr_neg_right {N : ℕ} (x y : Fin N → ℝ) :
    pearsonCorr x (-y) = -pearsonCorr x y := by
  have hmean : sampleMean (-y) = -sampleMean y := by
    simp only [sampleMean, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]
  have hcov : sampleCov x (-y) = -sampleCov x y := by
    simp only [sampleCov, Pi.neg_apply, hmean]
    have hsum :
        ∑ i : Fin N, (x i - sampleMean x) * (-y i - -sampleMean y) =
          -(∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, mul_neg]
  have hvar : sampleVar (-y) = sampleVar y := by
    simp only [sampleVar, Pi.neg_apply, hmean]
    congr 1
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [pearsonCorr, hcov, hvar, neg_div, ← pearsonCorr]

/-- Anti-correlation of a non-constant sample with its negation: `r_{x, -x} = -1`. -/
theorem pearsonCorr_self_neg {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVar x) :
    pearsonCorr x (-x) = -1 := by
  rw [pearsonCorr_neg_right, pearsonCorr_self hx]

/-- Positive affine invariance of Pearson correlation: for `α > 0` and any `β : ℝ`,
`r_{α x + β, y} = r_{x, y}`. -/
theorem pearsonCorr_affine_left {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    pearsonCorr (fun i ↦ α * x i + β) y = pearsonCorr x y := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hmean : sampleMean (fun i ↦ α * x i + β) = α * sampleMean x + β := by
    simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNr]
  have hcov : sampleCov (fun i ↦ α * x i + β) y = α * sampleCov x y := by
    simp only [sampleCov, hmean]
    have hsum :
        ∑ i : Fin N, (α * x i + β - (α * sampleMean x + β)) * (y i - sampleMean y) =
          α * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring
  have hvar : sampleVar (fun i ↦ α * x i + β) = α ^ 2 * sampleVar x := by
    simp only [sampleVar, hmean]
    have hsum :
        ∑ i : Fin N, (α * x i + β - (α * sampleMean x + β)) ^ 2 =
          α ^ 2 * ∑ i : Fin N, (x i - sampleMean x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring
  rw [pearsonCorr, hcov, hvar, mul_assoc, Real.sqrt_mul (sq_nonneg α),
    Real.sqrt_sq (le_of_lt hα), mul_div_mul_left _ _ (ne_of_gt hα), ← pearsonCorr]

/-- Sharp equality characterization of Cauchy–Schwarz for Pearson correlation:
for non-constant samples (`0 < sampleVar x`, `0 < sampleVar y`), `|r_{x,y}| = 1` if and only
if `y` is a non-constant affine function of `x`. -/
theorem abs_pearsonCorr_eq_one_iff {N : ℕ} (hN : 0 < N) {x y : Fin N → ℝ}
    (hx : 0 < sampleVar x) (hy : 0 < sampleVar y) :
    |pearsonCorr x y| = 1 ↔ ∃ α ≠ 0, ∃ β : ℝ, ∀ i : Fin N, y i = α * x i + β := by
  have hprod : 0 < sampleVar x * sampleVar y := mul_pos hx hy
  have hsqrt : 0 < Real.sqrt (sampleVar x * sampleVar y) := Real.sqrt_pos.mpr hprod
  constructor
  · intro h1
    have hcov_sq : (sampleCov x y) ^ 2 = sampleVar x * sampleVar y := by
      have habs : |sampleCov x y| = Real.sqrt (sampleVar x * sampleVar y) := by
        rw [pearsonCorr, abs_div, abs_of_nonneg (le_of_lt hsqrt), div_eq_one_iff_eq
          (ne_of_gt hsqrt)] at h1
        exact h1
      have := congrArg (· ^ 2) habs
      simpa [sq_abs, Real.sq_sqrt (le_of_lt hprod)] using this
    let α : ℝ := sampleCov x y / sampleVar x
    have hα : α ≠ 0 := by
      intro h0
      have hcov0 : sampleCov x y = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hx)
      rw [hcov0, zero_pow (by norm_num : 2 ≠ 0)] at hcov_sq
      linarith
    let β : ℝ := sampleMean y - α * sampleMean x
    refine ⟨α, hα, β, fun i ↦ ?_⟩
    have hres_sum :
        ∑ j : Fin N, ((y j - sampleMean y) - α * (x j - sampleMean x)) ^ 2 = 0 := by
      have hNr : (0 : ℝ) < 1 / (N : ℝ) := by positivity
      have hexp :
          (1 / (N : ℝ)) *
              ∑ j : Fin N, ((y j - sampleMean y) - α * (x j - sampleMean x)) ^ 2 =
            sampleVar y - 2 * α * sampleCov x y + α ^ 2 * sampleVar x := by
        have h1' :
            ∑ j : Fin N, ((y j - sampleMean y) - α * (x j - sampleMean x)) ^ 2 =
              (∑ j : Fin N, (y j - sampleMean y) ^ 2) -
                2 * α * (∑ j : Fin N, (x j - sampleMean x) * (y j - sampleMean y)) +
                α ^ 2 * (∑ j : Fin N, (x j - sampleMean x) ^ 2) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1', sampleVar, sampleVar, sampleCov]
        ring
      have hzero : sampleVar y - 2 * α * sampleCov x y + α ^ 2 * sampleVar x = 0 := by
        dsimp only [α]
        have hxne : sampleVar x ≠ 0 := ne_of_gt hx
        field_simp [hxne]
        linarith
      rw [hzero] at hexp
      exact (mul_eq_zero.mp hexp).resolve_left (ne_of_gt hNr)
    have hterm : ((y i - sampleMean y) - α * (x i - sampleMean x)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hres_sum i (Finset.mem_univ i)
    have hlin : (y i - sampleMean y) - α * (x i - sampleMean x) = 0 := sq_eq_zero_iff.mp hterm
    dsimp only [β]
    linarith
  · rintro ⟨α, hα, β, haff⟩
    have hy_eq : y = fun i ↦ α * x i + β := funext haff
    rw [hy_eq, pearsonCorr_comm]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hpos' : 0 < -α := neg_pos.mpr hneg
      have hneg_eq : (fun i ↦ α * x i + β) = -(fun i ↦ (-α) * x i + (-β)) := by
        ext i; simp; ring
      rw [hneg_eq, pearsonCorr_comm, pearsonCorr_neg_right, pearsonCorr_comm,
        pearsonCorr_affine_left hN x x hpos' (-β), pearsonCorr_self hx, abs_neg, abs_one]
    · rw [pearsonCorr_affine_left hN x x hpos β, pearsonCorr_self hx, abs_one]

/-- Non-vacuity witness for Section 4.4: concrete non-constant 3-pixel samples with strictly
positive variances and strictly interior correlation `|r_{x,y}| < 1`. -/
theorem pearsonCorr_nonvacuity_witness :
    let x : Fin 3 → ℝ := ![1, 2, 4]
    let y : Fin 3 → ℝ := ![2, 5, 3]
    0 < sampleVar x ∧ 0 < sampleVar y ∧ |pearsonCorr x y| < 1 := by
  intro x y
  have hmx : sampleMean x = 7 / 3 := by
    simp only [sampleMean, Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hmy : sampleMean y = 10 / 3 := by
    simp only [sampleMean, Fin.sum_univ_three, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hvx : sampleVar x = 14 / 9 := by
    simp only [sampleVar, hmx, Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hvy : sampleVar y = 14 / 9 := by
    simp only [sampleVar, hmy, Fin.sum_univ_three, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hcov : sampleCov x y = 2 / 9 := by
    simp only [sampleCov, hmx, hmy, Fin.sum_univ_three, x, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  refine ⟨by rw [hvx]; norm_num, by rw [hvy]; norm_num, ?_⟩
  rw [pearsonCorr, hcov, hvx, hvy, Real.sqrt_mul_self (by norm_num)]
  norm_num

/-! ### Section 4.5: Differential Attack Metrics — NPCR & UACI (Eqs. (20)–(23)) -/

/-- An 8-bit `W × H` digital image color channel (`R`, `G`, or `B`), taking pixel intensities
in `{0, 1, …, 255}`. -/
abbrev ImageChannel (W H : ℕ) : Type := Fin W → Fin H → Fin 256

/-- Literal printed pixel-difference indicator `D_{R,G,B}(i, j)` in Eq. (22)
(`main.tex:308–312`), where both branches `C₂(i, j) = C₁(i, j)` and `C₂(i, j) ≠ C₁(i, j)`
are printed as `0`. -/
def pixelDiffLiteral {W H : ℕ} (C₁ C₂ : ImageChannel W H) (i : Fin W) (j : Fin H) : ℝ :=
  if C₂ i j = C₁ i j then 0 else 0

/-- NPCR computed using the literal printed Eq. (22) (`main.tex:296, 308–312`). -/
noncomputable def npcrLiteral {W H : ℕ} (C₁ C₂ : ImageChannel W H) : ℝ :=
  (∑ i : Fin W, ∑ j : Fin H, pixelDiffLiteral C₁ C₂ i j) / ((W : ℝ) * H) * 100

/-- **Refutation of literal Eq. (22)** (`main.tex:308–312`): because both branches of the
printed piecewise formula `D_{R,G,B}(i, j)` equal `0`, `npcrLiteral` vanishes identically
for every image dimension `(W, H)` and every pair of cipher channels `(C₁, C₂)`. -/
theorem npcrLiteral_eq_zero {W H : ℕ} (C₁ C₂ : ImageChannel W H) :
    npcrLiteral C₁ C₂ = 0 := by
  simp [npcrLiteral, pixelDiffLiteral]

/-- Standard repaired pixel-difference indicator `D_{R,G,B}(i, j)` for Eq. (22):
`0` if `C₂(i, j) = C₁(i, j)` and `1` if `C₂(i, j) ≠ C₁(i, j)`, matching the prose
definition ("how many pixels are different", `main.tex:276`) and Table 3 (`main.tex:341`). -/
def pixelDiff {W H : ℕ} (C₁ C₂ : ImageChannel W H) (i : Fin W) (j : Fin H) : ℝ :=
  if C₂ i j = C₁ i j then 0 else 1

/-- Number of Pixels Change Rate `NPCR_{R,G,B}` (Eq. (20), `main.tex:296`, using the
repaired `0`/`1` indicator `pixelDiff`). -/
noncomputable def npcr {W H : ℕ} (C₁ C₂ : ImageChannel W H) : ℝ :=
  (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / ((W : ℝ) * H) * 100

/-- Unified Average Changing Intensity `UACI_{R,G,B}` (Eq. (21), `main.tex:300–305`). -/
noncomputable def uaci {W H : ℕ} (C₁ C₂ : ImageChannel W H) : ℝ :=
  (1 / ((W : ℝ) * H)) *
    (∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) * 100

/-- Compiling counterexample for `## Formalization Notes` (Eq. (22), `main.tex:308–312`):
on two `256 × 256` channels that differ at every pixel (`0` vs `1`), the literal Eq. (22)
produces `npcrLiteral = 0` (contradicting the prose definition and Table 3), whereas the
repaired `0`/`1` indicator yields `npcr = 100`. -/
theorem npcrLiteral_refutes_distinct_nonzero :
    let C₁ : ImageChannel 256 256 := fun _ _ ↦ ⟨0, by decide⟩
    let C₂ : ImageChannel 256 256 := fun _ _ ↦ ⟨1, by decide⟩
    C₁ ≠ C₂ ∧ npcrLiteral C₁ C₂ = 0 ∧ npcr C₁ C₂ = 100 := by
  intro C₁ C₂
  refine ⟨?_, npcrLiteral_eq_zero C₁ C₂, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [C₁, C₂] at h0
  · have hdiff : ∀ (i j : Fin 256), pixelDiff C₁ C₂ i j = 1 := by
      intro i j
      simp [pixelDiff, C₁, C₂]
    simp only [npcr, hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    norm_num

/-- `0 ≤ npcr C₁ C₂`. -/
theorem npcr_nonneg {W H : ℕ} (C₁ C₂ : ImageChannel W H) : 0 ≤ npcr C₁ C₂ := by
  unfold npcr
  have hsum : 0 ≤ ∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      unfold pixelDiff; split_ifs <;> norm_num
  positivity

/-- `npcr C₁ C₂ ≤ 100`. -/
theorem npcr_le_hundred {W H : ℕ} (C₁ C₂ : ImageChannel W H) : npcr C₁ C₂ ≤ 100 := by
  unfold npcr
  by_cases hWH : (W : ℝ) * H = 0
  · rw [hWH, div_zero, zero_mul]; norm_num
  · have hpos : 0 < (W : ℝ) * H := lt_of_le_of_ne (by positivity) (Ne.symm hWH)
    have hsum : ∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j ≤ (W : ℝ) * H := by
      calc
        ∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j
            ≤ ∑ _i : Fin W, ∑ _j : Fin H, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
            unfold pixelDiff; split_ifs <;> norm_num
        _ = (W : ℝ) * H := by
          simp [Finset.sum_const, Fintype.card_fin]
    have hdiv : (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / ((W : ℝ) * H) ≤ 1 :=
      (div_le_one hpos).mpr hsum
    linarith

/-- Symmetry of NPCR: `npcr C₁ C₂ = npcr C₂ C₁`. -/
theorem npcr_comm {W H : ℕ} (C₁ C₂ : ImageChannel W H) : npcr C₁ C₂ = npcr C₂ C₁ := by
  simp only [npcr, pixelDiff]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : C₂ i j = C₁ i j
  · simp [h]
  · simp [h, Ne.symm h]

/-- For non-empty images (`0 < W`, `0 < H`), `npcr C₁ C₂ = 0 ↔ C₁ = C₂`. -/
theorem npcr_eq_zero_iff {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (C₁ C₂ : ImageChannel W H) :
    npcr C₁ C₂ = 0 ↔ C₁ = C₂ := by
  have hWH : (0 : ℝ) < (W : ℝ) * H := by positivity
  constructor
  · intro h0
    have hsum : ∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j = 0 := by
      unfold npcr at h0
      have hdiv : (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / ((W : ℝ) * H) = 0 := by
        linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right (ne_of_gt hWH)
    funext i j
    have hrow : ∑ j' : Fin H, pixelDiff C₁ C₂ i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        unfold pixelDiff; split_ifs <;> norm_num).mp hsum i (Finset.mem_univ i)
    have hcell : pixelDiff C₁ C₂ i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
        unfold pixelDiff; split_ifs <;> norm_num).mp hrow j (Finset.mem_univ j)
    unfold pixelDiff at hcell
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hcell
    norm_num at hcell
  · rintro rfl
    simp [npcr, pixelDiff]

/-- For non-empty images (`0 < W`, `0 < H`), `npcr C₁ C₂ = 100` iff every pixel differs. -/
theorem npcr_eq_hundred_iff {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (C₁ C₂ : ImageChannel W H) :
    npcr C₁ C₂ = 100 ↔ ∀ i j, C₁ i j ≠ C₂ i j := by
  have hWH : (0 : ℝ) < (W : ℝ) * H := by positivity
  constructor
  · intro h100 i j
    have hsum : ∑ i' : Fin W, ∑ j' : Fin H, pixelDiff C₁ C₂ i' j' = (W : ℝ) * H := by
      unfold npcr at h100
      have hdiv : (∑ i' : Fin W, ∑ j' : Fin H, pixelDiff C₁ C₂ i' j') / ((W : ℝ) * H) = 1 := by
        linarith
      exact (div_eq_one_iff_eq (ne_of_gt hWH)).mp hdiv
    have hgap : ∑ i' : Fin W, ∑ j' : Fin H, (1 - pixelDiff C₁ C₂ i' j') = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, sub_self]
    have hrow : ∑ j' : Fin H, (1 - pixelDiff C₁ C₂ i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        unfold pixelDiff; split_ifs <;> norm_num).mp hgap i (Finset.mem_univ i)
    have hcell : 1 - pixelDiff C₁ C₂ i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
        unfold pixelDiff; split_ifs <;> norm_num).mp hrow j (Finset.mem_univ j)
    unfold pixelDiff at hcell
    intro heq
    rw [ite_eq_left heq.symm] at hcell
    norm_num at hcell
  · intro hall
    have hdiff : ∀ i j, pixelDiff C₁ C₂ i j = 1 := fun i j ↦ by
      unfold pixelDiff; rw [ite_eq_right (Ne.symm (hall i j))]
    simp only [npcr, hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [ne_of_gt hWH]

private lemma abs_fin256_diff_le (a b : Fin 256) :
    |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| ≤ 255 := by
  have ha : ((a : ℕ) : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ a.isLt
  have hb : ((b : ℕ) : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ b.isLt
  have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
  rw [abs_le]
  exact ⟨by linarith [ha, hb0], by linarith [hb, ha0]⟩

/-- `0 ≤ uaci C₁ C₂`. -/
theorem uaci_nonneg {W H : ℕ} (C₁ C₂ : ImageChannel W H) : 0 ≤ uaci C₁ C₂ := by
  unfold uaci
  have hsum : 0 ≤ ∑ i : Fin W, ∑ j : Fin H,
      |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  exact mul_nonneg (mul_nonneg (by positivity) hsum) (by norm_num)

/-- `uaci C₁ C₂ ≤ 100`. -/
theorem uaci_le_hundred {W H : ℕ} (C₁ C₂ : ImageChannel W H) : uaci C₁ C₂ ≤ 100 := by
  unfold uaci
  by_cases hWH : (W : ℝ) * H = 0
  · rw [hWH, div_zero, zero_mul, zero_mul]; norm_num
  · have hpos : 0 < (W : ℝ) * H := lt_of_le_of_ne (by positivity) (Ne.symm hWH)
    have hsum :
        ∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 ≤
          (W : ℝ) * H := by
      calc
        ∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255
            ≤ ∑ _i : Fin W, ∑ _j : Fin H, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hle := abs_fin256_diff_le (C₁ i j) (C₂ i j)
            linarith
        _ = (W : ℝ) * H := by simp [Finset.sum_const, Fintype.card_fin]
    have hprod :
        (1 / ((W : ℝ) * H)) *
            (∑ i : Fin W, ∑ j : Fin H,
              |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one hpos).mpr hsum
    linarith

/-- Symmetry of UACI: `uaci C₁ C₂ = uaci C₂ C₁`. -/
theorem uaci_comm {W H : ℕ} (C₁ C₂ : ImageChannel W H) : uaci C₁ C₂ = uaci C₂ C₁ := by
  simp only [uaci]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_sub_comm]

/-- For non-empty images (`0 < W`, `0 < H`), `uaci C₁ C₂ = 0 ↔ C₁ = C₂`. -/
theorem uaci_eq_zero_iff {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (C₁ C₂ : ImageChannel W H) :
    uaci C₁ C₂ = 0 ↔ C₁ = C₂ := by
  constructor
  · intro h0
    have hsum :
        ∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 = 0 := by
      unfold uaci at h0
      have hmul :
          (1 / ((W : ℝ) * H)) *
              (∑ i : Fin W, ∑ j : Fin H,
                |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    funext i j
    have hrow :
        ∑ j' : Fin H, |((C₂ i j' : ℕ) : ℝ) - ((C₁ i j' : ℕ) : ℝ)| / 255 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).mp hsum i (Finset.mem_univ i)
    have hcell : |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hrow j (Finset.mem_univ j)
    have habs : |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| = 0 := by linarith
    have heq : ((C₂ i j : ℕ) : ℝ) = ((C₁ i j : ℕ) : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp habs)
    exact Fin.ext (Nat.cast_injective heq).symm
  · rintro rfl
    simp [uaci]

/-- For non-empty images (`0 < W`, `0 < H`), `uaci C₁ C₂ = 100` if and only if every pixel pair
attains the maximum 8-bit difference `255` (i.e., `{C₁ i j, C₂ i j} = {0, 255}`). -/
theorem uaci_eq_hundred_iff {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (C₁ C₂ : ImageChannel W H) :
    uaci C₁ C₂ = 100 ↔ ∀ i j, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| = 255 := by
  have hWH : (0 : ℝ) < (W : ℝ) * H := by positivity
  constructor
  · intro h100 i j
    have hsum :
        ∑ i' : Fin W, ∑ j' : Fin H, |((C₂ i' j' : ℕ) : ℝ) - ((C₁ i' j' : ℕ) : ℝ)| / 255 =
          (W : ℝ) * H := by
      unfold uaci at h100
      have hmul :
          (1 / ((W : ℝ) * H)) *
              (∑ i' : Fin W, ∑ j' : Fin H,
                |((C₂ i' j' : ℕ) : ℝ) - ((C₁ i' j' : ℕ) : ℝ)| / 255) = 1 := by linarith
      rw [one_div_mul_eq_div] at hmul
      exact (div_eq_one_iff_eq (ne_of_gt hWH)).mp hmul
    have hgap :
        ∑ i' : Fin W, ∑ j' : Fin H,
          (1 - |((C₂ i' j' : ℕ) : ℝ) - ((C₁ i' j' : ℕ) : ℝ)| / 255) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum, sub_self]
    have hrow :
        ∑ j' : Fin H, (1 - |((C₂ i j' : ℕ) : ℝ) - ((C₁ i j' : ℕ) : ℝ)| / 255) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ by
          have hle := abs_fin256_diff_le (C₁ i' j') (C₂ i' j')
          linarith).mp hgap i (Finset.mem_univ i)
    have hcell : 1 - |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
        have hle := abs_fin256_diff_le (C₁ i j') (C₂ i j')
        linarith).mp hrow j (Finset.mem_univ j)
    linarith
  · intro hall
    have hterm : ∀ i j, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 = 1 := fun i j ↦ by
      rw [hall i j]; norm_num
    simp only [uaci, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp [ne_of_gt hWH]

/-- Sharp lower coupling between UACI and NPCR: `npcr C₁ C₂ / 255 ≤ uaci C₁ C₂`, because
distinct 8-bit integer pixels differ in intensity by at least `1`. -/
theorem npcr_div_255_le_uaci {W H : ℕ} (C₁ C₂ : ImageChannel W H) :
    npcr C₁ C₂ / 255 ≤ uaci C₁ C₂ := by
  have hpoint : ∀ (i : Fin W) (j : Fin H),
      pixelDiff C₁ C₂ i j / 255 ≤ |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 := by
    intro i j
    unfold pixelDiff
    split_ifs with h
    · simp [h]
    · have hne : (C₂ i j : ℕ) ≠ (C₁ i j : ℕ) := fun heq ↦ h (Fin.ext heq)
      have hge : (1 : ℝ) ≤ |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((C₂ i j : ℕ) : ℝ) + 1 ≤ ((C₁ i j : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : ((C₁ i j : ℕ) : ℝ) + 1 ≤ ((C₂ i j : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      linarith
  have hsum :
      (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / 255 ≤
        ∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ hpoint i j
  unfold npcr uaci
  have hfac : 0 ≤ (1 / ((W : ℝ) * H)) * 100 := by positivity
  calc
    (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / ((W : ℝ) * H) * 100 / 255
        = ((1 / ((W : ℝ) * H)) * 100) *
            ((∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / 255) := by ring
    _ ≤ ((1 / ((W : ℝ) * H)) * 100) *
          (∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) :=
      mul_le_mul_of_nonneg_left hsum hfac
    _ = (1 / ((W : ℝ) * H)) *
          (∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) * 100 := by
      ring

/-- Sharp upper coupling between UACI and NPCR: `uaci C₁ C₂ ≤ npcr C₁ C₂`, because pixel
differences are at most `255` and vanish when pixels agree. -/
theorem uaci_le_npcr {W H : ℕ} (C₁ C₂ : ImageChannel W H) :
    uaci C₁ C₂ ≤ npcr C₁ C₂ := by
  have hpoint : ∀ (i : Fin W) (j : Fin H),
      |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 ≤ pixelDiff C₁ C₂ i j := by
    intro i j
    unfold pixelDiff
    split_ifs with h
    · simp [h]
    · have hle := abs_fin256_diff_le (C₁ i j) (C₂ i j)
      linarith
  have hsum :
      ∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255 ≤
        ∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
  unfold npcr uaci
  have hfac : 0 ≤ (1 / ((W : ℝ) * H)) * 100 := by positivity
  calc
    (1 / ((W : ℝ) * H)) *
        (∑ i : Fin W, ∑ j : Fin H, |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) * 100
        = ((1 / ((W : ℝ) * H)) * 100) *
            (∑ i : Fin W, ∑ j : Fin H,
              |((C₂ i j : ℕ) : ℝ) - ((C₁ i j : ℕ) : ℝ)| / 255) := by ring
    _ ≤ ((1 / ((W : ℝ) * H)) * 100) *
          (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) :=
      mul_le_mul_of_nonneg_left hsum hfac
    _ = (∑ i : Fin W, ∑ j : Fin H, pixelDiff C₁ C₂ i j) / ((W : ℝ) * H) * 100 := by ring

/-- Perturb a single pixel `(i₀, j₀)` of a channel `C` to a new value `v`. -/
def perturbPixel {W H : ℕ} (C : ImageChannel W H) (i₀ : Fin W) (j₀ : Fin H) (v : Fin 256) :
    ImageChannel W H :=
  fun i j ↦ if i = i₀ ∧ j = j₀ then v else C i j

/-- Single-pixel perturbation NPCR (Section 4.5, Eq. (23), `main.tex:315–323`): modifying
exactly one pixel `(i₀, j₀)` to a different value produces `NPCR = 100 / (W · H)`
(for `256 × 256`, `25 / 16384 ≈ 0.001526%`). -/
theorem npcr_perturbPixel {W H : ℕ} (C : ImageChannel W H) (i₀ : Fin W) (j₀ : Fin H)
    {v : Fin 256} (hv : v ≠ C i₀ j₀) :
    npcr C (perturbPixel C i₀ j₀ v) = 100 / ((W : ℝ) * H) := by
  have hsum :
      ∑ i : Fin W, ∑ j : Fin H, pixelDiff C (perturbPixel C i₀ j₀ v) i j = 1 := by
    have hinner : ∀ i : Fin W,
        ∑ j : Fin H, pixelDiff C (perturbPixel C i₀ j₀ v) i j = if i = i₀ then 1 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left rfl, Finset.sum_eq_single j₀]
        · simp [pixelDiff, perturbPixel, hv]
        · intro j _ hj
          simp [pixelDiff, perturbPixel, hj]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [pixelDiff, perturbPixel, hi]
    simp [hinner]
  rw [npcr, hsum]
  ring

/-- Single-pixel `+1` perturbation UACI (Eq. (23), `main.tex:318–320`, where pixel `(100, 100)`
is incremented by `1` in each channel): `UACI = 100 / (255 · W · H)`. -/
theorem uaci_perturbPixel_succ {W H : ℕ} (C : ImageChannel W H) (i₀ : Fin W) (j₀ : Fin H)
    {v : Fin 256} (hv : (v : ℕ) = (C i₀ j₀ : ℕ) + 1) :
    uaci C (perturbPixel C i₀ j₀ v) = 100 / (255 * ((W : ℝ) * H)) := by
  have hsum :
      ∑ i : Fin W, ∑ j : Fin H,
        |((perturbPixel C i₀ j₀ v i j : ℕ) : ℝ) - ((C i j : ℕ) : ℝ)| / 255 = 1 / 255 := by
    have hinner : ∀ i : Fin W,
        ∑ j : Fin H,
          |((perturbPixel C i₀ j₀ v i j : ℕ) : ℝ) - ((C i j : ℕ) : ℝ)| / 255 =
            if i = i₀ then 1 / 255 else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left rfl, Finset.sum_eq_single j₀]
        · simp only [perturbPixel, and_self, ↓reduceIte, hv, Nat.cast_add, Nat.cast_one,
            add_sub_cancel_left, abs_one]
        · intro j _ hj
          simp [perturbPixel, hj]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [perturbPixel, hi]
    simp [hinner]
  rw [uaci, hsum]
  ring

/-- Closed-form sum of pairwise absolute differences on `{0, …, n - 1}`:
`3 · ∑_{a < n} ∑_{b < n} |b - a| = n (n² - 1)`. -/
private lemma three_mul_sum_abs_sub_range (n : ℕ) :
    3 * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |((b : ℝ) - (a : ℝ))| =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), |((b : ℝ) - (a : ℝ))| =
          (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, |((b : ℝ) - (a : ℝ))|) +
            2 * ∑ a ∈ Finset.range k, ((k : ℝ) - (a : ℝ)) := by
      rw [Finset.sum_range_succ]
      have h1 :
          ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (k + 1), |((b : ℝ) - (a : ℝ))| =
            (∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, |((b : ℝ) - (a : ℝ))|) +
              ∑ a ∈ Finset.range k, ((k : ℝ) - (a : ℝ)) := by
        simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hlt : (a : ℝ) ≤ k := by exact_mod_cast le_of_lt (Finset.mem_range.mp ha)
        rw [abs_of_nonneg (sub_nonneg.mpr hlt)]
      have h2 :
          ∑ b ∈ Finset.range (k + 1), |((b : ℝ) - (k : ℝ))| =
            ∑ a ∈ Finset.range k, ((k : ℝ) - (a : ℝ)) := by
        rw [Finset.sum_range_succ, sub_self, abs_zero, add_zero]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hlt : (a : ℝ) ≤ k := by exact_mod_cast le_of_lt (Finset.mem_range.mp ha)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt)]
      rw [h1, h2]
      ring
    have hlin : 2 * ∑ a ∈ Finset.range k, ((k : ℝ) - (a : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) := by
      have hsum_nat : 2 * ∑ a ∈ Finset.range k, a = k * (k - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two k
      have hsum_real : 2 * ∑ a ∈ Finset.range k, (a : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ m =>
          have hcast : ((2 * ∑ a ∈ Finset.range (m + 1), a : ℕ) : ℝ) =
              (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hsum_nat
          push_cast at hcast ⊢
          linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      linarith
    rw [hsplit, hlin, mul_add, ih]
    push_cast
    ring

/-- **Theoretical uniform-random expected NPCR** (`main.tex:314`, Table 3): for two
independent uniformly random 8-bit pixels `a, b ∈ Fin 256`, the expected NPCR is
`100 · (255 / 256) = 6375 / 64 = 99.609375%`. -/
theorem expected_npcr_uniform :
    (∑ a : Fin 256, ∑ b : Fin 256, if b = a then (0 : ℝ) else 1) / (256 * 256 : ℝ) * 100 =
      6375 / 64 := by
  have hinner : ∀ a : Fin 256, (∑ b : Fin 256, if b = a then (0 : ℝ) else 1) = 255 := by
    intro a
    have h1 :
        ∑ b : Fin 256, (if b = a then (0 : ℝ) else 1) =
          ∑ b : Fin 256, ((1 : ℝ) - if b = a then 1 else 0) :=
      Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> norm_num
    rw [h1, Finset.sum_sub_distrib]
    simp [Finset.sum_const, Fintype.card_fin]
    norm_num
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma sum_fin_abs_sub_div (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| / 255 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / (3 * 255) := by
  have hfin :
      ∑ a : Fin n, ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |((b : ℝ) - (a : ℝ))| := by
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| =
          ∑ b ∈ Finset.range n, |((b : ℝ) - ((a : ℕ) : ℝ))| := fun a ↦
      Fin.sum_univ_eq_sum_range (fun b : ℕ ↦ |((b : ℝ) - ((a : ℕ) : ℝ))|) n
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a]
    exact Fin.sum_univ_eq_sum_range
      (fun a : ℕ ↦ ∑ b ∈ Finset.range n, |((b : ℝ) - (a : ℝ))|) n
  have htot :
      ∑ a : Fin n, ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| =
        (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3 := by
    rw [hfin]
    linarith [three_mul_sum_abs_sub_range n]
  calc
    ∑ a : Fin n, ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| / 255
        = ∑ a : Fin n, (∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)|) / 255 :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_div _ _ _).symm
    _ = (∑ a : Fin n, ∑ b : Fin n, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)|) / 255 :=
      (Finset.sum_div _ _ _).symm
    _ = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / (3 * 255) := by
      rw [htot, div_div]

/-- **Theoretical uniform-random expected UACI** (`main.tex:314`, Table 3): for two
independent uniformly random 8-bit pixels `a, b ∈ Fin 256`, the expected UACI is
`100 · (257 / (3 · 256)) = 6425 / 192 ≈ 33.46354%` (the center of the ideal interval
`[33.2824%, 33.6447%]` cited in `main.tex:314`). -/
theorem expected_uaci_uniform :
    (∑ a : Fin 256, ∑ b : Fin 256, |((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)| / 255) /
        (256 * 256 : ℝ) * 100 = 6425 / 192 := by
  rw [sum_fin_abs_sub_div 256]
  norm_num

/-! ### Sections 3 & 4.3: Two-Stage Confusion–Diffusion & Histogram Invariance -/

/-- Pixel-intensity histogram count of value `v ∈ Fin 256` in an image channel `C`
(Section 4.3, `main.tex:247–248`). -/
def pixelHistogram {W H : ℕ} (C : ImageChannel W H) (v : Fin 256) : ℕ :=
  (Finset.univ.filter fun p : Fin W × Fin H ↦ C p.1 p.2 = v).card

/-- Confusion stage: permute pixel coordinates by a bijection `σ : Equiv.Perm (Fin W × Fin H)`
(Section 3, `main.tex:201`). -/
def confuseImage {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H)) (C : ImageChannel W H) :
    ImageChannel W H :=
  fun i j ↦ C (σ (i, j)).1 (σ (i, j)).2

/-- **Histogram Invariance of Confusion** (Sections 3 & 4.3): permuting pixel coordinates
preserves the exact histogram frequency of every intensity `v : Fin 256` (explaining why
diffusion is essential to flatten the cipher histogram in Section 4.3). -/
theorem pixelHistogram_confuseImage {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H))
    (C : ImageChannel W H) (v : Fin 256) :
    pixelHistogram (confuseImage σ C) v = pixelHistogram C v := by
  unfold pixelHistogram confuseImage
  refine Finset.card_bij (fun p _ ↦ σ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact σ.injective h
  · intro q hq
    refine ⟨σ.symm q, ?_, σ.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simpa [σ.apply_symm_apply] using hq

section TwoStageECC

variable {F : Type*} [Field F] [DecidableEq F] {E : WeierstrassCurve F}

/-- Two-stage confusion–diffusion encryption (Sections 2.5 & 3): permute pixels by `σ`,
embed each 8-bit pixel via an injective curve encoding `encode : Fin 256 ↪ E.toAffine.Point`,
and apply ECC ElGamal encryption (Eq. (12)) with per-pixel randomness `k i j`. -/
def twoStageEncrypt {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H))
    (encode : Fin 256 ↪ E.toAffine.Point) (G P_B : E.toAffine.Point)
    (k : Fin W → Fin H → ℤ) (C : ImageChannel W H) :
    Fin W → Fin H → E.toAffine.Point × E.toAffine.Point :=
  fun i j ↦ eccEncrypt G P_B (encode (confuseImage σ C i j)) (k i j)

/-- Two-stage decryption (Sections 2.5 & 3): decrypt each ciphertext pair with private key
`y` (Eq. (13)), invert `encode`, and undo the confusion permutation `σ`. -/
noncomputable def twoStageDecrypt {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H))
    (encode : Fin 256 ↪ E.toAffine.Point) (y : ℤ)
    (ct : Fin W → Fin H → E.toAffine.Point × E.toAffine.Point) :
    Fin W → Fin H → Option (Fin 256) :=
  fun i j ↦
    let q := σ.symm (i, j)
    let pt := eccDecrypt y (ct q.1 q.2)
    if h : ∃ v : Fin 256, encode v = pt then some h.choose else none

/-- **Two-Stage Confusion–Diffusion Lossless Recovery** (Sections 2.5 & 3): for every
elliptic curve `E`, confusion permutation `σ`, injective pixel encoding `encode`, recipient
key pair `(y, P_B = y • G)`, and randomness schedule `k`, decrypting a two-stage ciphertext
recovers every pixel of the original channel `C`. -/
theorem twoStageDecrypt_twoStageEncrypt {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H))
    (encode : Fin 256 ↪ E.toAffine.Point) (G : E.toAffine.Point) (y : ℤ)
    (k : Fin W → Fin H → ℤ) (C : ImageChannel W H) (i : Fin W) (j : Fin H) :
    twoStageDecrypt σ encode y
        (twoStageEncrypt σ encode G (eccPublicKey G y) k C) i j =
      some (C i j) := by
  unfold twoStageDecrypt twoStageEncrypt
  dsimp only
  rw [eccDecrypt_eccEncrypt]
  have hC : confuseImage σ C (σ.symm (i, j)).1 (σ.symm (i, j)).2 = C i j := by
    unfold confuseImage
    rw [Prod.mk.eta, σ.apply_symm_apply]
  rw [hC]
  have hex : ∃ v : Fin 256, encode v = encode (C i j) := ⟨C i j, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact encode.injective hex.choose_spec

end TwoStageECC

section PaperTwoStage

local instance instFactPaperPrimeMetrics : Fact paperPrime.Prime :=
  ⟨paperPrime_isPrime⟩

/-- Concrete injective 8-bit pixel-to-point embedding `v ↦ v • paperG` on Table 1's own
elliptic curve `E_{123457}(5376, 2438)` (injective because `256 < 30847 = addOrderOf paperG`). -/
def paperPixelEncode : Fin 256 ↪ paperCurve.toAffine.Point where
  toFun v := (v : ℕ) • paperG
  inj' u v h := by
    have hdiff : ∀ {a b : ℕ}, a ≤ b → b < 256 → a • paperG = b • paperG → a = b := by
      intro a b hab hb heq
      have hsub : (b - a) • paperG = 0 := by
        have hadd : (b - a) • paperG + a • paperG = a • paperG := by
          rw [← add_nsmul, Nat.sub_add_cancel hab, heq]
        exact add_eq_right.mp hadd
      have hdvd : addOrderOf paperG ∣ b - a := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rw [paperG_addOrderOf] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by omega
      omega
    rcases le_total (u : ℕ) (v : ℕ) with huv | hvu
    · exact Fin.ext (hdiff huv v.isLt h)
    · exact Fin.ext (hdiff hvu u.isLt h.symm).symm

/-- End-to-end unconditional non-vacuity witness on Table 1's curve `E_{123457}(5376, 2438)`:
for any `W × H` channel `C`, permutation `σ`, and randomness schedule `k`, two-stage
encryption with Table 1's `(paperG, paperPB)` and decryption with `y = 36548` recovers `C`. -/
theorem paperTwoStage_roundtrip_witness {W H : ℕ} (σ : Equiv.Perm (Fin W × Fin H))
    (k : Fin W → Fin H → ℤ) (C : ImageChannel W H) (i : Fin W) (j : Fin H) :
    twoStageDecrypt σ paperPixelEncode 36548
        (twoStageEncrypt σ paperPixelEncode paperG paperPB k C) i j =
      some (C i j) := by
  rw [← paperKeyRelation]
  exact twoStageDecrypt_twoStageEncrypt σ paperPixelEncode paperG 36548 k C i j

end PaperTwoStage

end Papers.arxiv_2411_17643
