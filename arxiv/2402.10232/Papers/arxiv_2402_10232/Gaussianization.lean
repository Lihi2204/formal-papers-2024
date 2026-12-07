module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Gaussianization and Upper Tail for Squared Sub-Gaussian Vector Norms

Formalization of `appendix/nnd-hdhw.tex:31-116` of Yingru Li, *"Simple, unified analysis of
Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v4`):

1. **Gaussianization (`lem:mgf-squared-norm`)**: integrability, comparison with `σ • Z`
   (`Z ~ stdGaussian`), and `(1 - σ² * t) ^ (-n / 2)` bound for `0 ≤ t` with `t * σ² < 1`.
2. **Centered MGF and tail (`lemma:upper-squared-norm`)**: elementary bound `nnd-hdhw.tex:100`,
   centered MGF `eq:mgf-squared-norm-1`, `HasSubGammaMGF (4 * n * σ ^ 4, 4 * σ ^ 2)`, tail
   bound `eq:prob-squared-norm` (`0 < n`, `0 < σ`), and `n = 0` / `σ = 0` boundary cases.

## Source correspondence

* `appendix/nnd-hdhw.tex`: `\label{lem:mgf-squared-norm}`,
  `\label{lemma:upper-squared-norm}`, `\label{eq:mgf-squared-norm-1}`,
  `\label{eq:prob-squared-norm}`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Topology

namespace Papers.arxiv_2402_10232

/-! ### 1. Gaussianization for squared Euclidean norms (`lem:mgf-squared-norm`) -/

section Gaussianization

private lemma ofReal_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂P) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma aemeasurable_of_isSubgaussianVecK {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) : AEMeasurable X P := by
  have hcoord : AEMeasurable (fun ω (j : Fin n) ↦ X ω j) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hX.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable
  have hfun : X = fun ω ↦ WithLp.toLp 2 (fun j ↦ X ω j) := by ext ω j; rfl
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable hcoord

private lemma map_innerSL_stdGaussian (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerSL ℝ v) =
      ProbabilityTheory.gaussianReal 0 (‖v‖₊ ^ 2) := by
  set γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal (μ := γ) (innerSL ℝ v),
    ProbabilityTheory.integral_strongDual_stdGaussian,
    ProbabilityTheory.variance_dual_stdGaussian]
  congr 1; ext; simp

private lemma integrable_exp_mul_inner_stdGaussian (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (r * ⟪v, z⟫_ℝ))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hL : (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (r * ⟪v, z⟫_ℝ)) =
      (fun y : ℝ ↦ Real.exp (r * y)) ∘ (innerSL ℝ v) := by ext z; simp
  rw [hL, ← integrable_map_measure (by fun_prop) (innerSL ℝ v).continuous.aemeasurable,
    map_innerSL_stdGaussian]
  exact ProbabilityTheory.integrable_exp_mul_gaussianReal r

private lemma integral_exp_mul_inner_stdGaussian (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (r : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (r * ⟪v, z⟫_ℝ)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      Real.exp (r ^ 2 * ‖v‖ ^ 2 / 2) := by
  have him := integral_map (μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
    (φ := ⇑(innerSL ℝ v)) (f := fun y : ℝ ↦ Real.exp (r * y))
    (innerSL ℝ v).continuous.aemeasurable (by fun_prop)
  rw [map_innerSL_stdGaussian] at him
  have hmgf := congr_fun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := ‖v‖₊ ^ 2)) r
  simp only [ProbabilityTheory.mgf, id_eq, zero_mul, zero_add, NNReal.coe_pow,
    coe_nnNorm] at hmgf
  simpa [mul_comm] using him.symm.trans hmgf

private lemma eigenvalues_one_eq {n : ℕ} (j : Fin n) :
    (Matrix.isHermitian_one (n := Fin n) (α := ℝ)).eigenvalues j = 1 := by
  set h1 := Matrix.isHermitian_one (n := Fin n) (α := ℝ)
  have heig := h1.toEuclideanLin_eigenvectorBasis j
  rw [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (h1.eigenvectorBasis j) =
      (1 : ℝ) • h1.eigenvectorBasis j by simp] at heig
  exact (smul_left_injective ℝ (h1.eigenvectorBasis.orthonormal.ne_zero j) heig).symm

private lemma exp_mul_norm_sq_eq_inner (n : ℕ) (σ : ℝ≥0) (t : ℝ) :
    (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2)) =
      fun z ↦ Real.exp ((t * (σ : ℝ) ^ 2 / 2) *
        ⟪z, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫_ℝ) := by
  ext z
  rw [norm_smul, Real.norm_of_nonneg σ.coe_nonneg, mul_pow,
    show ⟪z, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 by simp]
  ring_nf

/-- Integrability of `exp (t * ‖σ • z‖² / 2)` under the standard Gaussian law on
`EuclideanSpace ℝ (Fin n)` whenever `t * σ² < 1`. -/
theorem integrable_exp_mul_norm_sq_stdGaussian (n : ℕ) (σ : ℝ≥0) {t : ℝ}
    (ht : t * (σ : ℝ) ^ 2 < 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set h1 := Matrix.isHermitian_one (n := Fin n) (α := ℝ)
  have hmem : t * (σ : ℝ) ^ 2 / 2 ∈
      ProbabilityTheory.integrableExpSet
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z⟫)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff h1]
    intro j; rw [eigenvalues_one_eq j]; linarith
  rw [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq] at hmem
  simpa only [exp_mul_norm_sq_eq_inner] using hmem

/-- Exact MGF evaluation for the scaled standard Gaussian squared norm (`nnd-hdhw.tex:67-72`):
for `t * σ² < 1`, `∫ z, exp (t * ‖σ • z‖² / 2) ∂stdGaussian = (1 - σ² * t) ^ (-(n : ℝ) / 2)`. -/
theorem integral_exp_mul_norm_sq_stdGaussian (n : ℕ) (σ : ℝ≥0) {t : ℝ}
    (ht : t * (σ : ℝ) ^ 2 < 1) :
    ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (1 - (σ : ℝ) ^ 2 * t) ^ (-(n : ℝ) / 2) := by
  set h1 := Matrix.isHermitian_one (n := Fin n) (α := ℝ)
  have hcond : ∀ j : Fin n, 2 * (t * (σ : ℝ) ^ 2 / 2) * h1.eigenvalues j < 1 := fun j ↦ by
    rw [eigenvalues_one_eq j]; linarith
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian h1 hcond
  rw [exp_mul_norm_sq_eq_inner, ← ProbabilityTheory.mgf, hmgf]
  have hterm : ∀ j : Fin n,
      (1 - 2 * (t * (σ : ℝ) ^ 2 / 2) * h1.eigenvalues j) ^ (-1 / 2 : ℝ) =
        (1 - (σ : ℝ) ^ 2 * t) ^ (-1 / 2 : ℝ) := fun j ↦ by
    rw [eigenvalues_one_eq j]; congr 1; ring
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_const, Finset.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; ring

private lemma integrable_and_integral_exp_mul_norm_sq_div_two_le_stdGaussian {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0} (hX : IsSubgaussianVecK X σ P)
    {t : ℝ} (ht : 0 ≤ t) (hσt : t * (σ : ℝ) ^ 2 < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖ ^ 2 / 2)) P ∧
      ∫ ω, Real.exp (t * ‖X ω‖ ^ 2 / 2) ∂P ≤
        ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  set γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  have haeX : AEMeasurable X P := aemeasurable_of_isSubgaussianVecK hX
  have hlin (ω : Ω) : ENNReal.ofReal (Real.exp (t * ‖X ω‖ ^ 2 / 2)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (√t * ⟪z, X ω⟫_ℝ)) ∂γ := by
    have h1 := integral_exp_mul_inner_stdGaussian n (X ω) (√t)
    rw [Real.sq_sqrt ht, mul_comm t (‖X ω‖ ^ 2),
      show (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (√t * ⟪X ω, z⟫_ℝ)) =
        fun z ↦ Real.exp (√t * ⟪z, X ω⟫_ℝ) by ext z; rw [real_inner_comm]] at h1
    rw [show t * ‖X ω‖ ^ 2 / 2 = ‖X ω‖ ^ 2 * t / 2 by ring, ← h1]
    exact ofReal_integral_exp (by simpa only [real_inner_comm] using
      integrable_exp_mul_inner_stdGaussian n (X ω) (√t))
  have hae_prod : AEMeasurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (√t * ⟪p.2, X p.1⟫_ℝ))) (P.prod γ) := by
    have hcomp : AEMeasurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ (p.2, X p.1))
        (P.prod γ) :=
      AEMeasurable.prodMk measurable_snd.aemeasurable
        (haeX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    exact ((continuous_inner.measurable.comp_aemeasurable hcomp).const_mul (√t)).exp.ennreal_ofReal
  have hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ‖X ω‖ ^ 2 / 2)) ∂P ≤
      ENNReal.ofReal (∫ z, Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2) ∂γ) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ‖X ω‖ ^ 2 / 2)) ∂P
        = ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (Real.exp (√t * ⟪z, X ω⟫_ℝ)) ∂P ∂γ :=
          (lintegral_congr hlin).trans (lintegral_lintegral_swap hae_prod)
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2)) ∂γ :=
          lintegral_mono fun z ↦ by
            have hz := hX.hasSubgaussianMGF_inner z
            rw [← ofReal_integral_exp (hz.integrable_exp_mul (√t))]
            refine ENNReal.ofReal_le_ofReal ((hz.mgf_le (√t)).trans_eq ?_)
            congr 1; push_cast
            rw [Real.sq_sqrt ht, norm_smul, Real.norm_of_nonneg σ.coe_nonneg, mul_pow]; ring
      _ = ENNReal.ofReal (∫ z, Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2) ∂γ) :=
          (ofReal_integral_exp (integrable_exp_mul_norm_sq_stdGaussian n σ hσt)).symm
  have hint : Integrable (fun ω ↦ Real.exp (t * ‖X ω‖ ^ 2 / 2)) P :=
    ⟨(((haeX.norm.pow_const 2).const_mul t).div_const 2).exp.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp (ofReal_integral_exp hint ▸ hle)⟩

/-- **Integrability of squared-norm exponential moments (`lem:mgf-squared-norm`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` and `0 ≤ t` with `t * σ² < 1`,
`exp (t * ‖X‖² / 2)` is `P`-integrable. -/
theorem integrable_exp_mul_norm_sq_div_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) {t : ℝ} (ht : 0 ≤ t) (hσt : t * (σ : ℝ) ^ 2 < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖X ω‖ ^ 2 / 2)) P :=
  (integrable_and_integral_exp_mul_norm_sq_div_two_le_stdGaussian hX ht hσt).1

/-- **Gaussianization comparison (`lem:mgf-squared-norm`, `nnd-hdhw.tex:37`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` and `0 ≤ t` with `t * σ² < 1`,
`∫ ω, exp (t * ‖X ω‖² / 2) ∂P ≤ ∫ z, exp (t * ‖σ • z‖² / 2) ∂stdGaussian`. -/
theorem integral_exp_mul_norm_sq_div_two_le_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) {t : ℝ} (ht : 0 ≤ t) (hσt : t * (σ : ℝ) ^ 2 < 1) :
    ∫ ω, Real.exp (t * ‖X ω‖ ^ 2 / 2) ∂P ≤
      ∫ z : EuclideanSpace ℝ (Fin n), Real.exp (t * ‖(σ : ℝ) • z‖ ^ 2 / 2)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  (integrable_and_integral_exp_mul_norm_sq_div_two_le_stdGaussian hX ht hσt).2

/-- **Explicit MGF bound for squared norm (`lem:mgf-squared-norm`, `nnd-hdhw.tex:65`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` and `0 ≤ t` with `t * σ² < 1`,
`∫ ω, exp (t * ‖X ω‖² / 2) ∂P ≤ (1 - σ² * t) ^ (-(n : ℝ) / 2)`. -/
theorem integral_exp_mul_norm_sq_div_two_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) {t : ℝ} (ht : 0 ≤ t) (hσt : t * (σ : ℝ) ^ 2 < 1) :
    ∫ ω, Real.exp (t * ‖X ω‖ ^ 2 / 2) ∂P ≤ (1 - (σ : ℝ) ^ 2 * t) ^ (-(n : ℝ) / 2) :=
  (integral_exp_mul_norm_sq_div_two_le_stdGaussian hX ht hσt).trans_eq
    (integral_exp_mul_norm_sq_stdGaussian n σ hσt)

end Gaussianization

/-! ### 2. Centered MGF and upper tail (`lemma:upper-squared-norm`) -/

section UpperSquaredNorm

private lemma neg_half_log_one_sub_two_mul_sub_le {x : ℝ} (hx : x ≤ 1 / 4) :
    -(1 / 2 : ℝ) * Real.log (1 - 2 * x) - x ≤ 2 * x ^ 2 := by
  rcases le_total 0 x with hx0 | hx0
  · have h := Real.neg_log_one_sub_sub_le (x := 2 * x) (by linarith) (by linarith)
    have hden : (2 * x) ^ 2 / (2 * (1 - 2 * x)) ≤ 4 * x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    linarith
  · set w : ℝ := -2 * x
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hlog := Real.le_log_one_add_of_nonneg hw0
    have hrat : w - w ^ 2 ≤ 2 * w / (w + 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg w, mul_nonneg (sq_nonneg w) hw0]
    have h1 : -Real.log (1 + w) + w ≤ w ^ 2 := by linarith
    rw [show 1 + w = 1 - 2 * x by dsimp [w]; ring] at h1
    have hw : w = -2 * x := rfl
    have hw2 : w ^ 2 = 4 * x ^ 2 := by dsimp [w]; ring
    linarith

/-- **Elementary scalar inequality (`nnd-hdhw.tex:100`)**:
for `|x| < 1 / 4`, `exp (-x) / √(1 - 2 * x) ≤ exp (2 * x ^ 2)`. -/
theorem exp_neg_div_sqrt_one_sub_two_mul_le {x : ℝ} (hx : |x| < 1 / 4) :
    Real.exp (-x) / Real.sqrt (1 - 2 * x) ≤ Real.exp (2 * x ^ 2) := by
  have hx' : x ≤ 1 / 4 := (abs_lt.mp hx).2.le
  have hsqrt : Real.sqrt (1 - 2 * x) = Real.exp ((1 / 2 : ℝ) * Real.log (1 - 2 * x)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), mul_comm]
  rw [hsqrt, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith [neg_half_log_one_sub_two_mul_sub_le hx'])

private lemma exp_half_mul_norm_sq_sub_eq {Ω : Type*} {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (σ : ℝ≥0) (t : ℝ) :
    (fun ω ↦ Real.exp ((t / 2) * (‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2))) =
      fun ω ↦ Real.exp (-t * ((n : ℝ) * (σ : ℝ) ^ 2) / 2) *
        Real.exp (t * ‖X ω‖ ^ 2 / 2) := by
  ext ω; rw [← Real.exp_add]; congr 1; ring

/-- **Integrability for centered squared norm MGF (`lemma:upper-squared-norm`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` and `0 ≤ t` with `2 * σ² * t < 1`,
`exp ((t / 2) * (‖X‖² - n * σ²))` is `P`-integrable. -/
theorem integrable_exp_half_mul_norm_sq_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) {t : ℝ} (ht : 0 ≤ t) (hσt : 2 * (σ : ℝ) ^ 2 * t < 1) :
    Integrable (fun ω ↦ Real.exp ((t / 2) * (‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2))) P := by
  have ht1 : t * (σ : ℝ) ^ 2 < 1 := by linarith [show 0 ≤ (σ : ℝ) ^ 2 * t by positivity]
  rw [exp_half_mul_norm_sq_sub_eq]
  exact (integrable_exp_mul_norm_sq_div_two hX ht ht1).const_mul _

/-- **Centered squared-norm MGF bound (`eq:mgf-squared-norm-1`, `nnd-hdhw.tex:82`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` and `0 ≤ t` with `2 * σ² * t < 1`,
`∫ ω, exp ((t / 2) * (‖X ω‖² - n * σ²)) ∂P ≤ exp (t² * (n * σ⁴) / 2)`. -/
theorem integral_exp_half_mul_norm_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) {t : ℝ} (ht : 0 ≤ t) (hσt : 2 * (σ : ℝ) ^ 2 * t < 1) :
    ∫ ω, Real.exp ((t / 2) * (‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2)) ∂P ≤
      Real.exp (t ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2) := by
  have ht1 : t * (σ : ℝ) ^ 2 < 1 := by linarith [show 0 ≤ (σ : ℝ) ^ 2 * t by positivity]
  rw [exp_half_mul_norm_sq_sub_eq, integral_const_mul]
  have hmul : Real.exp (-t * ((n : ℝ) * (σ : ℝ) ^ 2) / 2) *
      ∫ ω, Real.exp (t * ‖X ω‖ ^ 2 / 2) ∂P ≤
      Real.exp (-t * ((n : ℝ) * (σ : ℝ) ^ 2) / 2) * (1 - (σ : ℝ) ^ 2 * t) ^ (-(n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (integral_exp_mul_norm_sq_div_two_le hX ht ht1) (Real.exp_nonneg _)
  refine hmul.trans ?_
  set x : ℝ := t * (σ : ℝ) ^ 2 / 2
  have hx_abs : |x| < 1 / 4 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]; dsimp [x]; linarith
  have h12x : 0 < 1 - 2 * x := by dsimp [x]; linarith
  have hpow : (Real.exp (-x) / Real.sqrt (1 - 2 * x)) ^ n ≤ (Real.exp (2 * x ^ 2)) ^ n :=
    pow_le_pow_left₀ (by positivity) (exp_neg_div_sqrt_one_sub_two_mul_le hx_abs) n
  have hsqn : Real.sqrt (1 - 2 * x) ^ n = (1 - (σ : ℝ) ^ 2 * t) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h12x.le,
      show 1 - 2 * x = 1 - (σ : ℝ) ^ 2 * t by dsimp [x]; ring]
    congr 1; ring
  have hlhs : Real.exp (-t * ((n : ℝ) * (σ : ℝ) ^ 2) / 2) *
      (1 - (σ : ℝ) ^ 2 * t) ^ (-(n : ℝ) / 2) = (Real.exp (-x) / Real.sqrt (1 - 2 * x)) ^ n := by
    rw [div_pow, ← Real.exp_nat_mul, hsqn,
      eq_div_iff (Real.rpow_pos_of_pos (by linarith) _).ne', mul_assoc,
      ← Real.rpow_add (by linarith : 0 < 1 - (σ : ℝ) ^ 2 * t)]
    simp [show (-(n : ℝ) / 2 + (n : ℝ) / 2 = 0) by ring]
    dsimp [x]; ring
  have hrhs : (Real.exp (2 * x ^ 2)) ^ n = Real.exp (t ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  linarith

/-- **Sub-gamma MGF packaging of centered squared norm**: for any `σ`-sub-Gaussian vector `X`
in `EuclideanSpace ℝ (Fin n)`, `ω ↦ ‖X ω‖² - n * σ²` satisfies `HasSubGammaMGF` with variance
parameter `4 * n * σ ^ 4` and scale parameter `4 * σ ^ 2`. -/
theorem hasSubGammaMGF_norm_sq_sub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) :
    ProbabilityTheory.HasSubGammaMGF (fun ω ↦ ‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2)
      (4 * n * σ ^ 4) (4 * σ ^ 2) P := by
  rw [ProbabilityTheory.hasSubGammaMGF_iff]
  refine ⟨fun r hr hcr ↦ ?_, fun r hr hcr ↦ ?_⟩
  · have hσ2r : 2 * (σ : ℝ) ^ 2 * (2 * r) < 1 := by push_cast at hcr; linarith
    simpa [show (2 * r) / 2 = r by ring] using
      integrable_exp_half_mul_norm_sq_sub hX (by linarith) hσ2r
  · have hσ2r : 2 * (σ : ℝ) ^ 2 * (2 * r) < 1 := by push_cast at hcr; linarith
    have hmgf : ∫ ω, Real.exp (r * (‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2)) ∂P ≤
        Real.exp ((2 * r) ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2) := by
      simpa [show (2 * r) / 2 = r by ring] using
        integral_exp_half_mul_norm_sq_sub_le hX (by linarith) hσ2r
    rw [ProbabilityTheory.mgf]
    refine hmgf.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    have hden : 0 < 2 * (1 - 4 * (σ : ℝ) ^ 2 * r) := by push_cast at hcr; linarith
    rw [show (2 * r) ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2 =
        (4 * (n : ℝ) * (σ : ℝ) ^ 4 * r ^ 2) / 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden (by
      linarith [show 0 ≤ 4 * (σ : ℝ) ^ 2 * r by positivity])

/-- **Upper tail bound for squared norm (`eq:prob-squared-norm`, `nnd-hdhw.tex:87`)**:
for a `σ`-sub-Gaussian vector `X` in `ℝⁿ` with `0 < n` and `0 < σ`, and for every `u ≥ 0`,
`P.real {ω | n * σ² + u ≤ ‖X ω‖²} ≤ exp (-(1 / 8) * min (u² / (n * σ⁴)) (u / σ²))`. -/
theorem measureReal_norm_sq_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) (hn : 0 < n) (hσ : 0 < (σ : ℝ)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | (n : ℝ) * (σ : ℝ) ^ 2 + u ≤ ‖X ω‖ ^ 2} ≤
      Real.exp (-(1 / 8 : ℝ) * min (u ^ 2 / ((n : ℝ) * (σ : ℝ) ^ 4)) (u / (σ : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : {ω : Ω | (n : ℝ) * (σ : ℝ) ^ 2 + u ≤ ‖X ω‖ ^ 2} =
      {ω : Ω | u ≤ ‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hmarkov : ∀ t : ℝ, 0 ≤ t → 2 * (σ : ℝ) ^ 2 * t < 1 →
      P.real {ω | (n : ℝ) * (σ : ℝ) ^ 2 + u ≤ ‖X ω‖ ^ 2} ≤
        Real.exp (-(t * u) / 2 + t ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2) := by
    intro t ht hσt
    rw [hset]
    have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P)
      (X := fun ω ↦ ‖X ω‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2) u (by positivity : 0 ≤ t / 2)
      (integrable_exp_half_mul_norm_sq_sub hX ht hσt)
    have h2 := mul_le_mul_of_nonneg_left
      (integral_exp_half_mul_norm_sq_sub_le hX ht hσt) (Real.exp_nonneg (-(t / 2) * u))
    refine (h1.trans (by simpa [ProbabilityTheory.mgf] using h2)).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  rcases lt_or_ge u ((n : ℝ) * (σ : ℝ) ^ 2) with hu_lt | hu_ge
  · set t : ℝ := u / (2 * (n : ℝ) * (σ : ℝ) ^ 4)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hσt : 2 * (σ : ℝ) ^ 2 * t < 1 := by
      rw [show 2 * (σ : ℝ) ^ 2 * t = u / ((n : ℝ) * (σ : ℝ) ^ 2) by
        dsimp [t]; field_simp [hn_pos.ne', hσ.ne'], div_lt_one (by positivity)]
      exact hu_lt
    have hmin : min (u ^ 2 / ((n : ℝ) * (σ : ℝ) ^ 4)) (u / (σ : ℝ) ^ 2) =
        u ^ 2 / ((n : ℝ) * (σ : ℝ) ^ 4) := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hu (sq_nonneg (σ : ℝ))]
    rw [hmin]
    refine (hmarkov t ht hσt).trans_eq ?_
    congr 1; dsimp [t]; field_simp [hn_pos.ne', hσ.ne']; ring
  · set t₀ : ℝ := (2 * (σ : ℝ) ^ 2)⁻¹
    have ht₀ : 0 < t₀ := inv_pos.mpr (by positivity)
    have hev : ∀ᶠ t in 𝓝[<] t₀, P.real {ω | (n : ℝ) * (σ : ℝ) ^ 2 + u ≤ ‖X ω‖ ^ 2} ≤
        Real.exp (-(t * u) / 2 + t ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
      have hσt : 2 * (σ : ℝ) ^ 2 * t < 1 := by
        have := mul_lt_mul_of_pos_left ht.2 (by positivity : 0 < 2 * (σ : ℝ) ^ 2)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      exact hmarkov t ht.1.le hσt
    have htend : Tendsto
        (fun t : ℝ ↦ Real.exp (-(t * u) / 2 + t ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2))
        (𝓝[<] t₀)
        (𝓝 (Real.exp (-(t₀ * u) / 2 + t₀ ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2))) :=
      (Continuous.tendsto (by fun_prop) t₀).mono_left nhdsWithin_le_nhds
    have hlim := ge_of_tendsto htend hev
    have hmin : min (u ^ 2 / ((n : ℝ) * (σ : ℝ) ^ 4)) (u / (σ : ℝ) ^ 2) =
        u / (σ : ℝ) ^ 2 := by
      refine min_eq_right ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hu (sq_nonneg (σ : ℝ))]
    rw [hmin]
    refine hlim.trans (Real.exp_le_exp.mpr ?_)
    rw [show -(t₀ * u) / 2 + t₀ ^ 2 * ((n : ℝ) * (σ : ℝ) ^ 4) / 2 =
        -u / (4 * (σ : ℝ) ^ 2) + (n : ℝ) / 8 by dsimp [t₀]; field_simp [hσ.ne']; ring]
    have hle : (n : ℝ) / 8 ≤ u / (8 * (σ : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [show -u / (4 * (σ : ℝ) ^ 2) = -(2 * (u / (8 * (σ : ℝ) ^ 2))) by ring,
      show -(1 / 8 : ℝ) * (u / (σ : ℝ) ^ 2) = -(u / (8 * (σ : ℝ) ^ 2)) by ring]
    linarith

/-- **Zero-dimension boundary for squared norm tail**: in `EuclideanSpace ℝ (Fin 0)`, every
vector has norm `0`, so `P.real {ω | u ≤ ‖X ω‖²} = 0` for all `u > 0`. -/
theorem measureReal_norm_sq_ge_eq_zero_of_fin_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → EuclideanSpace ℝ (Fin 0)} {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ ‖X ω‖ ^ 2} = 0 := by
  have hempty : {ω : Ω | u ≤ ‖X ω‖ ^ 2} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h0 : X ω = 0 := Subsingleton.elim (X ω) 0
    simpa [h0] using hu
  rw [hempty, measureReal_empty]

/-- **Zero-variance boundary for squared norm tail**: when `σ = 0`, any `0`-sub-Gaussian vector
`X` vanishes `P`-almost surely, so `P.real {ω | u ≤ ‖X ω‖²} = 0` for all `u > 0`. -/
theorem measureReal_norm_sq_ge_eq_zero_of_sigma_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : IsSubgaussianVecK X 0 P)
    {u : ℝ} (hu : 0 < u) : P.real {ω | u ≤ ‖X ω‖ ^ 2} = 0 := by
  have hcoord : ∀ j : Fin n, (fun ω ↦ X ω j) =ᵐ[P] 0 := fun j ↦ by
    have h0 := hX.hasSubgaussianMGF_coord_euclideanSpace j
    rw [zero_pow two_ne_zero] at h0
    exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
  have hae0 : X =ᵐ[P] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {ω : Ω | ¬ X ω = 0} ⊆ ⋃ j : Fin n, {ω : Ω | ¬ X ω j = 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [Set.mem_iUnion]
      by_contra hcon
      simp only [Set.mem_ofPred_eq, not_exists, not_not] at hcon
      exact hω (by ext j; exact hcon j)
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    simpa [Filter.EventuallyEq, ae_iff] using hcoord j
  have hnull : P {ω | u ≤ ‖X ω‖ ^ 2} = 0 := by
    refine measure_mono_null (fun ω (hω : u ≤ ‖X ω‖ ^ 2) ↦ ?_) (ae_iff.mp hae0)
    intro hX0; simp [hX0] at hω; linarith
  simp [measureReal_def, hnull]

end UpperSquaredNorm

end Papers.arxiv_2402_10232
