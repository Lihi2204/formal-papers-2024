module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic

import PaperLib.Analysis.HarmonicMapping.Bloch
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Function Classes and Extremal Mappings for Elliptic and Quasiregular Harmonic Mappings

This module defines the planar harmonic mapping classes, sharp Landau-Bloch radii, and extremal
functions studied in Sections 1 and 2 of M.-S. Liu and H. Xu, *On the elliptic harmonic mappings
and sense-preserving harmonic mappings* (`main.tex`, lines
314–675):

1. $(K, K')$-elliptic harmonic mappings (`Papers.arxiv_2404_07666.IsEllipticHarmonicOn`) and
   $K$-quasiregular harmonic mappings (`Papers.arxiv_2404_07666.IsQuasiregularHarmonicOn`) on
   open subsets `U ⊆ ℂ`, together with their pointwise stretch bounds, reduction at `K' = 0`, and
   monotonicity.
2. Sharp Landau radii and extremal mappings for bounded-derivative holomorphic/harmonic mappings
   ($f_1$ with $f_1'(z) = \Lambda(1 - \Lambda z)/(\Lambda - z)$ and coefficient extremals $f_n$,
   $F_n$).

## Main declarations

* `Papers.arxiv_2404_07666.IsEllipticHarmonicOn`,
  `Papers.arxiv_2404_07666.IsQuasiregularHarmonicOn`,
  `Papers.arxiv_2404_07666.isEllipticHarmonicOn_zero_iff`,
  `Papers.arxiv_2404_07666.IsEllipticHarmonicOn.maxDirectionalStretch_le`,
  `Papers.arxiv_2404_07666.IsQuasiregularHarmonicOn.norm_deriv_bar_le`: $(K, K')$-elliptic and
  $K$-quasiregular harmonic mappings, pointwise upper distortion estimates, and positive/negative
  witnesses.
* `Papers.arxiv_2404_07666.ellipticStretchBound`,
  `Papers.arxiv_2404_07666.ellipticLandauRadius`,
  `Papers.arxiv_2404_07666.ellipticLandauSchlichtRadius`,
  `Papers.arxiv_2404_07666.ellipticJacobianLandauRadius`,
  `Papers.arxiv_2404_07666.ellipticJacobianLandauSchlichtRadius`,
  `Papers.arxiv_2404_07666.ellipticCoeffBound`,
  `Papers.arxiv_2404_07666.ellipticStretchCoeffBound`: sharp quadratic bounds and Landau-Bloch
  radii for Theorems 1–3 and Corollaries 1–5.
* `Papers.arxiv_2404_07666.landauBoundedStretchExtremal`,
  `Papers.arxiv_2404_07666.ellipticCoeffExtremal`,
  `Papers.arxiv_2404_07666.quasiregularCoeffExtremal`: the extremal mappings $f_1$, $f_n$, and
  $F_n$, with holomorphy/harmonicity, derivative formulas, boundedness, and distortion verification.

## Source correspondence

Corresponds to `main.tex`, Sections 1–2 (lines 314–675):

* Section 1 (lines 336–359): `IsEllipticHarmonicOn`, `IsQuasiregularHarmonicOn`,
  `isEllipticHarmonicOn_zero_iff`, `IsQuasiregularHarmonicOn.isEllipticHarmonicOn`,
  `IsEllipticHarmonicOn.maxDirectionalStretch_le`,
  `IsQuasiregularHarmonicOn.maxDirectionalStretch_le`,
  `IsQuasiregularHarmonicOn.norm_deriv_bar_le`.
* Theorems 1–2 (`\label{HLP-th1}`,
  lines 446–512): `ellipticStretchBound`, `ellipticLandauRadius`,
  `ellipticLandauSchlichtRadius`, `ellipticJacobianLandauRadius`,
  `ellipticJacobianLandauSchlichtRadius`.
* Theorem 3, Corollaries 3–5, and Conjecture 1 (`\label{HLP-th2}`, lines 535–611):
  `ellipticCoeffBound`, `ellipticStretchCoeffBound`, `ellipticCoeffExtremal`,
  `quasiregularCoeffExtremal`.
* Theorem A / Corollary 1 / Theorem 9 extremals (`\label{liu22}`, lines 376–380, 488, 551, 608,
  673): `landauBoundedStretchExtremal`, `ellipticCoeffExtremal`, `quasiregularCoeffExtremal`.

## Formalization Notes

None for the definitions in this module; in `main.tex`,
Definition 1.2 (line 343) writes "onto $\mathbb{C}$" for "into $\mathbb{C}$", and the extremals
`f_1` and `f_n` have isolated critical zeros inside `Metric.ball 0 1` where `complexJacobian = 0`
(so `IsEllipticHarmonicOn` and `IsQuasiregularHarmonicOn` hold with `0 ≤ complexJacobian`
throughout `Metric.ball 0 1` while strict positivity `0 < complexJacobian` holds outside those
finitely many critical points).
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Elliptic and quasiregular harmonic mappings -/

section EllipticQuasiregular

/-- A planar mapping `f : ℂ → ℂ` is *$(K, K')$-elliptic harmonic* on `U : Set ℂ` if `1 ≤ K`,
`0 ≤ K'`, `f` is harmonic on neighborhoods of `U`, `0 ≤ complexJacobian f z` on `U`
(sense-preserving up to isolated critical points where `J_f = 0`), and
`maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K'` for every `z ∈ U`. -/
def IsEllipticHarmonicOn (K K' : ℝ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  1 ≤ K ∧ 0 ≤ K' ∧ HarmonicOnNhd f U ∧
    (∀ z ∈ U, 0 ≤ complexJacobian f z) ∧
    ∀ z ∈ U, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K'

/-- Definitional characterization of `IsEllipticHarmonicOn`. -/
@[simp, grind =]
lemma isEllipticHarmonicOn_iff {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsEllipticHarmonicOn K K' f U ↔
      1 ≤ K ∧ 0 ≤ K' ∧ HarmonicOnNhd f U ∧
        (∀ z ∈ U, 0 ≤ complexJacobian f z) ∧
        ∀ z ∈ U, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K' := Iff.rfl

/-- Lower bound `1 ≤ K` extraction from `IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.one_le {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) : 1 ≤ K := hf.1

/-- Nonnegativity `0 ≤ K'` extraction from `IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.k'_nonneg {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) : 0 ≤ K' := hf.2.1

/-- Harmonicity extraction from `IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.harmonicOnNhd {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) : HarmonicOnNhd f U := hf.2.2.1

/-- Nonnegative Jacobian extraction from `IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.complexJacobian_nonneg {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) {z : ℂ} (hz : z ∈ U) : 0 ≤ complexJacobian f z :=
  hf.2.2.2.1 z hz

/-- Distortion inequality extraction from `IsEllipticHarmonicOn`. -/
theorem IsEllipticHarmonicOn.stretch_sq_le {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) {z : ℂ} (hz : z ∈ U) :
    maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z + K' :=
  hf.2.2.2.2 z hz

/-- A planar mapping `f : ℂ → ℂ` is *$K$-quasiregular harmonic* on `U : Set ℂ` if `1 ≤ K`, `f` is
harmonic on neighborhoods of `U`, and `maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z`
for every `z ∈ U`. -/
def IsQuasiregularHarmonicOn (K : ℝ) (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  1 ≤ K ∧ HarmonicOnNhd f U ∧
    ∀ z ∈ U, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z

/-- Definitional characterization of `IsQuasiregularHarmonicOn`. -/
@[simp, grind =]
lemma isQuasiregularHarmonicOn_iff {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsQuasiregularHarmonicOn K f U ↔
      1 ≤ K ∧ HarmonicOnNhd f U ∧
        ∀ z ∈ U, maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z := Iff.rfl

/-- Lower bound `1 ≤ K` extraction from `IsQuasiregularHarmonicOn`. -/
theorem IsQuasiregularHarmonicOn.one_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) : 1 ≤ K := hf.1

/-- Harmonicity extraction from `IsQuasiregularHarmonicOn`. -/
theorem IsQuasiregularHarmonicOn.harmonicOnNhd {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) : HarmonicOnNhd f U := hf.2.1

/-- Distortion inequality extraction from `IsQuasiregularHarmonicOn`. -/
theorem IsQuasiregularHarmonicOn.stretch_sq_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) {z : ℂ} (hz : z ∈ U) :
    maxDirectionalStretch f z ^ 2 ≤ K * complexJacobian f z := hf.2.2 z hz

/-- At `K' = 0`, $(K, 0)$-elliptic harmonic mappings coincide with $K$-quasiregular harmonic
mappings. -/
theorem isEllipticHarmonicOn_zero_iff {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ} :
    IsEllipticHarmonicOn K 0 f U ↔ IsQuasiregularHarmonicOn K f U := by
  simp only [isEllipticHarmonicOn_iff, isQuasiregularHarmonicOn_iff, le_refl, add_zero, true_and]
  refine ⟨fun ⟨hK, hharm, _, hle⟩ ↦ ⟨hK, hharm, hle⟩,
    fun ⟨hK, hharm, hle⟩ ↦ ⟨hK, hharm, fun z hz ↦ ?_, hle⟩⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h := hle z hz
  nlinarith [sq_nonneg (maxDirectionalStretch f z)]

/-- Monotonicity of `IsEllipticHarmonicOn` in the additive parameter `K'`. -/
theorem IsEllipticHarmonicOn.mono_K' {K K₁' K₂' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K₁' f U) (hK' : K₁' ≤ K₂') :
    IsEllipticHarmonicOn K K₂' f U :=
  ⟨hf.1, hf.2.1.trans hK', hf.2.2.1, hf.2.2.2.1, fun z hz ↦ (hf.2.2.2.2 z hz).trans (by linarith)⟩

/-- Monotonicity of `IsQuasiregularHarmonicOn` in the dilatation parameter `K`. -/
theorem IsQuasiregularHarmonicOn.mono {K₁ K₂ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K₁ f U) (hK : K₁ ≤ K₂) :
    IsQuasiregularHarmonicOn K₂ f U := by
  refine ⟨hf.1.trans hK, hf.2.1, fun z hz ↦ ?_⟩
  have hle := hf.2.2 z hz
  have hJ : 0 ≤ complexJacobian f z := by
    nlinarith [hf.1, sq_nonneg (maxDirectionalStretch f z)]
  nlinarith

/-- Every $K$-quasiregular harmonic mapping is $(K, K')$-elliptic harmonic for any `0 ≤ K'`. -/
theorem IsQuasiregularHarmonicOn.isEllipticHarmonicOn {K K' : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) (hK' : 0 ≤ K') :
    IsEllipticHarmonicOn K K' f U :=
  (isEllipticHarmonicOn_zero_iff.mpr hf).mono_K' hK'

/-- Unconditional upper bound
`complexJacobian f z ≤ maxDirectionalStretch f z * minDirectionalStretch f z`. -/
theorem complexJacobian_le_max_mul_min (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian f z ≤ maxDirectionalStretch f z * minDirectionalStretch f z := by
  rw [complexJacobian_apply, maxDirectionalStretch_apply, minDirectionalStretch_apply]
  have hsq : ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 =
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) *
        (‖planarWirtingerDeriv f z‖ - ‖planarWirtingerDerivBar f z‖) := by ring
  rw [hsq]
  exact mul_le_mul_of_nonneg_left (le_abs_self _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Quadratic bound on `maxDirectionalStretch` for a $(K, K')$-elliptic harmonic mapping: if
`minDirectionalStretch f z ≤ Λ`, then
`maxDirectionalStretch f z ≤ (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2`. -/
theorem IsEllipticHarmonicOn.maxDirectionalStretch_le {K K' Λ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) {z : ℂ} (hz : z ∈ U)
    (hlam : minDirectionalStretch f z ≤ Λ) :
    maxDirectionalStretch f z ≤ (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 := by
  have hK : 0 ≤ K := zero_le_one.trans hf.1
  have hK' : 0 ≤ K' := hf.2.1
  have hLam_nn : 0 ≤ Λ := (minDirectionalStretch_nonneg f z).trans hlam
  have hM_nn : 0 ≤ maxDirectionalStretch f z := maxDirectionalStretch_nonneg f z
  have hq : maxDirectionalStretch f z ^ 2 ≤ K * (maxDirectionalStretch f z * Λ) + K' := by
    refine (hf.2.2.2.2 z hz).trans ?_
    have h1 := (complexJacobian_le_max_mul_min f z).trans
      (mul_le_mul_of_nonneg_left hlam hM_nn)
    nlinarith
  have hcomp : (2 * maxDirectionalStretch f z - K * Λ) ^ 2 ≤ (K * Λ) ^ 2 + 4 * K' := by
    nlinarith
  have hsq_le : 2 * maxDirectionalStretch f z - K * Λ ≤ Real.sqrt ((K * Λ) ^ 2 + 4 * K') := by
    calc 2 * maxDirectionalStretch f z - K * Λ
        ≤ |2 * maxDirectionalStretch f z - K * Λ| := le_abs_self _
      _ = Real.sqrt ((2 * maxDirectionalStretch f z - K * Λ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((K * Λ) ^ 2 + 4 * K') := Real.sqrt_le_sqrt hcomp
  linarith

/-- Strict quadratic bound on `maxDirectionalStretch` for a $(K, K')$-elliptic harmonic mapping
when `minDirectionalStretch f z < Λ` and `0 < Λ`. -/
theorem IsEllipticHarmonicOn.maxDirectionalStretch_lt {K K' Λ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsEllipticHarmonicOn K K' f U) {z : ℂ} (hz : z ∈ U) (hΛ : 0 < Λ)
    (hlam : minDirectionalStretch f z < Λ) :
    maxDirectionalStretch f z < (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 := by
  have hK : 0 < K := zero_lt_one.trans_le hf.1
  have hK' : 0 ≤ K' := hf.2.1
  have hM_nn : 0 ≤ maxDirectionalStretch f z := maxDirectionalStretch_nonneg f z
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [← hM0]
    have hKL : 0 < K * Λ := mul_pos hK hΛ
    have hsq : 0 ≤ Real.sqrt ((K * Λ) ^ 2 + 4 * K') := Real.sqrt_nonneg _
    linarith
  · have hq : maxDirectionalStretch f z ^ 2 < K * (maxDirectionalStretch f z * Λ) + K' := by
      refine (hf.2.2.2.2 z hz).trans_lt ?_
      have h1 : complexJacobian f z < maxDirectionalStretch f z * Λ :=
        (complexJacobian_le_max_mul_min f z).trans_lt (mul_lt_mul_of_pos_left hlam hM_pos)
      nlinarith
    have hcomp : (2 * maxDirectionalStretch f z - K * Λ) ^ 2 < (K * Λ) ^ 2 + 4 * K' := by
      nlinarith
    have hsq_lt : 2 * maxDirectionalStretch f z - K * Λ < Real.sqrt ((K * Λ) ^ 2 + 4 * K') := by
      refine (le_abs_self _).trans_lt ?_
      rw [← Real.sqrt_sq_eq_abs (2 * maxDirectionalStretch f z - K * Λ)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hcomp
    linarith

/-- For a $K$-quasiregular harmonic mapping on `U`, `maxDirectionalStretch f z ≤ K * Λ` whenever
`minDirectionalStretch f z ≤ Λ`. -/
theorem IsQuasiregularHarmonicOn.maxDirectionalStretch_le {K Λ : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) {z : ℂ} (hz : z ∈ U)
    (hlam : minDirectionalStretch f z ≤ Λ) :
    maxDirectionalStretch f z ≤ K * Λ := by
  have h := (hf.isEllipticHarmonicOn le_rfl).maxDirectionalStretch_le hz hlam
  have hKL : 0 ≤ K * Λ := mul_nonneg (zero_le_one.trans hf.1)
    ((minDirectionalStretch_nonneg f z).trans hlam)
  rw [mul_zero, add_zero, Real.sqrt_sq hKL] at h
  linarith

/-- For a $K$-quasiregular harmonic mapping on `U`,
`maxDirectionalStretch f z ≤ K * minDirectionalStretch f z` at every `z ∈ U`. -/
theorem IsQuasiregularHarmonicOn.maxDirectionalStretch_le_mul_min {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) {z : ℂ} (hz : z ∈ U) :
    maxDirectionalStretch f z ≤ K * minDirectionalStretch f z :=
  hf.maxDirectionalStretch_le hz le_rfl

/-- For a $K$-quasiregular harmonic mapping on `U`,
`‖planarWirtingerDerivBar f z‖ ≤ ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖` and
`‖planarWirtingerDerivBar f z‖ ≤ ‖planarWirtingerDeriv f z‖` at every `z ∈ U`. -/
theorem IsQuasiregularHarmonicOn.norm_deriv_bar_le {K : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : IsQuasiregularHarmonicOn K f U) {z : ℂ} (hz : z ∈ U) :
    ‖planarWirtingerDerivBar f z‖ ≤
      ((K - 1) / (K + 1)) * ‖planarWirtingerDeriv f z‖ ∧
      ‖planarWirtingerDerivBar f z‖ ≤ ‖planarWirtingerDeriv f z‖ := by
  have hK : 1 ≤ K := hf.1
  have hK1 : 0 < K + 1 := by linarith
  have hle := hf.2.2 z hz
  rw [maxDirectionalStretch_apply, complexJacobian_apply] at hle
  set a := ‖planarWirtingerDeriv f z‖
  set b := ‖planarWirtingerDerivBar f z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hmul : (K + 1) * b ≤ (K - 1) * a := by
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [ha0, hb0]
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have hfac : (a + b) * (a + b) ≤ (a + b) * (K * (a - b)) := by nlinarith
      have hlin : a + b ≤ K * (a - b) := le_of_mul_le_mul_left hfac hab_pos
      nlinarith
  have hdiv : b ≤ ((K - 1) / (K + 1)) * a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK1]
    linarith
  have hfrac : (K - 1) / (K + 1) ≤ 1 := by
    rw [div_le_one hK1]
    linarith
  exact ⟨hdiv, hdiv.trans (mul_le_of_le_one_left ha hfrac)⟩

/-- Positive witness: the identity map on `ℂ` is $K$-quasiregular harmonic on any set `U` for
every `1 ≤ K`. -/
theorem isQuasiregularHarmonicOn_id {K : ℝ} (hK : 1 ≤ K) (U : Set ℂ) :
    IsQuasiregularHarmonicOn K id U := by
  have hid : HarmonicOnNhd (fun z : ℂ ↦ z) U := by
    simpa only [id_eq, map_zero, add_zero] using
      harmonicOnNhd_add_conj_of_analyticOnNhd (U := U) analyticOnNhd_id
        (analyticOnNhd_const (v := (0 : ℂ)))
  refine ⟨hK, hid, fun z _ ↦ ?_⟩
  rw [maxDirectionalStretch_apply, complexJacobian_apply, planarWirtingerDeriv_id',
    planarWirtingerDerivBar_id', norm_one, norm_zero]
  nlinarith

/-- Positive witness: the identity map on `ℂ` is $(K, K')$-elliptic harmonic on any set `U` for
every `1 ≤ K` and `0 ≤ K'`. -/
theorem isEllipticHarmonicOn_id {K K' : ℝ} (hK : 1 ≤ K) (hK' : 0 ≤ K') (U : Set ℂ) :
    IsEllipticHarmonicOn K K' id U :=
  (isQuasiregularHarmonicOn_id hK U).isEllipticHarmonicOn hK'

/-- Negative witness: complex conjugation is not $K$-quasiregular harmonic on any nonempty set
`U`. -/
theorem not_isQuasiregularHarmonicOn_conj {K : ℝ} {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsQuasiregularHarmonicOn K conj U := by
  rintro ⟨hK, _, hle⟩
  obtain ⟨z, hz⟩ := hU
  have h := hle z hz
  rw [maxDirectionalStretch_apply, planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
    complexJacobian_conj, norm_zero, norm_one] at h
  linarith

/-- Negative witness: complex conjugation is not $(K, K')$-elliptic harmonic on any nonempty set
`U` for any `K, K'`. -/
theorem not_isEllipticHarmonicOn_conj {K K' : ℝ} {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsEllipticHarmonicOn K K' conj U := by
  rintro ⟨_, _, _, hJ, _⟩
  obtain ⟨z, hz⟩ := hU
  have h := hJ z hz
  rw [complexJacobian_conj] at h
  linarith

end EllipticQuasiregular

/-! ### Elliptic radii and coefficient bounds -/

section RadiiAndBounds

/-- The quadratic upper bound $\Lambda_1 = \frac{K\Lambda + \sqrt{K^2\Lambda^2 + 4K'}}{2}$ on the
maximal directional stretch modulus. -/
@[expose] noncomputable def ellipticStretchBound (K K' Λ : ℝ) : ℝ :=
  (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) / 2

lemma ellipticStretchBound_def (K K' Λ : ℝ) :
    ellipticStretchBound K K' Λ = (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) / 2 := rfl

@[simp, grind =]
lemma ellipticStretchBound_zero {K Λ : ℝ} (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) :
    ellipticStretchBound K 0 Λ = K * Λ := by
  rw [ellipticStretchBound_def, mul_zero, add_zero,
    show K ^ 2 * Λ ^ 2 = (K * Λ) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hK hΛ)]
  ring

/-- The improved univalence radius $r_1 = \frac{2}{K\Lambda + \sqrt{K^2\Lambda^2 + 4K'}}$ in
Theorem 1 (`HLP-th1`). -/
@[expose] noncomputable def ellipticLandauRadius (K K' Λ : ℝ) : ℝ :=
  2 / (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K'))

lemma ellipticLandauRadius_def (K K' Λ : ℝ) :
    ellipticLandauRadius K K' Λ = 2 / (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) := rfl

lemma ellipticLandauRadius_eq_inv (K K' Λ : ℝ) :
    ellipticLandauRadius K K' Λ = (ellipticStretchBound K K' Λ)⁻¹ := by
  rw [ellipticLandauRadius_def, ellipticStretchBound_def, inv_div]

/-- The improved schlicht-disk radius
$\sigma_1 = \frac{1}{r_1} + \left(\frac{1}{r_1^3} - \frac{1}{r_1}\right)\ln(1 - r_1^2)$ in
Theorem 1 (`HLP-th1`). -/
@[expose] noncomputable def ellipticLandauSchlichtRadius (K K' Λ : ℝ) : ℝ :=
  let r₁ := ellipticLandauRadius K K' Λ
  1 / r₁ + (1 / r₁ ^ 3 - 1 / r₁) * Real.log (1 - r₁ ^ 2)

lemma ellipticLandauSchlichtRadius_def (K K' Λ : ℝ) :
    ellipticLandauSchlichtRadius K K' Λ =
      let r₁ := ellipticLandauRadius K K' Λ
      1 / r₁ + (1 / r₁ ^ 3 - 1 / r₁) * Real.log (1 - r₁ ^ 2) := rfl

/-- The improved univalence radius
$r_3 = \frac{2}{\sqrt{K + K'}(K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})}$ in Theorem 2 (`HLP-th3`). -/
@[expose] noncomputable def ellipticJacobianLandauRadius (K K' Λ : ℝ) : ℝ :=
  2 / (Real.sqrt (K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')))

lemma ellipticJacobianLandauRadius_def (K K' Λ : ℝ) :
    ellipticJacobianLandauRadius K K' Λ =
      2 / (Real.sqrt (K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K'))) := rfl

/-- The improved schlicht-disk radius
$\sigma_3 = \frac{1}{\sqrt{K + K'}}\left\{\frac{1}{r_3} +
  \left(\frac{1}{r_3^3} - \frac{1}{r_3}\right)\ln(1 - r_3^2)\right\}$ in Theorem 2 (`HLP-th3`). -/
@[expose] noncomputable def ellipticJacobianLandauSchlichtRadius (K K' Λ : ℝ) : ℝ :=
  let r₃ := ellipticJacobianLandauRadius K K' Λ
  1 / Real.sqrt (K + K') * (1 / r₃ + (1 / r₃ ^ 3 - 1 / r₃) * Real.log (1 - r₃ ^ 2))

lemma ellipticJacobianLandauSchlichtRadius_def (K K' Λ : ℝ) :
    ellipticJacobianLandauSchlichtRadius K K' Λ =
      let r₃ := ellipticJacobianLandauRadius K K' Λ
      1 / Real.sqrt (K + K') * (1 / r₃ + (1 / r₃ ^ 3 - 1 / r₃) * Real.log (1 - r₃ ^ 2)) := rfl

/-- The `n`-th coefficient upper bound
$\frac{(K + K')(K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})^2 - 4}
  {2 n (K + K')(K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})}$ in Theorem 3 (`HLP-th2`). -/
@[expose] noncomputable def ellipticCoeffBound (K K' Λ : ℝ) (n : ℕ) : ℝ :=
  ((K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) ^ 2 - 4) /
    (2 * (n : ℝ) * (K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')))

lemma ellipticCoeffBound_def (K K' Λ : ℝ) (n : ℕ) :
    ellipticCoeffBound K K' Λ n =
      ((K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) ^ 2 - 4) /
        (2 * (n : ℝ) * (K + K') * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K'))) := rfl

/-- The `n`-th coefficient upper bound
$\frac{(K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})^2 - 4}
  {2 n (K\Lambda + \sqrt{K^2\Lambda^2 + 4K'})}$ in Corollary 3 (`HLP-cr5`). -/
@[expose] noncomputable def ellipticStretchCoeffBound (K K' Λ : ℝ) (n : ℕ) : ℝ :=
  ((K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) ^ 2 - 4) /
    (2 * (n : ℝ) * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')))

lemma ellipticStretchCoeffBound_def (K K' Λ : ℝ) (n : ℕ) :
    ellipticStretchCoeffBound K K' Λ n =
      ((K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')) ^ 2 - 4) /
        (2 * (n : ℝ) * (K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K'))) := rfl

end RadiiAndBounds

/-! ### Extremal mappings $f_1$, $f_n$, and $F_n$ -/

section Extremals

/-- Extremal holomorphic mapping
$f_1(z) = \Lambda \int_0^z \frac{1 - \Lambda w}{\Lambda - w}\,dw
  = \Lambda^2 z + (\Lambda^3 - \Lambda)\ln(1 - z/\Lambda)$ for `1 ≤ Λ` (`ball 0 1`). -/
@[expose] noncomputable def landauBoundedStretchExtremal (Λ : ℝ) (z : ℂ) : ℂ :=
  (Λ : ℂ) ^ 2 * z + ((Λ : ℂ) ^ 3 - (Λ : ℂ)) * Complex.log (1 - z / (Λ : ℂ))

lemma landauBoundedStretchExtremal_def (Λ : ℝ) :
    landauBoundedStretchExtremal Λ =
      fun z ↦ (Λ : ℂ) ^ 2 * z + ((Λ : ℂ) ^ 3 - (Λ : ℂ)) * Complex.log (1 - z / (Λ : ℂ)) := rfl

@[simp, grind =]
lemma landauBoundedStretchExtremal_zero (Λ : ℝ) : landauBoundedStretchExtremal Λ 0 = 0 := by
  simp [landauBoundedStretchExtremal_def]

/-- For `1 ≤ Λ` and `z ∈ ball 0 1`, `1 - z / Λ` lies in the slit plane `Complex.slitPlane`. -/
lemma one_sub_div_mem_slitPlane {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z / (Λ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : (z / (Λ : ℂ)).re ≤ ‖z / (Λ : ℂ)‖ := Complex.re_le_norm _
  have hnorm : ‖z / (Λ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, div_lt_one hΛ0]
    exact hz1.trans_le hΛ
  simp only [sub_re, one_re]
  linarith

/-- For `1 ≤ Λ`, `landauBoundedStretchExtremal Λ` is holomorphic on `Metric.ball 0 1` with
derivative `Λ * (1 - Λ * z) / (Λ - z)`. -/
theorem hasDerivAt_landauBoundedStretchExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (landauBoundedStretchExtremal Λ)
      ((Λ : ℂ) * (1 - (Λ : ℂ) * z) / ((Λ : ℂ) - z)) z := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ0.ne'
  have hslit := one_sub_div_mem_slitPlane hΛ hz
  have hzΛ : (Λ : ℂ) - z ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [Complex.norm_real, Real.norm_of_nonneg hΛ0.le] at hnorm
    linarith [mem_ball_zero_iff.mp hz]
  have h1 : HasDerivAt (fun w : ℂ ↦ (Λ : ℂ) ^ 2 * w) ((Λ : ℂ) ^ 2) z := by
    simpa using (hasDerivAt_id z).const_mul ((Λ : ℂ) ^ 2)
  have h2 : HasDerivAt (fun w : ℂ ↦ 1 - w / (Λ : ℂ)) (-(Λ : ℂ)⁻¹) z := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id z).const_mul ((Λ : ℂ)⁻¹)).const_sub 1
  have h3 : HasDerivAt (fun w : ℂ ↦ ((Λ : ℂ) ^ 3 - Λ) * Complex.log (1 - w / (Λ : ℂ)))
      (((Λ : ℂ) ^ 3 - Λ) * (-(Λ : ℂ)⁻¹ / (1 - z / (Λ : ℂ)))) z :=
    (h2.clog hslit).const_mul ((Λ : ℂ) ^ 3 - Λ)
  have hsub' : (1 : ℂ) - z / (Λ : ℂ) ≠ 0 := slitPlane_ne_zero hslit
  rw [landauBoundedStretchExtremal_def]
  convert h1.add h3 using 1
  field_simp [hΛc, hzΛ, hsub']
  ring

/-- Holomorphy of `landauBoundedStretchExtremal Λ` on `Metric.ball 0 1` for `1 ≤ Λ`. -/
theorem differentiableOn_landauBoundedStretchExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    DifferentiableOn ℂ (landauBoundedStretchExtremal Λ) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_landauBoundedStretchExtremal hΛ hz).differentiableAt.differentiableWithinAt

/-- Formula for `deriv (landauBoundedStretchExtremal Λ) z` on `Metric.ball 0 1` for `1 ≤ Λ`. -/
theorem deriv_landauBoundedStretchExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (landauBoundedStretchExtremal Λ) z = (Λ : ℂ) * (1 - (Λ : ℂ) * z) / ((Λ : ℂ) - z) :=
  (hasDerivAt_landauBoundedStretchExtremal hΛ hz).deriv

/-- Derivative at the origin: `deriv (landauBoundedStretchExtremal Λ) 0 = 1` for `1 ≤ Λ`. -/
theorem deriv_landauBoundedStretchExtremal_zero {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    deriv (landauBoundedStretchExtremal Λ) 0 = 1 := by
  have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le hΛ).ne'
  rw [deriv_landauBoundedStretchExtremal hΛ (mem_ball_self one_pos)]
  field_simp [hΛc]
  ring

/-- Derivative bound: for `1 < Λ` and `z ∈ Metric.ball 0 1`,
`‖deriv (landauBoundedStretchExtremal Λ) z‖ < Λ`. -/
theorem norm_deriv_landauBoundedStretchExtremal_lt {Λ : ℝ} (hΛ : 1 < Λ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (landauBoundedStretchExtremal Λ) z‖ < Λ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [deriv_landauBoundedStretchExtremal hΛ.le hz, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hΛ0.le]
  have hdiff : ‖(Λ : ℂ) - z‖ ^ 2 - ‖(1 : ℂ) - (Λ : ℂ) * z‖ ^ 2 = (Λ ^ 2 - 1) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im]
    ring
  have hpos_diff : 0 < (Λ ^ 2 - 1) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith [norm_nonneg z])
  have hden_pos : 0 < ‖(Λ : ℂ) - z‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (sq_pos_iff.mp (by nlinarith [sq_nonneg ‖(1 : ℂ) - (Λ : ℂ) * z‖])))
  have hquot_lt : ‖(1 : ℂ) - (Λ : ℂ) * z‖ / ‖(Λ : ℂ) - z‖ < 1 :=
    (div_lt_one hden_pos).mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right hΛ0 hquot_lt

/-- Conjugation symmetry
`landauBoundedStretchExtremal Λ (conj z) = conj (landauBoundedStretchExtremal Λ z)`
for `1 ≤ Λ` and `z ∈ Metric.ball 0 1`. -/
theorem landauBoundedStretchExtremal_conj {Λ : ℝ} (hΛ : 1 ≤ Λ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    landauBoundedStretchExtremal Λ (conj z) = conj (landauBoundedStretchExtremal Λ z) := by
  have hslit : 1 - z / (Λ : ℂ) ∈ Complex.slitPlane := one_sub_div_mem_slitPlane hΛ hz
  have hconj_eq : 1 - conj z / (Λ : ℂ) = conj (1 - z / (Λ : ℂ)) := by
    simp [map_sub, map_div₀, conj_ofReal]
  have him_zero : (1 - z / (Λ : ℂ)).im = 0 → 0 < (1 - z / (Λ : ℂ)).re := fun him ↦ by
    rcases Complex.mem_slitPlane_iff.mp hslit with hre | him_ne
    · exact hre
    · exact False.elim (him_ne him)
  have hlog : Complex.log (1 - conj z / (Λ : ℂ)) = conj (Complex.log (1 - z / (Λ : ℂ))) := by
    rw [hconj_eq]
    exact Complex.log_conj (1 - z / (Λ : ℂ)) fun harg ↦ by
      have him0 : (1 - z / (Λ : ℂ)).im = 0 := by
        rw [← Complex.norm_mul_exp_arg_mul_I (1 - z / (Λ : ℂ)), harg]
        simp
      have hre0 : (1 - z / (Λ : ℂ)).re ≤ 0 := by
        rw [← Complex.norm_mul_exp_arg_mul_I (1 - z / (Λ : ℂ)), harg]
        simp [norm_nonneg]
      linarith [him_zero him0]
  simp only [landauBoundedStretchExtremal_def, hlog, map_add, map_mul, map_sub, map_pow,
    conj_ofReal]

/-- The real value of `landauBoundedStretchExtremal Λ` on real `x ∈ (-1, 1)` for `1 ≤ Λ`. -/
theorem landauBoundedStretchExtremal_ofReal {Λ x : ℝ} (hΛ : 1 ≤ Λ) (hx : |x| < 1) :
    landauBoundedStretchExtremal Λ (x : ℂ) =
      ((Λ ^ 2 * x + (Λ ^ 3 - Λ) * Real.log (1 - x / Λ) : ℝ) : ℂ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hpos : 0 < 1 - x / Λ := by
    rw [sub_pos, div_lt_one hΛ0]
    exact (abs_lt.mp hx).2.trans_le hΛ
  have hsub : (1 : ℂ) - (x : ℂ) / (Λ : ℂ) = ((1 - x / Λ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [landauBoundedStretchExtremal_def]
  dsimp only
  rw [hsub, ← Complex.ofReal_log hpos.le]
  push_cast
  ring

/-- Extremal holomorphic mapping for coefficient sharpness (Theorem 3, Corollaries 3–5):
$f_n(z) = \Lambda^2 z - \int_0^z \frac{\Lambda^3 - \Lambda}{\Lambda + w^{n-1}}\,dw$, defined on
`Metric.ball 0 1` by the convergent radial integral for `n ≥ 2` and `1 ≤ Λ`. -/
@[expose] noncomputable def ellipticCoeffExtremal (Λ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (Λ : ℂ) ^ 2 * z - ∫ t in (0 : ℝ)..1,
    ((Λ : ℂ) ^ 3 - (Λ : ℂ)) / ((Λ : ℂ) + ((t : ℂ) * z) ^ (n - 1)) * z

lemma ellipticCoeffExtremal_def (Λ : ℝ) (n : ℕ) :
    ellipticCoeffExtremal Λ n = fun z ↦
      (Λ : ℂ) ^ 2 * z - ∫ t in (0 : ℝ)..1,
        ((Λ : ℂ) ^ 3 - (Λ : ℂ)) / ((Λ : ℂ) + ((t : ℂ) * z) ^ (n - 1)) * z := rfl

@[simp, grind =]
lemma ellipticCoeffExtremal_zero (Λ : ℝ) (n : ℕ) : ellipticCoeffExtremal Λ n 0 = 0 := by
  simp [ellipticCoeffExtremal_def]

/-- For `1 ≤ Λ` and `z ∈ Metric.ball 0 1`, `(Λ : ℂ) + z ^ k ≠ 0`. -/
lemma add_pow_ne_zero_of_mem_ball {Λ : ℝ} (hΛ : 1 ≤ Λ) {k : ℕ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (Λ : ℂ) + z ^ k ≠ 0 := by
  intro h0
  have heq : (Λ : ℂ) = -z ^ k := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hΛ), norm_neg, norm_pow] at hnorm
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rcases eq_or_ne k 0 with rfl | hk
  · have hre : ((Λ : ℂ) + z ^ 0).re = 0 := by rw [h0, zero_re]
    simp only [pow_zero, add_re, ofReal_re, one_re] at hre
    linarith
  · have hlt : ‖z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg z) hz1 hk
    linarith

/-- Explicit holomorphic derivative of `ellipticCoeffExtremal Λ n` on `Metric.ball 0 1` for
`1 ≤ Λ` and `2 ≤ n`: `f_n'(z) = Λ * (1 + Λ * z ^ (n - 1)) / (Λ + z ^ (n - 1))`. -/
theorem hasDerivAt_ellipticCoeffExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (ellipticCoeffExtremal Λ n)
      ((Λ : ℂ) * (1 + (Λ : ℂ) * z ^ (n - 1)) / ((Λ : ℂ) + z ^ (n - 1))) z := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hn1 : 1 ≤ n - 1 := by omega
  let G : ℂ → ℂ := fun w ↦ ((Λ : ℂ) ^ 3 - (Λ : ℂ)) / ((Λ : ℂ) + w ^ (n - 1))
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have hd : DifferentiableAt ℂ (fun x : ℂ ↦ (Λ : ℂ) + x ^ (n - 1)) w :=
      (differentiableAt_id.pow (n - 1)).const_add (Λ : ℂ)
    exact ((differentiableAt_const (((Λ : ℂ) ^ 3 - (Λ : ℂ)))).div hd
      (add_pow_ne_zero_of_mem_ball hΛ hw)).differentiableWithinAt
  obtain ⟨P, hP⟩ := DifferentiableOn.isExactOn_ball hG_diff
  have hP_int : ∀ w ∈ ball (0 : ℂ) 1,
      P w - P 0 = ∫ t in (0 : ℝ)..1, G ((t : ℂ) * w) * w := by
    intro w hw
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (mem_ball_zero_iff.mp hw)
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ P ((s : ℂ) * w))
        (G ((t : ℂ) * w) * w) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      exact (hP _ (hseg t ht)).comp t h1
    have hc : ContinuousOn (fun t : ℝ ↦ G ((t : ℂ) * w) * w) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hG_diff.continuousOn.comp (by fun_prop) hseg).mul continuousOn_const
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm
  have hev : ellipticCoeffExtremal Λ n =ᶠ[𝓝 z] fun w ↦ (Λ : ℂ) ^ 2 * w - (P w - P 0) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [ellipticCoeffExtremal_def, hP_int w hw]
  have hd_sub : HasDerivAt (fun w ↦ (Λ : ℂ) ^ 2 * w - (P w - P 0))
      ((Λ : ℂ) ^ 2 - G z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (Λ : ℂ) ^ 2 * w) ((Λ : ℂ) ^ 2) z := by
      simpa using (hasDerivAt_id z).const_mul ((Λ : ℂ) ^ 2)
    exact h1.sub ((hP z hz).sub_const (P 0))
  have heq_d : (Λ : ℂ) ^ 2 - G z =
      (Λ : ℂ) * (1 + (Λ : ℂ) * z ^ (n - 1)) / ((Λ : ℂ) + z ^ (n - 1)) := by
    dsimp only [G]
    have hne := add_pow_ne_zero_of_mem_ball hΛ (k := n - 1) hz
    field_simp [hne]
    ring
  exact (hd_sub.congr_of_eventuallyEq hev).congr_deriv heq_d

/-- Holomorphy of `ellipticCoeffExtremal Λ n` on `Metric.ball 0 1` for `1 ≤ Λ` and `2 ≤ n`. -/
theorem differentiableOn_ellipticCoeffExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) :
    DifferentiableOn ℂ (ellipticCoeffExtremal Λ n) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_ellipticCoeffExtremal hΛ hn hz).differentiableAt.differentiableWithinAt

/-- Formula for `deriv (ellipticCoeffExtremal Λ n) z` on `Metric.ball 0 1` for `1 ≤ Λ` and
`2 ≤ n`. -/
theorem deriv_ellipticCoeffExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (ellipticCoeffExtremal Λ n) z =
      (Λ : ℂ) * (1 + (Λ : ℂ) * z ^ (n - 1)) / ((Λ : ℂ) + z ^ (n - 1)) :=
  (hasDerivAt_ellipticCoeffExtremal hΛ hn hz).deriv

/-- Derivative at the origin: `deriv (ellipticCoeffExtremal Λ n) 0 = 1` for `1 ≤ Λ` and
`2 ≤ n`. -/
theorem deriv_ellipticCoeffExtremal_zero {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) :
    deriv (ellipticCoeffExtremal Λ n) 0 = 1 := by
  have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le hΛ).ne'
  rw [deriv_ellipticCoeffExtremal hΛ hn (mem_ball_self one_pos),
    zero_pow (by omega : n - 1 ≠ 0), mul_zero, add_zero, add_zero, mul_one, div_self hΛc]

/-- Bound `‖deriv (ellipticCoeffExtremal Λ n) z‖ ≤ Λ` on `Metric.ball 0 1` for `1 ≤ Λ` and
`2 ≤ n`. -/
theorem norm_deriv_ellipticCoeffExtremal_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (ellipticCoeffExtremal Λ n) z‖ ≤ Λ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖z ^ (n - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
  rw [deriv_ellipticCoeffExtremal hΛ hn hz, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hΛ0.le]
  have hdiff : ‖(Λ : ℂ) + z ^ (n - 1)‖ ^ 2 - ‖(1 : ℂ) + (Λ : ℂ) * z ^ (n - 1)‖ ^ 2 =
      (Λ ^ 2 - 1) * (1 - ‖z ^ (n - 1)‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im]
    ring
  have hnn : 0 ≤ (Λ ^ 2 - 1) * (1 - ‖z ^ (n - 1)‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg (z ^ (n - 1))])
  have hden_pos : 0 < ‖(Λ : ℂ) + z ^ (n - 1)‖ :=
    norm_pos_iff.mpr (add_pow_ne_zero_of_mem_ball hΛ hz)
  have hquot_le : ‖(1 : ℂ) + (Λ : ℂ) * z ^ (n - 1)‖ / ‖(Λ : ℂ) + z ^ (n - 1)‖ ≤ 1 :=
    (div_le_one hden_pos).mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hΛ0.le hquot_le

/-- The extremal `f_n` is $(1, 0)$-elliptic (and $1$-quasiregular) harmonic on `Metric.ball 0 1`
with `complexJacobian = 1` and `minDirectionalStretch = 1` at `0`, and `minDirectionalStretch ≤ Λ`
everywhere on `Metric.ball 0 1`. -/
theorem isEllipticHarmonicOn_ellipticCoeffExtremal {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) :
    IsEllipticHarmonicOn 1 0 (ellipticCoeffExtremal Λ n) (ball 0 1) ∧
      ellipticCoeffExtremal Λ n 0 = 0 ∧
      complexJacobian (ellipticCoeffExtremal Λ n) 0 = 1 ∧
      minDirectionalStretch (ellipticCoeffExtremal Λ n) 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (ellipticCoeffExtremal Λ n) z ≤ Λ := by
  have hd := differentiableOn_ellipticCoeffExtremal hΛ hn
  have hharm : HarmonicOnNhd (ellipticCoeffExtremal Λ n) (ball 0 1) :=
    fun z hz ↦ ((hd.analyticOnNhd isOpen_ball) z hz).harmonicAt
  have hmin (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      minDirectionalStretch (ellipticCoeffExtremal Λ n) z =
        ‖deriv (ellipticCoeffExtremal Λ n) z‖ := by
    have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [minDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda, norm_zero, sub_zero, abs_norm]
  have hmax (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      maxDirectionalStretch (ellipticCoeffExtremal Λ n) z =
        ‖deriv (ellipticCoeffExtremal Λ n) z‖ := by
    have hda := hd.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [maxDirectionalStretch_apply, planarWirtingerDeriv_of_differentiableAt hda,
      planarWirtingerDerivBar_of_differentiableAt hda, norm_zero, add_zero]
  have hJ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      complexJacobian (ellipticCoeffExtremal Λ n) z =
        ‖deriv (ellipticCoeffExtremal Λ n) z‖ ^ 2 :=
    complexJacobian_of_differentiableAt (hd.differentiableAt (isOpen_ball.mem_nhds hz))
  refine ⟨⟨le_rfl, le_rfl, hharm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, ellipticCoeffExtremal_zero Λ n,
    ?_, ?_, fun z hz ↦ ?_⟩
  · rw [hJ z hz]; exact sq_nonneg _
  · rw [hmax z hz, hJ z hz, one_mul, add_zero]
  · rw [hJ 0 (mem_ball_self one_pos), deriv_ellipticCoeffExtremal_zero hΛ hn, norm_one, one_pow]
  · rw [hmin 0 (mem_ball_self one_pos), deriv_ellipticCoeffExtremal_zero hΛ hn, norm_one]
  · rw [hmin z hz]
    exact norm_deriv_ellipticCoeffExtremal_le hΛ hn hz

/-- Extremal harmonic mapping for Conjecture 1 (`HLP-con2`):
$F_n(z) = \frac{K+1}{2} f_n(z) + \frac{K-1}{2} \overline{f_n(z)}$. -/
@[expose] noncomputable def quasiregularCoeffExtremal (K Λ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((K + 1) / 2 : ℝ) * ellipticCoeffExtremal Λ n z +
    ((K - 1) / 2 : ℝ) * conj (ellipticCoeffExtremal Λ n z)

lemma quasiregularCoeffExtremal_def (K Λ : ℝ) (n : ℕ) :
    quasiregularCoeffExtremal K Λ n = fun z ↦
      ((K + 1) / 2 : ℝ) * ellipticCoeffExtremal Λ n z +
        ((K - 1) / 2 : ℝ) * conj (ellipticCoeffExtremal Λ n z) := rfl

@[simp, grind =]
lemma quasiregularCoeffExtremal_zero (K Λ : ℝ) (n : ℕ) :
    quasiregularCoeffExtremal K Λ n 0 = 0 := by
  simp [quasiregularCoeffExtremal_def]

/-- `quasiregularCoeffExtremal K Λ n` is $K$-quasiregular harmonic on `Metric.ball 0 1` with
`minDirectionalStretch _ 0 = 1` and `minDirectionalStretch _ z ≤ Λ` on `Metric.ball 0 1`. -/
theorem isQuasiregularHarmonicOn_quasiregularCoeffExtremal {K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
    {n : ℕ} (hn : 2 ≤ n) :
    IsQuasiregularHarmonicOn K (quasiregularCoeffExtremal K Λ n) (ball 0 1) ∧
      quasiregularCoeffExtremal K Λ n 0 = 0 ∧
      minDirectionalStretch (quasiregularCoeffExtremal K Λ n) 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (quasiregularCoeffExtremal K Λ n) z ≤ Λ := by
  let h : ℂ → ℂ := fun z ↦ (((K + 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
  let g : ℂ → ℂ := fun z ↦ (((K - 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
  have hfn := differentiableOn_ellipticCoeffExtremal hΛ hn
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := (differentiableOn_const _).mul hfn
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := (differentiableOn_const _).mul hfn
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) := hh_diff.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := hg_diff.analyticOnNhd isOpen_ball
  have heq : quasiregularCoeffExtremal K Λ n = fun z ↦ h z + conj (g z) := by
    ext z
    dsimp only [h, g]
    rw [quasiregularCoeffExtremal_def, map_mul, conj_ofReal]
  have hderiv_h (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      deriv h z = (((K + 1) / 2 : ℝ) : ℂ) * deriv (ellipticCoeffExtremal Λ n) z := by
    have hda := (hfn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hda.const_mul (((K + 1) / 2 : ℝ) : ℂ)).deriv
  have hderiv_g (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      deriv g z = (((K - 1) / 2 : ℝ) : ℂ) * deriv (ellipticCoeffExtremal Λ n) z := by
    have hda := (hfn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hda.const_mul (((K - 1) / 2 : ℝ) : ℂ)).deriv
  have hnorm_h (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖deriv h z‖ = (K + 1) / 2 * ‖deriv (ellipticCoeffExtremal Λ n) z‖ := by
    rw [hderiv_h z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnorm_g (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖deriv g z‖ = (K - 1) / 2 * ‖deriv (ellipticCoeffExtremal Λ n) z‖ := by
    rw [hderiv_g z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [heq]
  refine ⟨⟨hK, harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an, fun z hz ↦ ?_⟩,
    by simp [h, g], ?_, fun z hz ↦ ?_⟩
  · rw [maxDirectionalStretch_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
      complexJacobian_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
      hnorm_h z hz, hnorm_g z hz]
    nlinarith
  · rw [minDirectionalStretch_add_conj (hh_an 0 (mem_ball_self one_pos)).differentiableAt
        (hg_an 0 (mem_ball_self one_pos)).differentiableAt,
      hnorm_h 0 (mem_ball_self one_pos), hnorm_g 0 (mem_ball_self one_pos),
      deriv_ellipticCoeffExtremal_zero hΛ hn, norm_one, mul_one, mul_one,
      show (K + 1) / 2 - (K - 1) / 2 = 1 by ring, abs_one]
  · rw [minDirectionalStretch_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
      hnorm_h z hz, hnorm_g z hz,
      show (K + 1) / 2 * ‖deriv (ellipticCoeffExtremal Λ n) z‖ -
        (K - 1) / 2 * ‖deriv (ellipticCoeffExtremal Λ n) z‖ =
        ‖deriv (ellipticCoeffExtremal Λ n) z‖ by ring, abs_norm]
    exact norm_deriv_ellipticCoeffExtremal_le hΛ hn hz

end Extremals

end Papers.arxiv_2404_07666
