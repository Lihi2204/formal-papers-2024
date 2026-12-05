module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.BoundaryHall
public import Papers.arxiv_2401_10434.BoundaryLift
public import Papers.arxiv_2401_10434.HeinzExtremal
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.SmoothRKC

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2401_10434.BoundaryLimit

/-!
# Heinz-Type Lemma (Theorem 1.2), Erratum Refutation, and Sharpness at $\alpha = 0$

This module completes the formalization of Theorem 1.2 (`\label{theorem1.2}`, `\eqref{1.7}`), its
univalence repair and counterexample (`u(z) = z^2`), the non-surjectivity of the extremal candidate
$U_0$ onto $\mathbb{D}$, and the sharpness of the lower bound $\frac{27}{4\pi^2}$ at $\alpha = 0$
in Boyong Long, *"Some coefficient estimates on complex valued kernel $\alpha$-harmonic mappings"*
(`arXiv:2401.10434`).

## Main declarations

- `heinz_type_lemma`: Theorem 1.2 (repaired), establishing
  $|c_1|^2 + \frac{3\sqrt{3}}{\pi}|c_0|^2 + (\alpha+1)^{-2}|c_{-1}|^2 \ge \frac{27}{4\pi^2}$
  under the additional univalence hypothesis `Set.InjOn u Complex.openUnitDisk`.
- `heinz_type_lemma_wirtinger`: Wirtinger-derivative formulation of Theorem 1.2 without an
  explicit series parameter `c`.
- `heinz_type_lemma_unrepaired_disproof` and `not_heinz_type_lemma_unrepaired`: counterexamples via
  $u(z) = z^2$ for every $\alpha > -1$, proving that omitting univalence makes Theorem 1.2 false
  even for sense-preserving $\alpha$-harmonic surjections onto $\mathbb{D}$.
- `not_extremalU_zero_image_eq_disk`: proves $\mathrm{Re}(U_0(z)) \ge -1/2$ for all
  $z \in \mathbb{D}$, so $-3/4 \in \mathbb{D} \setminus U_0(\mathbb{D})$ and $U_0$ is not onto
  $\mathbb{D}$ (Remark 1(2) notes $U_0(\mathbb{D})$ is an equilateral triangle).
- `heinz_sharpness_alpha_zero`: proves that $\frac{27}{4\pi^2}$ is sharp as an infimum at
  $\alpha = 0$ via $C^3$ circle diffeomorphism approximations `rkc_smooth_circle_diffeo` of
  `extremalBoundary`.
- `heinz_type_lemma_id_witness`: joint non-vacuity witness showing `id` satisfies all hypotheses of
  Theorem 1.2 for every $\alpha > -1$.

## Source correspondence

- `\label{theorem1.2}`, `\eqref{1.7}`: `heinz_type_lemma`, `heinz_type_lemma_wirtinger`.
- Sharpness of `\eqref{1.7}` at `\alpha = 0`: `heinz_sharpness_alpha_zero`.
- `\label{remark1}` ($\alpha = 0$ non-onto): `not_extremalU_zero_image_eq_disk`.

## Formalization notes

- Theorem 1.2 (`L143-151`) omits the univalence hypothesis $u$ injective on $\mathbb{D}$:
  $u(z) = z^2$ satisfies every stated hypothesis (and is even sense-preserving) for all
  $\alpha > -1$ yet yields $0 < \frac{27}{4\pi^2}$ (`heinz_type_lemma_unrepaired_disproof`).
- `U_0` is not surjective onto $\mathbb{D}$ (`not_extremalU_zero_image_eq_disk`), and for
  $\alpha \in (-1, 0)$ does not even map $\mathbb{D}$ into $\mathbb{D}$ (`HeinzExtremal.lean`), so
  sharpness is formulated and proved via univalent self-map approximations at $\alpha = 0$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Theorem 1.2 (Repaired with Univalence) -/

/-- **Theorem 1.2 (Heinz's type lemma, repaired)** (`\label{theorem1.2}`, `\eqref{1.7}`):
if $u$ is a univalent complex-valued kernel $\alpha$-harmonic mapping with series representation
`HasAlphaSeries α u c` mapping `Complex.openUnitDisk` onto itself, then
$|c_1|^2 + \frac{3\sqrt{3}}{\pi}|c_0|^2 + (\alpha + 1)^{-2}|c_{-1}|^2 \ge \frac{27}{4\pi^2}$.
Univalence (`Set.InjOn u Complex.openUnitDisk`) is required for validity; see
`heinz_type_lemma_unrepaired_disproof`. -/
theorem heinz_type_lemma {α : ℝ} {u : ℂ → ℂ} {c : ℤ → ℂ}
    (hu : IsAlphaHarmonic α u) (hc : HasAlphaSeries α u c)
    (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    27 / (4 * Real.pi ^ 2) ≤
      ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 +
        (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 := by
  obtain ⟨f, θ, hf_per, hf_norm, hf_memLp, hc_pos, hc_neg, hθ_ord, hθ_ae⟩ :=
    exists_monotone_or_antitone_boundary_lift hu.alpha_gt_neg_one hc hinj himg
  exact heinz_coeff_lower_bound_of_monotone_or_antitone hu.alpha_gt_neg_one
    hf_per hf_norm hf_memLp hc_pos hc_neg hθ_ord hθ_ae

/-- Wirtinger-derivative formulation of **Theorem 1.2 (repaired)** without an explicit series
argument `c`: for any univalent $\alpha$-harmonic mapping $u$ with $u(\mathbb{D}) = \mathbb{D}$,
$|\partial_z u(0)|^2 + \frac{3\sqrt{3}}{\pi}|u(0)|^2 +
(\alpha + 1)^{-2}|\partial_{\bar z} u(0)|^2 \ge \frac{27}{4\pi^2}$. -/
theorem heinz_type_lemma_wirtinger {α : ℝ} {u : ℂ → ℂ}
    (hu : IsAlphaHarmonic α u) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    27 / (4 * Real.pi ^ 2) ≤
      ‖Complex.planarWirtingerDeriv u 0‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖u 0‖ ^ 2 +
        (α + 1)⁻¹ ^ 2 * ‖Complex.planarWirtingerDerivBar u 0‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hasAlphaSeries_of_isAlphaHarmonic hu
  rw [← hc.coeff_one_eq_wirtinger, ← hc.coeff_zero, ← hc.coeff_neg_one_eq_wirtingerBar]
  exact heinz_type_lemma hu hc hinj himg

/-! ### Erratum 1: Counterexample $u(z) = z^2$ Without Univalence -/

private def sqSeriesCoeff (k : ℤ) : ℂ :=
  if k = 2 then 1 else 0

private lemma hasUnitConvergenceRadius_sqSeriesCoeff : HasUnitConvergenceRadius sqSeriesCoeff := by
  refine hasUnitConvergenceRadius_iff.mpr fun R hR ↦ ?_
  rw [Filter.eventually_cofinite]
  refine (({0, 2} : Finset ℤ).finite_toSet).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hk ⊢
  by_contra hnot
  push Not at hnot
  have hnat_ne : ((k.natAbs : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnot.1))
  have hzero : ‖sqSeriesCoeff k‖ ^ ((k.natAbs : ℝ)⁻¹) = 0 := by
    simp only [sqSeriesCoeff, hnot.2, ↓reduceIte, norm_zero]
    exact Real.zero_rpow hnat_ne
  linarith

private lemma hasAlphaSeries_sq (α : ℝ) :
    HasAlphaSeries α (fun z : ℂ ↦ z ^ 2) sqSeriesCoeff := by
  refine hasAlphaSeries_iff.mpr ⟨hasUnitConvergenceRadius_sqSeriesCoeff, fun z _ ↦ ?_⟩
  have hs1 : Summable fun k : ℕ ↦ sqSeriesCoeff (k : ℤ) * z ^ k := by
    refine summable_of_ne_finset_zero (s := {2}) fun k hk ↦ ?_
    have hk2 : (k : ℤ) ≠ 2 := by
      simp only [Finset.mem_singleton] at hk
      omega
    simp [sqSeriesCoeff, hk2]
  have hzero_neg (k : ℕ) :
      sqSeriesCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1) = 0 := by
    have hne : -(k + 1 : ℤ) ≠ 2 := by omega
    rw [sqSeriesCoeff, ite_eq_right hne, zero_mul, zero_mul]
  have hs2 : Summable fun k : ℕ ↦
      sqSeriesCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1) := by
    simp_rw [hzero_neg]
    exact summable_zero
  refine ⟨hs1, hs2, ?_⟩
  have ht1 : (∑' k : ℕ, sqSeriesCoeff (k : ℤ) * z ^ k) = z ^ 2 := by
    rw [tsum_eq_single 2]
    · simp [sqSeriesCoeff]
    · intro k hk
      have hk2 : (k : ℤ) ≠ 2 := by omega
      simp [sqSeriesCoeff, hk2]
  have ht2 : (∑' k : ℕ,
      sqSeriesCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) *
        (star z) ^ (k + 1)) = 0 := by
    simp_rw [hzero_neg]
    exact tsum_zero
  rw [ht1, ht2, add_zero]

private lemma isAlphaSensePreservingOnDisk_sq :
    IsAlphaSensePreservingOnDisk (fun z : ℂ ↦ z ^ 2) := by
  rw [isAlphaSensePreservingOnDisk_iff]
  intro z₀ _
  rw [isAlphaSensePreservingAt_iff]
  have hdz (z : ℂ) : Complex.planarWirtingerDeriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2) z := differentiableAt_fun_id.pow 2
    rw [Complex.planarWirtingerDeriv_of_differentiableAt hd]
    simp
  have hdbar_star (z : ℂ) :
      Complex.planarWirtingerDeriv (star ∘ fun w : ℂ ↦ w ^ 2) z = 0 := by
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2) z := differentiableAt_fun_id.pow 2
    rw [planarWirtingerDeriv_star_comp (hd.restrictScalars ℝ),
      Complex.planarWirtingerDerivBar_pow, star_zero]
  have hwit : (1 / 2 : ℂ) ∈ Complex.openUnitDisk ∧
      Complex.planarWirtingerDeriv (fun w : ℂ ↦ w ^ 2) (1 / 2 : ℂ) ≠ 0 := by
    refine ⟨?_, ?_⟩
    · rw [Complex.mem_openUnitDisk_iff]
      norm_num
    · rw [hdz]
      norm_num
  have hne : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ,
      Complex.planarWirtingerDeriv (fun w : ℂ ↦ w ^ 2) z ≠ 0 := by
    rcases eq_or_ne z₀ 0 with rfl | hz₀
    · refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      rw [hdz]
      exact mul_ne_zero two_ne_zero (Set.mem_compl_singleton_iff.mp hz)
    · have hball : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := by
        filter_upwards [Metric.ball_mem_nhds z₀ (norm_pos_iff.mpr hz₀)] with z hz h0
        rw [mem_ball_iff_norm, h0, zero_sub, norm_neg] at hz
        exact lt_irrefl _ hz
      filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hdz]
      exact mul_ne_zero two_ne_zero hz
  refine ⟨⟨1 / 2, hwit⟩, hne, 0, by simp, ?_⟩
  have hquot : (fun z : ℂ ↦
      Complex.planarWirtingerDeriv (star ∘ fun w : ℂ ↦ w ^ 2) z /
        Complex.planarWirtingerDeriv (fun w : ℂ ↦ w ^ 2) z) = fun _ ↦ 0 := by
    ext z
    rw [hdbar_star z, zero_div]
  rw [hquot]
  exact tendsto_const_nhds

private lemma sq_image_openUnitDisk :
    (fun z : ℂ ↦ z ^ 2) '' Complex.openUnitDisk = Complex.openUnitDisk := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [Complex.mem_openUnitDisk_iff, norm_pow]
    have hz1 := Complex.mem_openUnitDisk_iff.mp hz
    nlinarith [norm_nonneg z]
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, by simp, by simp⟩
    · let z : ℂ := Complex.exp ((2 : ℂ)⁻¹ * Complex.log w)
      have hzsq : z ^ 2 = w := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        push_cast
        have hmul : (2 : ℂ) * ((2 : ℂ)⁻¹ * Complex.log w) = Complex.log w := by ring
        rw [hmul, Complex.exp_log hw0]
      have hz_disk : z ∈ Complex.openUnitDisk := by
        rw [Complex.mem_openUnitDisk_iff]
        have hnorm_sq : ‖z‖ ^ 2 < 1 := by
          rw [← norm_pow, hzsq]
          exact Complex.mem_openUnitDisk_iff.mp hw
        by_contra! hge
        nlinarith [norm_nonneg z]
      exact ⟨z, hz_disk, hzsq⟩

/-- **Erratum 1 counterexample (`L143-151`)**: for every $\alpha > -1$, the quadratic monomial
$u(z) = z^2$ is $\alpha$-harmonic, admits the series expansion `HasAlphaSeries α u c`, is
sense-preserving on `Complex.openUnitDisk`, and maps `Complex.openUnitDisk` onto itself, yet
violates the Heinz lower bound `(1.7)` with value $0 < \frac{27}{4\pi^2}$. -/
theorem heinz_type_lemma_unrepaired_disproof {α : ℝ} (hα : -1 < α) :
    ∃ (u : ℂ → ℂ) (c : ℤ → ℂ),
      IsAlphaHarmonic α u ∧ HasAlphaSeries α u c ∧
        IsAlphaSensePreservingOnDisk u ∧
        u '' Complex.openUnitDisk = Complex.openUnitDisk ∧
        ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 +
          (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 < 27 / (4 * Real.pi ^ 2) := by
  refine ⟨fun z ↦ z ^ 2, sqSeriesCoeff, isAlphaHarmonic_pow hα 2, hasAlphaSeries_sq α,
    isAlphaSensePreservingOnDisk_sq, sq_image_openUnitDisk, ?_⟩
  have hc1 : sqSeriesCoeff 1 = 0 := by simp [sqSeriesCoeff]
  have hc0 : sqSeriesCoeff 0 = 0 := by simp [sqSeriesCoeff]
  have hcm1 : sqSeriesCoeff (-1) = 0 := by simp [sqSeriesCoeff]
  rw [hc1, hc0, hcm1, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_zero, add_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Literal quantified refutation of Theorem 1.2 without univalence (`L143-151`) for every
$\alpha > -1$. -/
theorem not_heinz_type_lemma_unrepaired {α : ℝ} (hα : -1 < α) :
    ¬ ∀ (u : ℂ → ℂ) (c : ℤ → ℂ),
      IsAlphaHarmonic α u → HasAlphaSeries α u c →
      u '' Complex.openUnitDisk = Complex.openUnitDisk →
      27 / (4 * Real.pi ^ 2) ≤
        ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 +
          (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 := by
  intro h
  obtain ⟨u, c, hu, hc, _, himg, hlt⟩ := heinz_type_lemma_unrepaired_disproof hα
  exact not_le_of_gt hlt (h u c hu hc himg)

/-! ### Non-Surjectivity of $U_0$ onto $\mathbb{D}$ -/

private lemma poissonKernelAlpha_zero_eq_ofReal {w : ℂ} (hw : w ∈ Complex.openUnitDisk) :
    poissonKernelAlpha 0 w = (((1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
  have hw1 : ‖w‖ < 1 := Complex.mem_openUnitDisk_iff.mp hw
  have h1w : 1 - w ≠ 0 := by
    intro h
    have hnorm : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have hconj : (1 - w) * (1 - star w) = ((‖1 - w‖ ^ 2 : ℝ) : ℂ) := by
    have hst : (1 - star w : ℂ) = (starRingEnd ℂ) (1 - w) := by simp
    rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [poissonKernelAlpha_apply, zero_add, Real.rpow_one, Complex.ofReal_one, Complex.cpow_one,
    hconj, Complex.ofReal_div]

private lemma neg_half_le_extremalBoundary_re (φ : ℝ) :
    -1 / 2 ≤ (extremalBoundary φ).re := by
  rw [extremalBoundary_apply]
  dsimp only
  split_ifs
  · simp; norm_num
  · rw [show Complex.I * (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · rw [show -Complex.I * (2 * (Real.pi : ℂ) / 3) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · simp; norm_num

/-- At $\alpha = 0$, the Remark 1 extremal candidate `extremalU 0` satisfies
$\mathrm{Re}(U_0(z)) \ge -1/2$ for all $z \in \mathbb{D}$, so $-3/4 \in \mathbb{D}
\setminus U_0(\mathbb{D})$ and $U_0(\mathbb{D}) \ne \mathbb{D}$. -/
theorem not_extremalU_zero_image_eq_disk :
    extremalU 0 '' Complex.openUnitDisk ≠ Complex.openUnitDisk := by
  have hre_ge : ∀ z ∈ Complex.openUnitDisk, -1 / 2 ≤ (extremalU 0 z).re := by
    intro z hz
    have hz1 : ‖z‖ < 1 := Complex.mem_openUnitDisk_iff.mp hz
    let K : ℝ → ℝ := fun φ ↦ (poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ))).re
    have hw_disk (φ : ℝ) : z * Complex.exp (-Complex.I * φ) ∈ Complex.openUnitDisk := by
      rw [Complex.mem_openUnitDisk_iff, norm_mul,
        show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz1
    have hK_eq (φ : ℝ) :
        poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) = (K φ : ℂ) := by
      dsimp only [K]
      rw [poissonKernelAlpha_zero_eq_ofReal (hw_disk φ), Complex.ofReal_re]
    have hK_nn (φ : ℝ) : 0 ≤ K φ := by
      dsimp only [K]
      rw [poissonKernelAlpha_zero_eq_ofReal (hw_disk φ), Complex.ofReal_re]
      have hw1 : ‖z * Complex.exp (-Complex.I * φ)‖ < 1 :=
        Complex.mem_openUnitDisk_iff.mp (hw_disk φ)
      exact div_nonneg (by nlinarith [norm_nonneg (z * Complex.exp (-Complex.I * φ))]) (sq_nonneg _)
    have hK_cont : Continuous K := by
      have heq : K = fun φ : ℝ ↦
          (1 - ‖z‖ ^ 2) / ‖1 - z * Complex.exp (-Complex.I * φ)‖ ^ 2 := by
        ext φ
        dsimp only [K]
        rw [poissonKernelAlpha_zero_eq_ofReal (hw_disk φ), Complex.ofReal_re, norm_mul,
          show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [heq]
      refine Continuous.div continuous_const ?_ fun φ ↦ ?_
      · exact ((continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm.pow
          2)
      · have hw1 : ‖z * Complex.exp (-Complex.I * φ)‖ < 1 :=
          Complex.mem_openUnitDisk_iff.mp (hw_disk φ)
        have hne : 1 - z * Complex.exp (-Complex.I * φ) ≠ 0 := by
          intro h
          have hnorm : ‖z * Complex.exp (-Complex.I * φ)‖ = 1 := by
            rw [← sub_eq_zero.mp h, norm_one]
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hK_int : IntervalIntegrable K volume 0 (2 * Real.pi) :=
      hK_cont.intervalIntegrable 0 (2 * Real.pi)
    have h1 := poissonKernelAlpha_integral_eq_one (α := 0) (by norm_num) hz
    have h1_re : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), K φ = 1 := by
      have hre := congrArg Complex.re h1
      have hint_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ))) =
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), K φ : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        exact intervalIntegral.integral_congr fun φ _ ↦ hK_eq φ
      rw [hint_eq, Complex.one_re] at hre
      simpa [← Complex.ofReal_inv, ← Complex.ofReal_mul] using hre
    have hprod_int : IntervalIntegrable (fun φ : ℝ ↦
        poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ)
        volume 0 (2 * Real.pi) := by
      have hm : AEStronglyMeasurable (fun φ : ℝ ↦
          poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ)
          (volume.restrict (Ι 0 (2 * Real.pi))) := by
        have h1m : AEStronglyMeasurable (fun φ : ℝ ↦ (K φ : ℂ))
            (volume.restrict (Ι 0 (2 * Real.pi))) :=
          (Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable
        have hm_b : Measurable extremalBoundary := by
          have hsub : extremalBoundary = fun φ ↦
              if toIcoMod Real.two_pi_pos 0 φ < Real.pi / 3 then 1
              else if toIcoMod Real.two_pi_pos 0 φ < Real.pi then
                Complex.exp (Complex.I * (2 * Real.pi / 3))
              else if toIcoMod Real.two_pi_pos 0 φ < 5 * Real.pi / 3 then
                Complex.exp (-Complex.I * (2 * Real.pi / 3))
              else 1 := extremalBoundary_def
          rw [hsub]
          have hm_mod : Measurable (toIcoMod Real.two_pi_pos (0 : ℝ)) := by
            have heq : toIcoMod Real.two_pi_pos (0 : ℝ) =
                fun x : ℝ ↦ x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
              ext x
              have h := toIcoMod_sub_self Real.two_pi_pos (0 : ℝ) x
              rw [toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul, Int.cast_neg] at h
              linarith
            rw [heq]
            exact measurable_id.sub
              ((measurable_from_top.comp (measurable_id.div_const (2 * Real.pi)).floor).mul_const _)
          exact (Measurable.ite measurableSet_Iio measurable_const
            (Measurable.ite measurableSet_Iio measurable_const
              (Measurable.ite measurableSet_Iio measurable_const measurable_const))).comp hm_mod
        exact (h1m.mul hm_b.aestronglyMeasurable).congr
          (ae_of_all _ fun φ ↦ by simp only [Pi.mul_apply]; rw [hK_eq φ])
      obtain ⟨M₀, hM₀⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
          hK_cont.continuousOn
      refine (intervalIntegrable_const (c := M₀) (μ := volume) (a := 0)
        (b := 2 * Real.pi)).mono_fun' hm ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ ↦ ?_
      dsimp only
      rw [norm_mul, norm_extremalBoundary, mul_one, hK_eq φ, Complex.norm_real,
        Real.norm_of_nonneg (hK_nn φ)]
      exact (le_abs_self _).trans (hM₀ φ (Set.Ioc_subset_Icc_self hφ))
    have hre_int : IntervalIntegrable (fun φ : ℝ ↦
        (poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ).re)
        volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
        (Complex.reCLM.integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hprod_int))
    have hmono : ∫ φ in (0 : ℝ)..(2 * Real.pi), (-1 / 2 : ℝ) * K φ ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ).re := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK_int.const_mul _) hre_int
        fun φ _ ↦ ?_
      rw [hK_eq φ, Complex.re_ofReal_mul, mul_comm (K φ)]
      exact mul_le_mul_of_nonneg_right (neg_half_le_extremalBoundary_re φ) (hK_nn φ)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hU_re : (extremalU 0 z).re = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ).re := by
      rw [extremalU_apply, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hprod_int]
      rfl
    rw [hU_re]
    calc (-1 / 2 : ℝ) = (-1 / 2 : ℝ) * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), K φ) := by
          rw [h1_re, mul_one]
      _ = (2 * Real.pi)⁻¹ * ((-1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), K φ) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (poissonKernelAlpha 0 (z * Complex.exp (-Complex.I * φ)) * extremalBoundary φ).re :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  intro heq
  have hmem : (-3 / 4 : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff]
    norm_num
  rw [← heq] at hmem
  obtain ⟨z, hz, hzu⟩ := hmem
  have hre := hre_ge z hz
  rw [hzu] at hre
  norm_num at hre

/-! ### Smooth Approximation of `extremalBoundary` and Sharpness at $\alpha = 0$ -/

private def psiSmooth (δ t : ℝ) : ℝ :=
  (2 * Real.pi / 3) * Real.smoothTransition ((t - (Real.pi / 3 - δ)) / (2 * δ))

private def tildeTheta (δ φ : ℝ) : ℝ :=
  let p : ℝ := 2 * Real.pi / 3
  p * (⌊φ / p⌋ : ℝ) + psiSmooth δ (φ - p * (⌊φ / p⌋ : ℝ))

private lemma psiSmooth_zero_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ Real.pi / 3 - δ) :
    psiSmooth δ t = 0 := by
  dsimp only [psiSmooth]
  have hle : (t - (Real.pi / 3 - δ)) / (2 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma psiSmooth_eq_period_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : Real.pi / 3 + δ ≤ t) :
    psiSmooth δ t = 2 * Real.pi / 3 := by
  dsimp only [psiSmooth]
  have hge : 1 ≤ (t - (Real.pi / 3 - δ)) / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]

private lemma psiSmooth_range (δ t : ℝ) :
    0 ≤ psiSmooth δ t ∧ psiSmooth δ t ≤ 2 * Real.pi / 3 := by
  dsimp only [psiSmooth]
  have hp : 0 ≤ 2 * Real.pi / 3 := by positivity
  refine ⟨mul_nonneg hp (Real.smoothTransition.nonneg _), ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hp

private lemma psiSmooth_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (psiSmooth δ) := by
  intro a b hab
  dsimp only [psiSmooth]
  refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma tildeTheta_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (tildeTheta δ) := by
  intro a b hab
  let p : ℝ := 2 * Real.pi / 3
  have hp : 0 < p := by dsimp only [p]; positivity
  have hfl : ⌊a / p⌋ ≤ ⌊b / p⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab hp.le)
  rcases eq_or_lt_of_le hfl with heq | hlt
  · dsimp only [tildeTheta]
    change p * (⌊a / p⌋ : ℝ) + psiSmooth δ (a - p * (⌊a / p⌋ : ℝ)) ≤
      p * (⌊b / p⌋ : ℝ) + psiSmooth δ (b - p * (⌊b / p⌋ : ℝ))
    rw [heq]
    exact add_le_add_right (psiSmooth_mono hδ (by linarith)) _
  · have hsucc : (⌊a / p⌋ : ℝ) + 1 ≤ (⌊b / p⌋ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    have hmul : p * ((⌊a / p⌋ : ℝ) + 1) ≤ p * (⌊b / p⌋ : ℝ) :=
      mul_le_mul_of_nonneg_left hsucc hp.le
    have hexp : p * ((⌊a / p⌋ : ℝ) + 1) = p * (⌊a / p⌋ : ℝ) + 2 * Real.pi / 3 := by
      dsimp only [p]; ring
    have hr1 := (psiSmooth_range δ (a - p * (⌊a / p⌋ : ℝ))).2
    have hr2 := (psiSmooth_range δ (b - p * (⌊b / p⌋ : ℝ))).1
    dsimp only [tildeTheta]
    change p * (⌊a / p⌋ : ℝ) + psiSmooth δ (a - p * (⌊a / p⌋ : ℝ)) ≤
      p * (⌊b / p⌋ : ℝ) + psiSmooth δ (b - p * (⌊b / p⌋ : ℝ))
    linarith

private lemma tildeTheta_add_period (δ φ : ℝ) :
    tildeTheta δ (φ + 2 * Real.pi / 3) = tildeTheta δ φ + 2 * Real.pi / 3 := by
  let p : ℝ := 2 * Real.pi / 3
  have hp : p ≠ 0 := by dsimp only [p]; positivity
  dsimp only [tildeTheta]
  change p * (⌊(φ + p) / p⌋ : ℝ) + psiSmooth δ (φ + p - p * (⌊(φ + p) / p⌋ : ℝ)) =
    (p * (⌊φ / p⌋ : ℝ) + psiSmooth δ (φ - p * (⌊φ / p⌋ : ℝ))) + p
  rw [add_div, div_self hp, Int.floor_add_one, Int.cast_add, Int.cast_one]
  have hsub : φ + p - p * ((⌊φ / p⌋ : ℝ) + 1) = φ - p * (⌊φ / p⌋ : ℝ) := by ring
  rw [hsub]
  ring

private lemma tildeTheta_add_two_pi (δ φ : ℝ) :
    tildeTheta δ (φ + 2 * Real.pi) = tildeTheta δ φ + 2 * Real.pi := by
  have h1 := tildeTheta_add_period δ φ
  have h2 := tildeTheta_add_period δ (φ + 2 * Real.pi / 3)
  have h3 := tildeTheta_add_period δ (φ + 2 * Real.pi / 3 + 2 * Real.pi / 3)
  have heq : φ + 2 * Real.pi = φ + 2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3 := by
    ring
  rw [heq, h3, h2, h1]
  ring

private lemma tildeTheta_contDiff {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 3) :
    ContDiff ℝ 3 (tildeTheta δ) := by
  rw [contDiff_iff_contDiffAt]
  intro φ₀
  let p : ℝ := 2 * Real.pi / 3
  have hp : 0 < p := by dsimp only [p]; positivity
  let k : ℤ := ⌊φ₀ / p⌋
  have hk_lo : p * (k : ℝ) ≤ φ₀ := by
    have h := (le_div_iff₀ hp).mp (Int.floor_le (φ₀ / p))
    linarith
  have hk_hi : φ₀ < p * ((k : ℝ) + 1) := by
    have h := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (φ₀ / p))
    linarith
  by_cases hmid : φ₀ < p * (k : ℝ) + (Real.pi / 3 - δ)
  · let r : ℝ := Real.pi / 3 - δ
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt_p : r < p := by dsimp only [r, p]; linarith
    let U : Set ℝ := Set.Ioo (p * (k : ℝ) - r) (p * (k : ℝ) + r)
    have hφ₀_U : φ₀ ∈ U := ⟨by linarith, hmid⟩
    have hev : tildeTheta δ =ᶠ[𝓝 φ₀] fun _ ↦ p * (k : ℝ) := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hφ₀_U) fun φ hφ ↦ ?_
      rcases le_or_gt (p * (k : ℝ)) φ with hle | hlt
      · have hlt1 : φ < p * ((k : ℝ) + 1) := by linarith [hφ.2]
        have hfl : ⌊φ / p⌋ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith)⟩
        dsimp only [tildeTheta]
        change p * (⌊φ / p⌋ : ℝ) + psiSmooth δ (φ - p * (⌊φ / p⌋ : ℝ)) = p * (k : ℝ)
        rw [hfl, psiSmooth_zero_of_le hδ0 (by dsimp only [r] at hφ; linarith [hφ.2]), add_zero]
      · have hgt1 : p * ((k - 1 : ℤ) : ℝ) < φ := by
          push_cast; dsimp only [r, p] at hφ ⊢; linarith [hφ.1]
        have hfl : ⌊φ / p⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hp).mpr (by linarith [hgt1]), (div_lt_iff₀ hp).mpr (by push_cast; linarith)⟩
        have hge : Real.pi / 3 + δ ≤ φ - p * ((k - 1 : ℤ) : ℝ) := by
          push_cast; dsimp only [r, p] at hφ ⊢; linarith [hφ.1]
        dsimp only [tildeTheta]
        change p * (⌊φ / p⌋ : ℝ) + psiSmooth δ (φ - p * (⌊φ / p⌋ : ℝ)) = p * (k : ℝ)
        rw [hfl, psiSmooth_eq_period_of_le hδ0 hge]
        push_cast
        dsimp only [p]
        ring
    exact (contDiffAt_const (c := p * (k : ℝ))).congr_of_eventuallyEq hev
  · have hr_pos : 0 < Real.pi / 3 - δ := by linarith
    have hφ₀_gt : p * (k : ℝ) < φ₀ := by linarith
    let U : Set ℝ := Set.Ioo (p * (k : ℝ)) (p * ((k : ℝ) + 1))
    have hφ₀_U : φ₀ ∈ U := ⟨hφ₀_gt, hk_hi⟩
    have hev : tildeTheta δ =ᶠ[𝓝 φ₀] fun φ ↦ p * (k : ℝ) + psiSmooth δ (φ - p * (k : ℝ)) := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hφ₀_U) fun φ hφ ↦ ?_
      have hfl : ⌊φ / p⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hp).mpr (by linarith [hφ.1]), (div_lt_iff₀ hp).mpr (by linarith [hφ.2])⟩
      dsimp only [tildeTheta]
      change p * (⌊φ / p⌋ : ℝ) + psiSmooth δ (φ - p * (⌊φ / p⌋ : ℝ)) = _
      rw [hfl]
    have hc : ContDiff ℝ 3 (fun φ ↦ p * (k : ℝ) + psiSmooth δ (φ - p * (k : ℝ))) := by
      refine contDiff_const.add (contDiff_const.mul ?_)
      exact (Real.smoothTransition.contDiff (n := 3)).comp
        (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)
    exact hc.contDiffAt.congr_of_eventuallyEq hev

private lemma tildeTheta_eq_zero_of_abs_lt {δ x : ℝ} (hδ0 : 0 < δ)
    (hx : |x| < Real.pi / 3 - δ) : tildeTheta δ x = 0 := by
  let p : ℝ := 2 * Real.pi / 3
  have hp : 0 < p := by dsimp only [p]; positivity
  have hx_lo : -(Real.pi / 3 - δ) < x := (abs_lt.mp hx).1
  have hx_hi : x < Real.pi / 3 - δ := (abs_lt.mp hx).2
  rcases le_or_gt 0 x with hx0 | hx0
  · have hfl : ⌊x / p⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hp).mpr (by simpa using hx0),
       (div_lt_iff₀ hp).mpr (by dsimp only [p]; linarith)⟩
    dsimp only [tildeTheta]
    change p * (⌊x / p⌋ : ℝ) + psiSmooth δ (x - p * (⌊x / p⌋ : ℝ)) = 0
    rw [hfl, Int.cast_zero, mul_zero, sub_zero, zero_add, psiSmooth_zero_of_le hδ0 hx_hi.le]
  · have hfl : ⌊x / p⌋ = -1 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hp).mpr (by dsimp only [p]; push_cast; linarith),
       (div_lt_iff₀ hp).mpr (by push_cast; linarith)⟩
    dsimp only [tildeTheta]
    change p * (⌊x / p⌋ : ℝ) + psiSmooth δ (x - p * (⌊x / p⌋ : ℝ)) = 0
    rw [hfl, Int.cast_neg, Int.cast_one,
      psiSmooth_eq_period_of_le hδ0 (by dsimp only [p]; linarith)]
    dsimp only [p]
    ring

private def thetaApprox (n : ℕ) (φ : ℝ) : ℝ :=
  let δ : ℝ := Real.pi / (6 * ((n + 1 : ℕ) : ℝ))
  let η : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
  (1 - η) * tildeTheta δ φ + η * φ

private lemma thetaApprox_contDiff (n : ℕ) : ContDiff ℝ 3 (thetaApprox n) := by
  have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
  have hδ1 : Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) < Real.pi / 3 := by
    have h6 : (3 : ℝ) < 6 * ((n + 1 : ℕ) : ℝ) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) h6
  exact (contDiff_const.mul (tildeTheta_contDiff hδ0 hδ1)).add (contDiff_const.mul contDiff_id)

private lemma thetaApprox_per (n : ℕ) (φ : ℝ) :
    thetaApprox n (φ + 2 * Real.pi) = thetaApprox n φ + 2 * Real.pi := by
  dsimp only [thetaApprox]
  rw [tildeTheta_add_two_pi]
  ring

private lemma thetaApprox_deriv_pos (n : ℕ) (φ : ℝ) : 0 < deriv (thetaApprox n) φ := by
  have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
  have hδ1 : Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) < Real.pi / 3 := by
    have h6 : (3 : ℝ) < 6 * ((n + 1 : ℕ) : ℝ) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) h6
  let δ : ℝ := Real.pi / (6 * ((n + 1 : ℕ) : ℝ))
  let η : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
  have hd_t : DifferentiableAt ℝ (tildeTheta δ) φ :=
    (tildeTheta_contDiff hδ0 hδ1).differentiable (by decide) φ
  have hd_mono : 0 ≤ deriv (tildeTheta δ) φ := (tildeTheta_mono hδ0).deriv_nonneg
  have h1 : HasDerivAt (fun x ↦ (1 - η) * tildeTheta δ x)
      ((1 - η) * deriv (tildeTheta δ) φ) φ :=
    hd_t.hasDerivAt.const_mul (1 - η)
  have h2 : HasDerivAt (fun x ↦ η * x) η φ := by
    simpa using (hasDerivAt_id φ).const_mul η
  have heq : (fun x ↦ (1 - η) * tildeTheta δ x + η * x) = thetaApprox n := rfl
  have hsum : HasDerivAt (thetaApprox n) ((1 - η) * deriv (tildeTheta δ) φ + η) φ :=
    heq ▸ h1.add h2
  rw [hsum.deriv]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 := by
    dsimp only [η]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
  nlinarith

private lemma extremalBoundary_eq_on_pieces {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    extremalBoundary φ =
      if φ < Real.pi / 3 then 1
      else if φ < Real.pi then Complex.exp (Complex.I * (2 * Real.pi / 3))
      else if φ < 5 * Real.pi / 3 then Complex.exp (-Complex.I * (2 * Real.pi / 3))
      else 1 := by
  rw [extremalBoundary_apply]
  have hmod : toIcoMod Real.two_pi_pos 0 φ = φ :=
    (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨hφ.1.le, by linarith [hφ.2]⟩
  rw [hmod]

private lemma tendsto_rkcBoundary_thetaApprox {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi))
    (h1 : φ ≠ Real.pi / 3) (h2 : φ ≠ Real.pi) (h3 : φ ≠ 5 * Real.pi / 3) :
    Tendsto (fun n : ℕ ↦ rkcBoundary (thetaApprox n) φ) atTop (𝓝 (extremalBoundary φ)) := by
  have hδ_lim : Tendsto (fun n : ℕ ↦ Real.pi / (6 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ 6 * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.div_atTop hnat
  have hη_lim : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hstep : ∃ L : ℝ, Complex.unitCircleParam L = extremalBoundary φ ∧
      ∀ᶠ n : ℕ in atTop,
        tildeTheta (Real.pi / (6 * ((n + 1 : ℕ) : ℝ))) φ = L := by
    rw [extremalBoundary_eq_on_pieces hφ]
    rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · refine ⟨0, by simp [Complex.unitCircleParam_def, ite_eq_left hlt1], ?_⟩
      filter_upwards [hδ_lim.eventually (Iio_mem_nhds (sub_pos.mpr hlt1))] with n hn
      have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
      have habs : |φ| < Real.pi / 3 - Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by
        rw [abs_of_pos hφ.1]; linarith
      exact tildeTheta_eq_zero_of_abs_lt hδ0 habs
    · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · refine ⟨2 * Real.pi / 3, ?_, ?_⟩
        · rw [ite_eq_right (not_lt.mpr hgt1.le), ite_eq_left hlt2, Complex.unitCircleParam_def]
          congr 1; push_cast; ring
        · have hgap : 0 < min (φ - Real.pi / 3) (Real.pi - φ) :=
            lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)
          filter_upwards [hδ_lim.eventually (Iio_mem_nhds hgap)] with n hn
          have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
          have habs : |φ - 2 * Real.pi / 3| <
              Real.pi / 3 - Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_lt]
            exact ⟨by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
              by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
          have hp := tildeTheta_add_period (Real.pi / (6 * ((n + 1 : ℕ) : ℝ)))
            (φ - 2 * Real.pi / 3)
          rw [sub_add_cancel, tildeTheta_eq_zero_of_abs_lt hδ0 habs, zero_add] at hp
          exact hp
      · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
        · refine ⟨4 * Real.pi / 3, ?_, ?_⟩
          · rw [ite_eq_right (not_lt.mpr (by linarith [Real.pi_pos] : Real.pi / 3 ≤ φ)),
              ite_eq_right (not_lt.mpr hgt2.le), ite_eq_left hlt3, Complex.unitCircleParam_def]
            have hdif : Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ) =
                -Complex.I * (2 * Real.pi / 3) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
            rw [hdif, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          · have hgap : 0 < min (φ - Real.pi) (5 * Real.pi / 3 - φ) :=
              lt_min (sub_pos.mpr hgt2) (sub_pos.mpr hlt3)
            filter_upwards [hδ_lim.eventually (Iio_mem_nhds hgap)] with n hn
            have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
            have habs : |φ - 4 * Real.pi / 3| <
                Real.pi / 3 - Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by
              rw [abs_lt]
              exact ⟨by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
                by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
            have hp1 := tildeTheta_add_period (Real.pi / (6 * ((n + 1 : ℕ) : ℝ)))
              (φ - 4 * Real.pi / 3)
            have hp2 := tildeTheta_add_period (Real.pi / (6 * ((n + 1 : ℕ) : ℝ)))
              (φ - 2 * Real.pi / 3)
            rw [show φ - 4 * Real.pi / 3 + 2 * Real.pi / 3 = φ - 2 * Real.pi / 3 by ring] at hp1
            rw [sub_add_cancel] at hp2
            rw [hp2, hp1, tildeTheta_eq_zero_of_abs_lt hδ0 habs]
            ring
        · refine ⟨2 * Real.pi, ?_, ?_⟩
          · rw [ite_eq_right (not_lt.mpr (by linarith [Real.pi_pos] : Real.pi / 3 ≤ φ)),
              ite_eq_right (not_lt.mpr (by linarith [Real.pi_pos] : Real.pi ≤ φ)),
              ite_eq_right (not_lt.mpr hgt3.le), Complex.unitCircleParam_def]
            rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
              push_cast; ring, Complex.exp_two_pi_mul_I]
          · have hgap : 0 < min (φ - 5 * Real.pi / 3) (7 * Real.pi / 3 - φ) :=
              lt_min (sub_pos.mpr hgt3) (sub_pos.mpr (by linarith [hφ.2, Real.pi_pos]))
            filter_upwards [hδ_lim.eventually (Iio_mem_nhds hgap)] with n hn
            have hδ0 : 0 < Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by positivity
            have habs : |φ - 2 * Real.pi| <
                Real.pi / 3 - Real.pi / (6 * ((n + 1 : ℕ) : ℝ)) := by
              rw [abs_lt]
              exact ⟨by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
                by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
            have hp := tildeTheta_add_two_pi (Real.pi / (6 * ((n + 1 : ℕ) : ℝ)))
              (φ - 2 * Real.pi)
            rw [sub_add_cancel, tildeTheta_eq_zero_of_abs_lt hδ0 habs, zero_add] at hp
            exact hp
  obtain ⟨L, hL_eq, hL_ev⟩ := hstep
  have hθ_lim : Tendsto (fun n : ℕ ↦ thetaApprox n φ) atTop (𝓝 L) := by
    have hbase : Tendsto (fun n : ℕ ↦ (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * L + ((n + 2 : ℕ) : ℝ)⁻¹ * φ)
        atTop (𝓝 ((1 - 0) * L + 0 * φ)) :=
      ((tendsto_const_nhds.sub hη_lim).mul tendsto_const_nhds).add (hη_lim.mul tendsto_const_nhds)
    rw [sub_zero, one_mul, zero_mul, add_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [hL_ev] with n hn
    dsimp only [thetaApprox]
    rw [hn]
  have hcirc := Complex.continuous_unitCircleParam.continuousAt.tendsto.comp hθ_lim
  rw [hL_eq] at hcirc
  exact hcirc.congr fun n ↦ (rkcBoundary_apply (thetaApprox n) φ).symm

private lemma integral_exp_const_piece (k : ℤ) (a b : ℝ) :
    ∫ φ in a..b, Complex.exp (-Complex.I * (k : ℂ) * φ) =
      if k = 0 then ((b - a : ℝ) : ℂ)
      else (Complex.exp (-Complex.I * (k : ℂ) * b) -
        Complex.exp (-Complex.I * (k : ℂ) * a)) / (-Complex.I * (k : ℂ)) := by
  by_cases hk : k = 0
  · subst hk
    simp [Complex.real_smul]
  · rw [ite_eq_right hk]
    have hden : -Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ φ ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * t) / (-Complex.I * (k : ℂ)))
          (Complex.exp (-Complex.I * (k : ℂ) * φ)) φ := fun φ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (k : ℂ) * (t : ℂ))
          (-Complex.I * (k : ℂ)) φ := by
        simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul (-Complex.I * (k : ℂ))
      have h2 := (h1.cexp).div_const (-Complex.I * (k : ℂ))
      refine h2.congr_deriv ?_
      field_simp [hden]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b)).trans
      (sub_div _ _ _).symm

private lemma integral_exp_mul_extremalBoundary_split (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ =
      (∫ φ in (0 : ℝ)..(Real.pi / 3), Complex.exp (-Complex.I * (k : ℂ) * φ)) +
        Complex.exp (Complex.I * (2 * Real.pi / 3)) *
          (∫ φ in (Real.pi / 3)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * φ)) +
        Complex.exp (-Complex.I * (2 * Real.pi / 3)) *
          (∫ φ in Real.pi..(5 * Real.pi / 3), Complex.exp (-Complex.I * (k : ℂ) * φ)) +
        (∫ φ in (5 * Real.pi / 3)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ)) := by
  have hm_b : Measurable extremalBoundary := by
    have hsub : extremalBoundary = fun φ ↦
        if toIcoMod Real.two_pi_pos 0 φ < Real.pi / 3 then 1
        else if toIcoMod Real.two_pi_pos 0 φ < Real.pi then
          Complex.exp (Complex.I * (2 * Real.pi / 3))
        else if toIcoMod Real.two_pi_pos 0 φ < 5 * Real.pi / 3 then
          Complex.exp (-Complex.I * (2 * Real.pi / 3))
        else 1 := extremalBoundary_def
    rw [hsub]
    have hm_mod : Measurable (toIcoMod Real.two_pi_pos (0 : ℝ)) := by
      have heq : toIcoMod Real.two_pi_pos (0 : ℝ) =
          fun x : ℝ ↦ x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        ext x
        have h := toIcoMod_sub_self Real.two_pi_pos (0 : ℝ) x
        rw [toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul, Int.cast_neg] at h
        linarith
      rw [heq]
      exact measurable_id.sub
        ((measurable_from_top.comp (measurable_id.div_const (2 * Real.pi)).floor).mul_const _)
    exact (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const))).comp hm_mod
  have hint_full : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ)
      volume 0 (2 * Real.pi) := by
    refine (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)
      (a := 0) (b := 2 * Real.pi)).mono_fun' ?_ ?_
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
        hm_b).aestronglyMeasurable
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine (ae_restrict_mem measurableSet_Ioc).mono fun φ _ ↦ ?_
      dsimp only
      rw [norm_mul, norm_extremalBoundary, mul_one,
        show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hI (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Real.pi) :
      IntervalIntegrable
        (fun φ : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ) volume a b :=
    hint_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb⟩)))
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (Real.pi / 3) le_rfl (by positivity) (by linarith [Real.pi_pos]))
    (hI (Real.pi / 3) Real.pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 Real.pi le_rfl (by positivity) (by linarith [Real.pi_pos]))
    (hI Real.pi (5 * Real.pi / 3) (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (5 * Real.pi / 3) le_rfl (by positivity) (by linarith [Real.pi_pos]))
    (hI (5 * Real.pi / 3) (2 * Real.pi) (by positivity) (by linarith [Real.pi_pos]) le_rfl)
  rw [← hsplit3, ← hsplit2, ← hsplit1]
  have heq1 :
      ∫ φ in (0 : ℝ)..(Real.pi / 3),
          Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ =
        ∫ φ in (0 : ℝ)..(Real.pi / 3), Complex.exp (-Complex.I * (k : ℂ) * φ) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    rw [extremalBoundary_eq_on_pieces ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩,
      ite_eq_left hφ.2, mul_one]
  have heq2 :
      ∫ φ in (Real.pi / 3)..Real.pi,
          Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ =
        Complex.exp (Complex.I * (2 * Real.pi / 3)) *
          ∫ φ in (Real.pi / 3)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * φ) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    rw [extremalBoundary_eq_on_pieces ⟨by linarith [hφ.1, Real.pi_pos],
      by linarith [hφ.2, Real.pi_pos]⟩, ite_eq_right (not_lt.mpr hφ.1.le),
      ite_eq_left hφ.2, mul_comm]
  have heq3 :
      ∫ φ in Real.pi..(5 * Real.pi / 3),
          Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ =
        Complex.exp (-Complex.I * (2 * Real.pi / 3)) *
          ∫ φ in Real.pi..(5 * Real.pi / 3), Complex.exp (-Complex.I * (k : ℂ) * φ) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    rw [extremalBoundary_eq_on_pieces ⟨by linarith [hφ.1, Real.pi_pos],
      by linarith [hφ.2, Real.pi_pos]⟩,
      ite_eq_right (not_lt.mpr (by linarith [hφ.1, Real.pi_pos])),
      ite_eq_right (not_lt.mpr hφ.1.le), ite_eq_left hφ.2, mul_comm]
  have heq4 :
      ∫ φ in (5 * Real.pi / 3)..(2 * Real.pi),
          Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ =
        ∫ φ in (5 * Real.pi / 3)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    rw [extremalBoundary_eq_on_pieces ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩,
      ite_eq_right (not_lt.mpr (by linarith [hφ.1, Real.pi_pos])),
      ite_eq_right (not_lt.mpr (by linarith [hφ.1, Real.pi_pos])),
      ite_eq_right (not_lt.mpr hφ.1.le), mul_one]
  rw [heq1, heq2, heq3, heq4]

private lemma extremal_fourier_vals :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), extremalBoundary φ) = 0 ∧
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (1 : ℤ) * φ) * extremalBoundary φ) =
      ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ∧
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (-1 : ℤ) * φ) * extremalBoundary φ) = 0 := by
  have hexp_ofReal (t : ℝ) :
      Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg_ofReal (t : ℝ) :
      Complex.exp (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    have h := hexp_ofReal (-t)
    rw [Complex.ofReal_neg, mul_neg, ← neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg] at h
    rw [sub_eq_add_neg, ← neg_mul]
    exact h
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos_5pi3 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hsin_5pi3 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three]
  have hω_cube :
      1 + Complex.exp (Complex.I * (2 * Real.pi / 3)) +
        Complex.exp (-Complex.I * (2 * Real.pi / 3)) = 0 := by
    rw [show (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      hexp_ofReal, hexp_neg_ofReal, hcos_2pi3, hsin_2pi3]
    push_cast
    ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h0 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), extremalBoundary φ = 0 := by
    have heq : (∫ φ in (0 : ℝ)..(2 * Real.pi), extremalBoundary φ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * φ) *
          extremalBoundary φ := by
      refine intervalIntegral.integral_congr fun φ _ ↦ by simp
    rw [heq, integral_exp_mul_extremalBoundary_split 0, integral_exp_const_piece,
      integral_exp_const_piece, integral_exp_const_piece, integral_exp_const_piece]
    simp only [↓reduceIte]
    have hcomb : ((Real.pi / 3 - 0 : ℝ) : ℂ) +
        Complex.exp (Complex.I * (2 * Real.pi / 3)) * ((Real.pi - Real.pi / 3 : ℝ) : ℂ) +
        Complex.exp (-Complex.I * (2 * Real.pi / 3)) *
          ((5 * Real.pi / 3 - Real.pi : ℝ) : ℂ) +
        ((2 * Real.pi - 5 * Real.pi / 3 : ℝ) : ℂ) =
        ((2 * Real.pi / 3 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (2 * Real.pi / 3)) +
          Complex.exp (-Complex.I * (2 * Real.pi / 3))) := by
      push_cast; ring
    rw [hcomb, hω_cube, mul_zero, mul_zero]
  have h1 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (1 : ℤ) * φ) * extremalBoundary φ =
      ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [integral_exp_mul_extremalBoundary_split 1, integral_exp_const_piece,
      integral_exp_const_piece, integral_exp_const_piece, integral_exp_const_piece]
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one, mul_one,
      show -Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero]
    rw [hexp_neg_ofReal (Real.pi / 3), hexp_neg_ofReal Real.pi,
      hexp_neg_ofReal (5 * Real.pi / 3), hexp_neg_ofReal (2 * Real.pi),
      Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi,
      hcos_5pi3, hsin_5pi3, Real.cos_two_pi, Real.sin_two_pi,
      show (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      hexp_ofReal, hexp_neg_ofReal, hcos_2pi3, hsin_2pi3]
    simp only [div_neg, Complex.div_I]
    push_cast
    ring_nf
    simp only [hI2]
    field_simp [hpi_ne]
  have hm1 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (-1 : ℤ) * φ) * extremalBoundary φ = 0 := by
    rw [integral_exp_mul_extremalBoundary_split (-1), integral_exp_const_piece,
      integral_exp_const_piece, integral_exp_const_piece, integral_exp_const_piece]
    have hne : (-1 : ℤ) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg,
      show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp, Complex.exp_zero]
    rw [hexp_ofReal (Real.pi / 3), hexp_ofReal Real.pi, hexp_ofReal (5 * Real.pi / 3),
      hexp_ofReal (2 * Real.pi), Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_pi, Real.sin_pi, hcos_5pi3, hsin_5pi3, Real.cos_two_pi, Real.sin_two_pi,
      show (2 * (Real.pi : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      hexp_ofReal, hexp_neg_ofReal, hcos_2pi3, hsin_2pi3]
    simp only [Complex.div_I]
    push_cast
    have hsum_zero :
        (-((1 / 2 + Real.sqrt 3 / 2 * Complex.I - 1) * Complex.I) +
          (-1 / 2 + Real.sqrt 3 / 2 * Complex.I) *
            -((-1 + 0 * Complex.I - (1 / 2 + Real.sqrt 3 / 2 * Complex.I)) * Complex.I) +
          (-1 / 2 - Real.sqrt 3 / 2 * Complex.I) *
            -((1 / 2 + -(Real.sqrt 3 / 2) * Complex.I - (-1 + 0 * Complex.I)) * Complex.I) +
          -((1 + 0 * Complex.I - (1 / 2 + -(Real.sqrt 3 / 2) * Complex.I)) * Complex.I) : ℂ) =
        0 := by
      ring
    rw [hsum_zero, mul_zero]
  exact ⟨h0, h1, hm1⟩

private lemma tendsto_rkcFourier_thetaApprox (k : ℤ) :
    Tendsto (fun n : ℕ ↦ rkcFourier (thetaApprox n) k) atTop
      (𝓝 ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ)) := by
  simp_rw [rkcFourier_eq_integral]
  refine (tendsto_const_nhds (x := (((2 * Real.pi)⁻¹ : ℝ) : ℂ))).mul ?_
  let F : ℕ → ℝ → ℂ := fun n φ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) *
    rkcBoundary (thetaApprox n) φ
  let f : ℝ → ℂ := fun φ ↦ Complex.exp (-Complex.I * (k : ℂ) * φ) * extremalBoundary φ
  have hF_meas : ∀ᶠ n : ℕ in atTop,
      AEStronglyMeasurable (F n) (volume.restrict (Ι 0 (2 * Real.pi))) :=
    Eventually.of_forall fun n ↦ by
      have hc : Continuous (F n) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          ((rkcBoundary_contDiff (thetaApprox_contDiff n)).continuous)
      exact hc.aestronglyMeasurable
  have hF_bd : ∀ᶠ n : ℕ in atTop,
      ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖F n φ‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun n ↦ Eventually.of_forall fun φ _ ↦ by
      dsimp only [F]
      rw [norm_mul, rkcBoundary_norm, mul_one,
        show -Complex.I * (k : ℂ) * (φ : ℂ) = (-((k : ℝ) * φ) : ℝ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h_lim : ∀ᵐ φ ∂volume, φ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      Tendsto (fun n : ℕ ↦ F n φ) atTop (𝓝 (f φ)) := by
    have hnull : ({0, Real.pi / 3, Real.pi, 5 * Real.pi / 3, 2 * Real.pi} : Set ℝ).Countable :=
      Set.Finite.countable (by simp)
    filter_upwards [hnull.ae_notMem volume] with φ hφ_not hφ_ioc
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hφ_ioc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hφ_not
    have hφ_ioo : φ ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hφ_ioc.1.le (Ne.symm hφ_not.1),
        lt_of_le_of_ne hφ_ioc.2 hφ_not.2.2.2.2⟩
    exact (tendsto_const_nhds (x := Complex.exp (-Complex.I * (k : ℂ) * φ))).mul
      (tendsto_rkcBoundary_thetaApprox hφ_ioo hφ_not.2.1 hφ_not.2.2.1 hφ_not.2.2.2.1)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hF_meas hF_bd intervalIntegrable_const h_lim

/-- **Sharpness of Theorem 1.2 at $\alpha = 0$**: for every $\varepsilon > 0$, there exists a
$0$-harmonic, sense-preserving, univalent self-map $u$ of `Complex.openUnitDisk` onto itself with
series representation `HasAlphaSeries 0 u c` whose Heinz coefficient combination is strictly less
than $\frac{27}{4\pi^2} + \varepsilon$. -/
theorem heinz_sharpness_alpha_zero :
    ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ → ℂ) (c : ℤ → ℂ),
      IsAlphaHarmonic 0 u ∧ HasAlphaSeries 0 u c ∧ IsAlphaSensePreservingOnDisk u ∧
        Set.InjOn u Complex.openUnitDisk ∧ u '' Complex.openUnitDisk = Complex.openUnitDisk ∧
        ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 +
          ((0 : ℝ) + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 < 27 / (4 * Real.pi ^ 2) + ε := by
  intro ε hε
  obtain ⟨hv0, hv1, hvm1⟩ := extremal_fourier_vals
  have ht1 : Tendsto (fun n : ℕ ↦ rkcCoeff (thetaApprox n) 1) atTop
      (𝓝 ((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ)) := by
    have heq : (fun n : ℕ ↦ rkcCoeff (thetaApprox n) 1) =
        fun n : ℕ ↦ rkcFourier (thetaApprox n) 1 := by
      ext n; simp [rkcCoeff_apply]
    rw [heq, ← hv1]
    exact tendsto_rkcFourier_thetaApprox 1
  have ht0 : Tendsto (fun n : ℕ ↦ rkcCoeff (thetaApprox n) 0) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ rkcCoeff (thetaApprox n) 0) =
        fun n : ℕ ↦ rkcFourier (thetaApprox n) 0 := by
      ext n; simp [rkcCoeff_apply]
    have h0_eq : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * φ) * extremalBoundary φ = 0 := by
      simpa using hv0
    rw [heq, ← h0_eq]
    exact tendsto_rkcFourier_thetaApprox 0
  have htm1 : Tendsto (fun n : ℕ ↦ rkcCoeff (thetaApprox n) (-1)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ rkcCoeff (thetaApprox n) (-1)) =
        fun n : ℕ ↦ rkcFourier (thetaApprox n) (-1) := by
      ext n
      simp [rkcCoeff_apply]
    rw [heq, ← hvm1]
    exact tendsto_rkcFourier_thetaApprox (-1)
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      ‖rkcCoeff (thetaApprox n) 1‖ ^ 2 +
        (3 * Real.sqrt 3 / Real.pi) * ‖rkcCoeff (thetaApprox n) 0‖ ^ 2 +
        ((0 : ℝ) + 1)⁻¹ ^ 2 * ‖rkcCoeff (thetaApprox n) (-1)‖ ^ 2) atTop
      (𝓝 (27 / (4 * Real.pi ^ 2))) := by
    have hval : ‖((3 * Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ)‖ ^ 2 +
        (3 * Real.sqrt 3 / Real.pi) * ‖(0 : ℂ)‖ ^ 2 + ((0 : ℝ) + 1)⁻¹ ^ 2 * ‖(0 : ℂ)‖ ^ 2 =
        27 / (4 * Real.pi ^ 2) := by
      rw [norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero, add_zero,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [← hval]
    exact ((ht1.norm.pow 2).add (tendsto_const_nhds.mul (ht0.norm.pow 2))).add
      (tendsto_const_nhds.mul (htm1.norm.pow 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim_lhs.eventually (Iio_mem_nhds (by linarith : 27 / (4 * Real.pi ^ 2) <
      27 / (4 * Real.pi ^ 2) + ε)))
  obtain ⟨hser, hharm, hsp, hinj, himg⟩ := rkc_smooth_circle_diffeo (thetaApprox_contDiff N)
    (thetaApprox_per N) (thetaApprox_deriv_pos N)
  exact ⟨rkcPoisson (thetaApprox N), rkcCoeff (thetaApprox N), hharm, hser, hsp, hinj, himg,
    hN N le_rfl⟩

/-! ### Joint Non-Vacuity Witness -/

private def idCoeff (k : ℤ) : ℂ :=
  if k = 1 then 1 else 0

private lemma hasUnitConvergenceRadius_idCoeff : HasUnitConvergenceRadius idCoeff := by
  refine hasUnitConvergenceRadius_iff.mpr fun R hR ↦ ?_
  rw [Filter.eventually_cofinite]
  refine (({0, 1} : Finset ℤ).finite_toSet).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hk ⊢
  by_contra hnot
  push Not at hnot
  have hnat_ne : ((k.natAbs : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnot.1))
  have hzero : ‖idCoeff k‖ ^ ((k.natAbs : ℝ)⁻¹) = 0 := by
    simp only [idCoeff, hnot.2, ↓reduceIte, norm_zero]
    exact Real.zero_rpow hnat_ne
  linarith

private lemma hasAlphaSeries_id' (α : ℝ) : HasAlphaSeries α id idCoeff := by
  refine hasAlphaSeries_iff.mpr ⟨hasUnitConvergenceRadius_idCoeff, fun z _ ↦ ?_⟩
  have hs1 : Summable fun k : ℕ ↦ idCoeff (k : ℤ) * z ^ k := by
    refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
    have hk1 : (k : ℤ) ≠ 1 := by
      simp only [Finset.mem_singleton] at hk
      omega
    simp [idCoeff, hk1]
  have hzero_neg (k : ℕ) :
      idCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) = 0 := by
    have hne : -(k + 1 : ℤ) ≠ 1 := by omega
    rw [idCoeff, ite_eq_right hne, zero_mul, zero_mul]
  have hs2 : Summable fun k : ℕ ↦
      idCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1) := by
    simp_rw [hzero_neg]
    exact summable_zero
  refine ⟨hs1, hs2, ?_⟩
  have ht1 : (∑' k : ℕ, idCoeff (k : ℤ) * z ^ k) = z := by
    rw [tsum_eq_single 1]
    · simp [idCoeff]
    · intro k hk
      have hk1 : (k : ℤ) ≠ 1 := by omega
      simp [idCoeff, hk1]
  have ht2 : (∑' k : ℕ,
      idCoeff (-(k + 1 : ℤ)) * (kernelP α (k + 1) (‖z‖ ^ 2) : ℂ) * (star z) ^ (k + 1)) = 0 := by
    simp_rw [hzero_neg]
    exact tsum_zero
  rw [ht1, ht2, add_zero, id_eq]

/-- Joint non-vacuity witness for **Theorem 1.2 (repaired)**: for every $\alpha > -1$, the
identity mapping `(id : ℂ → ℂ)` jointly satisfies `IsAlphaHarmonic α id`,
`HasAlphaSeries α id c`, `IsAlphaSensePreservingOnDisk id`, `Set.InjOn id Complex.openUnitDisk`,
`id '' Complex.openUnitDisk = Complex.openUnitDisk`, and the Heinz inequality `(1.7)`. -/
theorem heinz_type_lemma_id_witness {α : ℝ} (hα : -1 < α) :
    let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else 0
    IsAlphaHarmonic α (id : ℂ → ℂ) ∧ HasAlphaSeries α id c ∧ IsAlphaSensePreservingOnDisk id ∧
      Set.InjOn id Complex.openUnitDisk ∧ id '' Complex.openUnitDisk = Complex.openUnitDisk ∧
      27 / (4 * Real.pi ^ 2) ≤
        ‖c 1‖ ^ 2 + (3 * Real.sqrt 3 / Real.pi) * ‖c 0‖ ^ 2 +
          (α + 1)⁻¹ ^ 2 * ‖c (-1)‖ ^ 2 := by
  intro c
  have hharm : IsAlphaHarmonic α (id : ℂ → ℂ) := by
    have hpow := isAlphaHarmonic_pow hα 1
    have hid_eq : (id : ℂ → ℂ) = fun w : ℂ ↦ w ^ 1 := by ext w; simp
    rw [hid_eq]
    exact hpow
  have hser : HasAlphaSeries α id c := hasAlphaSeries_id' α
  have hinj : Set.InjOn (id : ℂ → ℂ) Complex.openUnitDisk := Set.injOn_id _
  have himg : (id : ℂ → ℂ) '' Complex.openUnitDisk = Complex.openUnitDisk := Set.image_id _
  exact ⟨hharm, hser, isAlphaSensePreservingOnDisk_id, hinj, himg,
    heinz_type_lemma hharm hser hinj himg⟩

end Papers.arxiv_2401_10434
