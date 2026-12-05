module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Kernel Calculus and Shifted-Kernel Differentiation

Formalizes the Euclidean ball-volume normalization $\sigma_d$, radially symmetric interaction
kernels $K : \mathbb{R}^d \to \mathbb{R}$ supported in the closed unit ball, normalized radial
moments $\kappa_p$, the canonical normalized unit-ball indicator kernel, rescaled kernel moment and
radial-symmetry cancellation identities, the global cubic remainder bound $|\sin t - t| \le |t|^3$,
and differentiation under the integral sign for shifted-kernel convolutions
$$F(x) = \int_{\mathbb{R}^d} g(x, y)\, \mathsf{K}(y - x)\, dy.$$
In our differentiation theorems for `shiftedKernelIntegral`, compact support of $\mathsf{K}$ is
dropped, generalizing the source result to every integrable kernel
$\mathsf{K} \in L^1(\mathbb{R}^d)$.

## Main declarations

- `unitBallVolume`, `unitBallVolume_pos`, `volumeReal_ball`, `volumeReal_closedBall`:
  Lebesgue volume $\sigma_d$ of the Euclidean unit ball in $\mathbb{R}^d$ and homogeneous
  rescaling of open and closed ball volumes.
- `IsInteractionKernel`, `kernelMoment`, `unitBallKernel`, `isInteractionKernel_unitBallKernel`,
  `memLp_top_unitBallKernel`: radially symmetric interaction kernels on $\mathbb{R}^d$, moments
  $\kappa_p$, $L^1$-dominated integrability and positivity of moments without $L^\infty$
  hypotheses, and the canonical unit-ball indicator witness together with `[Nontrivial]` positive
  and negative witnesses.
- `IsInteractionKernel.integrable_rescaled`, `IsInteractionKernel.integral_rescaled`,
  `integral_norm_rpow_rescaled`, `integral_norm_pow_rescaled`,
  `IsInteractionKernel.integral_linear_mul_rescaled`,
  `IsInteractionKernel.integral_coord_mul_coord_rescaled`,
  `IsInteractionKernel.integral_coord_sq_rescaled`,
  `IsInteractionKernel.integral_bilinear_rescaled`: rescaled kernel normalization, moment scaling,
  odd linear cancellation, off-diagonal coordinate cancellation, diagonal coordinate variance, and
  trace formula for quadratic forms.
- `abs_sin_sub_le_cube`: global bound $|\sin t - t| \le |t|^3$ for all $t \in \mathbb{R}$.
- `shiftedKernelIntegral`, `hasFDerivAt_shiftedKernelIntegral`, `fderiv_shiftedKernelIntegral`,
  `gradient_shiftedKernelIntegral`, `contDiff_one_shiftedKernelIntegral`: Fréchet derivative,
  gradient identity, and $C^1$ regularity of $x \mapsto \int g(x, y)\, \mathsf{K}(y - x)\, dy$ for
  bounded $C^1_b$ integrands $g$ and arbitrary $\mathsf{K} \in L^1(\mathbb{R}^d)$.

## Source correspondence (`main_black.tex`)

- Lines 283--287: `unitBallVolume`, `IsInteractionKernel`, `kernelMoment`,
  `IsInteractionKernel.integrable_norm_rpow_mul`, `IsInteractionKernel.kernelMoment_pos`.
- Line 306: `unitBallKernel`, `isInteractionKernel_unitBallKernel`, `memLp_top_unitBallKernel`.
- Lines 557--591: `shiftedKernelIntegral`,
  `hasFDerivAt_shiftedKernelIntegral`, `fderiv_shiftedKernelIntegral`,
  `gradient_shiftedKernelIntegral`, `contDiff_one_shiftedKernelIntegral` (generalized from
  compactly supported $L^1$ kernels to all $\mathsf{K} \in L^1(\mathbb{R}^d)$).
- Lines 856--860: `abs_sin_sub_le_cube`.
- Lines 877--884: `IsInteractionKernel.integral_linear_mul_rescaled`,
  `IsInteractionKernel.integral_coord_mul_coord_rescaled`,
  `IsInteractionKernel.integral_coord_sq_rescaled`,
  `IsInteractionKernel.integral_bilinear_rescaled`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Topology BigOperators Gradient ENNReal

namespace Papers.arxiv_2402_15311

/-! ### Unit ball volume, interaction kernels, moments, and canonical witnesses -/

/-- Lebesgue volume $\sigma_d$ of the open Euclidean unit ball in $\mathbb{R}^d$. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- Definitional expansion of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d =
      MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  rfl

/-- The Euclidean unit ball in $\mathbb{R}^d$ has strictly positive finite Lebesgue volume for
every dimension $d \in \mathbb{N}$. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def, measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne

/-- The unit ball volume $\sigma_d$ is nonzero for every $d \in \mathbb{N}$. -/
theorem unitBallVolume_ne_zero (d : ℕ) : unitBallVolume d ≠ 0 :=
  (unitBallVolume_pos d).ne'

/-- Lebesgue volume of an open Euclidean ball of radius $r > 0$ in $\mathbb{R}^d$ equals
$r^d \sigma_d$. -/
theorem volumeReal_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real (Metric.ball x r) = r ^ d * unitBallVolume d := by
  rw [unitBallVolume_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d),
    measureReal_def]

/-- Lebesgue volume of a closed Euclidean ball of radius $r \ge 0$ in $\mathbb{R}^d$ equals
$r^d \sigma_d$. -/
theorem volumeReal_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.closedBall x r) = r ^ d * unitBallVolume d := by
  rw [unitBallVolume_def, Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

/-- Predicate characterizing an admissible Kuramoto interaction kernel
$K : \mathbb{R}^d \to \mathbb{R}$: measurable, Lebesgue integrable, nonnegative, radially
symmetric, supported inside the closed unit ball, strictly positive on the open unit ball, and
normalized to have unit total integral. -/
def IsInteractionKernel {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable K ∧
    MeasureTheory.Integrable K MeasureTheory.volume ∧
    (∀ z, 0 ≤ K z) ∧
    (∀ z w, ‖z‖ = ‖w‖ → K z = K w) ∧
    tsupport K ⊆ Metric.closedBall 0 1 ∧
    (∀ z, ‖z‖ < 1 → 0 < K z) ∧
    (∫ z, K z) = 1

@[simp, grind =]
theorem isInteractionKernel_iff {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsInteractionKernel K ↔
      Measurable K ∧
        MeasureTheory.Integrable K MeasureTheory.volume ∧
        (∀ z, 0 ≤ K z) ∧
        (∀ z w, ‖z‖ = ‖w‖ → K z = K w) ∧
        tsupport K ⊆ Metric.closedBall 0 1 ∧
        (∀ z, ‖z‖ < 1 → 0 < K z) ∧
        (∫ z, K z) = 1 :=
  Iff.rfl

namespace IsInteractionKernel

section Projections

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

/-- An interaction kernel is Borel measurable. -/
theorem measurable (hK : IsInteractionKernel K) : Measurable K :=
  hK.1

/-- An interaction kernel is integrable with respect to Lebesgue volume. -/
theorem integrable (hK : IsInteractionKernel K) :
    MeasureTheory.Integrable K MeasureTheory.volume :=
  hK.2.1

/-- An interaction kernel is pointwise nonnegative. -/
theorem nonneg (hK : IsInteractionKernel K) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ K z :=
  hK.2.2.1 z

/-- An interaction kernel depends only on the Euclidean norm of its argument. -/
theorem radial (hK : IsInteractionKernel K) {z w : EuclideanSpace ℝ (Fin d)} (h : ‖z‖ = ‖w‖) :
    K z = K w :=
  hK.2.2.2.1 z w h

/-- An interaction kernel is even: $K(-z) = K(z)$. -/
theorem apply_neg (hK : IsInteractionKernel K) (z : EuclideanSpace ℝ (Fin d)) : K (-z) = K z :=
  hK.radial (norm_neg z)

/-- An interaction kernel is invariant under every linear isometric equivalence of
$\mathbb{R}^d$. -/
theorem apply_linearIsometryEquiv (hK : IsInteractionKernel K)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : K (e z) = K z :=
  hK.radial (e.norm_map z)

/-- The topological support of an interaction kernel is contained in the closed unit ball. -/
theorem tsupport_subset_closedBall (hK : IsInteractionKernel K) :
    tsupport K ⊆ Metric.closedBall 0 1 :=
  hK.2.2.2.2.1

/-- The algebraic support of an interaction kernel is contained in the closed unit ball. -/
theorem support_subset_closedBall (hK : IsInteractionKernel K) :
    Function.support K ⊆ Metric.closedBall 0 1 :=
  (subset_tsupport K).trans hK.tsupport_subset_closedBall

/-- An interaction kernel vanishes strictly outside the closed unit ball. -/
theorem eq_zero_of_one_lt_norm (hK : IsInteractionKernel K) {z : EuclideanSpace ℝ (Fin d)}
    (hz : 1 < ‖z‖) : K z = 0 := by
  by_contra hne
  have hmem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    hK.support_subset_closedBall (Function.mem_support.mpr hne)
  rw [mem_closedBall_zero_iff] at hmem
  linarith

/-- An interaction kernel has compact topological support in $\mathbb{R}^d$. -/
theorem hasCompactSupport (hK : IsInteractionKernel K) : HasCompactSupport K :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (isClosed_tsupport K) hK.tsupport_subset_closedBall

/-- An interaction kernel is strictly positive on the open unit ball. -/
theorem pos_of_norm_lt_one (hK : IsInteractionKernel K) {z : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z‖ < 1) : 0 < K z :=
  hK.2.2.2.2.2.1 z hz

/-- An interaction kernel has unit total integral over $\mathbb{R}^d$. -/
theorem integral_eq_one (hK : IsInteractionKernel K) : (∫ z, K z) = 1 :=
  hK.2.2.2.2.2.2

end Projections

end IsInteractionKernel

/-- Normalized $p$-th radial moment $\kappa_p = \sigma_d^{-1} \int_{\mathbb{R}^d} \|z\|^p K(z)\,dz$
of a kernel $K : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def kernelMoment {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) : ℝ :=
  (unitBallVolume d)⁻¹ * ∫ z, ‖z‖ ^ p * K z

/-- Definitional expansion of `kernelMoment`. -/
theorem kernelMoment_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    kernelMoment K p = (unitBallVolume d)⁻¹ * ∫ z, ‖z‖ ^ p * K z :=
  rfl

namespace IsInteractionKernel

section Moments

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For $p \ge 0$, the weighted kernel $\|z\|^p K(z)$ is pointwise dominated by $K(z)$. -/
theorem norm_rpow_mul_le (hK : IsInteractionKernel K) {p : ℝ} (hp : 0 ≤ p)
    (z : EuclideanSpace ℝ (Fin d)) : ‖z‖ ^ p * K z ≤ K z := by
  by_cases hz : ‖z‖ ≤ 1
  · calc
      ‖z‖ ^ p * K z ≤ 1 * K z :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_one (norm_nonneg z) hz hp) (hK.nonneg z)
      _ = K z := one_mul (K z)
  · rw [hK.eq_zero_of_one_lt_norm (lt_of_not_ge hz), mul_zero]

/-- For $p \ge 0$, $z \mapsto \|z\|^p K(z)$ is Lebesgue integrable without requiring
$K \in L^\infty$. -/
theorem integrable_norm_rpow_mul (hK : IsInteractionKernel K) {p : ℝ} (hp : 0 ≤ p) :
    MeasureTheory.Integrable (fun z ↦ ‖z‖ ^ p * K z) MeasureTheory.volume := by
  refine hK.integrable.mono' ((measurable_norm.pow_const p).mul hK.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have hnonneg : 0 ≤ ‖z‖ ^ p * K z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) p) (hK.nonneg z)
  rw [Real.norm_of_nonneg hnonneg]
  exact hK.norm_rpow_mul_le hp z

/-- For every $m \in \mathbb{N}$, $z \mapsto \|z\|^m K(z)$ is Lebesgue integrable. -/
theorem integrable_norm_pow_mul (hK : IsInteractionKernel K) (m : ℕ) :
    MeasureTheory.Integrable (fun z ↦ ‖z‖ ^ m * K z) MeasureTheory.volume := by
  simpa only [Real.rpow_natCast] using hK.integrable_norm_rpow_mul (Nat.cast_nonneg m)

/-- Every radial moment $\kappa_p$ of an interaction kernel is nonnegative. -/
theorem kernelMoment_nonneg (hK : IsInteractionKernel K) (p : ℝ) :
    0 ≤ kernelMoment K p := by
  rw [kernelMoment_def]
  exact mul_nonneg (inv_nonneg.mpr (unitBallVolume_pos d).le)
    (integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) p) (hK.nonneg z))

/-- For $p \ge 0$, the moment $\kappa_p$ is bounded above by $\sigma_d^{-1}$. -/
theorem kernelMoment_le (hK : IsInteractionKernel K) {p : ℝ} (hp : 0 ≤ p) :
    kernelMoment K p ≤ (unitBallVolume d)⁻¹ := by
  rw [kernelMoment_def]
  calc
    (unitBallVolume d)⁻¹ * (∫ z, ‖z‖ ^ p * K z)
      ≤ (unitBallVolume d)⁻¹ * (∫ z, K z) :=
        mul_le_mul_of_nonneg_left
          (integral_mono (hK.integrable_norm_rpow_mul hp) hK.integrable (hK.norm_rpow_mul_le hp))
          (inv_nonneg.mpr (unitBallVolume_pos d).le)
    _ = (unitBallVolume d)⁻¹ := by rw [hK.integral_eq_one, mul_one]

/-- The zeroth moment $\kappa_0$ of an interaction kernel equals $\sigma_d^{-1}$. -/
theorem kernelMoment_zero (hK : IsInteractionKernel K) :
    kernelMoment K 0 = (unitBallVolume d)⁻¹ := by
  simp [kernelMoment_def, hK.integral_eq_one]

/-- In positive dimension $d > 0$, every moment $\kappa_p$ with $p \ge 0$ is strictly positive. -/
theorem kernelMoment_pos (hK : IsInteractionKernel K) (hd : 0 < d) {p : ℝ} (hp : 0 ≤ p) :
    0 < kernelMoment K p := by
  rw [kernelMoment_def]
  refine mul_pos (inv_pos.mpr (unitBallVolume_pos d)) ?_
  rw [integral_pos_iff_support_of_nonneg
    (fun z ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg z) p) (hK.nonneg z))
    (hK.integrable_norm_rpow_mul hp)]
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff (R := ℝ).mp (by rwa [finrank_euclideanSpace_fin])
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0} ⊆
      Function.support (fun z ↦ ‖z‖ ^ p * K z) := by
    rintro z ⟨hz_ball, hz_ne⟩
    rw [mem_singleton_iff] at hz_ne
    rw [mem_ball_zero_iff] at hz_ball
    exact Function.mem_support.mpr (mul_pos
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) p) (hK.pos_of_norm_lt_one hz_ball)).ne'
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hdiff_eq :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))
  exact (hball_pos.trans_eq hdiff_eq.symm).trans_le (measure_mono hsub)

end Moments

end IsInteractionKernel

/-- Canonical interaction kernel on $\mathbb{R}^d$ given by the normalized indicator function
$\sigma_d^{-1} \mathbf{1}_{B(0, 1)}$. -/
noncomputable def unitBallKernel (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Set.indicator (Metric.ball 0 1) (fun _ ↦ (unitBallVolume d)⁻¹)

/-- Definitional expansion of `unitBallKernel`. -/
theorem unitBallKernel_def (d : ℕ) :
    unitBallKernel d = Set.indicator (Metric.ball 0 1) (fun _ ↦ (unitBallVolume d)⁻¹) :=
  rfl

@[simp, grind =]
theorem unitBallKernel_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    unitBallKernel d z = if ‖z‖ < 1 then (unitBallVolume d)⁻¹ else 0 := by
  by_cases hz : ‖z‖ < 1
  · rw [unitBallKernel_def, Set.indicator_of_mem (mem_ball_zero_iff.mpr hz)]; simp [hz]
  · rw [unitBallKernel_def, Set.indicator_of_notMem (mt mem_ball_zero_iff.mp hz)]; simp [hz]

/-- The normalized indicator of the open unit ball satisfies `IsInteractionKernel` in every
dimension $d \in \mathbb{N}$. -/
theorem isInteractionKernel_unitBallKernel (d : ℕ) :
    IsInteractionKernel (unitBallKernel d) := by
  have hmeas : Measurable (unitBallKernel d) :=
    measurable_const.indicator measurableSet_ball
  have hint : Integrable (unitBallKernel d) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine ⟨hmeas, hint, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (unitBallVolume_pos d).le) z
  · intro z w hzw
    simp [hzw]
  · refine closure_minimal (fun z hz ↦ Metric.ball_subset_closedBall ?_)
      Metric.isClosed_closedBall
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  · intro z hz
    simp [hz, unitBallVolume_pos d]
  · rw [unitBallKernel_def, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
      ← unitBallVolume_def, mul_inv_cancel₀ (unitBallVolume_ne_zero d)]

/-- The canonical unit-ball kernel belongs to $L^\infty(\mathbb{R}^d)$. -/
theorem memLp_top_unitBallKernel (d : ℕ) :
    MeasureTheory.MemLp (unitBallKernel d) ⊤ MeasureTheory.volume := by
  refine memLp_top_of_bound
    (measurable_const.indicator measurableSet_ball).aestronglyMeasurable (unitBallVolume d)⁻¹
    (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : ‖z‖ < 1
  · simp [hz, abs_of_pos (unitBallVolume_pos d)]
  · simp [hz, inv_nonneg.mpr (unitBallVolume_pos d).le]

/-- Non-vacuity witness: an admissible interaction kernel exists in every dimension $d$, and in
particular on the nontrivial space $\mathbb{R}^1$. -/
theorem exists_isInteractionKernel (d : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ, IsInteractionKernel K :=
  ⟨unitBallKernel d, isInteractionKernel_unitBallKernel d⟩

/-- Explicit `[Nontrivial]` non-vacuity witness for `IsInteractionKernel` on $\mathbb{R}^1$. -/
theorem exists_isInteractionKernel_fin_one :
    ∃ K : EuclideanSpace ℝ (Fin 1) → ℝ, IsInteractionKernel K :=
  exists_isInteractionKernel 1

/-- Non-tautology witness: the zero function is not an admissible interaction kernel in any
dimension $d$. -/
theorem exists_not_isInteractionKernel (d : ℕ) :
    ∃ K : EuclideanSpace ℝ (Fin d) → ℝ, ¬ IsInteractionKernel K := by
  refine ⟨0, fun h ↦ ?_⟩
  have h1 := h.integral_eq_one
  simp at h1

/-- Explicit `[Nontrivial]` non-tautology witness refuting `IsInteractionKernel` on
$\mathbb{R}^1$. -/
theorem exists_not_isInteractionKernel_fin_one :
    ∃ K : EuclideanSpace ℝ (Fin 1) → ℝ, ¬ IsInteractionKernel K :=
  exists_not_isInteractionKernel 1

/-! ### Rescaled kernel integrals and radial symmetry identities -/

/-- Rescaling and translating an integrable radial moment $\|y - x\|^p K(\varepsilon^{-1}(y - x))$
produces $\varepsilon^d \varepsilon^p \sigma_d \kappa_p$ for every $\varepsilon > 0$. -/
theorem integral_norm_rpow_rescaled {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    (∫ y, ‖y - x‖ ^ p * K (ε⁻¹ • (y - x))) =
      ε ^ d * ε ^ p * unitBallVolume d * kernelMoment K p := by
  have hfun : (fun y ↦ ‖y - x‖ ^ p * K (ε⁻¹ • (y - x))) =
      fun y ↦ ε ^ p * (‖ε⁻¹ • (y - x)‖ ^ p * K (ε⁻¹ • (y - x))) := by
    ext y
    have hnorm : ‖y - x‖ = ε * ‖ε⁻¹ • (y - x)‖ := by
      conv_lhs => rw [← smul_inv_smul₀ hε.ne' (y - x), norm_smul_of_nonneg hε.le]
    rw [hnorm, Real.mul_rpow hε.le (norm_nonneg _), mul_assoc]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun z ↦ ‖ε⁻¹ • z‖ ^ p * K (ε⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun z ↦ ‖z‖ ^ p * K z) hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul, kernelMoment_def]
  have hvol : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  field_simp [hvol]

/-- Natural-number power specialization of `integral_norm_rpow_rescaled`:
$\int \|y - x\|^m K(\varepsilon^{-1}(y - x))\,dy = \varepsilon^{d + m} \sigma_d \kappa_m$. -/
theorem integral_norm_pow_rescaled {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    (∫ y, ‖y - x‖ ^ m * K (ε⁻¹ • (y - x))) =
      ε ^ (d + m) * unitBallVolume d * kernelMoment K m := by
  simpa only [Real.rpow_natCast, pow_add] using integral_norm_rpow_rescaled K x hε (m : ℝ)

private noncomputable def coordReflect {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact LinearIsometryEquiv.piLpCongrRight 2
    (fun k : Fin d ↦ if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private lemma coordReflect_apply_self {d : ℕ} (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordReflect i z i = -z i := by
  classical
  simp [coordReflect, LinearIsometryEquiv.piLpCongrRight_apply]

private lemma coordReflect_apply_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (z : EuclideanSpace ℝ (Fin d)) : coordReflect i z j = z j := by
  classical
  simp [coordReflect, LinearIsometryEquiv.piLpCongrRight_apply, hij.symm]

private noncomputable def coordSwap {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private lemma coordSwap_apply_right {d : ℕ} (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordSwap i j z j = z i := by
  classical
  simp [coordSwap, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

namespace IsInteractionKernel

section Rescaled

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For $\varepsilon > 0$, the shifted rescaled kernel $y \mapsto K(\varepsilon^{-1}(y - x))$ is
Lebesgue integrable. -/
theorem integrable_rescaled (hK : IsInteractionKernel K) (x : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun y ↦ K (ε⁻¹ • (y - x))) MeasureTheory.volume :=
  (hK.integrable.comp_smul (inv_ne_zero hε.ne')).comp_sub_right x

/-- The total integral of the rescaled kernel $K(\varepsilon^{-1}(y - x))$ over $\mathbb{R}^d$
equals $\varepsilon^d$ for every $\varepsilon > 0$. -/
theorem integral_rescaled (hK : IsInteractionKernel K) (x : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    (∫ y, K (ε⁻¹ • (y - x))) = ε ^ d := by
  rw [integral_sub_right_eq_self (fun z ↦ K (ε⁻¹ • z)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume K hε.le,
    finrank_euclideanSpace_fin, hK.integral_eq_one, smul_eq_mul, mul_one]

/-- For $\varepsilon > 0$ and $p \ge 0$, $y \mapsto \|y - x\|^p K(\varepsilon^{-1}(y - x))$ is
Lebesgue integrable. -/
theorem integrable_norm_rpow_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 0 ≤ p) :
    MeasureTheory.Integrable (fun y ↦ ‖y - x‖ ^ p * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
  have hfun : (fun y ↦ ‖y - x‖ ^ p * K (ε⁻¹ • (y - x))) =
      fun y ↦ ε ^ p * (‖ε⁻¹ • (y - x)‖ ^ p * K (ε⁻¹ • (y - x))) := by
    ext y
    have hnorm : ‖y - x‖ = ε * ‖ε⁻¹ • (y - x)‖ := by
      conv_lhs => rw [← smul_inv_smul₀ hε.ne' (y - x), norm_smul_of_nonneg hε.le]
    rw [hnorm, Real.mul_rpow hε.le (norm_nonneg _), mul_assoc]
  rw [hfun]
  exact (((hK.integrable_norm_rpow_mul hp).comp_smul (inv_ne_zero hε.ne')).comp_sub_right
    x).const_mul _

/-- Natural-number power specialization of `integrable_norm_rpow_rescaled`. -/
theorem integrable_norm_pow_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    MeasureTheory.Integrable (fun y ↦ ‖y - x‖ ^ m * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
  simpa only [Real.rpow_natCast] using hK.integrable_norm_rpow_rescaled x hε (Nat.cast_nonneg m)

/-- Rescaled real-power moment identity scoped under `IsInteractionKernel` for dot-notation use:
for $\varepsilon > 0$, $\int \|y - x\|^p K(\varepsilon^{-1}(y - x))\,dy =
\varepsilon^d \varepsilon^p \sigma_d \kappa_p$. -/
theorem integral_norm_rpow_mul_rescaled_eq (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 0 ≤ p) :
    MeasureTheory.Integrable (fun y ↦ ‖y - x‖ ^ p * K (ε⁻¹ • (y - x))) MeasureTheory.volume ∧
      (∫ y, ‖y - x‖ ^ p * K (ε⁻¹ • (y - x))) =
        ε ^ d * ε ^ p * unitBallVolume d * kernelMoment K p :=
  ⟨hK.integrable_norm_rpow_rescaled x hε hp, integral_norm_rpow_rescaled K x hε p⟩

/-- Integrability of a continuous linear form weighted by the rescaled kernel. -/
theorem integrable_linear_mul_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    MeasureTheory.Integrable (fun y ↦ L (y - x) * K (ε⁻¹ • (y - x))) MeasureTheory.volume := by
  have hmeas_K : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • (y - x)) :=
    hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)
  refine ((hK.integrable_norm_pow_rescaled x hε 1).const_mul ‖L‖).mono'
    (((L.continuous.comp (continuous_id.sub continuous_const)).measurable).mul
      hmeas_K).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), pow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm (y - x)) (hK.nonneg _)

/-- Odd radial cancellation: for every continuous linear functional $L$ on $\mathbb{R}^d$,
$\int L(y - x)\, K(\varepsilon^{-1}(y - x))\,dy = 0$. -/
theorem integral_linear_mul_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∫ y, L (y - x) * K (ε⁻¹ • (y - x))) = 0 := by
  rw [integral_sub_right_eq_self (fun z ↦ L z * K (ε⁻¹ • z)) x]
  have hcomp := MeasureTheory.integral_comp
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
    (fun z ↦ L z * K (ε⁻¹ • z))
  have hneg : (fun z : EuclideanSpace ℝ (Fin d) ↦
      L (-z) * K (ε⁻¹ • -z)) = fun z ↦ -(L z * K (ε⁻¹ • z)) := by
    ext z
    rw [map_neg, smul_neg, hK.apply_neg, neg_mul]
  dsimp at hcomp
  rw [hneg, integral_neg] at hcomp
  linarith

/-- Integrability of coordinate products $(y_i - x_i)(y_j - x_j) K(\varepsilon^{-1}(y - x))$ for
every $\varepsilon > 0$ and $i, j \in \{0, \dots, d - 1\}$. -/
theorem integrable_coord_mul_coord_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (i j : Fin d) :
    MeasureTheory.Integrable (fun y ↦ (y i - x i) * (y j - x j) * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
  have hmeas_coord : ∀ k : Fin d, Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ y k - x k :=
    fun k ↦ ((EuclideanSpace.proj k).continuous.measurable).sub measurable_const
  have hmeas_K : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • (y - x)) :=
    hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)
  refine (hK.integrable_norm_pow_rescaled x hε 2).mono'
    (((hmeas_coord i).mul (hmeas_coord j)).mul hmeas_K).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have hi : |y i - x i| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - x) i)
  have hj : |y j - x j| ≤ ‖y - x‖ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - x) j)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (hK.nonneg _)

/-- Off-diagonal radial cancellation: for distinct coordinates $i \ne j$,
$\int (y_i - x_i)(y_j - x_j)\, K(\varepsilon^{-1}(y - x))\,dy = 0$. -/
theorem integral_coord_mul_coord_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) {i j : Fin d} (hij : i ≠ j) :
    (∫ y, (y i - x i) * (y j - x j) * K (ε⁻¹ • (y - x))) = 0 := by
  have hsub : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (y i - x i) * (y j - x j) * K (ε⁻¹ • (y - x))) =
      fun y ↦ ((y - x) i * (y - x) j) * K (ε⁻¹ • (y - x)) := by
    ext y; rfl
  rw [hsub, integral_sub_right_eq_self (fun z ↦ (z i * z j) * K (ε⁻¹ • z)) x]
  have hcomp := MeasureTheory.integral_comp (coordReflect i)
    (fun z ↦ (z i * z j) * K (ε⁻¹ • z))
  have hrefl : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ((coordReflect i z) i * (coordReflect i z) j) * K (ε⁻¹ • coordReflect i z)) =
      fun z ↦ -((z i * z j) * K (ε⁻¹ • z)) := by
    ext z
    rw [coordReflect_apply_self, coordReflect_apply_ne hij, ← map_smul,
      hK.apply_linearIsometryEquiv (coordReflect i), neg_mul, neg_mul]
  dsimp at hcomp
  rw [hrefl, integral_neg] at hcomp
  linarith

/-- Diagonal quadratic moment identity: for $d > 0$, $\varepsilon > 0$, and any coordinate $i$,
$\int (y_i - x_i)^2 K(\varepsilon^{-1}(y - x))\,dy = \varepsilon^{d + 2} \sigma_d \kappa_2 / d$. -/
theorem integral_coord_sq_rescaled (hK : IsInteractionKernel K) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) (i : Fin d) :
    (∫ y, (y i - x i) ^ 2 * K (ε⁻¹ • (y - x))) =
      ε ^ (d + 2) * unitBallVolume d * kernelMoment K 2 / d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [eq_div_iff hd_ne]
  have hswap : ∀ j : Fin d,
      (∫ y, (y j - x j) ^ 2 * K (ε⁻¹ • (y - x))) =
        ∫ y, (y i - x i) ^ 2 * K (ε⁻¹ • (y - x)) := by
    intro j
    have hsub_j : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j - x j) ^ 2 * K (ε⁻¹ • (y - x))) =
        fun y ↦ ((y - x) j) ^ 2 * K (ε⁻¹ • (y - x)) := by ext y; rfl
    have hsub_i : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - x i) ^ 2 * K (ε⁻¹ • (y - x))) =
        fun y ↦ ((y - x) i) ^ 2 * K (ε⁻¹ • (y - x)) := by ext y; rfl
    rw [hsub_j, hsub_i,
      integral_sub_right_eq_self (fun z ↦ (z j) ^ 2 * K (ε⁻¹ • z)) x,
      integral_sub_right_eq_self (fun z ↦ (z i) ^ 2 * K (ε⁻¹ • z)) x,
      ← MeasureTheory.integral_comp (coordSwap i j) (fun z ↦ (z j) ^ 2 * K (ε⁻¹ • z))]
    congr 1
    ext z
    rw [coordSwap_apply_right, ← map_smul, hK.apply_linearIsometryEquiv (coordSwap i j)]
  have hint_sq : ∀ j : Fin d,
      Integrable (fun y ↦ (y j - x j) ^ 2 * K (ε⁻¹ • (y - x))) volume := by
    intro j
    simpa only [sq] using hK.integrable_coord_mul_coord_rescaled x hε j j
  calc
    (∫ y, (y i - x i) ^ 2 * K (ε⁻¹ • (y - x))) * (d : ℝ)
      = ∑ j : Fin d, ∫ y, (y i - x i) ^ 2 * K (ε⁻¹ • (y - x)) := by
          simp [mul_comm]
    _ = ∑ j : Fin d, ∫ y, (y j - x j) ^ 2 * K (ε⁻¹ • (y - x)) := by
          refine Finset.sum_congr rfl fun j _ ↦ (hswap j).symm
    _ = ∫ y, ∑ j : Fin d, (y j - x j) ^ 2 * K (ε⁻¹ • (y - x)) :=
          (integral_finsetSum Finset.univ fun j _ ↦ hint_sq j).symm
    _ = ∫ y, ‖y - x‖ ^ 2 * K (ε⁻¹ • (y - x)) := by
          congr 1
          ext y
          rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq (y - x)]
          rfl
    _ = ε ^ (d + 2) * unitBallVolume d * kernelMoment K 2 := by
          simpa using integral_norm_pow_rescaled K x hε 2

/-- Integrability of a continuous bilinear form evaluated on $(y - x, y - x)$ against the rescaled
kernel $K(\varepsilon^{-1}(y - x))$. -/
theorem integrable_bilinear_rescaled (hK : IsInteractionKernel K)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    MeasureTheory.Integrable
      (fun y ↦ (1 / 2 : ℝ) * B (y - x) (y - x) * K (ε⁻¹ • (y - x)))
      MeasureTheory.volume := by
  have hcont_B : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ B (y - x) (y - x) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((B.continuous.comp (continuous_id.sub continuous_const)).prodMk
        (continuous_id.sub continuous_const))
  have hmeas_K : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ K (ε⁻¹ • (y - x)) :=
    hK.measurable.comp ((measurable_id.sub measurable_const).const_smul ε⁻¹)
  refine ((hK.integrable_norm_pow_rescaled x hε 2).const_mul ((1 / 2 : ℝ) * ‖B‖)).mono'
    ((measurable_const.mul hcont_B.measurable).mul hmeas_K).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (hK.nonneg _), sq]
  calc
    1 / 2 * |B (y - x) (y - x)| * K (ε⁻¹ • (y - x))
      ≤ 1 / 2 * (‖B‖ * ‖y - x‖ * ‖y - x‖) * K (ε⁻¹ • (y - x)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (B.le_opNorm₂ (y - x) (y - x)) (by positivity))
            (hK.nonneg _)
    _ = 1 / 2 * ‖B‖ * ((‖y - x‖ * ‖y - x‖) * K (ε⁻¹ • (y - x))) := by ring

/-- Quadratic trace identity: integrating $\frac{1}{2} B(y - x, y - x) K(\varepsilon^{-1}(y - x))$
against any continuous bilinear form $B$ on $\mathbb{R}^d$ ($d > 0$) yields
$(\kappa_2 / (2d)) \sum_{i=1}^d B(e_i, e_i)$ after normalizing by
$(\sigma_d \varepsilon^{d+2})^{-1}$. -/
theorem integral_bilinear_rescaled (hK : IsInteractionKernel K) (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        (∫ y, (1 / 2 : ℝ) * B (y - x) (y - x) * K (ε⁻¹ • (y - x))) =
      (kernelMoment K 2 / (2 * d)) *
        ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * B (y - x) (y - x) * K (ε⁻¹ • (y - x)) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
            ((y i - x i) * (y j - x j) * K (ε⁻¹ • (y - x))) := by
    intro y
    have hz : y - x = ∑ i : Fin d, (y i - x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hB : B (y - x) (y - x) =
        ∑ i : Fin d, ∑ j : Fin d,
          (y i - x i) * (y j - x j) *
            B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hB, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (hK.integrable_coord_mul_coord_rescaled x hε i j).const_mul _]
  have hrow : ∀ i : Fin d,
      (∫ y, ∑ j : Fin d,
          ((1 / 2 : ℝ) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
            ((y i - x i) * (y j - x j) * K (ε⁻¹ • (y - x)))) =
        ((1 / 2 : ℝ) * (ε ^ (d + 2) * unitBallVolume d * kernelMoment K 2 / d)) *
          B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro i
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (hK.integrable_coord_mul_coord_rescaled x hε i j).const_mul _]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (y i - x i) * (y i - x i) * K (ε⁻¹ • (y - x))) =
          fun y ↦ (y i - x i) ^ 2 * K (ε⁻¹ • (y - x)) := by
        ext y; rw [sq]
      rw [hsq, hK.integral_coord_sq_rescaled hd x hε i]
      ring
    · intro j _ hji
      rw [integral_const_mul, hK.integral_coord_mul_coord_rescaled x ε hji.symm, mul_zero]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  simp_rw [hrow, ← Finset.mul_sum]
  have hvol : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  have hε_pow : ε ^ (d + 2) ≠ 0 := pow_ne_zero (d + 2) hε.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hvol, hε_pow, hd_ne]

end Rescaled

end IsInteractionKernel

/-! ### Cubic remainder estimate for the sine function -/

/-- Global cubic remainder estimate $|\sin t - t| \le |t|^3$ valid for every $t \in \mathbb{R}$. -/
theorem abs_sin_sub_le_cube (t : ℝ) : |Real.sin t - t| ≤ |t| ^ 3 := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → |Real.sin s - s| ≤ |s| ^ 3 := by
    intro s hs
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · have h1 : Real.sin s ≤ s := Real.sin_le hs
      have h2 : s - s ^ 3 / 6 < Real.sin s := Real.sin_gt_sub_cube hs_pos
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_pos hs_pos, neg_sub]
      have hcube : 0 ≤ s ^ 3 := pow_nonneg hs 3
      linarith
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · have hneg := hnonneg (-t) (neg_nonneg.mpr ht.le)
    have heq : Real.sin (-t) - -t = -(Real.sin t - t) := by
      rw [Real.sin_neg]
      ring
    rwa [heq, abs_neg, abs_neg] at hneg

/-! ### Differentiation under the integral sign for shifted-kernel convolutions -/

/-- Shifted-kernel integral transform $F(x) = \int_{\mathbb{R}^d} g(x, y)\, K(y - x)\, dy$. -/
noncomputable def shiftedKernelIntegral {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, g (x, y) * K (y - x)

/-- Definitional expansion of `shiftedKernelIntegral`. -/
theorem shiftedKernelIntegral_def {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) :
    shiftedKernelIntegral g K = fun x ↦ ∫ y, g (x, y) * K (y - x) :=
  rfl

@[simp, grind =]
theorem shiftedKernelIntegral_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedKernelIntegral g K x = ∫ y, g (x, y) * K (y - x) :=
  rfl

section ShiftedKernelCalc

variable {d : ℕ}

private lemma shiftedKernelIntegral_eq_shift
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedKernelIntegral g K x = ∫ z, g (x, x + z) * K z := by
  rw [shiftedKernelIntegral_apply,
    ← integral_add_right_eq_self (fun y ↦ g (x, y) * K (y - x)) x]
  congr 1
  ext z
  rw [add_sub_cancel_right, add_comm z x]

private lemma fderiv_sum_eq_comp_diag
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y =
      (fderiv ℝ g (x, y)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgx : HasFDerivAt (fun x' : E ↦ g (x', y))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    (hg (x, y)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hgy : HasFDerivAt (fun y' : E ↦ g (x, y'))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
    (hg (x, y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [hgx.fderiv, hgy.fderiv]
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ← map_add]
  congr 1
  exact Prod.ext (add_zero v) (zero_add v)

private lemma hasFDerivAt_diagShift
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' ↦ g (x', x' + z) * K z)
      (K z • (fderiv ℝ (fun x' ↦ g (x', x + z)) x + fderiv ℝ (fun y' ↦ g (x, y')) (x + z))) x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpair : HasFDerivAt (fun x' : E ↦ (x', x' + z))
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).add_const z)
  have hcomp : HasFDerivAt (fun x' : E ↦ g (x', x' + z))
      (fderiv ℝ (fun x' ↦ g (x', x + z)) x + fderiv ℝ (fun y' ↦ g (x, y')) (x + z)) x :=
    ((hg (x, x + z)).hasFDerivAt.comp x hpair).congr_fderiv
      (fderiv_sum_eq_comp_diag hg x (x + z)).symm
  have hmul : (fun x' : E ↦ g (x', x' + z) * K z) = fun x' ↦ K z • g (x', x' + z) := by
    ext x'; rw [smul_eq_mul, mul_comm]
  rw [hmul]
  exact hcomp.const_smul (K z)

private lemma norm_smul_fderiv_sum_le
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) {C : ℝ}
    (hC : ∀ p, ‖fderiv ℝ g p‖ ≤ C) (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖c • (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y)‖ ≤
      max C 0 * ‖c‖ := by
  rw [fderiv_sum_eq_comp_diag hg x y, norm_smul, mul_comm ‖c‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C 0) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  calc
    ‖fderiv ℝ g (x, y) (v, v)‖ ≤ ‖fderiv ℝ g (x, y)‖ * ‖(v, v)‖ :=
      (fderiv ℝ g (x, y)).le_opNorm (v, v)
    _ ≤ max C 0 * ‖v‖ := by
      rw [Prod.norm_mk, max_self]
      exact mul_le_mul_of_nonneg_right ((hC (x, y)).trans (le_max_left C 0)) (norm_nonneg v)

/-- If $g : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ is continuous and globally bounded and
$K \in L^1(\mathbb{R}^d)$, then $y \mapsto g(x, y) K(y - x)$ is Lebesgue integrable for every
$x \in \mathbb{R}^d$. -/
theorem integrable_shiftedKernel_integrand
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ p, ‖g p‖ ≤ M)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MeasureTheory.Integrable K MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable (fun y ↦ g (x, y) * K (y - x)) MeasureTheory.volume := by
  rcases hg_bdd with ⟨M, hM⟩
  have hK_shift : Integrable (fun y ↦ K (y - x)) volume := hK.comp_sub_right x
  refine (hK_shift.norm.const_mul (max M 0)).mono'
    ((hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      hK_shift.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM (x, y)).trans (le_max_left M 0)) (norm_nonneg _)

/-- Differentiation under the integral sign for `shiftedKernelIntegral`: for every bounded
$C^1$ function $g : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ with bounded Fréchet
derivative and every integrable kernel $K \in L^1(\mathbb{R}^d)$ (without requiring compact
support), $F(x) = \int g(x, y)\,K(y - x)\,dy$ has Fréchet derivative
$\int K(y - x) \cdot (D_x g(x, y) + D_y g(x, y))\,dy$. -/
theorem hasFDerivAt_shiftedKernelIntegral
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_bdd : ∃ M, ∀ p, ‖g p‖ ≤ M)
    (hg_fderiv : ∃ C, ∀ p, ‖fderiv ℝ g p‖ ≤ C)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MeasureTheory.Integrable K MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (shiftedKernelIntegral g K)
      (∫ y, K (y - x) •
        (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdiff_g : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont_fg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  rcases hg_bdd with ⟨M, hM⟩
  rcases hg_fderiv with ⟨C, hC⟩
  let F : E → E → ℝ := fun x' z ↦ g (x', x' + z) * K z
  let F' : E → E → E →L[ℝ] ℝ := fun x' z ↦
    K z • (fderiv ℝ (fun u ↦ g (u, x' + z)) x' + fderiv ℝ (fun v ↦ g (x', v)) (x' + z))
  have hF_eq : shiftedKernelIntegral g K = fun x' ↦ ∫ z, F x' z := by
    ext x'
    exact shiftedKernelIntegral_eq_shift g K x'
  have hF_meas : ∀ x' : E, AEStronglyMeasurable (F x') volume := fun x' ↦
    ((hg.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
      |>.aestronglyMeasurable).mul hK.aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    refine (hK.norm.const_mul (max M 0)).mono' (hF_meas x) (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM (x, x + z)).trans (le_max_left M 0)) (norm_nonneg _)
  let diagL : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))
  have hF'_cont : ∀ x' : E, Continuous fun z : E ↦
      (fderiv ℝ g (x', x' + z)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) := fun x' ↦
    diagL.continuous.comp
      (hcont_fg.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
  have hF'_meas : AEStronglyMeasurable (F' x) volume := by
    have heq : F' x = fun z ↦ K z • (fderiv ℝ g (x, x + z)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) := by
      ext z
      dsimp only [F']
      rw [fderiv_sum_eq_comp_diag hdiff_g x (x + z)]
    rw [heq]
    exact hK.aestronglyMeasurable.smul (hF'_cont x).aestronglyMeasurable
  have hderiv : HasFDerivAt (fun x' ↦ ∫ z, F x' z) (∫ z, F' x z) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (Eventually.of_forall fun z x' _ ↦ norm_smul_fderiv_sum_le hdiff_g hC (K z) x' (x' + z))
      (hK.norm.const_mul (max C 0))
      (Eventually.of_forall fun z x' _ ↦ hasFDerivAt_diagShift hdiff_g K x' z)
  rw [hF_eq]
  refine hderiv.congr_fderiv ?_
  rw [← integral_add_right_eq_self
    (fun y ↦ K (y - x) • (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y)) x]
  congr 1; ext z; dsimp only [F']
  rw [add_sub_cancel_right, add_comm z x]

/-- Fréchet derivative formula for `shiftedKernelIntegral` under bounded $C^1$ regularity of $g$
and $L^1$ integrability of $K$. -/
theorem fderiv_shiftedKernelIntegral
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_bdd : ∃ M, ∀ p, ‖g p‖ ≤ M)
    (hg_fderiv : ∃ C, ∀ p, ‖fderiv ℝ g p‖ ≤ C)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MeasureTheory.Integrable K MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (shiftedKernelIntegral g K) x =
      ∫ y, K (y - x) •
        (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y) :=
  (hasFDerivAt_shiftedKernelIntegral hg hg_bdd hg_fderiv hK x).fderiv

/-- Gradient formula for `shiftedKernelIntegral`:
$\nabla F(x) = \int K(y - x)\, (\nabla_x g(x, y) + \nabla_y g(x, y))\, dy$ for bounded $C^1$
functions $g$ with bounded derivative and arbitrary $K \in L^1(\mathbb{R}^d)$. -/
theorem gradient_shiftedKernelIntegral
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_bdd : ∃ M, ∀ p, ‖g p‖ ≤ M)
    (hg_fderiv : ∃ C, ∀ p, ‖fderiv ℝ g p‖ ≤ C)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MeasureTheory.Integrable K MeasureTheory.volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (shiftedKernelIntegral g K) x =
      ∫ y, K (y - x) •
        (gradient (fun x' ↦ g (x', y)) x + gradient (fun y' ↦ g (x, y')) y) := by
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
  change L (fderiv ℝ (shiftedKernelIntegral g K) x) = _
  rw [fderiv_shiftedKernelIntegral hg hg_bdd hg_fderiv hK x, ← L.integral_comp_comm]
  congr 1; ext y; rw [map_smul, map_add]; rfl

/-- Continuous differentiability ($C^1$) of `shiftedKernelIntegral` for every bounded $C^1$
function $g$ with bounded derivative and every integrable kernel $K \in L^1(\mathbb{R}^d)$. -/
theorem contDiff_one_shiftedKernelIntegral
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_bdd : ∃ M, ∀ p, ‖g p‖ ≤ M)
    (hg_fderiv : ∃ C, ∀ p, ‖fderiv ℝ g p‖ ≤ C)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : MeasureTheory.Integrable K MeasureTheory.volume) :
    ContDiff ℝ 1 (shiftedKernelIntegral g K) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdiff_g : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont_fg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  rcases hg_fderiv with ⟨C, hC⟩
  let diagL : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))
  let G : E → E → E →L[ℝ] ℝ := fun x z ↦ K z • diagL (fderiv ℝ g (x, x + z))
  have hG_eq : ∀ x : E,
      (∫ y, K (y - x) • (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y)) =
        ∫ z, G x z := by
    intro x
    rw [← integral_add_right_eq_self
      (fun y ↦ K (y - x) • (fderiv ℝ (fun x' ↦ g (x', y)) x + fderiv ℝ (fun y' ↦ g (x, y')) y)) x]
    congr 1; ext z
    rw [add_sub_cancel_right, add_comm z x, fderiv_sum_eq_comp_diag hdiff_g x (x + z)]
    rfl
  have hG_meas : ∀ x : E, AEStronglyMeasurable (G x) volume := fun x ↦
    hK.aestronglyMeasurable.smul
      (diagL.continuous.comp
        (hcont_fg.comp (continuous_const.prodMk
          (continuous_const.add continuous_id)))).aestronglyMeasurable
  have hG_bound : ∀ x : E, ∀ᵐ z ∂volume, ‖G x z‖ ≤ max C 0 * ‖K z‖ := fun x ↦
    Eventually.of_forall fun z ↦ by
      change ‖K z • (fderiv ℝ g (x, x + z)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))‖ ≤ max C 0 * ‖K z‖
      rw [← fderiv_sum_eq_comp_diag hdiff_g x (x + z)]
      exact norm_smul_fderiv_sum_le hdiff_g hC (K z) x (x + z)
  have hG_cont : ∀ᵐ z ∂volume, Continuous fun x : E ↦ G x z :=
    Eventually.of_forall fun z ↦
      (diagL.continuous.comp
        (hcont_fg.comp (continuous_id.prodMk (continuous_id.add continuous_const)))).const_smul
        (K z)
  have hcont_deriv : Continuous fun x : E ↦ ∫ z, G x z :=
    MeasureTheory.continuous_of_dominated hG_meas hG_bound (hK.norm.const_mul (max C 0)) hG_cont
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ ∫ z, G x z, hcont_deriv, fun x ↦ ?_⟩
  dsimp only
  rw [← hG_eq x]
  exact hasFDerivAt_shiftedKernelIntegral hg hg_bdd ⟨C, hC⟩ hK x

end ShiftedKernelCalc

end Papers.arxiv_2402_15311
