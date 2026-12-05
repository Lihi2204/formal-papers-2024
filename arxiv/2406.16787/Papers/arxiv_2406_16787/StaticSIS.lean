module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2406_16787.Defs

import PaperLib.Analysis.ODE.PiecewiseSmooth
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Static SIS Linear and Nonlinear Dynamics

Formalization of the static linear and nonlinear individual-based approximation (IBA) SIS ODE
results from Section `\label{sec:SIS_static}` (Eqs. (1)--(4)) of
`manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `exp_smul_staticLinMatrix`, `isStaticLinearSISSol_iff_eq_exp`,
  `isStaticLinearSISSol_eq_exp_factor`: exact and factored exponential representations of the
  static linearized SIS ODE (Eq. (4)).
* `staticSISIBA_mem_boxCube_of_mem`, `staticSISIBA_mem_Icc_zero_one`: forward invariance of
  `[0, 1]^N` under the static nonlinear IBA SIS ODE (Eqs. (1)--(2)).
* `existsUnique_staticSISIBASol_on_Icc`, `existsUnique_staticSISIBASol`: local and global
  existence and uniqueness of `[0, 1]^N`-valued IBA solutions.
* `staticSISIBA_le_staticLinearSIS`: coordinatewise dominance of the static nonlinear IBA
  trajectory by the linearized SIS trajectory (Sec. 2.1, Eq. (3)).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2406_16787

section LinearStatic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Factoring the static linear SIS propagator
`exp (t • staticLinMatrix A beta mu) = exp (-mu * t) • exp ((beta * t) • A)` (Eq. (4)). -/
theorem exp_smul_staticLinMatrix (A : Matrix ι ι ℝ) (beta mu t : ℝ) :
    NormedSpace.exp (t • staticLinMatrix A beta mu) =
      Real.exp (-(mu * t)) • NormedSpace.exp ((beta * t) • A) := by
  have hsplit : t • staticLinMatrix A beta mu =
      (-(mu * t)) • (1 : Matrix ι ι ℝ) + (beta * t) • A := by
    rw [staticLinMatrix_def, smul_sub, smul_smul, smul_smul]
    ext i j; simp [mul_comm, sub_eq_add_neg, add_comm]
  have hcomm : Commute ((-(mu * t)) • (1 : Matrix ι ι ℝ)) ((beta * t) • A) :=
    ((Commute.one_left A).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

/-- Product rule for `s ↦ exp ((a - s) • M) *ᵥ x s` along a one-sided derivative. -/
theorem hasDerivWithinAt_exp_sub_mulVec (M : Matrix ι ι ℝ) (a : ℝ) {x : ℝ → ι → ℝ}
    {x' : ι → ℝ} {S : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' S t) :
    HasDerivWithinAt (fun s ↦ NormedSpace.exp ((a - s) • M) *ᵥ x s)
      (NormedSpace.exp ((a - t) • M) *ᵥ (x' - M *ᵥ x t)) S t := by
  have hEij (i j : ι) : HasDerivWithinAt (fun s ↦ NormedSpace.exp ((a - s) • M) i j)
      ((NormedSpace.exp ((a - t) • M) * (-M)) i j) S t :=
    (((Matrix.hasDerivAt_exp_smul_const_apply M (a - t) i j).comp t
      ((hasDerivAt_const t a).sub (hasDerivAt_id t))).congr_deriv (by simp)).hasDerivWithinAt
  refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : ι, NormedSpace.exp ((a - s) • M) i j * x s j)
      (∑ j : ι, ((NormedSpace.exp ((a - t) • M) * (-M)) i j * x t j +
        NormedSpace.exp ((a - t) • M) i j * x' j)) S t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hEij i j).mul (hasDerivWithinAt_pi.mp hx j)
  refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.mul_neg, Matrix.neg_apply,
    neg_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hassoc : ∑ j : ι, (NormedSpace.exp ((a - t) • M) * M) i j * x t j =
      ∑ k : ι, NormedSpace.exp ((a - t) • M) i k * ∑ j : ι, M k j * x t j := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Product rule for `s ↦ exp ((a - s) • M) *ᵥ x s`. -/
theorem hasDerivAt_exp_sub_mulVec (M : Matrix ι ι ℝ) (a : ℝ) {x : ℝ → ι → ℝ}
    {x' : ι → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((a - s) • M) *ᵥ x s)
      (NormedSpace.exp ((a - t) • M) *ᵥ (x' - M *ᵥ x t)) t := by
  simpa [hasDerivWithinAt_univ] using
    hasDerivWithinAt_exp_sub_mulVec M a (S := univ) hx.hasDerivWithinAt

/-- Exact exponential solution characterization for the static linearized SIS ODE (Eq. (4)). -/
theorem isStaticLinearSISSol_iff_eq_exp (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsStaticLinearSISSol A beta mu x ↔
      ∀ t : ℝ, x t = NormedSpace.exp (t • staticLinMatrix A beta mu) *ᵥ x 0 := by
  rw [isStaticLinearSISSol_iff]
  set M := staticLinMatrix A beta mu
  constructor
  · intro hx t
    let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((0 - s) • M) *ᵥ x s
    have hg (s : ℝ) : HasDerivAt g 0 s := by
      simpa [g, sub_self, Matrix.mulVec_zero] using hasDerivAt_exp_sub_mulVec M 0 (hx s)
    have hconst : g t = g 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
    have h0 : g 0 = x 0 := by simp [g]
    have heq := congrArg (fun v ↦ NormedSpace.exp (t • M) *ᵥ v) (hconst.trans h0)
    dsimp [g] at heq
    have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left t).smul_right (-t)
    rwa [zero_sub, Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at heq
  · intro hx t
    have heq : x = fun s ↦ NormedSpace.exp (s • M) *ᵥ x 0 := funext hx
    rw [heq]; simpa [hx t] using Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec M (x 0) t

/-- Factored exponential solution of the static linearized SIS ODE (Eq. (4)). -/
theorem isStaticLinearSISSol_eq_exp_factor {A : Matrix ι ι ℝ} {beta mu : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsStaticLinearSISSol A beta mu x) (t : ℝ) :
    x t = Real.exp (-(mu * t)) • (NormedSpace.exp ((beta * t) • A) *ᵥ x 0) := by
  rw [(isStaticLinearSISSol_iff_eq_exp A beta mu x).mp hx t, exp_smul_staticLinMatrix,
    Matrix.smul_mulVec]

end LinearStatic

section NonlinearStaticIBA

private theorem continuousOn_Icc_coord_bound {ι : Type*} [Finite ι] {b : ℝ} {y : ℝ → ι → ℝ}
    (hy : ContinuousOn y (Icc 0 b)) (c : ℝ) :
    ∃ R : ℝ, c ≤ R ∧ ∀ s ∈ Icc 0 b, ∀ i : ι, |y s i| ≤ R := by
  have := Fintype.ofFinite ι
  have hterm (i : ι) : ContinuousOn (fun s ↦ |y s i|) (Icc 0 b) :=
    ((continuous_apply i).comp_continuousOn hy).abs
  have hf_cont : ContinuousOn (fun s ↦ ∑ i : ι, |y s i|) (Icc 0 b) := by fun_prop
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).bddAbove
  refine ⟨max R c, le_max_right R c, fun s hs i ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun j : ι ↦ |y s j|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_univ i)).trans ((hR ⟨s, hs, rfl⟩).trans (le_max_left R c))

variable {ι : Type*} [Fintype ι]

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    refine ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using
        ((continuous_abs : Continuous (abs : ℝ → ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> simp [h0, abs_nonneg]
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]

/-- Forward invariance of `[0, 1]^N` (`ODE.boxCube ι 0 1`) for any time-varying nonnegative
bounded matrix family `A : ℝ → Matrix ι ι ℝ` along right-differentiable curves. -/
theorem sisIBA_mem_boxCube_of_hasDerivWithinAt {A : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hAnn : ∀ t ∈ Ico 0 T, (A t).IsEntrywiseNonneg) {B : ℝ} (hB : 0 ≤ B)
    (hAbnd : ∀ t ∈ Ico 0 T, ∀ i j, A t i j ≤ B) {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu)
    {x : ℝ → ι → ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (sisIBADrift (A t) beta mu (x t)) (Ici t) t)
    (hx0 : WithLp.toLp 2 (x 0) ∈ ODE.boxCube ι 0 1) :
    ∀ t ∈ Icc 0 T, WithLp.toLp 2 (x t) ∈ ODE.boxCube ι 0 1 := by
  have hx_coord (i : ι) : ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn hx_cont
  obtain ⟨R, hR0, hR⟩ := continuousOn_Icc_coord_bound hx_cont 0
  let E : ℝ → ℝ := fun s ↦ ∑ i : ι, (min (x s i) 0) ^ 2
  have hE_term (i : ι) : ContinuousOn (fun s ↦ (min (x s i) 0) ^ 2) (Icc 0 T) :=
    ((continuous_id.min continuous_const).pow 2).comp_continuousOn (hx_coord i)
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    change ContinuousOn (fun s ↦ ∑ i : ι, (min (x s i) 0) ^ 2) (Icc 0 T); fun_prop
  have hE_deriv (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt E (2 * ∑ i : ι, min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i)
        (Ici s) s := by
    have hsum : HasDerivWithinAt E
        (∑ i : ι, 2 * min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i) (Ici s) s :=
      HasDerivWithinAt.fun_sum fun i _ ↦ by
        have h := (hasDerivAt_sq_min_zero (x s i)).comp_hasDerivWithinAt s
          (hasDerivWithinAt_pi.mp (hx_deriv s hs) i)
        exact h
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  let L : ℝ := beta * (1 + R) * B * (Fintype.card ι : ℝ)
  have hL : 0 ≤ L := by positivity
  let g : ℝ → ℝ := fun s ↦ -E s * Real.exp (-2 * L * s)
  have hg_deriv (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt g
        (-(2 * ∑ i : ι, min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i) *
            Real.exp (-2 * L * s) +
          (-E s) * ((-2 * L) * Real.exp (-2 * L * s))) (Ici s) s :=
    (hE_deriv s hs).neg.mul
      (((hasDerivAt_id' s).const_mul (-2 * L)).exp.hasDerivWithinAt.congr_deriv (by ring))
  have hg_sign (s : ℝ) (hs : s ∈ Ico 0 T) (_ : g s < 0) :
      0 ≤ -(2 * ∑ i : ι, min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i) *
          Real.exp (-2 * L * s) + (-E s) * ((-2 * L) * Real.exp (-2 * L * s)) := by
    have hs_cc := Ico_subset_Icc_self hs
    have hterm (i : ι) : min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i ≤
        beta * (1 + R) * B * ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| := by
      rw [sisIBADrift_apply]
      rcases le_or_gt 0 (x s i) with hxi | hxi
      · rw [min_eq_right hxi, zero_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      · have hmin : min (x s i) 0 = x s i := min_eq_left hxi.le
        have h1x_le : 1 - x s i ≤ 1 + R := by linarith [abs_le.mp (hR s hs_cc i)]
        have hsum_le : ∑ j : ι, A s i j * min (x s j) 0 ≤ ∑ j : ι, A s i j * x s j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hAnn s hs i j)
        have hmul_le : x s i * (beta * (1 - x s i) * ∑ j : ι, A s i j * x s j) ≤
            x s i * (beta * (1 - x s i) * ∑ j : ι, A s i j * min (x s j) 0) :=
          mul_le_mul_of_nonpos_left
            (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hb (by linarith))) hxi.le
        have hrhs : x s i * (beta * (1 - x s i) * ∑ j : ι, A s i j * min (x s j) 0) =
            beta * (1 - x s i) * ∑ j : ι, A s i j * (|min (x s i) 0| * |min (x s j) 0|) := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmin, abs_of_neg hxi, abs_of_nonpos (min_le_right _ _)]; ring
        have hB_le : ∑ j : ι, A s i j * (|min (x s i) 0| * |min (x s j) 0|) ≤
            B * ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hAbnd s hs i j) (by positivity)
        have hneg_nn : 0 ≤ ∑ j : ι, A s i j * (|min (x s i) 0| * |min (x s j) 0|) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAnn s hs i j) (by positivity)
        have hpart : beta * (1 - x s i) * ∑ j : ι, A s i j * (|min (x s i) 0| * |min (x s j) 0|) ≤
            beta * (1 + R) * B * ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| :=
          (mul_le_mul (mul_le_mul_of_nonneg_left h1x_le hb) hB_le hneg_nn (by positivity)).trans_eq
            (by ring)
        have hmu_neg : 0 ≤ -(mu * x s i) :=
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hm hxi.le)
        have hmu_sq : x s i * (-(mu * x s i)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxi.le hmu_neg
        have hlhs : min (x s i) 0 *
            (beta * (1 - x s i) * ∑ j : ι, A s i j * x s j - mu * x s i) =
            x s i * (beta * (1 - x s i) * ∑ j : ι, A s i j * x s j) +
              x s i * (-(mu * x s i)) := by
          rw [hmin]; ring
        linarith
    have hsum_ij : ∑ i : ι, ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| ≤
        (Fintype.card ι : ℝ) * E s := by
      have hpair : ∑ i : ι, ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| ≤
          ∑ i : ι, ∑ j : ι, ((min (x s i) 0) ^ 2 + (min (x s j) 0) ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have := sq_nonneg (|min (x s i) 0| - |min (x s j) 0|)
          rw [sub_sq, sq_abs, sq_abs] at this; linarith
      refine hpair.trans_eq ?_
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      dsimp only [E]; ring
    have hE_ineq :
        2 * ∑ i : ι, min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i ≤ 2 * L * E s := by
      calc 2 * ∑ i : ι, min (x s i) 0 * sisIBADrift (A s) beta mu (x s) i
        _ ≤ 2 * ∑ i : ι,
            (beta * (1 + R) * B * ∑ j : ι, |min (x s i) 0| * |min (x s j) 0|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le_two
        _ = 2 * (beta * (1 + R) * B) *
            ∑ i : ι, ∑ j : ι, |min (x s i) 0| * |min (x s j) 0| := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 2 * (beta * (1 + R) * B) * ((Fintype.card ι : ℝ) * E s) :=
            mul_le_mul_of_nonneg_left hsum_ij (by positivity)
        _ = 2 * L * E s := by simp only [L]; ring
    nlinarith [Real.exp_pos (-2 * L * s)]
  have hg0 : 0 ≤ g 0 := by
    have hE0 : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [min_eq_right (hx0 i).1, zero_pow two_ne_zero]
    simp [g, hE0]
  have hg_nn := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
    (hE_cont.neg.mul (Continuous.continuousOn (by fun_prop))) hg0 hg_deriv hg_sign
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : 0 ≤ x t i := by
    have hgt : 0 ≤ -E t * Real.exp (-2 * L * t) := hg_nn t ht
    have hE_eq : E t = 0 := le_antisymm
      (by nlinarith [hgt, Real.exp_pos (-2 * L * t),
        show 0 ≤ E t from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _])
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hE_eq i (Finset.mem_univ i)))
  let E1 : ℝ → ℝ := fun s ↦ ∑ i : ι, (min (1 - x s i) 0) ^ 2
  have hE1_term (i : ι) : ContinuousOn (fun s ↦ (min (1 - x s i) 0) ^ 2) (Icc 0 T) :=
    (((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub continuous_id).min
      continuous_const).pow 2 |>.comp_continuousOn (hx_coord i)
  have hE1_cont : ContinuousOn (fun s ↦ -E1 s) (Icc 0 T) := by
    have hE1 : ContinuousOn (fun s ↦ ∑ i : ι, (min (1 - x s i) 0) ^ 2) (Icc 0 T) := by fun_prop
    exact hE1.neg
  have hE1_0 : 0 ≤ -E1 0 := by
    have h0 : E1 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [min_eq_right (sub_nonneg.mpr (hx0 i).2), zero_pow two_ne_zero]
    linarith
  have hE1_deriv (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun r ↦ -E1 r)
        (-(2 * ∑ i : ι, min (1 - x s i) 0 * (-sisIBADrift (A s) beta mu (x s) i))) (Ici s) s := by
    have hsum : HasDerivWithinAt E1
        (∑ i : ι, 2 * min (1 - x s i) 0 * (-sisIBADrift (A s) beta mu (x s) i)) (Ici s) s :=
      HasDerivWithinAt.fun_sum fun i _ ↦ by
        have h := (hasDerivAt_sq_min_zero (1 - x s i)).comp_hasDerivWithinAt s
          ((hasDerivWithinAt_pi.mp (hx_deriv s hs) i).const_sub 1)
        exact h
    exact (by simpa only [Finset.mul_sum, mul_assoc] using hsum :
      HasDerivWithinAt E1 (2 * ∑ i : ι, min (1 - x s i) 0 * (-sisIBADrift (A s) beta mu (x s) i))
        (Ici s) s).neg
  have hE1_sign (s : ℝ) (hs : s ∈ Ico 0 T) (_ : -E1 s < 0) :
      0 ≤ -(2 * ∑ i : ι, min (1 - x s i) 0 * (-sisIBADrift (A s) beta mu (x s) i)) := by
    have hle0 : ∑ i : ι, min (1 - x s i) 0 * (-sisIBADrift (A s) beta mu (x s) i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [sisIBADrift_apply]
      rcases le_or_gt (x s i) 1 with hle1 | hgt1
      · rw [min_eq_right (sub_nonneg.mpr hle1), zero_mul]
      · rw [min_eq_left (by linarith : 1 - x s i ≤ 0)]
        have hsum_nn : 0 ≤ ∑ j : ι, A s i j * x s j := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hAnn s hs i j) (hnonneg s (Ico_subset_Icc_self hs) j)
        nlinarith [mul_nonneg (mul_nonneg hb (sq_nonneg (1 - x s i))) hsum_nn, hm]
    linarith
  have hE1_nn :=
    ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hE1_cont hE1_0 hE1_deriv hE1_sign
  intro t ht i
  refine ⟨hnonneg t ht i, ?_⟩
  have hE1_eq : E1 t = 0 :=
    le_antisymm (by linarith [hE1_nn t ht]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [min_eq_right_iff.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hE1_eq i (Finset.mem_univ i)))]

/-- Forward invariance of `[0, 1]^N` (`ODE.boxCube ι 0 1`) for the static nonlinear IBA SIS ODE
(Eqs. (1)--(2)). -/
theorem staticSISIBA_mem_boxCube_of_mem {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) {x : ℝ → ι → ℝ}
    (hx : IsStaticSISIBASol A beta mu x) (hx0 : WithLp.toLp 2 (x 0) ∈ ODE.boxCube ι 0 1) :
    ∀ t ≥ (0 : ℝ), WithLp.toLp 2 (x t) ∈ ODE.boxCube ι 0 1 := by
  rw [isStaticSISIBASol_iff] at hx
  intro t ht
  let B : ℝ := ∑ i : ι, ∑ j : ι, A i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j
  have hAbnd : ∀ _ ∈ Ico 0 t, ∀ i j : ι, A i j ≤ B := fun _ _ i j ↦
    (Finset.single_le_sum (f := fun k : ι ↦ A i k) (fun k _ ↦ hA i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun r : ι ↦ ∑ k : ι, A r k)
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ hA r k) (Finset.mem_univ i))
  exact sisIBA_mem_boxCube_of_hasDerivWithinAt (fun _ _ ↦ hA) hB hAbnd hb hm
    (fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hx0 t ⟨ht, le_rfl⟩

/-- Coordinatewise `[0, 1]` forward invariance for the static nonlinear IBA SIS ODE. -/
theorem staticSISIBA_mem_Icc_zero_one {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) {x : ℝ → ι → ℝ}
    (hx : IsStaticSISIBASol A beta mu x) (hx0 : ∀ i : ι, x 0 i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ≥ (0 : ℝ), ∀ i : ι, x t i ∈ Set.Icc (0 : ℝ) 1 :=
  fun t ht i ↦ staticSISIBA_mem_boxCube_of_mem hA hb hm hx hx0 t ht i

private theorem lipschitzWith_sisIBADrift_clampCube (A : Matrix ι ι ℝ) (beta mu : ℝ)
    {lo hi R : ℝ} (hle : lo ≤ hi) (hR : 0 ≤ R) (hlo : -R ≤ lo) (hhi : hi ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun y : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (sisIBADrift A beta mu (ODE.clampCube hle y))) := by
  let S : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  let C : ℝ := |beta| * S * R + |beta| * (1 + R) * S + |mu|
  let K : ℝ := Real.sqrt (Fintype.card ι) * C
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK : 0 ≤ K := by positivity
  refine ⟨⟨K, hK⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  let u : EuclideanSpace ℝ ι := ODE.clampCube hle x
  let w : EuclideanSpace ℝ ι := ODE.clampCube hle y
  have hu_le (i : ι) : |u i| ≤ R :=
    abs_le.mpr ⟨by linarith [(ODE.clampCube_mem_boxCube hle x i).1],
      (ODE.clampCube_mem_boxCube hle x i).2.trans hhi⟩
  have hw_le (i : ι) : |w i| ≤ R :=
    abs_le.mpr ⟨by linarith [(ODE.clampCube_mem_boxCube hle y i).1],
      (ODE.clampCube_mem_boxCube hle y i).2.trans hhi⟩
  have hdiff_le (i : ι) : |u i - w i| ≤ ‖u - w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - w) i
  have hcoord (i : ι) : |sisIBADrift A beta mu u i - sisIBADrift A beta mu w i| ≤ C * ‖u - w‖ := by
    simp only [sisIBADrift_apply]
    have hsumA : ∑ j : ι, |A i j| ≤ S := Finset.single_le_sum
      (f := fun k : ι ↦ ∑ j : ι, |A k j|)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsplit : beta * (1 - u i) * (∑ j : ι, A i j * u j) - mu * u i -
        (beta * (1 - w i) * (∑ j : ι, A i j * w j) - mu * w i) =
        beta * ((w i - u i) * (∑ j : ι, A i j * u j)) +
          beta * ((1 - w i) * (∑ j : ι, A i j * (u j - w j))) - mu * (u i - w i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have hsum_u : |∑ j : ι, A i j * u j| ≤ S * R := by
      calc |∑ j : ι, A i j * u j|
        _ ≤ ∑ j : ι, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |A i j| * R := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_le j) (abs_nonneg _)
        _ = (∑ j : ι, |A i j|) * R := (Finset.sum_mul _ _ _).symm
        _ ≤ S * R := mul_le_mul_of_nonneg_right hsumA hR
    have hsum_uw : |∑ j : ι, A i j * (u j - w j)| ≤ S * ‖u - w‖ := by
      calc |∑ j : ι, A i j * (u j - w j)|
        _ ≤ ∑ j : ι, |A i j * (u j - w j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : ι, |A i j| * ‖u - w‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_le j) (abs_nonneg _)
        _ = (∑ j : ι, |A i j|) * ‖u - w‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ S * ‖u - w‖ := mul_le_mul_of_nonneg_right hsumA (norm_nonneg _)
    have ht1 : |beta * ((w i - u i) * (∑ j : ι, A i j * u j))| ≤ |beta| * S * R * ‖u - w‖ := by
      rw [abs_mul, abs_mul, abs_sub_comm (w i) (u i)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hdiff_le i) hsum_u (abs_nonneg _)
        (norm_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
    have ht2 : |beta * ((1 - w i) * (∑ j : ι, A i j * (u j - w j)))| ≤
        |beta| * (1 + R) * S * ‖u - w‖ := by
      rw [abs_mul, abs_mul]
      have h1w : |1 - w i| ≤ 1 + R := (abs_sub 1 (w i)).trans (by rw [abs_one]; linarith [hw_le i])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1w hsum_uw (abs_nonneg _) (by linarith))
        (abs_nonneg _)).trans_eq (by ring)
    have ht3 : |mu * (u i - w i)| ≤ |mu| * ‖u - w‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_le i) (abs_nonneg _)
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      |>.trans_eq (by simp only [C]; ring)
  have hsq : ‖WithLp.toLp 2 (sisIBADrift A beta mu u) -
      WithLp.toLp 2 (sisIBADrift A beta mu w)‖ ^ 2 ≤ (K * ‖u - w‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : ι, (sisIBADrift A beta mu u i - sisIBADrift A beta mu w i) ^ 2
      _ ≤ ∑ _i : ι, (C * ‖u - w‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (K * ‖u - w‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hclamp : ‖u - w‖ ≤ ‖x - y‖ := by
    simpa [u, w, dist_eq_norm] using
      (ODE.lipschitzWith_one_clampCube (ι := ι) hle).dist_le_mul x y
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans
    (mul_le_mul_of_nonneg_left hclamp hK)

private theorem mem_boxCube01_of_clampCube_Ioo {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu b lo hi R : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) (hle : lo ≤ hi) (hR : 0 ≤ R)
    (hlo : -R ≤ lo) (hhi : hi ≤ R) (hlo0 : lo ≤ 0) (hhi1 : 1 ≤ hi)
    {Y : ℝ → EuclideanSpace ℝ ι} (hY_cont : ContinuousOn Y (Icc 0 b))
    (hY0 : Y 0 ∈ ODE.boxCube ι 0 1)
    (hY_deriv : ∀ t ∈ Ioo 0 b,
      HasDerivAt Y (WithLp.toLp 2 (sisIBADrift A beta mu (ODE.clampCube hle (Y t)))) t) :
    ∀ t ∈ Icc 0 b, Y t ∈ ODE.boxCube ι 0 1 := by
  obtain ⟨L, hL⟩ := lipschitzWith_sisIBADrift_clampCube A beta mu hle hR hlo hhi
  have h0_mem : (0 : ℝ) ∈ Icc lo hi := ⟨hlo0, zero_le_one.trans hhi1⟩
  have h1_mem : (1 : ℝ) ∈ Icc lo hi := ⟨hlo0.trans zero_le_one, hhi1⟩
  have hY_nn : ∀ t ∈ Icc 0 b, Y t ∈ ODE.nonnegOrthant ι := by
    refine ODE.mem_nonnegOrthant_of_inward hY_cont hY_deriv (fun i ↦ (hY0 i).1)
      (fun _ _ u₁ u₂ ↦ by simpa [dist_eq_norm] using hL.dist_le_mul u₁ u₂) ?_
    intro _ _ u hu i hui
    change 0 ≤ sisIBADrift A beta mu (ODE.clampCube hle u) i
    rw [sisIBADrift_apply, ODE.clampCube_apply, hui, Set.projIcc_of_mem hle h0_mem,
      sub_zero, mul_one, mul_zero, sub_zero]
    exact mul_nonneg hb (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) <| by
      rw [ODE.clampCube_apply]
      simpa [Set.projIcc_of_mem hle h0_mem] using
        Subtype.coe_le_coe.mpr (Set.monotone_projIcc hle (hu j)))
  let Z : ℝ → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 (fun i ↦ 1 - Y s i)
  have hZeq : Z = fun s ↦ WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) - Y s := by ext s i; rfl
  let w : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ u ↦
    WithLp.toLp 2 (fun i ↦
      -sisIBADrift A beta mu (ODE.clampCube hle (WithLp.toLp 2 fun k ↦ 1 - u k)) i)
  have hZ_deriv : ∀ s ∈ Ioo 0 b, HasDerivAt Z (w s (Z s)) s := fun s hs ↦ by
    rw [hZeq]
    refine ((hasDerivAt_const s (WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)))).sub
      (hY_deriv s hs)).congr_deriv ?_
    have hu : (WithLp.toLp 2 fun k ↦
        1 - (WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) - Y s) k) = Y s := by
      ext k; simp
    ext i
    simp only [zero_sub, PiLp.neg_apply, w, hu]
  have hw_lip : ∀ s ∈ Ioo 0 b, ∀ u₁ u₂, ‖w s u₁ - w s u₂‖ ≤ (L : ℝ) * ‖u₁ - u₂‖ := by
    intro _ _ u₁ u₂
    let v₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ 1 - u₁ k
    let v₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ 1 - u₂ k
    have hw_neg : w 0 u₁ - w 0 u₂ = -(WithLp.toLp 2 (sisIBADrift A beta mu (ODE.clampCube hle v₁)) -
        WithLp.toLp 2 (sisIBADrift A beta mu (ODE.clampCube hle v₂))) := by
      ext i; dsimp [w, v₁, v₂]; ring
    have hu_neg : v₁ - v₂ = -(u₁ - u₂) := by ext i; dsimp [v₁, v₂]; ring
    change ‖w 0 u₁ - w 0 u₂‖ ≤ (L : ℝ) * ‖u₁ - u₂‖
    rw [hw_neg, norm_neg, ← norm_neg (u₁ - u₂), ← hu_neg]
    simpa [dist_eq_norm] using hL.dist_le_mul v₁ v₂
  have hw_inw : ∀ s ∈ Ioo 0 b, ∀ u ∈ ODE.nonnegOrthant ι, ∀ i, u i = 0 → 0 ≤ w s u i := by
    intro _ _ u _ i hui
    change 0 ≤ -sisIBADrift A beta mu (ODE.clampCube hle (WithLp.toLp 2 fun k ↦ 1 - u k)) i
    have h1 : (WithLp.toLp 2 (fun k ↦ 1 - u k) : EuclideanSpace ℝ ι) i = 1 := by
      change 1 - u i = 1; rw [hui, sub_zero]
    rw [sisIBADrift_apply, ODE.clampCube_apply, h1, Set.projIcc_of_mem hle h1_mem, sub_self,
      mul_zero, zero_mul, zero_sub, neg_neg]
    simpa using hm
  have hZ_nn := ODE.mem_nonnegOrthant_of_inward (hZeq ▸ continuousOn_const.sub hY_cont) hZ_deriv
    (fun i ↦ sub_nonneg.mpr (by simpa [Z] using (hY0 i).2)) hw_lip hw_inw
  exact fun t ht i ↦ ⟨hY_nn t ht i, sub_nonneg.mp (hZ_nn t ht i)⟩

/-- Existence and uniqueness on `[0, b]` of solutions in `[0, 1]^N` for the static nonlinear
IBA SIS ODE (Eq. (1)). -/
theorem existsUnique_staticSISIBASol_on_Icc {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu b : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) (hb0 : 0 ≤ b)
    {x₀ : ι → ℝ} (hx₀ : WithLp.toLp 2 x₀ ∈ ODE.boxCube ι 0 1) :
    ∃ x : ℝ → ι → ℝ,
      ContinuousOn x (Icc 0 b) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 b, WithLp.toLp 2 (x t) ∈ ODE.boxCube ι 0 1) ∧
      (∀ t ∈ Icc 0 b, HasDerivWithinAt x (sisIBADrift A beta mu (x t)) (Icc 0 b) t) ∧
      ∀ y : ℝ → ι → ℝ, ContinuousOn y (Icc 0 b) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 b, HasDerivAt y (sisIBADrift A beta mu (y t)) t) → EqOn y x (Icc 0 b) := by
  classical
  have htoLp_deriv {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
      HasDerivAt (fun r ↦ WithLp.toLp 2 (f r)) (WithLp.toLp 2 f') t := by
    have hsum (u : ι → ℝ) : WithLp.toLp 2 u = ∑ i : ι, u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hfun : (fun r ↦ WithLp.toLp 2 (f r)) =
        fun r ↦ ∑ i : ι, f r i • EuclideanSpace.single i (1 : ℝ) :=
      funext fun r ↦ hsum (f r)
    rw [hfun, hsum f']
    exact HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_pi.mp hf i).smul_const (EuclideanSpace.single i (1 : ℝ))
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun _ y ↦ WithLp.toLp 2 (sisIBADrift A beta mu (ODE.clampCube zero_le_one y))
  obtain ⟨L, hL⟩ := lipschitzWith_sisIBADrift_clampCube A beta mu zero_le_one zero_le_one
    (by norm_num) le_rfl
  obtain ⟨X, hX_cont, hX0, hX_Icc, hX_Ioo, _, hX_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := v) hb0
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hL) (WithLp.toLp 2 x₀)
  have hX_box := mem_boxCube01_of_clampCube_Ioo hA hb hm zero_le_one zero_le_one (by norm_num)
    le_rfl le_rfl le_rfl hX_cont (by simpa [hX0] using hx₀) hX_Ioo
  let x : ℝ → ι → ℝ := fun t ↦ (X t).ofLp
  refine ⟨x, e.symm.continuous.comp_continuousOn hX_cont, by simp [x, hX0], hX_box,
    fun t ht ↦ ?_, fun y hy_cont hy0 hy_deriv t ht ↦ ?_⟩
  · have hd : HasDerivWithinAt x (v t (X t)).ofLp (Icc 0 b) t :=
      hasDerivWithinAt_pi.mpr fun i ↦ by
        have h := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t (hX_Icc t ht)
        exact h
    have hc := ODE.clampCube_eq_self zero_le_one (hX_box t ht)
    simpa [x, v, hc] using hd
  · obtain ⟨R, hR1, hR⟩ := continuousOn_Icc_coord_bound hy_cont 1
    have hRR : -R ≤ R := by linarith
    have hY_box := mem_boxCube01_of_clampCube_Ioo hA hb hm hRR (zero_le_one.trans hR1) le_rfl le_rfl
      (by linarith) hR1 (Y := fun s ↦ WithLp.toLp 2 (y s)) (e.continuous.comp_continuousOn hy_cont)
      (by simpa [hy0] using hx₀) (fun s hs ↦ by
        have hd := htoLp_deriv (hy_deriv s hs)
        have hc : ODE.clampCube hRR (WithLp.toLp 2 (y s)) = WithLp.toLp 2 (y s) :=
          ODE.clampCube_eq_self hRR fun i ↦ abs_le.mp (hR s (Ioo_subset_Icc_self hs) i)
        simpa [hc] using hd)
    exact congrArg WithLp.ofLp <| hX_uniq (fun s ↦ WithLp.toLp 2 (y s))
      (e.continuous.comp_continuousOn hy_cont) (by simp [hy0]) (fun s hs ↦ by
        have hd := htoLp_deriv (hy_deriv s hs)
        have hc := ODE.clampCube_eq_self zero_le_one (hY_box s (Ioo_subset_Icc_self hs))
        simpa [v, hc] using hd) ht

/-- Global existence and uniqueness on `[0, ∞)` of solutions in `[0, 1]^N` for the static
nonlinear IBA SIS ODE (Eq. (1)). -/
theorem existsUnique_staticSISIBASol {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu)
    {x₀ : ι → ℝ} (hx₀ : WithLp.toLp 2 x₀ ∈ ODE.boxCube ι 0 1) :
    ∃ x : ℝ → ι → ℝ,
      x 0 = x₀ ∧ IsStaticSISIBASol A beta mu x ∧
      (∀ t ≥ (0 : ℝ), WithLp.toLp 2 (x t) ∈ ODE.boxCube ι 0 1) ∧
      ∀ y : ℝ → ι → ℝ, y 0 = x₀ → IsStaticSISIBASol A beta mu y → ∀ t ≥ (0 : ℝ), y t = x t := by
  let xN (n : ℕ) :=
    (existsUnique_staticSISIBASol_on_Icc hA hb hm (Nat.cast_nonneg (n + 1)) hx₀).choose
  have hxN (n : ℕ) :=
    (existsUnique_staticSISIBASol_on_Icc hA hb hm (Nat.cast_nonneg (n + 1)) hx₀).choose_spec
  have hcompat (m n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (htle : t ≤ ((min m n + 1 : ℕ) : ℝ)) :
      xN m t = xN n t := by
    let k : ℕ := min m n
    have hm_le : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (min_le_left m n)
    have hn_le : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (min_le_right m n)
    have hm_eq := (hxN k).2.2.2.2 (xN m) ((hxN m).1.mono (Icc_subset_Icc_right hm_le))
      (hxN m).2.1 (fun s hs ↦ ((hxN m).2.2.2.1 s
        (Icc_subset_Icc_right hm_le (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hm_le))) ⟨ht0, htle⟩
    have hn_eq := (hxN k).2.2.2.2 (xN n) ((hxN n).1.mono (Icc_subset_Icc_right hn_le))
      (hxN n).2.1 (fun s hs ↦ ((hxN n).2.2.2.1 s
        (Icc_subset_Icc_right hn_le (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hn_le))) ⟨ht0, htle⟩
    exact hm_eq.trans hn_eq.symm
  let x : ℝ → ι → ℝ := fun t ↦ xN (Nat.floor (max t 0)) t
  have hx_eq (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (htn : t ≤ ((n + 1 : ℕ) : ℝ)) : x t = xN n t := by
    have hfl : Nat.floor (max t 0) = Nat.floor t := by rw [max_eq_left ht0]
    refine hcompat _ n t ht0 ?_
    rw [hfl]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_min]
    have h1 : t ≤ (Nat.floor t : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have h2 : t ≤ (n : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using htn
    rw [min_add]
    exact le_min h1 h2
  refine ⟨x, by simpa [x] using (hxN 0).2.1, ?_, fun t ht ↦ ?_, fun y hy0 hy t ht ↦ ?_⟩
  · rw [isStaticSISIBASol_iff]
    intro t ht
    let n : ℕ := Nat.floor t + 1
    have ht_lt : t < ((n + 1 : ℕ) : ℝ) := by have := Nat.lt_floor_add_one t; push_cast [n]; linarith
    have hmem : Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio ((n + 1 : ℕ) : ℝ), isOpen_Iio, ht_lt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    have hxt := hx_eq n t ht ht_lt.le
    rw [hxt]
    exact (((hxN n).2.2.2.1 t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Eventually.mono hmem fun s hs ↦ hx_eq n s hs.1 hs.2) hxt
  · have htn : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one t; push_cast; exact this.le
    rw [hx_eq (Nat.floor t) t ht htn]; exact (hxN (Nat.floor t)).2.2.1 t ⟨ht, htn⟩
  · rw [isStaticSISIBASol_iff] at hy
    have htn : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one t; push_cast; exact this.le
    rw [hx_eq (Nat.floor t) t ht htn]
    exact (hxN (Nat.floor t)).2.2.2.2 y
      (fun s hs ↦ (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self) hy0
      (fun s hs ↦ (hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) ⟨ht, htn⟩

/-- Linear-vs-nonlinear dominance for the static SIS model (Sec. 2.1, Eq. (3)):
any `[0, 1]^N`-valued static nonlinear IBA solution `x` starting at `x(0) ≤ y(0)` remains
coordinatewise dominated by the linearized solution `y` for all `t ≥ 0`. -/
theorem staticSISIBA_le_staticLinearSIS [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu)
    {x y : ℝ → ι → ℝ} (hx : IsStaticSISIBASol A beta mu x)
    (hy : IsStaticLinearSISSol A beta mu y)
    (hx0 : WithLp.toLp 2 (x 0) ∈ ODE.boxCube ι 0 1) (hxy0 : ∀ i : ι, x 0 i ≤ y 0 i) :
    ∀ t ≥ (0 : ℝ), ∀ i : ι, x t i ≤ y t i := by
  set M := staticLinMatrix A beta mu
  have hM_metz : M.IsMetzler := fun i j hij ↦ by
    dsimp [M]
    rw [staticLinMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
    exact mul_nonneg hb (hA i j)
  have hx_box := staticSISIBA_mem_boxCube_of_mem hA hb hm hx hx0
  rw [isStaticSISIBASol_iff] at hx
  rw [isStaticLinearSISSol_iff] at hy
  intro t ht i
  let z : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((t - s) • M) *ᵥ (y s - x s)
  have hz_deriv (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt (fun r ↦ z r i)
        ((NormedSpace.exp ((t - s) • M) *ᵥ (M *ᵥ x s - sisIBADrift A beta mu (x s))) i)
        (Ici s) s := by
    have hsub : HasDerivWithinAt (fun r ↦ y r - x r)
        (M *ᵥ y s - sisIBADrift A beta mu (x s)) (Ici s) s :=
      (hy s).hasDerivWithinAt.sub ((hx s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    have hzd := hasDerivWithinAt_exp_sub_mulVec M t hsub
    refine (hasDerivWithinAt_pi.mp hzd i).congr_deriv ?_
    congr 1
    rw [Matrix.mulVec_sub]
    ext j
    simp only [Pi.sub_apply]
    ring
  have hz_cont : ContinuousOn (fun r ↦ z r i) (Icc 0 t) := by
    have hE_cont (j : ι) : ContinuousOn (fun r ↦ NormedSpace.exp ((t - r) • M) i j) (Icc 0 t) :=
      fun s _ ↦
        (((Matrix.hasDerivAt_exp_smul_const_apply M (t - s) i j).comp s
          ((hasDerivAt_const s t).sub (hasDerivAt_id s))).continuousAt).continuousWithinAt
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      fun s _ ↦ (hy s).continuousAt.continuousWithinAt
    have hx_cont : ContinuousOn x (Icc 0 t) :=
      fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    have hdiff_cont (j : ι) : ContinuousOn (fun r ↦ y r j - x r j) (Icc 0 t) :=
      ((continuous_apply j).comp_continuousOn hy_cont).sub
        ((continuous_apply j).comp_continuousOn hx_cont)
    change ContinuousOn (fun r ↦ ∑ j : ι, NormedSpace.exp ((t - r) • M) i j * (y r j - x r j))
      (Icc 0 t)
    have hprod (j : ι) : ContinuousOn
        (fun r ↦ NormedSpace.exp ((t - r) • M) i j * (y r j - x r j)) (Icc 0 t) :=
      (hE_cont j).mul (hdiff_cont j)
    fun_prop
  have hz0 : 0 ≤ z 0 i := by
    have hexp_nn := (Matrix.isMetzler_iff_forall_exp_nonneg M).mp hM_metz t ht
    have hz0_eq : z 0 i = ∑ j : ι, NormedSpace.exp (t • M) i j * (y 0 j - x 0 j) := by
      simp [z, Matrix.mulVec, dotProduct]
    rw [hz0_eq]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hexp_nn i j) (sub_nonneg.mpr (hxy0 j))
  have hz_sign (s : ℝ) (hs : s ∈ Ico 0 t) (_ : z s i < 0) :
      0 ≤ (NormedSpace.exp ((t - s) • M) *ᵥ (M *ᵥ x s - sisIBADrift A beta mu (x s))) i := by
    have hexp_nn :=
      (Matrix.isMetzler_iff_forall_exp_nonneg M).mp hM_metz (t - s) (sub_nonneg.mpr hs.2.le)
    refine hexp_nn.mulVec_nonneg (fun j ↦ ?_) i
    have hdiff : (M *ᵥ x s - sisIBADrift A beta mu (x s)) j =
        beta * x s j * ∑ k : ι, A j k * x s k := by
      simp only [Pi.sub_apply, M, staticLinMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, sisIBADrift_apply]
      have hAx : (A *ᵥ x s) j = ∑ k : ι, A j k * x s k := rfl
      rw [hAx]; ring
    rw [hdiff]
    have hx_nn (k : ι) : 0 ≤ x s k := (hx_box s hs.1 k).1
    exact mul_nonneg (mul_nonneg hb (hx_nn j))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA j k) (hx_nn k))
  have hz_nn := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hz_cont hz0 hz_deriv hz_sign
  have hzt := hz_nn t ⟨ht, le_rfl⟩
  simp only [z, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, Pi.sub_apply,
    sub_nonneg] at hzt
  exact hzt

end NonlinearStaticIBA

end Papers.arxiv_2406_16787
