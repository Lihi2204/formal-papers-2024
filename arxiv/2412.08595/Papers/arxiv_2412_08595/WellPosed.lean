module

/- Source paper attribution (adapted work):
   Adapted from: Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   "Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models",
   arXiv:2412.08595 (v2, 2025-06-09), https://arxiv.org/abs/2412.08595v2.
   Copyright (c) 2025 Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2412_08595.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Well-Posedness of the HiPPO-LegS ODE

Establishes the Section 3 well-posedness theory of the HiPPO-LegS ordinary differential equation
$c'(t) = -t^{-1} A c(t) + t^{-1} B f(t)$ on $[0, T]$ under standard Lean axioms:

1. Explicit diagonalized solution `legsDiagSolution` and coupled state solution `legsSolution`.
2. Existence and uniqueness of extended-sense solutions (`IsLegSSolution`) for Lebesgue
   integrable inputs having a right Lebesgue point at $t = 0$, together with forced initial data
   $c_0 = f(0) e_1$ (`legsSolution_isLegSSolution`, `eqOn_legsSolution_of_isLegSSolution`,
   `exists_unique_isLegSSolution`, `not_exists_isLegSSolution_of_ne`).
3. A continuous input `nonAcCounterexampleInput` on $[0, 1/2]$ whose unique LegS solution is
   not absolutely continuous on the closed interval $[0, 1/2]$
   (`not_absolutelyContinuousOnInterval_legsSolution_nonAcCounterexample`).
4. The $L^2([0, t])$ shifted Legendre polynomial projection representation of every LegS solution
   (`legsSolution_apply_eq_legendre`, `isLegSSolution_apply_eq_legendre`).
5. Non-uniqueness for the $N = 1$, $A = -1$ negative-eigenvalue model (`IsNegOneLegSSolution`,
   `negOneLegS_family_isSolution`).
6. Right differentiability at $t = 0$ with $c'(0^+) = (A + I)^{-1} B f'(0^+)$ when $f$ is
   right-differentiable at $0$ (`hasDerivWithinAt_legsSolution_zero`).

## Main declarations

* `Papers.arxiv_2412_08595.legsDiagSolution`, `Papers.arxiv_2412_08595.legsDiagSolution_def`,
  `Papers.arxiv_2412_08595.legsDiagSolution_zero`,
  `Papers.arxiv_2412_08595.legsDiagSolution_of_ne_zero`.
* `Papers.arxiv_2412_08595.legsSolution`, `Papers.arxiv_2412_08595.legsSolution_def`,
  `Papers.arxiv_2412_08595.legsSolution_zero`,
  `Papers.arxiv_2412_08595.legsSolution_isLegSSolution`,
  `Papers.arxiv_2412_08595.eqOn_legsSolution_of_isLegSSolution`,
  `Papers.arxiv_2412_08595.exists_unique_isLegSSolution`,
  `Papers.arxiv_2412_08595.not_exists_isLegSSolution_of_ne`,
  `Papers.arxiv_2412_08595.exists_isLegSSolution_iff`.
* `Papers.arxiv_2412_08595.nonAcCounterexampleInput`,
  `Papers.arxiv_2412_08595.nonAcCounterexamplePrimitive`,
  `Papers.arxiv_2412_08595.hasDerivAt_nonAcCounterexamplePrimitive`,
  `Papers.arxiv_2412_08595.continuousOn_nonAcCounterexampleInput`,
  `Papers.arxiv_2412_08595.legsSolution_nonAcCounterexampleInput_isLegSSolution`,
  `not_absolutelyContinuousOnInterval_legsSolution_nonAcCounterexample`
  (in `Papers.arxiv_2412_08595`).
* `Papers.arxiv_2412_08595.legsSolution_apply_eq_shiftedLegendre`,
  `Papers.arxiv_2412_08595.legsSolution_apply_eq_legendre`,
  `Papers.arxiv_2412_08595.isLegSSolution_apply_eq_shiftedLegendre`,
  `Papers.arxiv_2412_08595.isLegSSolution_apply_eq_legendre`.
* `Papers.arxiv_2412_08595.IsNegOneLegSSolution`,
  `Papers.arxiv_2412_08595.isNegOneLegSSolution_def`,
  `Papers.arxiv_2412_08595.isNegOneLegSSolution_iff`,
  `Papers.arxiv_2412_08595.negOneLegS_family_isSolution`,
  `Papers.arxiv_2412_08595.negOneLegS_not_unique`.
* `Papers.arxiv_2412_08595.hasDerivWithinAt_legsSolution_zero`,
  `Papers.arxiv_2412_08595.hasDerivWithinAt_legsSolution_zero_apply`.

## Source correspondence

`template.tex` (`arXiv:2412.08595v2`,
Section `\label{sec:well-posed}`):
* `\label{thm:exist and unique}`: `legsDiagSolution`, `legsSolution`,
  `legsSolution_isLegSSolution`, `eqOn_legsSolution_of_isLegSSolution`,
  `exists_unique_isLegSSolution`, `not_exists_isLegSSolution_of_ne`.
* Non-AC counterexample lemma (`lines 794-904`): `nonAcCounterexampleInput`,
  `hasDerivAt_nonAcCounterexamplePrimitive`, `continuousOn_nonAcCounterexampleInput`,
  `not_absolutelyContinuousOnInterval_legsSolution_nonAcCounterexample`.
* `\label{cor:sol_legen_form}`: `legsSolution_apply_eq_legendre`,
  `isLegSSolution_apply_eq_legendre`, `legsSolution_apply_eq_shiftedLegendre`,
  `isLegSSolution_apply_eq_shiftedLegendre`.
* Negative-eigenvalue remark (`lines 970-982`): `IsNegOneLegSSolution`,
  `negOneLegS_family_isSolution`, `negOneLegS_not_unique`.
* `\label{lem:t=0 calc}`: `hasDerivWithinAt_legsSolution_zero`,
  `hasDerivWithinAt_legsSolution_zero_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Polynomial Set Filter
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2412_08595

/-! ### 1. Explicit Diagonal and Coupled LegS Solutions -/

section ExplicitSolutions

/-- Closed-form solution $\tilde{c}_j(t)$ of the decoupled $1$-dimensional HiPPO-LegS ODE
(in `0`-based indexing $j \in \{0, \dots, N-1\}$, where the eigenvalue is $j + 1$ and
$(V^{-1} B)_j = 1$): $\tilde{c}_j(0) = \frac{1}{j+1} f(0)$ and
$\tilde{c}_j(t) = t^{-(j+1)} \int_0^t s^j f(s)\,ds$ for $t \neq 0$. -/
noncomputable def legsDiagSolution (N : ℕ) (f : ℝ → ℝ) (j : Fin N) (t : ℝ) : ℝ :=
  if t = 0 then (1 / ((j.1 : ℝ) + 1)) * f 0
  else (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * f s

/-- Definitional equation for `legsDiagSolution`. -/
theorem legsDiagSolution_def (N : ℕ) (f : ℝ → ℝ) (j : Fin N) (t : ℝ) :
    legsDiagSolution N f j t =
      if t = 0 then (1 / ((j.1 : ℝ) + 1)) * f 0
      else (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * f s :=
  rfl

/-- Value of `legsDiagSolution` at `t = 0`. -/
@[simp, grind =]
theorem legsDiagSolution_zero (N : ℕ) (f : ℝ → ℝ) (j : Fin N) :
    legsDiagSolution N f j 0 = (1 / ((j.1 : ℝ) + 1)) * f 0 := by
  rw [legsDiagSolution_def, ite_eq_left rfl]

/-- Value of `legsDiagSolution` for `t ≠ 0`. -/
theorem legsDiagSolution_of_ne_zero (N : ℕ) (f : ℝ → ℝ) (j : Fin N) {t : ℝ} (ht : t ≠ 0) :
    legsDiagSolution N f j t = (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * f s := by
  rw [legsDiagSolution_def, ite_eq_right ht]

/-- Explicit closed-form solution $c(t) = V \tilde{c}(t)$ of the coupled HiPPO-LegS ODE. -/
noncomputable def legsSolution (N : ℕ) (f : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun j ↦ legsDiagSolution N f j t)

/-- Definitional equation for `legsSolution`. -/
theorem legsSolution_def (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    legsSolution N f t =
      Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun j ↦ legsDiagSolution N f j t) :=
  rfl

/-- Transforming `legsSolution N f t` by `V⁻¹` recovers the diagonal coordinates
`legsDiagSolution N f · t`. -/
@[simp, grind =]
theorem legsEigenVInv_mulVec_legsSolution (N : ℕ) (f : ℝ → ℝ) (t : ℝ) (j : Fin N) :
    (Matrix.toEuclideanLin (legsEigenVInv N) (legsSolution N f t)) j =
      legsDiagSolution N f j t := by
  rw [legsSolution_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    legsEigenVInv_mul_legsEigenV, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Value of `legsSolution` at `t = 0`: $c(0) = f(0) e_1$. -/
@[simp, grind =]
theorem legsSolution_zero (N : ℕ) [NeZero N] (f : ℝ → ℝ) :
    legsSolution N f 0 = f 0 • legsBasisE1 N := by
  have hvec : (WithLp.toLp 2 fun j : Fin N ↦ legsDiagSolution N f j 0) =
      f 0 • Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N) := by
    ext j
    change legsDiagSolution N f j 0 =
      f 0 * (Matrix.toEuclideanLin (legsEigenVInv N) (legsBasisE1 N)) j
    rw [legsDiagSolution_zero, legsEigenVInv_mulVec_e1]
    ring
  rw [legsSolution_def, hvec, map_smul, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    legsEigenV_mul_legsEigenVInv, Matrix.toLpLin_one, LinearMap.id_apply]

/-- First coordinate (`0`-based index `0`) of `legsSolution` equals the first diagonal coordinate
`legsDiagSolution N f ⟨0, _⟩`. -/
theorem legsSolution_apply_zero_coord {N : ℕ} [NeZero N] (f : ℝ → ℝ) (t : ℝ) :
    legsSolution N f t ⟨0, NeZero.pos N⟩ = legsDiagSolution N f ⟨0, NeZero.pos N⟩ t := by
  rw [legsSolution_def, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ k : Fin N, legsEigenV N ⟨0, NeZero.pos N⟩ k *
      (WithLp.ofLp (WithLp.toLp 2 fun j ↦ legsDiagSolution N f j t)) k =
      legsEigenV N ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩ *
        legsDiagSolution N f ⟨0, NeZero.pos N⟩ t := by
    refine Finset.sum_eq_single (⟨0, NeZero.pos N⟩ : Fin N) ?_ ?_
    · intro k _ hk
      rw [legsEigenV_of_lt (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h))),
        zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum, legsEigenV_apply, coeff_legsShiftedLegendre]
  simp

end ExplicitSolutions

/-! ### 2. Existence and Uniqueness of Extended-Sense LegS Solutions -/

section WellPosedness

private theorem integrableOn_pow_mul {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc 0 T)) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * f s) (Set.Icc 0 T) := by
  have hf_int : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
    (hf_int.continuousOn_mul (continuous_pow k).continuousOn)

private theorem intervalIntegrable_pow_mul_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc 0 T)) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ k * f s) volume 0 t := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ k * f s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_pow_mul hT hf k)
  refine hint.mono_set ?_
  rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]
  exact Set.Icc_subset_Icc le_rfl ht.2

private theorem legsDiagSolution_tendsto_zero {N : ℕ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc 0 T)) (hf_leb : HasRightLebesguePointAtZero f)
    (j : Fin N) :
    Filter.Tendsto (legsDiagSolution N f j) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (legsDiagSolution N f j 0)) := by
  rw [hasRightLebesguePointAtZero_iff] at hf_leb
  have hbound : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
      ‖legsDiagSolution N f j t - legsDiagSolution N f j 0‖ ≤
        t⁻¹ * ∫ s in (0 : ℝ)..t, |f s - f 0| := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    have ht_pos : 0 < t := ht.1
    have hpow_pos : (0 : ℝ) < t ^ (j.1 + 1) := pow_pos ht_pos _
    have hconst : (1 / ((j.1 : ℝ) + 1)) * f 0 =
        (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * f 0 := by
      rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero j.1),
        sub_zero]
      field_simp [hpow_pos.ne', (by positivity : ((j.1 : ℝ) + 1) ≠ 0)]
    have hint1 := intervalIntegrable_pow_mul_zero hT hf_int j.1 ⟨ht_pos.le, ht.2.le⟩
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ s ^ j.1 * f 0) volume 0 t :=
      ((continuous_pow j.1).mul continuous_const).intervalIntegrable 0 t
    rw [legsDiagSolution_of_ne_zero N f j ht_pos.ne', legsDiagSolution_zero, hconst, ← mul_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    rw [show (fun s : ℝ ↦ s ^ j.1 * f s - s ^ j.1 * f 0) = fun s ↦ s ^ j.1 * (f s - f 0) by
      ext s; ring, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hpow_pos)]
    have hf0t : IntervalIntegrable f volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf_int).mono_set
        (by rw [Set.uIcc_of_le ht_pos.le, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc le_rfl ht.2.le)
    have hint_abs : IntervalIntegrable (fun s : ℝ ↦ |s ^ j.1 * (f s - f 0)|) volume 0 t :=
      ((hint1.sub hint2).congr (fun s _ ↦ by ring)).abs
    have habs_le : |∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0)| ≤
        ∫ s in (0 : ℝ)..t, t ^ j.1 * |f s - f 0| := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht_pos.le).trans
        (intervalIntegral.integral_mono_on ht_pos.le hint_abs
          ((hf0t.sub intervalIntegrable_const).abs.const_mul _) fun s hs ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1 j.1)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 j.1) (abs_nonneg _)
    calc
      (1 / t ^ (j.1 + 1)) * |∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0)|
        ≤ (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, t ^ j.1 * |f s - f 0| :=
            mul_le_mul_of_nonneg_left habs_le (one_div_nonneg.mpr hpow_pos.le)
      _ = t⁻¹ * ∫ s in (0 : ℝ)..t, |f s - f 0| := by
            rw [intervalIntegral.integral_const_mul, pow_succ', one_div, mul_inv, mul_assoc,
              ← mul_assoc (t ^ j.1)⁻¹, inv_mul_cancel₀ (pow_ne_zero j.1 ht_pos.ne'), one_mul]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hf_leb

private theorem legsDiagSolution_continuousOn {N : ℕ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc 0 T)) (hf_leb : HasRightLebesguePointAtZero f)
    (j : Fin N) :
    ContinuousOn (legsDiagSolution N f j) (Set.Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
      (legsDiagSolution_tendsto_zero hT hf_int hf_leb j)) ε hε
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simpa using hε
    · exact hδ hs_pos hdist
  · have hint_uIcc : IntegrableOn (fun s : ℝ ↦ s ^ j.1 * f s) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]; exact integrableOn_pow_mul hT hf_int j.1
    have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, s ^ j.1 * f s) (Set.Icc 0 T) := by
      simpa only [Set.uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
        hint_uIcc
    have hpow : ContinuousAt (fun u : ℝ ↦ 1 / u ^ (j.1 + 1)) t :=
      continuousAt_const.div ((continuous_pow (j.1 + 1)).continuousAt) (pow_ne_zero _ ht_pos.ne')
    refine (hpow.continuousWithinAt.mul (hprim t ht)).congr_of_eventuallyEq ?_
      (legsDiagSolution_of_ne_zero N f j ht_pos.ne')
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos)] with u hu
    exact legsDiagSolution_of_ne_zero N f j (hu : 0 < u).ne'

private theorem legsDiagSolution_isAbsolutelyContinuousOnIoc {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T)) (j : Fin N) :
    IsAbsolutelyContinuousOnIoc (legsDiagSolution N f j) T := by
  intro ε hε
  have hpow_ac : AbsolutelyContinuousOnInterval (fun u : ℝ ↦ 1 / u ^ (j.1 + 1)) ε T := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [Set.uIcc_of_le hε.2.le]
    exact contDiffOn_const.div (contDiff_id.pow (j.1 + 1)).contDiffOn fun u hu ↦
      pow_ne_zero _ (lt_of_lt_of_le hε.1 hu.1).ne'
  have hint_tot : IntervalIntegrable (fun s : ℝ ↦ s ^ j.1 * f s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_pow_mul hT hf_int j.1)
  have hprim_ac : AbsolutelyContinuousOnInterval
      (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, s ^ j.1 * f s) ε T := by
    refine (hint_tot.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by simp [hT.le])).mono ?_
    rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hε.1.le le_rfl
  refine (hpow_ac.mul hprim_ac).congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hε.2.le] at hu
  exact (legsDiagSolution_of_ne_zero N f j (lt_of_lt_of_le hε.1 hu.1).ne').symm

private theorem legsDiagSolution_ae_hasDerivAt {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T)) (j : Fin N) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      HasDerivAt (legsDiagSolution N f j)
        (-(((j.1 : ℝ) + 1) * t⁻¹ * legsDiagSolution N f j t) + t⁻¹ * f t) t := by
  have hint_tot : IntervalIntegrable (fun s : ℝ ↦ s ^ j.1 * f s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrableOn_pow_mul hT hf_int j.1)
  have hae_prim := IntervalIntegrable.ae_hasDerivAt_integral hint_tot
  have hae_neT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  rw [← restrict_Ioo_eq_restrict_Ioc, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae_prim, hae_neT] with t hprim _ ht
  have ht_pos : 0 < t := ht.1
  have ht_mem : t ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact ⟨ht_pos.le, ht.2.le⟩
  have hG : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, s ^ j.1 * f s) (t ^ j.1 * f t) t :=
    hprim ht_mem 0 (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
  have hinv_pow : HasDerivAt (fun u : ℝ ↦ 1 / u ^ (j.1 + 1))
      (-(((j.1 : ℝ) + 1) * t ^ j.1) / (t ^ (j.1 + 1)) ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_pow (j.1 + 1) t)
      (pow_ne_zero _ ht_pos.ne')).congr_deriv (by simp [Nat.cast_add, Nat.cast_one])
  have heq : (fun u : ℝ ↦ (1 / u ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..u, s ^ j.1 * f s) =ᶠ[𝓝 t]
      legsDiagSolution N f j := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with u hu
    exact (legsDiagSolution_of_ne_zero N f j (hu : 0 < u).ne').symm
  refine ((hinv_pow.fun_mul hG).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [legsDiagSolution_of_ne_zero N f j ht_pos.ne']
  field_simp [ht_pos.ne']; ring

/-- Existence of extended-sense LegS solutions: for `N ≥ 1`, `T > 0`, and `f` Lebesgue
integrable on `[0, T]` with a right Lebesgue point at `0`, `legsSolution N f` is an
extended-sense LegS solution with initial value `f 0 • legsBasisE1 N`. -/
theorem legsSolution_isLegSSolution {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) :
    IsLegSSolution N T f (f 0 • legsBasisE1 N) (legsSolution N f) := by
  rw [isLegSSolution_iff]
  let LV : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin (legsEigenV N)).toContinuousLinearMap
  let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
  refine ⟨?_, ?_, ?_, legsSolution_zero N f⟩
  · change ContinuousOn (fun t ↦ LV (e (fun j ↦ legsDiagSolution N f j t))) (Set.Icc 0 T)
    exact LV.continuous.comp_continuousOn (e.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ legsDiagSolution_continuousOn hT hf_int hf_leb j))
  · refine isAbsolutelyContinuousOnIoc_comp_continuousLinearMap LV ?_
    rw [isAbsolutelyContinuousOnIoc_euclideanSpace_iff]
    exact fun j ↦ legsDiagSolution_isAbsolutelyContinuousOnIoc hT hf_int j
  · have hae_all : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        ∀ j : Fin N, HasDerivAt (legsDiagSolution N f j)
          (-(((j.1 : ℝ) + 1) * t⁻¹ * legsDiagSolution N f j t) + t⁻¹ * f t) t :=
      ae_all_iff.mpr fun j ↦ legsDiagSolution_ae_hasDerivAt hT hf_int j
    filter_upwards [hae_all] with t ht
    have hcomp := (LV.comp e).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr ht)
    have hderiv_eq : deriv (legsSolution N f) t =
        Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun j : Fin N ↦
          -(t⁻¹ * ((j.1 : ℝ) + 1) * legsDiagSolution N f j t) + t⁻¹ * f t) := by
      change deriv ((LV.comp e) ∘ fun s j ↦ legsDiagSolution N f j s) t = _
      rw [hcomp.deriv]
      change Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun j : Fin N ↦
        -(((j.1 : ℝ) + 1) * t⁻¹ * legsDiagSolution N f j t) + t⁻¹ * f t) = _
      congr 1; ext j; ring
    have hB_eq : legsVecB N =
        Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ)) := by
      have h1 : (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ)) =
          Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N) := by
        ext k; exact (legsEigenVInv_mulVec_vecB N k).symm
      rw [h1, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        legsEigenV_mul_legsEigenVInv, Matrix.toLpLin_one, LinearMap.id_apply]
    have hAV_eq : Matrix.toEuclideanLin (legsMatrixA N) (legsSolution N f t) =
        Matrix.toEuclideanLin (legsEigenV N) (Matrix.toEuclideanLin (legsDiagD N)
          (WithLp.toLp 2 fun j ↦ legsDiagSolution N f j t)) := by
      rw [legsSolution_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        legsMatrixA_mul_legsEigenV, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hsub : (WithLp.toLp 2 fun j : Fin N ↦
          -(t⁻¹ * ((j.1 : ℝ) + 1) * legsDiagSolution N f j t) + t⁻¹ * f t) =
        -(t⁻¹ • Matrix.toEuclideanLin (legsDiagD N)
          (WithLp.toLp 2 fun j ↦ legsDiagSolution N f j t)) +
          t⁻¹ • (f t • WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ)) := by
      ext j
      change -(t⁻¹ * ((j.1 : ℝ) + 1) * legsDiagSolution N f j t) + t⁻¹ * f t =
        -(t⁻¹ * (Matrix.toEuclideanLin (legsDiagD N)
          (WithLp.toLp 2 fun k ↦ legsDiagSolution N f k t) j)) + t⁻¹ * (f t * 1)
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, legsDiagD_def, Matrix.mulVec_diagonal]; ring
    rw [hderiv_eq, hsub, map_add, map_neg, map_smul, map_smul, map_smul, ← hAV_eq, ← hB_eq]

private theorem isAbsolutelyContinuousOnIoc_ae_differentiableAt {N : ℕ} {T : ℝ} (hT : 0 < T)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : IsAbsolutelyContinuousOnIoc c T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), DifferentiableAt ℝ c t := by
  have hcomp : ∀ i : Fin N, IsAbsolutelyContinuousOnIoc (fun t ↦ c t i) T :=
    (isAbsolutelyContinuousOnIoc_euclideanSpace_iff c T).mp hc
  have hcoord : ∀ i : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      DifferentiableAt ℝ (fun s ↦ c s i) t := by
    intro i
    have hcount : ∀ n : ℕ, ∀ᵐ t : ℝ,
        t ∈ Set.uIcc (T / ((n : ℝ) + 2)) T → DifferentiableAt ℝ (fun s ↦ c s i) t := fun n ↦
      (hcomp i (T / ((n : ℝ) + 2))
        ⟨by positivity, div_lt_self hT (by linarith)⟩).ae_differentiableAt
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_all_iff.mpr hcount] with t ht ht_mem
    obtain ⟨n, hn⟩ := exists_nat_gt (T / t)
    have hsub : T / ((n : ℝ) + 2) ≤ t := by
      have hlt : T / t < (n : ℝ) + 2 := lt_of_lt_of_le hn (by linarith)
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ ht_mem.1).mp hlt])
    exact ht n (by rw [Set.uIcc_of_le (le_trans hsub ht_mem.2)]; exact ⟨hsub, ht_mem.2⟩)
  let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
  filter_upwards [ae_all_iff.mpr hcoord] with t ht
  change DifferentiableAt ℝ (fun s ↦ e (fun i ↦ c s i)) t
  exact e.differentiableAt.comp t (differentiableAt_pi.mpr ht)

private theorem eqOn_legsDiagSolution_of_ode {N : ℕ} {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc 0 T)) (hf_leb : HasRightLebesguePointAtZero f)
    (j : Fin N) {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Set.Icc 0 T))
    (hy_ac : IsAbsolutelyContinuousOnIoc y T)
    (hy_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      HasDerivAt y (-(((j.1 : ℝ) + 1) * t⁻¹ * y t) + t⁻¹ * f t) t) :
    Set.EqOn y (legsDiagSolution N f j) (Set.Icc 0 T) := by
  have hy_Ioc : ∀ t ∈ Set.Ioc 0 T, y t = legsDiagSolution N f j t := by
    intro t ht
    have ht_pos : 0 < t := ht.1; have ht_le : t ≤ T := ht.2
    let h : ℝ → ℝ := fun s ↦ s ^ (j.1 + 1) * y s
    have h_int_eq : ∀ ε ∈ Set.Ioo 0 t, h t - h ε = ∫ s in ε..t, s ^ j.1 * f s := by
      intro ε hε
      have hε_lt_T : ε < T := lt_of_lt_of_le hε.2 ht_le
      have hpow_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s ^ (j.1 + 1)) ε t :=
        (contDiff_id.pow (j.1 + 1)).contDiffOn.absolutelyContinuousOnInterval
      have hy_ac_εt : AbsolutelyContinuousOnInterval y ε t :=
        (hy_ac ε ⟨hε.1, hε_lt_T⟩).mono (by
          rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hε_lt_T.le]
          exact Set.Icc_subset_Icc le_rfl ht_le)
      rw [← (hpow_ac.fun_mul hy_ac_εt).integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      have hIoc_sub : Set.uIoc ε t ⊆ Set.Ioc 0 T := by
        rw [Set.uIoc_of_le hε.2.le]; exact Set.Ioc_subset_Ioc hε.1.le ht_le
      have hy_deriv' : ∀ᵐ s ∂(volume.restrict (Set.uIoc ε t)),
          HasDerivAt y (-(((j.1 : ℝ) + 1) * s⁻¹ * y s) + s⁻¹ * f s) s :=
        ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hy_deriv
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc] at hy_deriv'
      filter_upwards [hy_deriv'] with s hs hs_mem
      have hs_mem' : s ∈ Set.Ioc ε t := by rwa [Set.uIoc_of_le hε.2.le] at hs_mem
      have hs_pos : 0 < s := lt_of_lt_of_le hε.1 hs_mem'.1.le
      have hderiv_s : HasDerivAt h ((((j.1 : ℝ) + 1) * s ^ j.1) * y s +
          s ^ (j.1 + 1) * (-(((j.1 : ℝ) + 1) * s⁻¹ * y s) + s⁻¹ * f s)) s := by
        simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (j.1 + 1) s).fun_mul (hs hs_mem)
      rw [hderiv_s.deriv, pow_succ']; field_simp [hs_pos.ne']; ring
    have hRHS_tendsto : Filter.Tendsto (fun ε : ℝ ↦ ∫ s in ε..t, s ^ j.1 * f s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ s in (0 : ℝ)..t, s ^ j.1 * f s)) := by
      have hint_g : IntegrableOn (fun s : ℝ ↦ s ^ j.1 * f s) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht_pos.le]
        exact (integrableOn_pow_mul hT hf_int j.1).mono_set (Set.Icc_subset_Icc le_rfl ht_le)
      have hprim := intervalIntegral.continuousOn_primitive_interval_left hint_g 0
        (by rw [Set.uIcc_of_le ht_pos.le]; exact ⟨le_rfl, ht_pos.le⟩)
      exact hprim.tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (Set.uIcc_of_le ht_pos.le ▸
          mem_of_superset (Ioc_mem_nhdsGT ht_pos) Set.Ioc_subset_Icc_self)))
    have hLHS_tendsto : Filter.Tendsto (fun ε : ℝ ↦ h t - h ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (h t - 0)) := by
      have hpow0 : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (j.1 + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        by simpa [zero_pow (Nat.succ_ne_zero j.1)] using
          ((continuous_pow (j.1 + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hy0 : Filter.Tendsto y (nhdsWithin 0 (Set.Ioi 0)) (nhds (y 0)) :=
        ((hy_cont 0 ⟨le_rfl, hT.le⟩).mono Set.Ioc_subset_Icc_self).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Ioc_mem_nhdsGT hT)))
      exact tendsto_const_nhds.sub (by simpa [h] using hpow0.mul hy0)
    have hRHS_eq_LHS : Filter.Tendsto (fun ε : ℝ ↦ h t - h ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ s in (0 : ℝ)..t, s ^ j.1 * f s)) :=
      hRHS_tendsto.congr' (by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε; exact (h_int_eq ε hε).symm)
    have h_eq : h t = ∫ s in (0 : ℝ)..t, s ^ j.1 * f s := by
      have he := tendsto_nhds_unique hLHS_tendsto hRHS_eq_LHS; linarith
    rw [legsDiagSolution_of_ne_zero N f j ht_pos.ne', ← h_eq]
    dsimp [h]; field_simp [pow_ne_zero (j.1 + 1) ht_pos.ne']
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hy0 : Filter.Tendsto y (nhdsWithin 0 (Set.Ioc 0 T)) (nhds (y 0)) :=
      ((hy_cont 0 ⟨le_rfl, hT.le⟩).mono Set.Ioc_subset_Icc_self).tendsto
    have hdiag0 : Filter.Tendsto (legsDiagSolution N f j)
        (nhdsWithin 0 (Set.Ioc 0 T)) (nhds (legsDiagSolution N f j 0)) :=
      ((legsDiagSolution_continuousOn hT hf_int hf_leb j 0 ⟨le_rfl, hT.le⟩).mono
        Set.Ioc_subset_Icc_self).tendsto
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioc 0 T)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hT.ne]; exact ⟨le_rfl, hT.le⟩
    exact tendsto_nhds_unique hy0 (hdiag0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact (hy_Ioc s hs).symm))
  · exact hy_Ioc t ⟨ht_pos, ht.2⟩

/-- Uniqueness of extended-sense LegS solutions: every solution `c` has forced initial condition
`c₀ = f 0 • legsBasisE1 N` and agrees with `legsSolution N f` on `[0, T]`. -/
theorem eqOn_legsSolution_of_isLegSSolution {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c₀ : EuclideanSpace ℝ (Fin N)}
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : IsLegSSolution N T f c₀ c) :
    c₀ = f 0 • legsBasisE1 N ∧ Set.EqOn c (legsSolution N f) (Set.Icc 0 T) := by
  rw [isLegSSolution_iff] at hc
  rcases hc with ⟨hc_cont, hc_ac, hc_ode, hc_zero⟩
  let LV : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin (legsEigenV N)).toContinuousLinearMap
  let LVInv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin (legsEigenVInv N)).toContinuousLinearMap
  let y : Fin N → ℝ → ℝ := fun j t ↦ LVInv (c t) j
  have hy_cont : ∀ j : Fin N, ContinuousOn (y j) (Set.Icc 0 T) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (LVInv.continuous.comp_continuousOn hc_cont)
  have hy_ac : ∀ j : Fin N, IsAbsolutelyContinuousOnIoc (y j) T :=
    (isAbsolutelyContinuousOnIoc_euclideanSpace_iff (fun t ↦ LVInv (c t)) T).mp
      (isAbsolutelyContinuousOnIoc_comp_continuousLinearMap LVInv hc_ac)
  have hc_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), DifferentiableAt ℝ c t :=
    isAbsolutelyContinuousOnIoc_ae_differentiableAt hT hc_ac
  have hy_deriv : ∀ j : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      HasDerivAt (y j) (-(((j.1 : ℝ) + 1) * t⁻¹ * y j t) + t⁻¹ * f t) t := by
    intro j
    filter_upwards [hc_diff, hc_ode] with t hdiff hode
    have hc_deriv : HasDerivAt c (-(t⁻¹ • Matrix.toEuclideanLin (legsMatrixA N) (c t)) +
        t⁻¹ • (f t • legsVecB N)) t := hode ▸ hdiff.hasDerivAt
    refine (((EuclideanSpace.proj (𝕜 := ℝ) j).comp LVInv).hasFDerivAt.comp_hasDerivAt
      t hc_deriv).congr_deriv ?_
    change LVInv (-(t⁻¹ • Matrix.toEuclideanLin (legsMatrixA N) (c t)) +
        t⁻¹ • (f t • legsVecB N)) j = -(((j.1 : ℝ) + 1) * t⁻¹ * LVInv (c t) j) + t⁻¹ * f t
    rw [map_add, map_neg, map_smul, map_smul, map_smul]
    have hVA : Matrix.toEuclideanLin (legsEigenVInv N)
        (Matrix.toEuclideanLin (legsMatrixA N) (c t)) j =
        ((j.1 : ℝ) + 1) * Matrix.toEuclideanLin (legsEigenVInv N) (c t) j := by
      have hmul : legsEigenVInv N * legsMatrixA N = legsDiagD N * legsEigenVInv N := by
        calc
          legsEigenVInv N * legsMatrixA N
            = legsEigenVInv N * (legsEigenV N * legsDiagD N * legsEigenVInv N) := by
                rw [← legsMatrixA_eq_conj_diag]
          _ = (legsEigenVInv N * legsEigenV N) * (legsDiagD N * legsEigenVInv N) := by
                simp only [Matrix.mul_assoc]
          _ = legsDiagD N * legsEigenVInv N := by
                rw [legsEigenVInv_mul_legsEigenV, Matrix.one_mul]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, legsDiagD_def,
        Matrix.mulVec_diagonal]
    have hVB : Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N) j = 1 :=
      legsEigenVInv_mulVec_vecB N j
    change -(t⁻¹ * Matrix.toEuclideanLin (legsEigenVInv N)
        (Matrix.toEuclideanLin (legsMatrixA N) (c t)) j) +
        t⁻¹ * (f t * Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N) j) =
      -(((j.1 : ℝ) + 1) * t⁻¹ * Matrix.toEuclideanLin (legsEigenVInv N) (c t) j) + t⁻¹ * f t
    rw [hVA, hVB]; ring
  have hy_eq : ∀ j : Fin N, Set.EqOn (y j) (legsDiagSolution N f j) (Set.Icc 0 T) :=
    fun j ↦ eqOn_legsDiagSolution_of_ode hT hf_int hf_leb j (hy_cont j) (hy_ac j) (hy_deriv j)
  have hEq : Set.EqOn c (legsSolution N f) (Set.Icc 0 T) := by
    intro t ht
    have hVInv_eq : LVInv (c t) = WithLp.toLp 2 (fun j ↦ legsDiagSolution N f j t) := by
      ext j; exact hy_eq j ht
    calc
      c t = LV (LVInv (c t)) := by
              change c t = Matrix.toEuclideanLin (legsEigenV N)
                (Matrix.toEuclideanLin (legsEigenVInv N) (c t))
              rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
                legsEigenV_mul_legsEigenVInv, Matrix.toLpLin_one, LinearMap.id_apply]
      _ = legsSolution N f t := by
              change Matrix.toEuclideanLin (legsEigenV N) (LVInv (c t)) = _
              rw [hVInv_eq, ← legsSolution_def]
  exact ⟨by rw [← hc_zero, hEq ⟨le_rfl, hT.le⟩, legsSolution_zero], hEq⟩

/-- Combined existence and uniqueness statement for the LegS ODE when
`c₀ = f 0 • legsBasisE1 N`. -/
theorem exists_unique_isLegSSolution {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c₀ : EuclideanSpace ℝ (Fin N)}
    (hc₀ : c₀ = f 0 • legsBasisE1 N) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin N), IsLegSSolution N T f c₀ c ∧
      ∀ c' : ℝ → EuclideanSpace ℝ (Fin N), IsLegSSolution N T f c₀ c' →
        Set.EqOn c' c (Set.Icc 0 T) := by
  subst hc₀
  exact ⟨legsSolution N f, legsSolution_isLegSSolution hT hf_int hf_leb, fun c' hc' ↦
    (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc').2⟩

/-- Nonexistence of extended-sense LegS solutions when `c₀ ≠ f 0 • legsBasisE1 N`. -/
theorem not_exists_isLegSSolution_of_ne {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c₀ : EuclideanSpace ℝ (Fin N)}
    (hc₀ : c₀ ≠ f 0 • legsBasisE1 N) :
    ¬ ∃ c : ℝ → EuclideanSpace ℝ (Fin N), IsLegSSolution N T f c₀ c := by
  rintro ⟨c, hc⟩
  exact hc₀ (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).1

/-- Necessary and sufficient condition for existence of an extended-sense LegS solution:
`c₀ = f 0 • legsBasisE1 N`. -/
theorem exists_isLegSSolution_iff {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) (c₀ : EuclideanSpace ℝ (Fin N)) :
    (∃ c : ℝ → EuclideanSpace ℝ (Fin N), IsLegSSolution N T f c₀ c) ↔
      c₀ = f 0 • legsBasisE1 N :=
  ⟨fun ⟨_, hc⟩ ↦ (eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).1,
   fun hc₀ ↦ ⟨legsSolution N f, hc₀ ▸ legsSolution_isLegSSolution hT hf_int hf_leb⟩⟩

end WellPosedness

/-! ### 3. Continuous Input Whose LegS Solution Is Not Absolutely Continuous on `[0, T]` -/

section NonAcCounterexample

/-- Continuous input on `[0, 1/2]` given for `0 < t ≤ 1/2` by
$\frac{d}{dt}\left(\frac{t^2}{\log(1/t)} \sin(1/t)\right)$ and `0` otherwise. -/
noncomputable def nonAcCounterexampleInput (t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ 1 / 2 then
    (2 * t / Real.log (1 / t) + t / (Real.log (1 / t)) ^ 2) * Real.sin (1 / t) -
      (1 / Real.log (1 / t)) * Real.cos (1 / t)
  else 0

/-- Definitional equation for `nonAcCounterexampleInput`. -/
theorem nonAcCounterexampleInput_def (t : ℝ) :
    nonAcCounterexampleInput t =
      if 0 < t ∧ t ≤ 1 / 2 then
        (2 * t / Real.log (1 / t) + t / (Real.log (1 / t)) ^ 2) * Real.sin (1 / t) -
          (1 / Real.log (1 / t)) * Real.cos (1 / t)
      else 0 :=
  rfl

/-- Primitive $t \mapsto \frac{t^2}{\log(1/t)} \sin(1/t)$ for `0 < t` (and `0` for `t ≤ 0`). -/
noncomputable def nonAcCounterexamplePrimitive (t : ℝ) : ℝ :=
  if 0 < t then t ^ 2 / Real.log (1 / t) * Real.sin (1 / t) else 0

/-- Definitional equation for `nonAcCounterexamplePrimitive`. -/
theorem nonAcCounterexamplePrimitive_def (t : ℝ) :
    nonAcCounterexamplePrimitive t =
      if 0 < t then t ^ 2 / Real.log (1 / t) * Real.sin (1 / t) else 0 :=
  rfl

/-- On `(0, 1/2)`, `nonAcCounterexamplePrimitive` has derivative `nonAcCounterexampleInput`. -/
theorem hasDerivAt_nonAcCounterexamplePrimitive {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / 2)) :
    HasDerivAt nonAcCounterexamplePrimitive (nonAcCounterexampleInput t) t := by
  have ht_pos : 0 < t := ht.1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (by
    rw [one_div]; exact (one_lt_inv₀ ht_pos).mpr (by linarith [ht.2]))
  have hlog_ne : Real.log (1 / t) ≠ 0 := hlog_pos.ne'
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa only [one_div] using hasDerivAt_inv ht_ne
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-t⁻¹) t := by
    refine ((Real.hasDerivAt_log (one_div_ne_zero ht_ne)).comp t hinv).congr_deriv ?_
    field_simp [ht_ne]
  have hquot : HasDerivAt (fun s : ℝ ↦ s ^ 2 / Real.log (1 / s))
      ((2 * t * Real.log (1 / t) - t ^ 2 * (-t⁻¹)) / (Real.log (1 / t)) ^ 2) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 t).fun_div hlog hlog_ne
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s)) (Real.cos (1 / t) * (-(t ^ 2)⁻¹)) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have heq : (fun s : ℝ ↦ s ^ 2 / Real.log (1 / s) * Real.sin (1 / s)) =ᶠ[𝓝 t]
      nonAcCounterexamplePrimitive := by
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
    have hs' : 0 < s := hs
    rw [nonAcCounterexamplePrimitive_def, ite_eq_left hs']
  refine ((hquot.fun_mul hsin).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [nonAcCounterexampleInput_def, ite_eq_left ⟨ht_pos, ht.2.le⟩]
  field_simp [ht_ne, hlog_ne]
  ring

private theorem nonAc_log_inv_pos {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 2) :
    0 < Real.log (1 / t) :=
  Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ ht_pos).mpr (by linarith))

private theorem nonAcCounterexamplePrimitive_continuousOn :
    ContinuousOn nonAcCounterexamplePrimitive (Set.Icc 0 (1 / 2)) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hprim0 : nonAcCounterexamplePrimitive 0 = 0 := by
      rw [nonAcCounterexamplePrimitive_def, ite_eq_right (lt_irrefl 0)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbd : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 (1 / 2)),
        ‖nonAcCounterexamplePrimitive s - 0‖ ≤ s ^ 2 / Real.log 2 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp [hprim0]
      · have hlog_ge : Real.log 2 ≤ Real.log (1 / s) :=
          Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hs_pos]; linarith [hs.2])
        have hlog_pos := nonAc_log_inv_pos hs_pos hs.2
        rw [nonAcCounterexamplePrimitive_def, ite_eq_left hs_pos, sub_zero, Real.norm_eq_abs,
          abs_mul, abs_div, abs_of_nonneg (sq_nonneg s), abs_of_pos hlog_pos]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (div_nonneg (sq_nonneg s) hlog_pos.le)).trans
          (by rw [mul_one]; exact div_le_div_of_nonneg_left (sq_nonneg s) hlog2 hlog_ge)
    have htend0 : Filter.Tendsto (fun s : ℝ ↦ s ^ 2 / Real.log 2)
        (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      have h0 : (0 : ℝ) ^ 2 / Real.log 2 = 0 := by simp
      simpa [h0] using (((continuous_pow 2).div_const (Real.log 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [ContinuousWithinAt, hprim0, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbd htend0
  · have hlog_pos := nonAc_log_inv_pos ht_pos ht.2
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ 2 / Real.log (1 / s) * Real.sin (1 / s)) t :=
      (((continuous_pow 2).continuousAt.div
        ((Real.continuousAt_log (one_div_ne_zero ht_pos.ne')).comp
          (continuousAt_const.div continuousAt_id ht_pos.ne')) hlog_pos.ne')).mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id ht_pos.ne'))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
      (by rw [nonAcCounterexamplePrimitive_def, ite_eq_left ht_pos])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos)] with s hs
    have hs' : 0 < s := hs
    rw [nonAcCounterexamplePrimitive_def, ite_eq_left hs']

/-- `nonAcCounterexampleInput` is continuous on `[0, 1/2]`. -/
theorem continuousOn_nonAcCounterexampleInput :
    ContinuousOn nonAcCounterexampleInput (Set.Icc 0 (1 / 2)) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hf0 : nonAcCounterexampleInput 0 = 0 := by
      rw [nonAcCounterexampleInput_def, ite_eq_right (fun h ↦ lt_irrefl 0 h.1)]
    have hbd : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 (1 / 2)),
        ‖nonAcCounterexampleInput s - 0‖ ≤
          (2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2) + 1 / Real.log (1 / s) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp [hf0]
      · have hlog_pos := nonAc_log_inv_pos hs_pos hs.2
        rw [nonAcCounterexampleInput_def, ite_eq_left ⟨hs_pos, hs.2⟩, sub_zero, Real.norm_eq_abs]
        have ha_nn : 0 ≤ 2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2 := by positivity
        have hb_nn : 0 ≤ 1 / Real.log (1 / s) := by positivity
        calc
          |(2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2) * Real.sin (1 / s) -
              (1 / Real.log (1 / s)) * Real.cos (1 / s)|
            ≤ (2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2) * |Real.sin (1 / s)| +
                (1 / Real.log (1 / s)) * |Real.cos (1 / s)| := by
                refine (abs_sub _ _).trans_eq ?_
                rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
          _ ≤ (2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2) + 1 / Real.log (1 / s) := by
                have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (1 / s)) ha_nn
                have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (1 / s)) hb_nn
                linarith
    have htend_log : Filter.Tendsto (fun s : ℝ ↦ Real.log (1 / s))
        (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [Function.comp_def, one_div] using
        Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have htend_inv_log : Filter.Tendsto (fun s : ℝ ↦ 1 / Real.log (1 / s))
        (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((Metric.tendsto_nhds.mp ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htend_log)) ε hε)
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨Set.Icc 0 (1 / 2) ∩ Set.Iio δ,
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)), fun s hs ↦ ?_⟩
      rcases hs.1.1.eq_or_lt with rfl | hs_pos
      · simpa using hε
      · exact hδ ⟨hs_pos, hs.2⟩
    have htend_id : Filter.Tendsto (fun s : ℝ ↦ s)
        (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hsum : Filter.Tendsto
        (fun s : ℝ ↦ 2 * s * (1 / Real.log (1 / s)) + s * (1 / Real.log (1 / s)) ^ 2 +
          1 / Real.log (1 / s))
        (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      simpa using (((tendsto_const_nhds.mul htend_id).mul htend_inv_log).add
        (htend_id.mul (htend_inv_log.pow 2))).add htend_inv_log
    rw [ContinuousWithinAt, hf0, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (hsum.congr (fun s ↦ by ring))
  · have hlog_pos := nonAc_log_inv_pos ht_pos ht.2
    have hinv_c : ContinuousAt (fun s : ℝ ↦ 1 / s) t :=
      continuousAt_const.div continuousAt_id ht_pos.ne'
    have hlog_c : ContinuousAt (fun s : ℝ ↦ Real.log (1 / s)) t :=
      (Real.continuousAt_log (one_div_ne_zero ht_pos.ne')).comp hinv_c
    have hcont : ContinuousAt (fun s : ℝ ↦
        (2 * s / Real.log (1 / s) + s / (Real.log (1 / s)) ^ 2) * Real.sin (1 / s) -
          (1 / Real.log (1 / s)) * Real.cos (1 / s)) t :=
      ((((continuousAt_const.mul continuousAt_id).div hlog_c hlog_pos.ne').add
        (continuousAt_id.div (hlog_c.pow 2) (pow_ne_zero 2 hlog_pos.ne'))).mul
        (Real.continuous_sin.continuousAt.comp hinv_c)).sub
        ((continuousAt_const.div hlog_c hlog_pos.ne').mul
          (Real.continuous_cos.continuousAt.comp hinv_c))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_
      (by rw [nonAcCounterexampleInput_def, ite_eq_left ⟨ht_pos, ht.2⟩])
    filter_upwards [inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_pos))
      self_mem_nhdsWithin] with s hs
    rw [nonAcCounterexampleInput_def, ite_eq_left ⟨hs.1, hs.2.2⟩]

/-- `nonAcCounterexampleInput` defines an extended-sense LegS solution on `[0, 1/2]` with
initial value `0`. -/
theorem legsSolution_nonAcCounterexampleInput_isLegSSolution {N : ℕ} [NeZero N] :
    IsLegSSolution N (1 / 2) nonAcCounterexampleInput 0
      (legsSolution N nonAcCounterexampleInput) := by
  have hint : IntegrableOn nonAcCounterexampleInput (Set.Icc 0 (1 / 2)) :=
    continuousOn_nonAcCounterexampleInput.integrableOn_Icc
  have hleb : HasRightLebesguePointAtZero nonAcCounterexampleInput := by
    refine hasRightLebesguePointAtZero_of_continuousWithinAt ?_ ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
    · exact (continuousOn_nonAcCounterexampleInput 0 ⟨le_rfl, by norm_num⟩).mono_left
        (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hs1 hs2
          exact ⟨hs1, hs2⟩)))
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hint
  have h0 : nonAcCounterexampleInput 0 = 0 := by
    rw [nonAcCounterexampleInput_def, ite_eq_right (fun h ↦ lt_irrefl 0 h.1)]
  simpa [h0] using legsSolution_isLegSSolution (N := N) (T := (1 / 2 : ℝ)) (by norm_num) hint hleb

private theorem integral_nonAcCounterexampleInput {t : ℝ} (ht : t ∈ Set.Ioc 0 (1 / 2)) :
    ∫ s in (0 : ℝ)..t, nonAcCounterexampleInput s =
      t ^ 2 / Real.log (1 / t) * Real.sin (1 / t) := by
  have hcont : ContinuousOn nonAcCounterexamplePrimitive (Set.Icc 0 t) :=
    nonAcCounterexamplePrimitive_continuousOn.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt nonAcCounterexamplePrimitive (nonAcCounterexampleInput s) s :=
    fun s hs ↦ hasDerivAt_nonAcCounterexamplePrimitive ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hint : IntervalIntegrable nonAcCounterexampleInput volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1.le]
    exact continuousOn_nonAcCounterexampleInput.mono (Set.Icc_subset_Icc le_rfl ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont hderiv hint
  rw [hftc, nonAcCounterexamplePrimitive_def, nonAcCounterexamplePrimitive_def, ite_eq_left ht.1,
    ite_eq_right (lt_irrefl 0), sub_zero]

private noncomputable def nonAcU (M k : ℕ) : ℝ :=
  ((2 * ((M + k : ℕ) : ℝ) + 2) * Real.pi)⁻¹

private noncomputable def nonAcV (M k : ℕ) : ℝ :=
  ((2 * ((M + k : ℕ) : ℝ) + 1 / 2) * Real.pi)⁻¹

private theorem nonAcU_lt_nonAcV (M k : ℕ) : nonAcU M k < nonAcV M k :=
  inv_strictAnti₀ (by positivity) (by nlinarith [Real.pi_pos])

private theorem nonAcV_succ_lt_nonAcU (M k : ℕ) : nonAcV M (k + 1) < nonAcU M k :=
  inv_strictAnti₀ (by positivity) (by push_cast; nlinarith [Real.pi_pos])

private theorem nonAcV_strictAnti (M : ℕ) : StrictAnti (nonAcV M) :=
  strictAnti_nat_of_succ_lt fun k ↦ lt_trans (nonAcV_succ_lt_nonAcU M k) (nonAcU_lt_nonAcV M k)

private theorem nonAc_variation_step {N : ℕ} [NeZero N] (M k : ℕ) (hM : 1 ≤ M)
    (hv0 : nonAcV M 0 ≤ 1 / 2) :
    (2 * Real.pi * ((M : ℝ) + 1 + k) * Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)))⁻¹ ≤
      dist (legsSolution N nonAcCounterexampleInput (nonAcU M k) ⟨0, NeZero.pos N⟩)
        (legsSolution N nonAcCounterexampleInput (nonAcV M k) ⟨0, NeZero.pos N⟩) := by
  have hv_le : nonAcV M k ≤ 1 / 2 := le_trans ((nonAcV_strictAnti M).antitone (Nat.zero_le k)) hv0
  have hu_pos : 0 < nonAcU M k := by dsimp [nonAcU]; positivity
  have hv_pos : 0 < nonAcV M k := by dsimp [nonAcV]; positivity
  have huk_mem : nonAcU M k ∈ Set.Ioc 0 (1 / 2) :=
    ⟨hu_pos, (nonAcU_lt_nonAcV M k).le.trans hv_le⟩
  have hvk_mem : nonAcV M k ∈ Set.Ioc 0 (1 / 2) := ⟨hv_pos, hv_le⟩
  have hc1_form : ∀ t ∈ Set.Ioc 0 (1 / 2),
      legsSolution N nonAcCounterexampleInput t ⟨0, NeZero.pos N⟩ =
        t / Real.log (1 / t) * Real.sin (1 / t) := fun t ht ↦ by
    rw [legsSolution_apply_zero_coord, legsDiagSolution_of_ne_zero _ _ _ ht.1.ne',
      show (⟨0, NeZero.pos N⟩ : Fin N).1 = 0 from rfl]
    simp only [pow_zero, one_mul, zero_add, pow_one, integral_nonAcCounterexampleInput ht]
    field_simp [ht.1.ne']
  have hcu : legsSolution N nonAcCounterexampleInput (nonAcU M k) ⟨0, NeZero.pos N⟩ = 0 := by
    rw [hc1_form _ huk_mem,
      show 1 / nonAcU M k = ((2 * (M + k) + 2 : ℕ) : ℝ) * Real.pi by
        dsimp [nonAcU]; push_cast; rw [one_div, inv_inv],
      Real.sin_nat_mul_pi, mul_zero]
  have hcv : legsSolution N nonAcCounterexampleInput (nonAcV M k) ⟨0, NeZero.pos N⟩ =
      nonAcV M k / Real.log (1 / nonAcV M k) := by
    rw [hc1_form _ hvk_mem,
      show 1 / nonAcV M k = Real.pi / 2 + ((M + k : ℕ) : ℝ) * (2 * Real.pi) by
        dsimp [nonAcV]; rw [one_div, inv_inv]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have hlog_vk : 0 < Real.log (1 / nonAcV M k) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hv_pos).mpr (by linarith [hvk_mem.2]))
  rw [hcu, hcv, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (div_pos hv_pos hlog_vk)]
  have hM_r : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hinv_le : 1 / nonAcV M k ≤ 2 * Real.pi * ((M : ℝ) + 1 + k) := by
    dsimp [nonAcV]; rw [one_div, inv_inv]; push_cast; nlinarith [Real.pi_pos]
  have hv_ge : (2 * Real.pi * ((M : ℝ) + 1 + k))⁻¹ ≤ nonAcV M k := by
    dsimp [nonAcV]; refine inv_anti₀ (by positivity) ?_; push_cast; nlinarith [Real.pi_pos]
  calc
    (2 * Real.pi * ((M : ℝ) + 1 + k) * Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)))⁻¹
      = (2 * Real.pi * ((M : ℝ) + 1 + k))⁻¹ / Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)) := by
          rw [mul_inv, ← div_eq_mul_inv]
    _ ≤ nonAcV M k / Real.log (1 / nonAcV M k) :=
          div_le_div₀ (by positivity) hv_ge hlog_vk (Real.log_le_log (by positivity) hinv_le)

private theorem nonAc_inv_mul_log_continuousOn {a b : ℝ} (ha : 1 < 2 * Real.pi * a) :
    ContinuousOn (fun t : ℝ ↦ (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹)
      (Set.Icc a b) := by
  intro t ht
  have h2pt_gt1 : 1 < 2 * Real.pi * t := lt_of_lt_of_le ha (by nlinarith [ht.1, Real.pi_pos])
  have hlog_ne : Real.log (2 * Real.pi * t) ≠ 0 := (Real.log_pos h2pt_gt1).ne'
  have h2pt_ne : (2 * Real.pi * t) ≠ 0 := by linarith
  exact (((continuousAt_const.mul continuousAt_id).mul
    ((Real.continuousAt_log h2pt_ne).comp
      (continuousAt_const.mul continuousAt_id))).inv₀
    (mul_ne_zero h2pt_ne hlog_ne)).continuousWithinAt

private theorem nonAc_log_log_integral_step {a : ℝ} (ha : 2 ≤ a) :
    ∫ t in a..(a + 1), (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹ ≤
      (2 * Real.pi * a * Real.log (2 * Real.pi * a))⁻¹ := by
  have h2pa_gt1 : 1 < 2 * Real.pi * a := by nlinarith [Real.pi_gt_three]
  have ha_le : a ≤ a + 1 := by linarith
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹) volume a (a + 1) :=
    ((nonAc_inv_mul_log_continuousOn h2pa_gt1).mono
      (by rw [Set.uIcc_of_le ha_le])).intervalIntegrable
  refine (intervalIntegral.integral_mono_on ha_le hint intervalIntegrable_const
      fun t ht ↦ ?_).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul])
  have h2pt_ge : 2 * Real.pi * a ≤ 2 * Real.pi * t := by nlinarith [ht.1, Real.pi_pos]
  have hlog_a_pos : 0 < Real.log (2 * Real.pi * a) := Real.log_pos h2pa_gt1
  have hlog_ge : Real.log (2 * Real.pi * a) ≤ Real.log (2 * Real.pi * t) :=
    Real.log_le_log (by nlinarith [Real.pi_pos, ha]) h2pt_ge
  exact inv_anti₀ (mul_pos (by nlinarith [Real.pi_pos, ha]) hlog_a_pos)
    (mul_le_mul h2pt_ge hlog_ge hlog_a_pos.le (by nlinarith [Real.pi_pos, ht.1]))

private theorem nonAc_log_log_integral_ge_sum (M K : ℕ) (hM : 1 ≤ M) :
    (2 * Real.pi)⁻¹ *
        (Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1 + K))) -
          Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1)))) ≤
      ∑ k ∈ Finset.range K,
        (2 * Real.pi * ((M : ℝ) + 1 + k) * Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)))⁻¹ := by
  have hM_r : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hcomp_int : ∀ k < K, IntervalIntegrable
      (fun t : ℝ ↦ (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹) volume
      ((M : ℝ) + 1 + (k : ℕ)) ((M : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)) := by
    intro k _
    have ha_le : (M : ℝ) + 1 + (k : ℕ) ≤ (M : ℝ) + 1 + ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha_le]
    exact nonAc_inv_mul_log_continuousOn (by nlinarith [Real.pi_gt_three])
  have hsum_int : ∑ k ∈ Finset.range K,
      ∫ t in ((M : ℝ) + 1 + (k : ℕ))..((M : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)),
        (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹ =
      ∫ t in ((M : ℝ) + 1)..((M : ℝ) + 1 + K),
        (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹ := by
    simpa using intervalIntegral.sum_integral_adjacent_intervals hcomp_int
  have hint_eval : ∫ t in ((M : ℝ) + 1)..((M : ℝ) + 1 + K),
      (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹ =
      (2 * Real.pi)⁻¹ *
        (Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1 + K))) -
          Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1)))) := by
    have hfun : (fun t : ℝ ↦ (2 * Real.pi * t * Real.log (2 * Real.pi * t))⁻¹) =
        fun t ↦ (2 * Real.pi * t)⁻¹ / Real.log (2 * Real.pi * t) := by
      ext t; rw [div_eq_mul_inv, mul_inv]
    rw [hfun, intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ x⁻¹ / Real.log x)
      (by positivity : 2 * Real.pi ≠ 0), smul_eq_mul,
      integral_inv_div_log (by nlinarith [Real.pi_gt_three]) (by nlinarith [Real.pi_gt_three])]
  rw [← hint_eval, ← hsum_int]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
    nonAc_log_log_integral_step (a := (M : ℝ) + 1 + k) (by linarith)

private theorem not_absolutelyContinuousOnInterval_of_nonAc_witness (g : ℝ → ℝ)
    (hg : ∀ (M : ℕ), 1 ≤ M → nonAcV M 0 ≤ 1 / 2 → ∀ k : ℕ,
      (2 * Real.pi * ((M : ℝ) + 1 + k) * Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)))⁻¹ ≤
        dist (g (nonAcU M k)) (g (nonAcV M k))) :
    ¬ AbsolutelyContinuousOnInterval g 0 (1 / 2) := by
  intro hac
  rw [absolutelyContinuousOnInterval_iff] at hac
  obtain ⟨δ, hδ_pos, hδ⟩ := hac 1 one_pos
  have hmin_pos : 0 < min δ (1 / 2) := lt_min hδ_pos (by norm_num)
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (2 * Real.pi * min δ (1 / 2)))
  obtain ⟨M, hM_ge1, hM_gt⟩ : ∃ M : ℕ, 1 ≤ M ∧ 1 / (2 * Real.pi * min δ (1 / 2)) < (M : ℝ) :=
    ⟨max M0 1, le_max_right _ _, lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_left _ _))⟩
  have hv0_lt_min : nonAcV M 0 < min δ (1 / 2) := by
    have hM_mul : 1 < (M : ℝ) * (2 * Real.pi * min δ (1 / 2)) := by
      rwa [one_div, inv_lt_iff_one_lt_mul₀ (by positivity)] at hM_gt
    have h1 : (min δ (1 / 2))⁻¹ < 2 * Real.pi * (M : ℝ) := by
      rw [← one_div, div_lt_iff₀ hmin_pos]; linarith
    have h2 : 2 * Real.pi * (M : ℝ) < (2 * ((M + 0 : ℕ) : ℝ) + 1 / 2) * Real.pi := by
      simp only [Nat.add_zero]; nlinarith [Real.pi_pos]
    exact inv_lt_of_inv_lt₀ hmin_pos (lt_trans h1 h2)
  have htend_ll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (htend_ll.eventually (Filter.eventually_ge_atTop
    (2 * Real.pi + Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1))))))
  obtain ⟨K, hK⟩ := exists_nat_gt (R / (2 * Real.pi) - (M : ℝ) - 1)
  have hK_ge : 2 * Real.pi + Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1))) ≤
      Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1 + (K : ℝ)))) := by
    refine hR _ (le_of_lt ?_)
    have hdiv : R / (2 * Real.pi) < (M : ℝ) + 1 + (K : ℝ) := by linarith
    exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hdiv |>.trans_eq (mul_comm _ _)
  have hv0_le_half : nonAcV M 0 ≤ 1 / 2 := le_trans hv0_lt_min.le (min_le_right _ _)
  have hE_disj : (K, fun k ↦ (nonAcU M k, nonAcV M k)) ∈
      AbsolutelyContinuousOnInterval.disjWithin 0 (1 / 2) := by
    refine ⟨fun k _ ↦ ?_, fun i _ j _ hij ↦ ?_⟩
    · have hvk_le : nonAcV M k ≤ 1 / 2 :=
        le_trans ((nonAcV_strictAnti M).antitone (Nat.zero_le k)) hv0_le_half
      rw [Set.uIcc_of_le (by norm_num)]
      have hu_pos : 0 < nonAcU M k := by dsimp [nonAcU]; positivity
      have hv_pos : 0 < nonAcV M k := by dsimp [nonAcV]; positivity
      exact ⟨⟨hu_pos.le, (nonAcU_lt_nonAcV M k).le.trans hvk_le⟩, ⟨hv_pos.le, hvk_le⟩⟩
    · rw [Function.onFun, Set.uIoc_of_le (nonAcU_lt_nonAcV M i).le,
        Set.uIoc_of_le (nonAcU_lt_nonAcV M j).le, Set.disjoint_iff]
      intro x ⟨hxi, hxj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hxi.1, hxj.2, nonAcV_succ_lt_nonAcU M i, (nonAcV_strictAnti M).antitone hlt]
      · linarith [hxj.1, hxi.2, nonAcV_succ_lt_nonAcU M j, (nonAcV_strictAnti M).antitone hgt]
  have hE_len : ∑ k ∈ Finset.range K, dist (nonAcU M k) (nonAcV M k) < δ := by
    have hsum_eq : ∑ k ∈ Finset.range K, dist (nonAcU M k) (nonAcV M k) =
        ∑ k ∈ Finset.range K, (nonAcV M k - nonAcU M k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr (nonAcU_lt_nonAcV M k))]
    have hsum_le : ∑ k ∈ Finset.range K, (nonAcV M k - nonAcU M k) ≤
        ∑ k ∈ Finset.range K, (nonAcV M k - nonAcV M (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ sub_le_sub_left (nonAcV_succ_lt_nonAcU M k).le _
    have hvK_pos : 0 < nonAcV M K := by dsimp [nonAcV]; positivity
    calc
      ∑ k ∈ Finset.range K, dist (nonAcU M k) (nonAcV M k)
        = ∑ k ∈ Finset.range K, (nonAcV M k - nonAcU M k) := hsum_eq
      _ ≤ nonAcV M 0 - nonAcV M K := (Finset.sum_range_sub' (nonAcV M) K) ▸ hsum_le
      _ < nonAcV M 0 := sub_lt_self _ hvK_pos
      _ < δ := lt_of_lt_of_le hv0_lt_min (min_le_left _ _)
  have hlt1 := hδ (K, fun k ↦ (nonAcU M k, nonAcV M k)) hE_disj hE_len
  have hge1 : 1 ≤ ∑ k ∈ Finset.range K, dist (g (nonAcU M k)) (g (nonAcV M k)) := by
    calc
      (1 : ℝ)
        = (2 * Real.pi)⁻¹ * (2 * Real.pi) := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ (2 * Real.pi)⁻¹ *
            (Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1 + K))) -
              Real.log (Real.log (2 * Real.pi * ((M : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (by linarith [hK_ge]) (by positivity)
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * Real.pi * ((M : ℝ) + 1 + k) * Real.log (2 * Real.pi * ((M : ℝ) + 1 + k)))⁻¹ :=
            nonAc_log_log_integral_ge_sum M K hM_ge1
      _ ≤ ∑ k ∈ Finset.range K, dist (g (nonAcU M k)) (g (nonAcV M k)) :=
            Finset.sum_le_sum fun k _ ↦ hg M hM_ge1 hv0_le_half k
  exact not_lt_of_ge hge1 hlt1

/-- The unique LegS solution `legsSolution N nonAcCounterexampleInput` is not absolutely
continuous on `[0, 1/2]`. -/
theorem not_absolutelyContinuousOnInterval_legsSolution_nonAcCounterexample
    {N : ℕ} [NeZero N] :
    ¬ AbsolutelyContinuousOnInterval (legsSolution N nonAcCounterexampleInput) 0 (1 / 2) := by
  intro hac
  have hlip : LipschitzWith 1
      (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, NeZero.pos N⟩) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [one_mul, dist_eq_norm, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) ⟨0, NeZero.pos N⟩
  exact not_absolutelyContinuousOnInterval_of_nonAc_witness
    (fun t ↦ legsSolution N nonAcCounterexampleInput t ⟨0, NeZero.pos N⟩)
    (fun M hM hv0 k ↦ nonAc_variation_step M k hM hv0)
    (hlip.comp_absolutelyContinuousOnInterval hac)

end NonAcCounterexample

/-! ### 4. Shifted Legendre Projection Representation -/

section LegendreForm

/-- Representation of `legsSolution N f t j` as the scaled $L^2([0, t])$ inner product against the
shifted Legendre polynomial `legsShiftedLegendre j.1` for `t ≠ 0`. -/
theorem legsSolution_apply_eq_shiftedLegendre {N : ℕ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hf : IntervalIntegrable f volume 0 t) (j : Fin N) :
    legsSolution N f t j =
      (Real.sqrt (2 * (j.1 : ℝ) + 1) / t) *
        ∫ s in (0 : ℝ)..t, f s * (legsShiftedLegendre j.1).eval (s / t) := by
  rw [legsSolution_def, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ k : Fin N, legsEigenV N j k * legsDiagSolution N f k t =
      ∑ k : Fin N, ∫ s in (0 : ℝ)..t,
        (legsEigenV N j k * (1 / t ^ (k.1 + 1)) * s ^ k.1) * f s := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [legsDiagSolution_of_ne_zero N f k ht,
      show (fun s : ℝ ↦ (legsEigenV N j k * (1 / t ^ (k.1 + 1)) * s ^ k.1) * f s) =
        fun s ↦ (legsEigenV N j k * (1 / t ^ (k.1 + 1))) * (s ^ k.1 * f s) by ext s; ring,
      intervalIntegral.integral_const_mul]; ring
  change ∑ k : Fin N, legsEigenV N j k * legsDiagSolution N f k t = _
  rw [hsum, ← intervalIntegral.integral_finsetSum]
  · have hfun : (fun s : ℝ ↦
        ∑ k : Fin N, (legsEigenV N j k * (1 / t ^ (k.1 + 1)) * s ^ k.1) * f s) =
        fun s ↦ (Real.sqrt (2 * (j.1 : ℝ) + 1) / t) *
          (f s * (legsShiftedLegendre j.1).eval (s / t)) := by
      ext s; rw [← Finset.sum_mul]
      have hterm : ∑ k : Fin N, legsEigenV N j k * (1 / t ^ (k.1 + 1)) * s ^ k.1 =
          (1 / t) * ∑ k : Fin N, legsEigenV N j k * (s / t) ^ k.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_pow, pow_succ']; field_simp [ht]
      rw [hterm, sum_legsEigenV_pow_eq_shiftedLegendre]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  · intro k _; exact hf.continuousOn_mul (continuous_const.mul (continuous_pow k.1)).continuousOn

/-- Representation of `legsSolution N f t j` in terms of `Polynomial.legendre j.1` at
`2 * s / t - 1` for `t ≠ 0`. -/
theorem legsSolution_apply_eq_legendre {N : ℕ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hf : IntervalIntegrable f volume 0 t) (j : Fin N) :
    legsSolution N f t j =
      (Real.sqrt (2 * (j.1 : ℝ) + 1) / t) *
        ∫ s in (0 : ℝ)..t, f s * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre j.1) := by
  rw [legsSolution_apply_eq_shiftedLegendre ht hf j]; congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
  rw [eval_legsShiftedLegendre, show 2 * (s / t) - 1 = 2 * s / t - 1 by ring]

/-- Any extended-sense LegS solution `c` satisfies the shifted Legendre integral formula for all
`t ∈ (0, T]` and `j : Fin N`. -/
theorem isLegSSolution_apply_eq_shiftedLegendre {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c₀ : EuclideanSpace ℝ (Fin N)}
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : IsLegSSolution N T f c₀ c)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (j : Fin N) :
    c t j =
      (Real.sqrt (2 * (j.1 : ℝ) + 1) / t) *
        ∫ s in (0 : ℝ)..t, f s * (legsShiftedLegendre j.1).eval (s / t) := by
  rw [(eqOn_legsSolution_of_isLegSSolution hT hf_int hf_leb hc).2 ⟨ht.1.le, ht.2⟩]
  have hf_0t : IntervalIntegrable f volume 0 t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf_int).mono_set
      (by rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl ht.2)
  exact legsSolution_apply_eq_shiftedLegendre ht.1.ne' hf_0t j

/-- Any extended-sense LegS solution `c` equals the $L^2([0, t])$ Legendre projection formula
for all `t ∈ (0, T]` and `j : Fin N`. -/
theorem isLegSSolution_apply_eq_legendre {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T))
    (hf_leb : HasRightLebesguePointAtZero f) {c₀ : EuclideanSpace ℝ (Fin N)}
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : IsLegSSolution N T f c₀ c)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (j : Fin N) :
    c t j =
      (Real.sqrt (2 * (j.1 : ℝ) + 1) / t) *
        ∫ s in (0 : ℝ)..t, f s * Polynomial.aeval (2 * s / t - 1) (Polynomial.legendre j.1) := by
  rw [isLegSSolution_apply_eq_shiftedLegendre hT hf_int hf_leb hc ht j]; congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
  rw [eval_legsShiftedLegendre, show 2 * (s / t) - 1 = 2 * s / t - 1 by ring]

end LegendreForm

/-! ### 5. Non-Uniqueness Under a Negative Eigenvalue (`N = 1`, `A = -1`) -/

section NegativeEigenvalue

/-- Extended-sense solution predicate for the scalar ($N = 1$) ODE with negative state matrix
$A = -1$: $c'(t) = t^{-1} c(t) + t^{-1} B f(t)$ for a.e. $t \in (0, T]$ with $c(0) = c_0$. -/
def IsNegOneLegSSolution (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin 1))
    (c : ℝ → EuclideanSpace ℝ (Fin 1)) : Prop :=
  ContinuousOn c (Set.Icc 0 T) ∧
    IsAbsolutelyContinuousOnIoc c T ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
      deriv c t = t⁻¹ • c t + t⁻¹ • (f t • legsVecB 1)) ∧
    c 0 = c₀

/-- Definitional equation for `IsNegOneLegSSolution`. -/
theorem isNegOneLegSSolution_def (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin 1))
    (c : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsNegOneLegSSolution T f c₀ c ↔
      ContinuousOn c (Set.Icc 0 T) ∧
        IsAbsolutelyContinuousOnIoc c T ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
          deriv c t = t⁻¹ • c t + t⁻¹ • (f t • legsVecB 1)) ∧
        c 0 = c₀ :=
  Iff.rfl

/-- Unfolding characterization of `IsNegOneLegSSolution`. -/
@[simp, grind =]
theorem isNegOneLegSSolution_iff (T : ℝ) (f : ℝ → ℝ) (c₀ : EuclideanSpace ℝ (Fin 1))
    (c : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsNegOneLegSSolution T f c₀ c ↔
      ContinuousOn c (Set.Icc 0 T) ∧
        IsAbsolutelyContinuousOnIoc c T ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
          deriv c t = t⁻¹ • c t + t⁻¹ • (f t • legsVecB 1)) ∧
        c 0 = c₀ :=
  Iff.rfl

/-- One-parameter family of solutions $c_C(t) = t \int_0^t s^{-2} f(s)\,ds + C t$ for the
$N = 1$, $A = -1$ negative-eigenvalue model with zero initial value, demonstrating
non-uniqueness whenever $T > 0$. -/
theorem negOneLegS_family_isSolution {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s : ℝ ↦ s⁻¹ ^ 2 * f s) (Set.Icc 0 T)) (C : ℝ) :
    IsNegOneLegSSolution T f 0
      (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        t * (∫ s in (0 : ℝ)..t, s⁻¹ ^ 2 * f s) + C * t) := by
  rw [isNegOneLegSSolution_iff]
  let g : ℝ → ℝ := fun s ↦ s⁻¹ ^ 2 * f s
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let y : ℝ → ℝ := fun t ↦ t * G t + C * t
  let e : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap
  have hg_uIcc : IntegrableOn g (Set.uIcc 0 T) := by rw [Set.uIcc_of_le hT.le]; exact hf
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := by
    simpa only [Set.uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
      hg_uIcc
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    (continuousOn_id.mul hG_cont).add (continuousOn_const.mul continuousOn_id)
  have hy_ac : IsAbsolutelyContinuousOnIoc y T := by
    intro ε hε
    have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) ε T :=
      contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    have hG_ac : AbsolutelyContinuousOnInterval G ε T :=
      (hg_uIcc.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
        (c := 0) (by simp [hT.le])).mono (by
          rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc hε.1.le le_rfl)
    exact (hid_ac.fun_mul hG_ac).fun_add (hid_ac.const_mul C)
  have hae_prim := IntervalIntegrable.ae_hasDerivAt_integral
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf)
  have hae_neT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have hc_ode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      deriv (fun t : ℝ ↦ e (fun _ ↦ y t)) t =
        t⁻¹ • e (fun _ ↦ y t) + t⁻¹ • (f t • legsVecB 1) := by
    rw [← restrict_Ioo_eq_restrict_Ioc, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_prim, hae_neT] with t hprim _ ht
    have ht_pos : 0 < t := ht.1
    have ht_mem : t ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT.le]; exact ⟨ht_pos.le, ht.2.le⟩
    have hG_deriv : HasDerivAt G (g t) t :=
      hprim ht_mem 0 (by rw [Set.uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    have hy_deriv : HasDerivAt y (1 * G t + t * g t + C * 1) t :=
      ((hasDerivAt_id t).fun_mul hG_deriv).fun_add ((hasDerivAt_id t).const_mul C)
    have hcomp := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr fun _ : Fin 1 ↦ hy_deriv)
    change deriv (e ∘ fun s _ ↦ y s) t = _; rw [hcomp.deriv]
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    change 1 * G t + t * g t + C * 1 = t⁻¹ * y t + t⁻¹ * (f t * legsVecB 1 0)
    rw [legsVecB_apply]; norm_num [y, g]; field_simp [ht_pos.ne']; ring
  refine ⟨e.continuous.comp_continuousOn (continuousOn_pi.mpr fun _ ↦ hy_cont),
    (isAbsolutelyContinuousOnIoc_euclideanSpace_iff _ T).mpr fun _ ↦ hy_ac, hc_ode,
    by ext i; simp⟩

/-- Distinct parameters `C₁ ≠ C₂` produce solutions differing at `t = T > 0`. -/
theorem negOneLegS_family_ne_of_ne {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) {C₁ C₂ : ℝ}
    (hC : C₁ ≠ C₂) :
    (WithLp.toLp 2 fun _ : Fin 1 ↦ T * (∫ s in (0 : ℝ)..T, s⁻¹ ^ 2 * f s) + C₁ * T) ≠
      (WithLp.toLp 2 fun _ : Fin 1 ↦ T * (∫ s in (0 : ℝ)..T, s⁻¹ ^ 2 * f s) + C₂ * T) := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  change T * (∫ s in (0 : ℝ)..T, s⁻¹ ^ 2 * f s) + C₁ * T =
    T * (∫ s in (0 : ℝ)..T, s⁻¹ ^ 2 * f s) + C₂ * T at h0
  rcases mul_eq_zero.mp (by linarith : (C₁ - C₂) * T = 0) with hsub | hT0
  · exact hC (sub_eq_zero.mp hsub)
  · exact hT.ne' hT0

/-- Explicit non-uniqueness witness for `IsNegOneLegSSolution` whenever `T > 0` and
`IntegrableOn (fun s ↦ s⁻¹ ^ 2 * f s) (Set.Icc 0 T)`. -/
theorem negOneLegS_not_unique {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s : ℝ ↦ s⁻¹ ^ 2 * f s) (Set.Icc 0 T)) :
    ∃ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 1),
      IsNegOneLegSSolution T f 0 c₁ ∧ IsNegOneLegSSolution T f 0 c₂ ∧ c₁ T ≠ c₂ T :=
  ⟨_, _, negOneLegS_family_isSolution hT hf 0, negOneLegS_family_isSolution hT hf 1,
    negOneLegS_family_ne_of_ne hT f zero_ne_one⟩

end NegativeEigenvalue

/-! ### 6. Right Differentiability at `t = 0` -/

section RightDerivAtZero

private theorem hasDerivWithinAt_legsDiagSolution_zero {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T)) {f'0 : ℝ}
    (hf_deriv : HasDerivWithinAt f f'0 (Set.Ici 0) 0) (j : Fin N) :
    HasDerivWithinAt (legsDiagSolution N f j) (f'0 / ((j.1 : ℝ) + 2)) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIci_sdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hIci_sdiff]
  have hslope_f : Filter.Tendsto (slope f 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds f'0) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hIci_sdiff] at hf_deriv; exact hf_deriv
  rw [Metric.tendsto_nhds] at hslope_f ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hslope_f ε hε)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Set.Ioo 0 (min δ T), Ioo_mem_nhdsGT (lt_min hδ_pos hT), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_lt_δ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have hint1 := intervalIntegrable_pow_mul_zero hT hf_int j.1
    ⟨ht_pos.le, (lt_of_lt_of_le ht.2 (min_le_right _ _)).le⟩
  have hint_const : IntervalIntegrable (fun s : ℝ ↦ s ^ j.1 * f 0) volume 0 t :=
    ((continuous_pow j.1).mul continuous_const).intervalIntegrable 0 t
  have hint_lin : IntervalIntegrable (fun s : ℝ ↦ s ^ j.1 * (f'0 * s)) volume 0 t :=
    ((continuous_pow j.1).mul (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  have hconst_0 : (1 / ((j.1 : ℝ) + 1)) * f 0 =
      (1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * f 0 := by
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero j.1),
      sub_zero]
    field_simp [pow_ne_zero (j.1 + 1) ht_pos.ne', (by positivity : ((j.1 : ℝ) + 1) ≠ 0)]
  have hconst_1 : f'0 / ((j.1 : ℝ) + 2) =
      t⁻¹ * ((1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * (f'0 * s)) := by
    have hfun : (fun s : ℝ ↦ s ^ j.1 * (f'0 * s)) = fun s ↦ f'0 * s ^ (j.1 + 1) := by
      ext s; rw [pow_succ']; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero (j.1 + 1)), sub_zero, pow_succ']
    push_cast
    field_simp [ht_pos.ne', pow_ne_zero (j.1 + 1) ht_pos.ne', (by positivity : ((j.1 : ℝ) + 2) ≠ 0)]
    ring
  have hsub1 : (∫ s in (0 : ℝ)..t, s ^ j.1 * f s) - ∫ s in (0 : ℝ)..t, s ^ j.1 * f 0 =
      ∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0) := by
    rw [← intervalIntegral.integral_sub hint1 hint_const]
    congr 1; ext s; ring
  have hsub2 : (∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0)) -
        ∫ s in (0 : ℝ)..t, s ^ j.1 * (f'0 * s) =
      ∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0 - f'0 * s) := by
    rw [← intervalIntegral.integral_sub ((hint1.sub hint_const).congr (fun s _ ↦ by ring)) hint_lin]
    congr 1; ext s; ring
  have hslope_eq : slope (legsDiagSolution N f j) 0 t - f'0 / ((j.1 : ℝ) + 2) =
      (1 / t ^ (j.1 + 2)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0 - f'0 * s) := by
    rw [slope_def_field, sub_zero, legsDiagSolution_of_ne_zero N f j ht_pos.ne',
      legsDiagSolution_zero, hconst_0, hconst_1]
    have ht_pow : t⁻¹ * (1 / t ^ (j.1 + 1)) = 1 / t ^ (j.1 + 2) := by
      rw [pow_add, pow_add, pow_one, pow_two]; field_simp [ht_pos.ne']
    calc
      ((1 / t ^ (j.1 + 1)) * (∫ s in (0 : ℝ)..t, s ^ j.1 * f s) -
          (1 / t ^ (j.1 + 1)) * (∫ s in (0 : ℝ)..t, s ^ j.1 * f 0)) / t -
          t⁻¹ * ((1 / t ^ (j.1 + 1)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * (f'0 * s))
        = (t⁻¹ * (1 / t ^ (j.1 + 1))) * (((∫ s in (0 : ℝ)..t, s ^ j.1 * f s) -
            ∫ s in (0 : ℝ)..t, s ^ j.1 * f 0) - ∫ s in (0 : ℝ)..t, s ^ j.1 * (f'0 * s)) := by
              ring
      _ = (1 / t ^ (j.1 + 2)) * ∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0 - f'0 * s) := by
            rw [hsub1, hsub2, ht_pow]
  have hpt_bd : ∀ s ∈ Set.Icc 0 t,
      |s ^ j.1 * (f s - f 0 - f'0 * s)| ≤ ε * s ^ (j.1 + 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp
    · have hs_slope := hδ ⟨hs_pos, lt_of_le_of_lt hs.2 ht_lt_δ⟩
      dsimp only [Set.mem_ofPred_eq] at hs_slope
      rw [slope_def_field, sub_zero, Real.dist_eq] at hs_slope
      have hdiv : |f s - f 0 - f'0 * s| / s < ε := by
        have heq : |(f s - f 0 - f'0 * s) / s| = |f s - f 0 - f'0 * s| / s := by
          rw [abs_div, abs_of_pos hs_pos]
        rw [← heq, ← (show (f s - f 0) / s - f'0 = (f s - f 0 - f'0 * s) / s by
          field_simp [hs_pos.ne'])]
        exact hs_slope
      have hsub_le : |f s - f 0 - f'0 * s| ≤ ε * s := ((div_lt_iff₀ hs_pos).mp hdiv).le
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs.1 j.1), pow_succ]
      nlinarith [pow_nonneg hs.1 j.1]
  have hint_err : IntervalIntegrable (fun s : ℝ ↦ |s ^ j.1 * (f s - f 0 - f'0 * s)|) volume 0 t :=
    (((hint1.sub hint_const).sub hint_lin).congr (fun s _ ↦ by ring)).abs
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ ε * s ^ (j.1 + 1)) volume 0 t :=
    (continuous_const.mul (continuous_pow (j.1 + 1))).intervalIntegrable 0 t
  have hmono := intervalIntegral.integral_mono_on ht_pos.le hint_err hint_rhs hpt_bd
  have hpow_int : ∫ s in (0 : ℝ)..t, ε * s ^ (j.1 + 1) =
      ε * (t ^ (j.1 + 2) / ((j.1 : ℝ) + 2)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero (j.1 + 1)), sub_zero]; push_cast; ring
  have hpow2_pos : 0 < t ^ (j.1 + 2) := pow_pos ht_pos _
  rw [Real.dist_eq, hslope_eq, abs_mul, abs_of_pos (one_div_pos.mpr hpow2_pos)]
  calc
    (1 / t ^ (j.1 + 2)) * |∫ s in (0 : ℝ)..t, s ^ j.1 * (f s - f 0 - f'0 * s)|
      ≤ (1 / t ^ (j.1 + 2)) * ∫ s in (0 : ℝ)..t, |s ^ j.1 * (f s - f 0 - f'0 * s)| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht_pos.le)
            (one_div_nonneg.mpr hpow2_pos.le)
    _ ≤ (1 / t ^ (j.1 + 2)) * ∫ s in (0 : ℝ)..t, ε * s ^ (j.1 + 1) :=
          mul_le_mul_of_nonneg_left hmono (one_div_nonneg.mpr hpow2_pos.le)
    _ = ε / ((j.1 : ℝ) + 2) := by rw [hpow_int]; field_simp [hpow2_pos.ne']
    _ < ε := div_lt_self hε (by linarith)

/-- Right differentiability at `t = 0` for any extended-sense LegS solution `c` when `f` is
right-differentiable at `0`: $c'(0^+) = (A + I)^{-1} B f'(0^+)$. -/
theorem hasDerivWithinAt_legsSolution_zero {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T)) {f'0 : ℝ}
    (hf_deriv : HasDerivWithinAt f f'0 (Set.Ici 0) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin N)}
    (hc : IsLegSSolution N T f (f 0 • legsBasisE1 N) c) :
    HasDerivWithinAt c (Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (f'0 • legsVecB N))
      (Set.Ici 0) 0 := by
  have hleb : HasRightLebesguePointAtZero f :=
    hasRightLebesguePointAtZero_of_continuousWithinAt hf_deriv.continuousWithinAt
      ⟨T, hT, (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf_int⟩
  have heq_on : Set.EqOn c (legsSolution N f) (Set.Icc 0 T) :=
    (eqOn_legsSolution_of_isLegSSolution hT hf_int hleb hc).2
  let LV : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin (legsEigenV N)).toContinuousLinearMap
  let e : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap
  have hpi : HasDerivWithinAt (fun t j ↦ legsDiagSolution N f j t)
      (fun j : Fin N ↦ f'0 / ((j.1 : ℝ) + 2)) (Set.Ici 0) 0 :=
    hasDerivWithinAt_pi.mpr fun j ↦ hasDerivWithinAt_legsDiagSolution_zero hT hf_int hf_deriv j
  have hcomp : HasDerivWithinAt (legsSolution N f)
      ((LV.comp e) (fun j : Fin N ↦ f'0 / ((j.1 : ℝ) + 2))) (Set.Ici 0) 0 :=
    (LV.comp e).hasFDerivAt.comp_hasDerivWithinAt 0 hpi
  have hderiv_vec : (LV.comp e) (fun j : Fin N ↦ f'0 / ((j.1 : ℝ) + 2)) =
      Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (f'0 • legsVecB N) := by
    have hc1 : ∀ k : Fin N, 1 + (1 : ℝ) * ((k.1 : ℝ) + 1) ≠ 0 := fun k ↦ by positivity
    have hinv := one_add_smul_legsMatrixA_inv_eq_legsSpectralMap hc1
    rw [one_smul, add_comm] at hinv
    have hR : Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (f'0 • legsVecB N) =
        Matrix.toEuclideanLin (legsEigenV N)
          (Matrix.toEuclideanLin (Matrix.diagonal (fun k : Fin N ↦
            (1 + (1 : ℝ) * ((k.1 : ℝ) + 1))⁻¹) * legsEigenVInv N) (f'0 • legsVecB N)) := by
      rw [hinv, legsSpectralMap_def, Matrix.mul_assoc, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply]
    change Matrix.toEuclideanLin (legsEigenV N) (WithLp.toLp 2 fun j : Fin N ↦
      f'0 / ((j.1 : ℝ) + 2)) = _
    rw [hR]; congr 1
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_smul, map_smul]; ext k
    change f'0 / ((k.1 : ℝ) + 2) = f'0 * (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin N ↦
      (1 + (1 : ℝ) * ((j.1 : ℝ) + 1))⁻¹) (Matrix.toEuclideanLin (legsEigenVInv N) (legsVecB N))) k
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal, legsEigenVInv_mulVec_vecB]
    ring
  refine (hderiv_vec ▸ hcomp).congr_of_eventuallyEq ?_ (heq_on ⟨le_rfl, hT.le⟩)
  have hIcc_mem : Set.Icc (0 : ℝ) T ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
  filter_upwards [hIcc_mem] with t ht; exact heq_on ht

/-- Componentwise right derivative at `t = 0`: `(c'(0⁺))_0 = f'(0⁺)/2`,
`(c'(0⁺))_1 = f'(0⁺)/(2√3)`, and `0` for `i ≥ 2`. -/
theorem hasDerivWithinAt_legsSolution_zero_apply {N : ℕ} [NeZero N] {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc 0 T)) {f'0 : ℝ}
    (hf_deriv : HasDerivWithinAt f f'0 (Set.Ici 0) 0)
    {c : ℝ → EuclideanSpace ℝ (Fin N)}
    (hc : IsLegSSolution N T f (f 0 • legsBasisE1 N) c) (i : Fin N) :
    HasDerivWithinAt (fun t ↦ c t i)
      (f'0 * (if i.1 = 0 then 1 / 2 else if i.1 = 1 then 1 / (2 * Real.sqrt 3) else 0))
      (Set.Ici 0) 0 := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
    (hasDerivWithinAt_legsSolution_zero hT hf_int hf_deriv hc)
  refine hd.congr_deriv ?_
  change Matrix.toEuclideanLin (legsMatrixA N + 1)⁻¹ (f'0 • legsVecB N) i = _
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, legsMatrixA_add_one_inv_mulVec_vecB_apply]

end RightDerivAtZero

end Papers.arxiv_2412_08595
