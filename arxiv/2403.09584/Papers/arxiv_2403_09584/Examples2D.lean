module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2403_09584.AnalyticAtInfinity
import Papers.arxiv_2403_09584.FourierSlices2D
import Papers.arxiv_2403_09584.InvSqrtAnalyticity
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Two-Dimensional Point-Charge and Newtonian Potential Examples

Formalization of Lemma `example` (`\label{example}`) and Remark `uniformbounds`
(`\label{uniformbounds}`) from Tristram de Piro, *Functions Analytic at Infinity and Normality*
(`arXiv:2403.09584v1`), proved under standard Lean axioms, together with 1D inverse-square-root
derivative formulas up to order $4$ shared with the 3D potential modules.

## Main declarations

* `Papers.«arxiv-2403.09584».invSqrtQuad1D`: 1D slice kernel $((t - t_0)^2 + A)^{-1/2}$.
* `Papers.«arxiv-2403.09584».isNormal2D_inv_sqrt_norm_sq_add`,
  `Papers.«arxiv-2403.09584».pointPotential2D_isNormal2D`,
  `Papers.«arxiv-2403.09584».sliceZ3_pointPotential3D_origin_isNormal2D`: Lemma `example`, part 1
  and global ($W = \emptyset$) 2D normality witness.
* `Papers.«arxiv-2403.09584».pointPotential2D_thirdDeriv_zero_bound`,
  `Papers.«arxiv-2403.09584».not_thirdDeriv_ncard_le_two_pointPotential2D`: Remark 0.9
  sharp bound and counterexample.
* `Papers.«arxiv-2403.09584».newtonianPotential2D_isQuasiNormal2D_closedBall`,
  `Papers.«arxiv-2403.09584».newtonianPotential2D_isQuasiNormal2D`: Lemma 0.8, part 2.
* `Papers.«arxiv-2403.09584».newtonianPotential2D_isQuasiSplitNormal2D`: Lemma 0.8, part 3.

## Source correspondence

* Lemma 0.8 (point charge): `isNormal2D_inv_sqrt_norm_sq_add`,
  `pointPotential2D_isNormal2D`, `sliceZ3_pointPotential3D_origin_isNormal2D`.
* Remarks 0.9 (sharp bound and counterexample):
  `pointPotential2D_thirdDeriv_zero_bound`, `not_thirdDeriv_ncard_le_two_pointPotential2D`.
* Lemma 0.8 (2D Newtonian potential):
  `newtonianPotential2D_isQuasiNormal2D_closedBall`, `newtonianPotential2D_isQuasiNormal2D`,
  `newtonianPotential2D_isQuasiSplitNormal2D`.

## Formalization notes

1. Remarks 0.9 (`main.tex:445`) divides out $(x - a)$ when solving
   $\partial_x^3 f = 0$ and states at most $2$ zeros; the sharp bound is $3$
   (`pointPotential2D_thirdDeriv_zero_bound`, `not_thirdDeriv_ncard_le_two_pointPotential2D`).
2. Lemma 0.8 (`main.tex:257–261`) requires $\mathrm{tsupport}\,\rho \subseteq
   B(0, 1)$ when $W = \mathrm{tsupport}\,\rho$ (`newtonianPotential2D_isQuasiNormal2D`; see
   `Papers/arxiv-2403.09584/PotentialCounterexamples.lean` and `README.md#formalization-notes`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Generalized Point-Charge Calculus and 1D Slice Zero Bounds (Orders `0`–`4`) -/

private lemma contDiffOn_inv_sqrt_norm_sq_add {c : Euclid2} {d : ℝ} {U : Set Euclid2}
    (hU : ∀ q ∈ U, 0 < ‖q - c‖ ^ 2 + d ^ 2) :
    ContDiffOn ℝ ∞ (fun q : Euclid2 ↦ (‖q - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) U := by
  have hg : ContDiffOn ℝ ∞ (fun q : Euclid2 ↦ ‖q - c‖ ^ 2 + d ^ 2) U :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).contDiffOn
  refine fun q hq ↦ ContDiffAt.comp_contDiffWithinAt
    (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) q
    ((Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) (hU q hq).ne').of_le le_top)
    (hg q hq)

private lemma hasFDerivAt_inv_sqrt_norm_sq_add {c : Euclid2} {d : ℝ} {p : Euclid2}
    (hp : 0 < ‖p - c‖ ^ 2 + d ^ 2) :
    HasFDerivAt (fun q : Euclid2 ↦ (‖q - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(‖p - c‖ ^ 2 + d ^ 2) ^ (-(3 / 2 : ℝ)) • innerSL ℝ (p - c)) p := by
  have hsq : HasFDerivAt (fun q : Euclid2 ↦ ‖q - c‖ ^ 2 + d ^ 2) (2 • innerSL ℝ (p - c)) p := by
    simpa using ((hasFDerivAt_id p).sub_const c).norm_sq.add_const (d ^ 2)
  rw [show (-(‖p - c‖ ^ 2 + d ^ 2) ^ (-(3 / 2 : ℝ))) • innerSL ℝ (p - c) =
      (-(1 / 2 : ℝ) * (‖p - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ) - 1)) • (2 • innerSL ℝ (p - c)) by
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, two_smul, smul_add, ← add_smul]
    congr 1; ring]
  exact (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hp.ne')).comp_hasFDerivAt p hsq

private lemma fderiv_inv_sqrt_norm_sq_add_apply_norm_le {c : Euclid2} {d : ℝ} {p v : Euclid2}
    (hp : 0 < ‖p - c‖ ^ 2 + d ^ 2) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fun q : Euclid2 ↦ (‖q - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) p v| ≤
      (‖p - c‖ ^ 2 + d ^ 2)⁻¹ := by
  rw [(hasFDerivAt_inv_sqrt_norm_sq_add hp).fderiv]
  change |-(‖p - c‖ ^ 2 + d ^ 2) ^ (-(3 / 2 : ℝ)) * inner ℝ (p - c) v| ≤ _
  rw [abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  have hinner : |inner ℝ (p - c) v| ≤ ‖p - c‖ :=
    (abs_real_inner_le_norm (p - c) v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hnorm_rpow : ‖p - c‖ ≤ (‖p - c‖ ^ 2 + d ^ 2) ^ (1 / 2 : ℝ) := by
    calc ‖p - c‖ = (‖p - c‖ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ (‖p - c‖ ^ 2 + d ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg d)) (by norm_num)
  calc (‖p - c‖ ^ 2 + d ^ 2) ^ (-(3 / 2 : ℝ)) * |inner ℝ (p - c) v|
      ≤ (‖p - c‖ ^ 2 + d ^ 2) ^ (-(3 / 2 : ℝ)) * (‖p - c‖ ^ 2 + d ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr; exact hinner.trans hnorm_rpow
    _ = (‖p - c‖ ^ 2 + d ^ 2)⁻¹ := by
          rw [← Real.rpow_add hp, show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- One-dimensional inverse-square-root slice kernel $t \mapsto ((t - t_0)^2 + A)^{-1/2}$. -/
@[expose] noncomputable def invSqrtQuad1D (t₀ A t : ℝ) : ℝ :=
  ((t - t₀) ^ 2 + A) ^ (-(1 / 2 : ℝ))

/-- Defining formula for `invSqrtQuad1D`. -/
theorem invSqrtQuad1D_def (t₀ A t : ℝ) :
    invSqrtQuad1D t₀ A t = ((t - t₀) ^ 2 + A) ^ (-(1 / 2 : ℝ)) := rfl

/-- Squared shifted Euclidean norm expansion in $\mathbb{R}^2$. -/
lemma norm_vec2_sub_sq (x y : ℝ) (c : Euclid2) (d : ℝ) :
    ‖vec2 x y - c‖ ^ 2 + d ^ 2 = (x - c 0) ^ 2 + (y - c 1) ^ 2 + d ^ 2 := by
  have hsub : vec2 x y - c = vec2 (x - c 0) (y - c 1) := by ext i; fin_cases i <;> simp
  rw [hsub, norm_vec2_sq]

/-- Derivative of $x \mapsto ((x - t_0)^2 + A)^r$ when $(t - t_0)^2 + A > 0$. -/
lemma hasDerivAt_quad_rpow {t₀ A t : ℝ} (ht : 0 < (t - t₀) ^ 2 + A) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((x - t₀) ^ 2 + A) ^ r)
      (2 * r * (t - t₀) * ((t - t₀) ^ 2 + A) ^ (r - 1)) t := by
  have hq : HasDerivAt (fun x : ℝ ↦ (x - t₀) ^ 2 + A) (2 * (t - t₀)) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).fun_pow 2).add_const A
  rw [show 2 * r * (t - t₀) * ((t - t₀) ^ 2 + A) ^ (r - 1) =
      r * ((t - t₀) ^ 2 + A) ^ (r - 1) * (2 * (t - t₀)) by ring]
  exact (Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')).comp t hq

/-- Split $u^r = u \cdot u^{r - 1}$ for $u > 0$. -/
lemma rpow_split_one_add {u : ℝ} (hu : 0 < u) (r : ℝ) : u ^ r = u * u ^ (r - 1) := by
  conv_lhs => rw [show r = 1 + (r - 1) by ring]
  rw [Real.rpow_add hu, Real.rpow_one]

/-- Explicit formulas for the first four derivatives of `invSqrtQuad1D t₀ A`. -/
lemma iteratedDeriv_invSqrtQuad1D {t₀ A t : ℝ} (ht : 0 < (t - t₀) ^ 2 + A) :
    iteratedDeriv 1 (invSqrtQuad1D t₀ A) t =
      -(t - t₀) * ((t - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ)) ∧
    iteratedDeriv 2 (invSqrtQuad1D t₀ A) t =
      (2 * (t - t₀) ^ 2 - A) * ((t - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ)) ∧
    iteratedDeriv 3 (invSqrtQuad1D t₀ A) t =
      3 * (t - t₀) * (3 * A - 2 * (t - t₀) ^ 2) * ((t - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ)) ∧
    iteratedDeriv 4 (invSqrtQuad1D t₀ A) t =
      3 * (8 * (t - t₀) ^ 4 - 24 * A * (t - t₀) ^ 2 + 3 * A ^ 2) *
        ((t - t₀) ^ 2 + A) ^ (-(9 / 2 : ℝ)) := by
  have hU : IsOpen {y : ℝ | 0 < (y - t₀) ^ 2 + A} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).pow 2).add continuous_const)
  have hd1 : ∀ x ∈ {y : ℝ | 0 < (y - t₀) ^ 2 + A},
      deriv (invSqrtQuad1D t₀ A) x = -(x - t₀) * ((x - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ)) :=
    fun x hx ↦ by
      have h := hasDerivAt_quad_rpow hx (-(1 / 2 : ℝ))
      rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num] at h
      rw [show invSqrtQuad1D t₀ A = fun y ↦ ((y - t₀) ^ 2 + A) ^ (-(1 / 2 : ℝ)) from rfl, h.deriv]
      ring
  have hd2 : ∀ x ∈ {y : ℝ | 0 < (y - t₀) ^ 2 + A},
      iteratedDeriv 2 (invSqrtQuad1D t₀ A) x =
        (2 * (x - t₀) ^ 2 - A) * ((x - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ)) := fun x hx ↦ by
    have hmul : HasDerivAt (fun y : ℝ ↦ -(y - t₀) * ((y - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ)))
        (-1 * ((x - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ)) +
          -(x - t₀) * (2 * -(3 / 2 : ℝ) * (x - t₀) * ((x - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ) - 1)))
        x :=
      (((hasDerivAt_id x).sub_const t₀).neg).mul (hasDerivAt_quad_rpow hx (-(3 / 2 : ℝ)))
    have hev : deriv (invSqrtQuad1D t₀ A) =ᶠ[𝓝 x]
        fun y ↦ -(y - t₀) * ((y - t₀) ^ 2 + A) ^ (-(3 / 2 : ℝ)) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) hd1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hmul.deriv,
      rpow_split_one_add hx (-(3 / 2 : ℝ)), show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hd3 : ∀ x ∈ {y : ℝ | 0 < (y - t₀) ^ 2 + A},
      iteratedDeriv 3 (invSqrtQuad1D t₀ A) x =
        3 * (x - t₀) * (3 * A - 2 * (x - t₀) ^ 2) * ((x - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ)) :=
    fun x hx ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (y - t₀) ^ 2 - A) (4 * (x - t₀)) x := by
        have hu := (hasDerivAt_id' x).sub_const t₀
        convert ((hu.fun_pow 2).const_mul 2).sub_const A using 1
        dsimp; ring
      have hmul : HasDerivAt
          (fun y : ℝ ↦ (2 * (y - t₀) ^ 2 - A) * ((y - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ)))
          (4 * (x - t₀) * ((x - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ)) +
            (2 * (x - t₀) ^ 2 - A) *
              (2 * -(5 / 2 : ℝ) * (x - t₀) * ((x - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ) - 1))) x :=
        h1.mul (hasDerivAt_quad_rpow hx (-(5 / 2 : ℝ)))
      have hev : iteratedDeriv 2 (invSqrtQuad1D t₀ A) =ᶠ[𝓝 x]
          fun y ↦ (2 * (y - t₀) ^ 2 - A) * ((y - t₀) ^ 2 + A) ^ (-(5 / 2 : ℝ)) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) hd2
      rw [iteratedDeriv_succ, hev.deriv_eq, hmul.deriv, rpow_split_one_add hx (-(5 / 2 : ℝ)),
        show (-(5 / 2 : ℝ)) - 1 = -(7 / 2 : ℝ) by norm_num]
      ring
  refine ⟨?_, hd2 t ht, hd3 t ht, ?_⟩
  · rw [iteratedDeriv_one]; exact hd1 t ht
  · have hp : HasDerivAt (fun y : ℝ ↦ 3 * (y - t₀) * (3 * A - 2 * (y - t₀) ^ 2))
        (9 * A - 18 * (t - t₀) ^ 2) t := by
      have hu := (hasDerivAt_id t).sub_const t₀
      have hleft : HasDerivAt (fun y : ℝ ↦ 3 * (y - t₀)) (3 * 1) t := hu.const_mul 3
      have hright : HasDerivAt (fun y : ℝ ↦ 3 * A - 2 * (y - t₀) ^ 2)
          (0 - 2 * (2 * (t - t₀) ^ 1 * 1)) t :=
        (hasDerivAt_const t (3 * A)).sub ((hu.pow 2).const_mul 2)
      convert hleft.mul hright using 1; ring
    have hmul : HasDerivAt
        (fun y : ℝ ↦ 3 * (y - t₀) * (3 * A - 2 * (y - t₀) ^ 2) *
          ((y - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ)))
        ((9 * A - 18 * (t - t₀) ^ 2) * ((t - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ)) +
          (3 * (t - t₀) * (3 * A - 2 * (t - t₀) ^ 2)) *
            (2 * -(7 / 2 : ℝ) * (t - t₀) * ((t - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ) - 1))) t :=
      hp.mul (hasDerivAt_quad_rpow ht (-(7 / 2 : ℝ)))
    have hev : iteratedDeriv 3 (invSqrtQuad1D t₀ A) =ᶠ[𝓝 t]
        fun y ↦ 3 * (y - t₀) * (3 * A - 2 * (y - t₀) ^ 2) *
          ((y - t₀) ^ 2 + A) ^ (-(7 / 2 : ℝ)) :=
      Filter.eventually_of_mem (hU.mem_nhds ht) hd3
    rw [iteratedDeriv_succ, hev.deriv_eq, hmul.deriv, rpow_split_one_add ht (-(7 / 2 : ℝ)),
      show (-(7 / 2 : ℝ)) - 1 = -(9 / 2 : ℝ) by norm_num]
    ring

/-- Roots of $(t - t_0)^2 = c$ belong to $\{t_0 + \sqrt{c}, t_0 - \sqrt{c}\}$. -/
lemma mem_pair_sqrt_of_sub_sq {t t₀ c : ℝ} (h : (t - t₀) ^ 2 = c) :
    t ∈ ({t₀ + Real.sqrt c, t₀ - Real.sqrt c} : Set ℝ) := by
  have hs : |t - t₀| = Real.sqrt c := by rw [← Real.sqrt_sq_eq_abs, h]
  rcases (abs_eq (Real.sqrt_nonneg c)).mp hs with h1 | h1
  · exact mem_insert_iff.mpr (Or.inl (by linarith))
  · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (by linarith))

/-- Zeros of `iteratedDeriv k (invSqrtQuad1D t₀ A)` ($k \le 2$) have cardinality at most `2`. -/
lemma invSqrtQuad1D_zero_ncard_le_two {S : Set ℝ} {t₀ A : ℝ}
    (hS : ∀ t ∈ S, 0 < (t - t₀) ^ 2 + A) {k : ℕ} (hk : k ≤ 2) :
    {t ∈ S | iteratedDeriv k (invSqrtQuad1D t₀ A) t = 0}.Finite ∧
    {t ∈ S | iteratedDeriv k (invSqrtQuad1D t₀ A) t = 0}.ncard ≤ 2 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have hemp : {t ∈ S | iteratedDeriv 0 (invSqrtQuad1D t₀ A) t = 0} = ∅ := by
      ext t; simp only [mem_ofPred_eq, iteratedDeriv_zero, invSqrtQuad1D, mem_empty_iff_false,
        iff_false, not_and]
      exact fun ht ↦ (Real.rpow_pos_of_pos (hS t ht) _).ne'
    rw [hemp]; simp
  · have hsub : {t ∈ S | iteratedDeriv 1 (invSqrtQuad1D t₀ A) t = 0} ⊆ ({t₀} : Set ℝ) := by
      intro t ⟨htS, htz⟩
      rw [(iteratedDeriv_invSqrtQuad1D (hS t htS)).1] at htz
      rcases mul_eq_zero.mp htz with h | h
      · exact mem_singleton_iff.mpr (by linarith)
      · exact absurd h (Real.rpow_pos_of_pos (hS t htS) _).ne'
    exact ⟨(finite_singleton t₀).subset hsub,
      (ncard_le_ncard hsub (finite_singleton t₀)).trans (by simp)⟩
  · let T : Set ℝ := {t₀ + Real.sqrt (A / 2), t₀ - Real.sqrt (A / 2)}
    have hsub : {t ∈ S | iteratedDeriv 2 (invSqrtQuad1D t₀ A) t = 0} ⊆ T := by
      intro t ⟨htS, htz⟩
      rw [(iteratedDeriv_invSqrtQuad1D (hS t htS)).2.1] at htz
      rcases mul_eq_zero.mp htz with h | h
      · exact mem_pair_sqrt_of_sub_sq (by linarith)
      · exact absurd h (Real.rpow_pos_of_pos (hS t htS) _).ne'
    have hTfin : T.Finite := (finite_singleton _).insert _
    exact ⟨hTfin.subset hsub,
      (ncard_le_ncard hsub hTfin).trans ((ncard_insert_le _ _).trans (by simp))⟩

/-- Zeros of `iteratedDeriv 3 (invSqrtQuad1D t₀ A)` have cardinality at most `3`. -/
lemma invSqrtQuad1D_thirdDeriv_zero_ncard_le_three {S : Set ℝ} {t₀ A : ℝ}
    (hS : ∀ t ∈ S, 0 < (t - t₀) ^ 2 + A) :
    {t ∈ S | iteratedDeriv 3 (invSqrtQuad1D t₀ A) t = 0}.Finite ∧
    {t ∈ S | iteratedDeriv 3 (invSqrtQuad1D t₀ A) t = 0}.ncard ≤ 3 := by
  let T : Set ℝ := {t₀, t₀ + Real.sqrt (3 * A / 2), t₀ - Real.sqrt (3 * A / 2)}
  have hsub : {t ∈ S | iteratedDeriv 3 (invSqrtQuad1D t₀ A) t = 0} ⊆ T := by
    intro t ⟨htS, htz⟩
    rw [(iteratedDeriv_invSqrtQuad1D (hS t htS)).2.2.1] at htz
    rcases mul_eq_zero.mp htz with h | h
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact mem_insert_iff.mpr (Or.inl (by linarith))
      · exact mem_insert_of_mem _ (mem_pair_sqrt_of_sub_sq (by linarith))
    · exact absurd h (Real.rpow_pos_of_pos (hS t htS) _).ne'
  have hTfin : T.Finite := ((finite_singleton _).insert _).insert _
  exact ⟨hTfin.subset hsub, (ncard_le_ncard hsub hTfin).trans
    ((ncard_insert_le _ _).trans (Nat.succ_le_succ ((ncard_insert_le _ _).trans (by simp))))⟩

/-- Zeros of `iteratedDeriv m (invSqrtQuad1D t₀ A)` ($m \le 4$) have cardinality at most `4`. -/
lemma invSqrtQuad1D_zero_ncard_le_four {S : Set ℝ} {t₀ A : ℝ}
    (hS : ∀ t ∈ S, 0 < (t - t₀) ^ 2 + A) {m : ℕ} (hm : m ≤ 4) :
    {t ∈ S | iteratedDeriv m (invSqrtQuad1D t₀ A) t = 0}.Finite ∧
    {t ∈ S | iteratedDeriv m (invSqrtQuad1D t₀ A) t = 0}.ncard ≤ 4 := by
  rcases (by omega : m ≤ 2 ∨ m = 3 ∨ m = 4) with hm2 | rfl | rfl
  · obtain ⟨hf, hc⟩ := invSqrtQuad1D_zero_ncard_le_two hS hm2
    exact ⟨hf, hc.trans (by omega)⟩
  · obtain ⟨hf, hc⟩ := invSqrtQuad1D_thirdDeriv_zero_ncard_le_three hS
    exact ⟨hf, hc.trans (by omega)⟩
  · let c₁ : ℝ := 3 * A / 2 + Real.sqrt (15 * A ^ 2 / 8)
    let c₂ : ℝ := 3 * A / 2 - Real.sqrt (15 * A ^ 2 / 8)
    let T₁ : Set ℝ := {t₀ + Real.sqrt c₁, t₀ - Real.sqrt c₁}
    let T₂ : Set ℝ := {t₀ + Real.sqrt c₂, t₀ - Real.sqrt c₂}
    have hsub : {t ∈ S | iteratedDeriv 4 (invSqrtQuad1D t₀ A) t = 0} ⊆ T₁ ∪ T₂ := by
      intro t ⟨htS, htz⟩
      rw [(iteratedDeriv_invSqrtQuad1D (hS t htS)).2.2.2] at htz
      rcases mul_eq_zero.mp htz with h | h
      · have hbiq : ((t - t₀) ^ 2 - 3 * A / 2) ^ 2 = 15 * A ^ 2 / 8 := by
          have h0 : 8 * (t - t₀) ^ 4 - 24 * A * (t - t₀) ^ 2 + 3 * A ^ 2 = 0 := by linarith
          linarith [show ((t - t₀) ^ 2 - 3 * A / 2) ^ 2 - 15 * A ^ 2 / 8 =
            (8 * (t - t₀) ^ 4 - 24 * A * (t - t₀) ^ 2 + 3 * A ^ 2) / 8 by ring]
        rcases mem_pair_sqrt_of_sub_sq hbiq with hsq | hsq
        · exact Or.inl (mem_pair_sqrt_of_sub_sq hsq)
        · exact Or.inr (mem_pair_sqrt_of_sub_sq hsq)
      · exact absurd h (Real.rpow_pos_of_pos (hS t htS) _).ne'
    have hfin₁ : T₁.Finite := (finite_singleton _).insert _
    have hfin₂ : T₂.Finite := (finite_singleton _).insert _
    have hc₁ : T₁.ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
    have hc₂ : T₂.ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
    exact ⟨(hfin₁.union hfin₂).subset hsub,
      (ncard_le_ncard hsub (hfin₁.union hfin₂)).trans
        ((ncard_union_le T₁ T₂).trans (Nat.add_le_add hc₁ hc₂))⟩

/-! ### 2. Normality of Generalized 2D Point-Charge Potentials and Remark `uniformbounds` -/

/-- General 2D normality of $q \mapsto (\|q - c\|^2 + d^2)^{-1/2}$ outside any closed bounded
set $W$ on which $\|q - c\|^2 + d^2 > s^2 > 0$. -/
theorem isNormal2D_inv_sqrt_norm_sq_add {W : Set Euclid2} {c : Euclid2} {d s : ℝ}
    (hs : 0 < s) (hWc : IsClosed W) (hWb : Bornology.IsBounded W)
    (hbound : ∀ q ∈ Wᶜ, s ^ 2 < ‖q - c‖ ^ 2 + d ^ 2) :
    IsNormal2D W (fun q ↦ (‖q - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) := by
  let f : Euclid2 → ℝ := fun q ↦ (‖q - c‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))
  have hf_pos : ∀ q ∈ Wᶜ, 0 < ‖q - c‖ ^ 2 + d ^ 2 := fun q hq ↦
    (sq_pos_of_pos hs).trans (hbound q hq)
  have hf_smooth : ContDiffOn ℝ ∞ f Wᶜ := contDiffOn_inv_sqrt_norm_sq_add hf_pos
  have hsliceX_eq : ∀ x : ℝ, sliceX2 f x = invSqrtQuad1D (c 1) ((x - c 0) ^ 2 + d ^ 2) :=
    fun x ↦ funext fun y ↦ by dsimp [sliceX2_def, f, invSqrtQuad1D]; rw [norm_vec2_sub_sq]; ring_nf
  have hsliceY_eq : ∀ y : ℝ, sliceY2 f y = invSqrtQuad1D (c 0) ((y - c 1) ^ 2 + d ^ 2) :=
    fun y ↦ funext fun x ↦ by dsimp [sliceY2_def, f, invSqrtQuad1D]; rw [norm_vec2_sub_sq]; ring_nf
  have hX_ana : ∀ x : ℝ, IsAnalyticAtInfinity (sliceSetX2 W x) (sliceX2 f x) := fun x ↦ by
    have hsb := isClosed_isBounded_sliceSetX2 hWc hWb x
    have hsm : ContDiffOn ℝ ∞ (sliceX2 f x) (sliceSetX2 W x)ᶜ :=
      hf_smooth.comp ((contDiff_vec2_right x).contDiffOn (s := (sliceSetX2 W x)ᶜ)) fun _ hy ↦ hy
    rw [hsliceX_eq x] at hsm ⊢
    exact isAnalyticAtInfinity_inv_sqrt_sq_add_const hsb.1 hsb.2 (by positivity) hsm
  have hY_ana : ∀ y : ℝ, IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 f y) := fun y ↦ by
    have hsb := isClosed_isBounded_sliceSetY2 hWc hWb y
    have hsm : ContDiffOn ℝ ∞ (sliceY2 f y) (sliceSetY2 W y)ᶜ :=
      hf_smooth.comp ((contDiff_vec2_left y).contDiffOn (s := (sliceSetY2 W y)ᶜ)) fun _ hx ↦ hx
    rw [hsliceY_eq y] at hsm ⊢
    exact isAnalyticAtInfinity_inv_sqrt_sq_add_const hsb.1 hsb.2 (by positivity) hsm
  let C : ℝ := max 2 (2 * ‖c‖ / s)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hf_bound : ∀ p ∈ Wᶜ, 1 < ‖p‖ → |f p| ≤ C / ‖p‖ := fun p hp hp1 ↦ by
    have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    rw [abs_of_nonneg (Real.rpow_nonneg (hf_pos p hp).le _)]
    by_cases h2 : 2 * ‖c‖ ≤ ‖p‖
    · have hhalf : ‖p‖ / 2 ≤ ‖p - c‖ := by linarith [norm_sub_norm_le p c]
      have hsq : (‖p‖ / 2) ^ 2 ≤ ‖p - c‖ ^ 2 + d ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hhalf 2).trans (le_add_of_nonneg_right (sq_nonneg d))
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hsimp : ((‖p‖ / 2) ^ 2) ^ (-(1 / 2 : ℝ)) = 2 / ‖p‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num; rw [Real.rpow_neg_one, inv_div]
      exact (hle.trans_eq hsimp).trans (by gcongr; exact le_max_left _ _)
    · push Not at h2
      have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hs) (hbound p hp).le
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hsimp : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num; exact Real.rpow_neg_one s
      calc f p ≤ s⁻¹ := hle.trans_eq hsimp
        _ ≤ (2 * ‖c‖ / s) / ‖p‖ := by
            rw [div_div, le_div_iff₀ (mul_pos hs hp_pos), inv_mul_cancel_left₀ hs.ne']
            exact h2.le
        _ ≤ C / ‖p‖ := by gcongr; exact le_max_right _ _
  have hder_mod : ∀ v : Euclid2, ‖v‖ ≤ 1 →
      IsModerateDecrease2D W (fun p ↦ fderiv ℝ f p v) := fun v hv ↦ by
    refine ⟨C ^ 2, sq_pos_of_pos hC_pos, fun p hp hp1 ↦ ?_⟩
    have h1 : f p ^ 2 = (‖p - c‖ ^ 2 + d ^ 2)⁻¹ := by
      dsimp [f]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_pos p hp).le]
      norm_num; exact Real.rpow_neg_one _
    have hsq : (‖p - c‖ ^ 2 + d ^ 2)⁻¹ ≤ C ^ 2 / ‖p‖ ^ 2 := by
      rw [← h1, ← sq_abs (f p), ← div_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound p hp hp1) 2
    exact (fderiv_inv_sqrt_norm_sq_add_apply_norm_le (hf_pos p hp) hv).trans hsq
  have he20 : ‖e20‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), e20_def, norm_vec2_sq]; norm_num
  have he21 : ‖e21‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), e21_def, norm_vec2_sq]; norm_num
  refine ⟨hWc, hWb, hf_smooth, hX_ana, hY_ana, ⟨C, hC_pos, hf_bound⟩,
    hder_mod e20 he20, hder_mod e21 he21, ⟨2, fun x k hk ↦ ?_, fun y k hk ↦ ?_⟩⟩
  · rw [hsliceX_eq x]
    exact invSqrtQuad1D_zero_ncard_le_two (fun y hy ↦ by
      have h := hf_pos (vec2 x y) hy; rw [norm_vec2_sub_sq] at h; linarith) hk
  · rw [hsliceY_eq y]
    exact invSqrtQuad1D_zero_ncard_le_two (fun x hx ↦ by
      have h := hf_pos (vec2 x y) hx; rw [norm_vec2_sub_sq] at h; linarith) hk

private lemma pointPotential2D_eq_invSqrt (a : Euclid2) :
    pointPotential2D a = fun q : Euclid2 ↦ (‖q - a‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  ext q; rw [pointPotential2D_def, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]; norm_num; exact (Real.rpow_neg_one _).symm

/-- Lemma `\label{example}`, part 1: For every $a \in \mathbb{R}^2$ and $s > 0$, the 2D
point-charge potential `pointPotential2D a` is normal outside `Metric.closedBall a s`. -/
theorem pointPotential2D_isNormal2D (a : Euclid2) {s : ℝ} (hs : 0 < s) :
    IsNormal2D (Metric.closedBall a s) (pointPotential2D a) := by
  rw [pointPotential2D_eq_invSqrt a]
  refine isNormal2D_inv_sqrt_norm_sq_add hs Metric.isClosed_closedBall Metric.isBounded_closedBall
    fun q hq ↦ ?_
  have hlt : s < ‖q - a‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
  nlinarith [sq_nonneg (‖q - a‖ - s)]

/-- Global ($W = \emptyset$) 2D normality witness: the slice $z = 1$ of `pointPotential3D 0`,
namely $(x, y) \mapsto (x^2 + y^2 + 1)^{-1/2}$, is normal on all of $\mathbb{R}^2$. -/
theorem sliceZ3_pointPotential3D_origin_isNormal2D :
    IsNormal2D ∅ (sliceZ3 (pointPotential3D 0) 1) := by
  have heq : sliceZ3 (pointPotential3D 0) 1 =
      fun q : Euclid2 ↦ (‖q - 0‖ ^ 2 + (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := funext fun q ↦ by
    dsimp [sliceZ3_def, pointPotential3D_def]
    have hnorm : ‖vec3 (q 0) (q 1) 1‖ ^ 2 = ‖q‖ ^ 2 + (1 : ℝ) ^ 2 := by
      rw [norm_vec3_sq, ← vec2_eta q, norm_vec2_sq]; simp
    rw [sub_zero, sub_zero, ← hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num; exact (Real.rpow_neg_one _).symm
  rw [heq]
  exact isNormal2D_inv_sqrt_norm_sq_add (s := 1 / 2) (by norm_num) isClosed_empty
    Bornology.isBounded_empty fun q _ ↦ by nlinarith [sq_nonneg ‖q - 0‖]

/-- Sharp zero bound for Remarks 0.9: the third derivatives of the coordinate
slices of `pointPotential2D a` outside `Metric.closedBall a s` have at most `3` zeros. -/
theorem pointPotential2D_thirdDeriv_zero_bound (a : Euclid2) {s : ℝ} (hs : 0 < s) :
    (∀ x : ℝ,
      {y ∈ (sliceSetX2 (Metric.closedBall a s) x)ᶜ |
        iteratedDeriv 3 (sliceX2 (pointPotential2D a) x) y = 0}.Finite ∧
      {y ∈ (sliceSetX2 (Metric.closedBall a s) x)ᶜ |
        iteratedDeriv 3 (sliceX2 (pointPotential2D a) x) y = 0}.ncard ≤ 3) ∧
    (∀ y : ℝ,
      {x ∈ (sliceSetY2 (Metric.closedBall a s) y)ᶜ |
        iteratedDeriv 3 (sliceY2 (pointPotential2D a) y) x = 0}.Finite ∧
      {x ∈ (sliceSetY2 (Metric.closedBall a s) y)ᶜ |
        iteratedDeriv 3 (sliceY2 (pointPotential2D a) y) x = 0}.ncard ≤ 3) := by
  have hX : ∀ x : ℝ, sliceX2 (pointPotential2D a) x = invSqrtQuad1D (a 1) ((x - a 0) ^ 2) :=
    fun x ↦ funext fun y ↦ by
      rw [sliceX2_def, pointPotential2D_eq_invSqrt]; dsimp [invSqrtQuad1D]
      rw [norm_vec2_sub_sq]; ring_nf
  have hY : ∀ y : ℝ, sliceY2 (pointPotential2D a) y = invSqrtQuad1D (a 0) ((y - a 1) ^ 2) :=
    fun y ↦ funext fun x ↦ by
      rw [sliceY2_def, pointPotential2D_eq_invSqrt]; dsimp [invSqrtQuad1D]
      rw [norm_vec2_sub_sq]; ring_nf
  have hpos_of : ∀ {x y : ℝ}, vec2 x y ∉ Metric.closedBall a s →
      0 < (x - a 0) ^ 2 + (y - a 1) ^ 2 := fun {x y} h ↦ by
    have hlt : s < ‖vec2 x y - a‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    have hsq : s ^ 2 < ‖vec2 x y - a‖ ^ 2 := by nlinarith
    rw [show ‖vec2 x y - a‖ ^ 2 = (x - a 0) ^ 2 + (y - a 1) ^ 2 by
      have := norm_vec2_sub_sq x y a 0; simpa using this] at hsq
    nlinarith [sq_pos_of_pos hs]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hX x]
    exact invSqrtQuad1D_thirdDeriv_zero_ncard_le_three fun y hy ↦ by linarith [hpos_of hy]
  · rw [hY y]; exact invSqrtQuad1D_thirdDeriv_zero_ncard_le_three fun x hx ↦ hpos_of hx

/-- Counterexample for Remarks 0.9: for $a = 0$, $s = 1/2$, and $y = 1$, the third derivative of
`sliceY2 (pointPotential2D 0) 1` vanishes at the `3` distinct points
$\{0, \sqrt{3/2}, -\sqrt{3/2}\}$ outside `closedBall 0 (1/2)`. -/
theorem not_thirdDeriv_ncard_le_two_pointPotential2D :
    ¬ ({x ∈ (sliceSetY2 (Metric.closedBall (0 : Euclid2) (1 / 2)) 1)ᶜ |
        iteratedDeriv 3 (sliceY2 (pointPotential2D 0) 1) x = 0}.ncard ≤ 2) := by
  let Z : Set ℝ :=
    {x ∈ (sliceSetY2 (Metric.closedBall (0 : Euclid2) (1 / 2)) 1)ᶜ |
      iteratedDeriv 3 (sliceY2 (pointPotential2D 0) 1) x = 0}
  have hfin : Z.Finite := (pointPotential2D_thirdDeriv_zero_bound 0 (by norm_num)).2 1 |>.1
  have hslice : sliceY2 (pointPotential2D 0) 1 = invSqrtQuad1D 0 1 := funext fun x ↦ by
    rw [sliceY2_def, pointPotential2D_eq_invSqrt]; dsimp [invSqrtQuad1D]
    rw [norm_vec2_sub_sq]; simp
  have hmem : ({0, Real.sqrt (3 / 2), -Real.sqrt (3 / 2)} : Set ℝ) ⊆ Z := fun x hx ↦ by
    have hnot : x ∈ (sliceSetY2 (Metric.closedBall (0 : Euclid2) (1 / 2)) 1)ᶜ := by
      simp only [sliceSetY2_def, mem_compl_iff, mem_ofPred_eq, Metric.mem_closedBall,
        dist_zero_right, not_le]
      rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), norm_vec2_sq]; nlinarith [sq_nonneg x]
    refine ⟨hnot, ?_⟩
    rw [hslice, (iteratedDeriv_invSqrtQuad1D (by positivity)).2.2.1]
    rcases hx with rfl | rfl | rfl
    · simp
    · rw [sub_zero, Real.sq_sqrt (by norm_num)]; ring
    · rw [sub_zero, neg_sq, Real.sq_sqrt (by norm_num)]; ring
  have hr : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (0 : ℝ) ∉ ({Real.sqrt (3 / 2), -Real.sqrt (3 / 2)} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff]; rintro (h | h) <;> linarith
  have h2 : Real.sqrt (3 / 2) ∉ ({-Real.sqrt (3 / 2)} : Set ℝ) := by
    simp only [mem_singleton_iff]; linarith
  have hcard3 : ({0, Real.sqrt (3 / 2), -Real.sqrt (3 / 2)} : Set ℝ).ncard = 3 := by
    rw [ncard_insert_of_notMem h1 ((finite_singleton _).insert _),
      ncard_insert_of_notMem h2 (finite_singleton _), ncard_singleton]
  have hle : 3 ≤ Z.ncard := hcard3 ▸ ncard_le_ncard hmem hfin
  change ¬ Z.ncard ≤ 2; omega

/-! ### 3. Two-Dimensional Newtonian Potentials and Quasi-(Split)-Normality -/

private lemma swap2_apply (q : Euclid2) : swap2 q = vec2 (q 1) (q 0) := by
  conv_lhs => rw [← vec2_eta q]
  exact swap2_vec2 (q 0) (q 1)

private lemma sliceX2_newtonianPotential2D (ρ : Euclid2 → ℝ) (x : ℝ) :
    sliceX2 (newtonianPotential2D ρ) x = sliceY2 (newtonianPotential2D (ρ ∘ swap2)) x :=
  funext fun y ↦ by
    dsimp [sliceX2_def, sliceY2_def, newtonianPotential2D_def]
    rw [← swap2.measurePreserving.integral_comp
      swap2.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z : Euclid2 ↦ ρ z * ‖vec2 x y - z‖⁻¹)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hsub : vec2 x y - swap2 q = swap2 (vec2 y x - q) := by
      ext i; fin_cases i <;> simp [swap2_apply]
    change ρ (swap2 q) * ‖vec2 x y - swap2 q‖⁻¹ = ρ (swap2 q) * ‖vec2 y x - q‖⁻¹
    rw [hsub, swap2.norm_map]

private lemma tsupport_comp_swap2 (ρ : Euclid2 → ℝ) :
    tsupport (ρ ∘ swap2) = swap2 ⁻¹' tsupport ρ := by
  simpa [tsupport, Function.support_comp_eq_preimage] using
    (swap2.toHomeomorph.preimage_closure (Function.support ρ)).symm

private lemma integrable_newtonianKernel {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) (p : Euclid2) :
    Integrable (fun q : Euclid2 ↦ ρ q * ‖p - q‖⁻¹) := by
  obtain ⟨M, hM⟩ := hρ_supp.exists_bound_of_continuousOn hρ_cont.continuousOn
  obtain ⟨R, hKR⟩ := hρ_supp.isBounded.subset_ball p
  have hfin2 : (Module.finrank ℝ Euclid2 : ℝ) = 2 := by simp
  have hint : IntegrableOn (fun q : Euclid2 ↦ ‖p - q‖⁻¹) (Metric.ball p R) := by
    simpa [Real.rpow_neg_one] using TauCeti.integrableOn_norm_sub_rpow_ball
      (E := Euclid2) (mu := volume) (s := -1) (by rw [hfin2]; norm_num) p (R := R)
  have hmul : IntegrableOn (fun q : Euclid2 ↦ ρ q * ‖p - q‖⁻¹) (Metric.ball p R) :=
    hint.bdd_mul hρ_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      by_cases hq : q ∈ tsupport ρ
      · exact (hM q hq).trans (le_max_left M 0)
      · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]; exact le_max_right M 0)
  exact (integrableOn_iff_integrable_of_support_subset fun q hq ↦
    hKR (subset_tsupport ρ fun h0 ↦ hq (by simp [h0]))).mp hmul

/-- Express `newtonianPotential2D ρ p` as a set integral over `tsupport ρ`. -/
lemma newtonianPotential2D_eq_setIntegral {ρ : Euclid2 → ℝ} (p : Euclid2) :
    newtonianPotential2D ρ p = ∫ q in tsupport ρ, ρ q * ‖p - q‖⁻¹ := by
  rw [newtonianPotential2D_def]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    simp [image_eq_zero_of_notMem_tsupport hq]).symm

private lemma contDiffOn_newtonianPotential2D {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (newtonianPotential2D ρ) (tsupport ρ)ᶜ := by
  let K := tsupport ρ; let u := Kᶜ
  have hu : IsOpen u := (isClosed_tsupport _).isOpen_compl
  let invN : Euclid2 → ℝ := fun z ↦ ‖z‖⁻¹
  have hinvN_smooth : ContDiffOn ℝ ∞ invN ({0} : Set Euclid2)ᶜ :=
    (contDiffOn_inv_sqrt_norm_sq_add (c := 0) (d := 0) fun z hz ↦ by
      have hz0 : z ≠ 0 := by simpa using hz
      rw [sub_zero, zero_pow two_ne_zero, add_zero]; positivity).congr fun z _ ↦ by
        dsimp [invN]; rw [sub_zero, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]; norm_num; exact (Real.rpow_neg_one _).symm
  have hsub : ∀ p ∈ u, ∀ q ∈ K, p - q ∈ ({0} : Set Euclid2)ᶜ := fun p hp q hq h0 ↦
    hp (by simpa [sub_eq_zero.mp h0] using hq)
  refine (contDiffOn_integral_of_continuousOn_iteratedFDeriv (F := fun p q ↦ ρ q * invN (p - q))
    hu hρ_supp hρ_supp.measure_lt_top.ne
    ((hρ_cont.comp continuous_snd).continuousOn.mul
      (hinvN_smooth.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn
        fun pq (hpq : pq ∈ u ×ˢ K) ↦ hsub pq.1 hpq.1 pq.2 hpq.2))
    (fun q hq ↦ contDiffOn_const.mul
      (hinvN_smooth.comp (contDiff_id.sub contDiff_const).contDiffOn fun p hp ↦ hsub p hp q hq))
    fun m ↦ ?_).congr fun p _ ↦ newtonianPotential2D_eq_setIntegral p
  have hm := ContinuousOn.continuousOn_iteratedFDeriv hinvN_smooth
    isClosed_singleton.isOpen_compl (by simp) (k := m)
  refine ContinuousOn.congr (s := u ×ˢ K)
    ((hρ_cont.comp continuous_snd).continuousOn.smul
      (hm.comp (continuous_fst.sub continuous_snd).continuousOn
        fun pq (hpq : pq ∈ u ×ˢ K) ↦ hsub pq.1 hpq.1 pq.2 hpq.2))
    fun pq (hpq : pq ∈ u ×ˢ K) ↦ ?_
  have hcat : ContDiffAt ℝ ∞ (fun x : Euclid2 ↦ invN (x - pq.2)) pq.1 :=
    ContDiffAt.comp (g := invN) pq.1
      (hinvN_smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
        (hsub pq.1 hpq.1 pq.2 hpq.2)))
      (contDiff_id.sub contDiff_const).contDiffAt
  change iteratedFDeriv ℝ m (ρ pq.2 • fun x : Euclid2 ↦ invN (x - pq.2)) pq.1 =
    ρ pq.2 • iteratedFDeriv ℝ m invN (pq.1 - pq.2)
  rw [iteratedFDeriv_const_smul_apply (hcat.of_le (by simp)), iteratedFDeriv_comp_sub]

/-- Directional Fréchet derivative of `newtonianPotential2D ρ` outside `tsupport ρ`. -/
lemma fderiv_newtonianPotential2D_apply {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    {p : Euclid2} (hp : p ∈ (tsupport ρ)ᶜ) (v : Euclid2) :
    fderiv ℝ (newtonianPotential2D ρ) p v =
      ∫ q in tsupport ρ, -ρ q * inner ℝ (p - q) v * (‖p - q‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let K := tsupport ρ; let u := Kᶜ
  have hu : IsOpen u := (isClosed_tsupport _).isOpen_compl
  have hK_meas : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hpos_sq : ∀ x ∈ u, ∀ q ∈ K, 0 < ‖x - q‖ ^ 2 := fun x hx q hq ↦
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx (h ▸ hq)))
  have hpos : ∀ x ∈ u, ∀ q ∈ K, 0 < ‖x - q‖ ^ 2 + (0 : ℝ) ^ 2 := fun x hx q hq ↦ by
    simpa using hpos_sq x hx q hq
  let F : Euclid2 → Euclid2 → ℝ := fun x q ↦ ρ q * (‖x - q‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))
  have hF_eq : ∀ x : Euclid2, newtonianPotential2D ρ x = ∫ q in K, F x q := fun x ↦ by
    rw [newtonianPotential2D_eq_setIntegral]; refine setIntegral_congr_fun hK_meas fun q _ ↦ ?_
    dsimp [F]; congr 1; rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]; norm_num; exact (Real.rpow_neg_one _).symm
  have hF_cont : ContinuousOn F.uncurry (u ×ˢ K) :=
    (hρ_cont.comp continuous_snd).continuousOn.mul
      ((((continuous_fst.sub continuous_snd).norm.pow 2).add
        continuous_const).continuousOn.rpow_const
        fun pq hpq ↦ Or.inl (hpos pq.1 hpq.1 pq.2 hpq.2).ne')
  have hF_fd : ∀ pq ∈ u ×ˢ K, fderiv ℝ (fun x ↦ F x pq.2) pq.1 =
      (-ρ pq.2 * (‖pq.1 - pq.2‖ ^ 2) ^ (-(3 / 2 : ℝ))) • innerSL ℝ (pq.1 - pq.2) :=
    fun pq hpq ↦ by
      rw [((hasFDerivAt_inv_sqrt_norm_sq_add (hpos pq.1 hpq.1 pq.2 hpq.2)).const_mul
        (ρ pq.2)).fderiv]
      ext w
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [zero_pow two_ne_zero, add_zero]; ring
  have hF_fd_cont : ContinuousOn (fun pq : Euclid2 × Euclid2 ↦ fderiv ℝ (fun x ↦ F x pq.2) pq.1)
      (u ×ˢ K) :=
    ContinuousOn.congr (s := u ×ˢ K)
      (((hρ_cont.comp continuous_snd).neg.continuousOn.mul
        (((continuous_fst.sub continuous_snd).norm.pow 2).continuousOn.rpow_const
          fun pq (hpq : pq ∈ u ×ˢ K) ↦ Or.inl (hpos_sq pq.1 hpq.1 pq.2 hpq.2).ne')).smul
        ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_snd)).continuousOn) hF_fd
  have hfd_int := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (hu.mem_nhds hp)
    hρ_supp hK_meas hρ_supp.measure_lt_top.ne Subset.rfl hF_cont (fun q hq x hx ↦
      ((hasFDerivAt_inv_sqrt_norm_sq_add (hpos x hx q hq)).const_mul
        (ρ q)).differentiableAt.differentiableWithinAt) hF_fd_cont
  have hpot_fd :
      HasFDerivAt (newtonianPotential2D ρ) (∫ q in K, fderiv ℝ (fun x ↦ F x q) p) p := by
    simpa only [← funext hF_eq] using hfd_int
  have hint_fd : Integrable (fun q ↦ fderiv ℝ (fun x ↦ F x q) p) (volume.restrict K) :=
    (hF_fd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hq ↦ ⟨hp, hq⟩).integrableOn_of_subset_isCompact hρ_supp hK_meas
      Subset.rfl hρ_supp.measure_lt_top.ne
  rw [hpot_fd.fderiv, ContinuousLinearMap.integral_apply hint_fd v]
  refine setIntegral_congr_fun hK_meas fun q hq ↦ ?_
  rw [hF_fd (p, q) ⟨hp, hq⟩]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

private lemma deriv_sliceY2_newtonianPotential2D {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) {y x : ℝ}
    (hx : x ∈ (sliceSetY2 (tsupport ρ) y)ᶜ) :
    deriv (sliceY2 (newtonianPotential2D ρ) y) x =
      ∫ q in tsupport ρ, -ρ q * (x - q 0) * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hpot_diff : DifferentiableAt ℝ (newtonianPotential2D ρ) (vec2 x y) :=
    ((contDiffOn_newtonianPotential2D hρ_cont hρ_supp).differentiableOn (by simp)).differentiableAt
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
  have hcomp := (hpot_diff.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_vec2_left x y)).deriv
  change deriv (newtonianPotential2D ρ ∘ fun t ↦ vec2 t y) x = _
  rw [hcomp, fderiv_newtonianPotential2D_apply hρ_cont hρ_supp hx e20]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun q _ ↦ ?_
  have hin : inner ℝ (vec2 x y - q) e20 = x - q 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e20_def]
  have hsq : ‖vec2 x y - q‖ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := by
    have := norm_vec2_sub_sq x y q 0; simpa using this
  rw [hin, hsq]

private lemma iteratedDeriv2_sliceY2_newtonianPotential2D {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ) {y x : ℝ}
    (hx : x ∈ (sliceSetY2 (tsupport ρ) y)ᶜ) :
    iteratedDeriv 2 (sliceY2 (newtonianPotential2D ρ) y) x =
      ∫ q in tsupport ρ, ρ q * ((2 * (x - q 0) ^ 2 - (y - q 1) ^ 2) *
        ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(5 / 2 : ℝ))) := by
  let K := tsupport ρ; let u : Set ℝ := (sliceSetY2 K y)ᶜ
  have hu : IsOpen u := ((isClosed_tsupport _).preimage (continuous_vec2_left y)).isOpen_compl
  have hK_meas : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hpos : ∀ t ∈ u, ∀ q ∈ K, 0 < (t - q 0) ^ 2 + (y - q 1) ^ 2 := fun t ht q hq ↦ by
    have hne : vec2 t y - q ≠ 0 := fun h ↦ ht (by rw [← sub_eq_zero.mp h] at hq; exact hq)
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith [norm_vec2_sub_sq t y q 0]
  let F₁ : ℝ → Euclid2 → ℝ := fun t q ↦
    -ρ q * (t - q 0) * ((t - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(3 / 2 : ℝ))
  let F₂ : ℝ → Euclid2 → ℝ := fun t q ↦
    ρ q * ((2 * (t - q 0) ^ 2 - (y - q 1) ^ 2) * ((t - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(5 / 2 : ℝ)))
  have hF₁_deriv : ∀ t ∈ u, ∀ q ∈ K, HasDerivAt (fun s ↦ F₁ s q) (F₂ t q) t := fun t ht q hq ↦ by
    have hmul := ((hasDerivAt_id t).sub_const (q 0)).neg.mul
      (hasDerivAt_quad_rpow (hpos t ht q hq) (-(3 / 2 : ℝ)))
    have hsp := rpow_split_one_add (hpos t ht q hq) (-(3 / 2 : ℝ))
    rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num] at hmul hsp
    convert hmul.const_mul (ρ q) using 1
    · ext s; dsimp [F₁]; ring
    · dsimp [F₂]; rw [hsp]; ring
  have hq_cont : Continuous (fun tq : ℝ × Euclid2 ↦ (tq.1 - tq.2 0) ^ 2 + (y - tq.2 1) ^ 2) := by
    fun_prop
  have hF₁_cont : ContinuousOn F₁.uncurry (u ×ˢ K) :=
    ((hρ_cont.comp continuous_snd).neg.continuousOn.mul (by fun_prop)).mul
      (hq_cont.continuousOn.rpow_const fun tq htq ↦ Or.inl (hpos tq.1 htq.1 tq.2 htq.2).ne')
  have h2_cont : ContinuousOn (fun tq : ℝ × Euclid2 ↦ F₂ tq.1 tq.2) (u ×ˢ K) :=
    (hρ_cont.comp continuous_snd).continuousOn.mul
      ((by fun_prop : Continuous fun tq : ℝ × Euclid2 ↦
        2 * (tq.1 - tq.2 0) ^ 2 - (y - tq.2 1) ^ 2).continuousOn.mul
      (hq_cont.continuousOn.rpow_const fun tq htq ↦ Or.inl (hpos tq.1 htq.1 tq.2 htq.2).ne'))
  have h_eq : EqOn (fun tq : ℝ × Euclid2 ↦ fderiv ℝ (fun s ↦ F₁ s tq.2) tq.1)
      (fun tq : ℝ × Euclid2 ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F₂ tq.1 tq.2))
      (u ×ˢ K) := fun tq htq ↦ by
    dsimp only; rw [(hF₁_deriv tq.1 htq.1 tq.2 htq.2).hasFDerivAt.fderiv]
    ext; simp
  have hF₂_cont : ContinuousOn (fun tq : ℝ × Euclid2 ↦ fderiv ℝ (fun s ↦ F₁ s tq.2) tq.1)
      (u ×ˢ K) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      h2_cont).congr h_eq
  have hint_deriv := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (hu.mem_nhds hx)
    hρ_supp hK_meas hρ_supp.measure_lt_top.ne Subset.rfl hF₁_cont
    (fun q hq t ht ↦ (hF₁_deriv t ht q hq).differentiableAt.differentiableWithinAt) hF₂_cont
  have hev : deriv (sliceY2 (newtonianPotential2D ρ) y) =ᶠ[𝓝 x] fun t ↦ ∫ q in K, F₁ t q :=
    Filter.eventually_of_mem (hu.mem_nhds hx) fun t ht ↦
      deriv_sliceY2_newtonianPotential2D hρ_cont hρ_supp ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hint_deriv.hasDerivAt.deriv]
  have hint_f : Integrable (fun q ↦ fderiv ℝ (fun s ↦ F₁ s q) x) (volume.restrict K) :=
    (hF₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hq ↦ ⟨hx, hq⟩).integrableOn_of_subset_isCompact hρ_supp hK_meas
      Subset.rfl hρ_supp.measure_lt_top.ne
  change (∫ q in K, fderiv ℝ (fun s ↦ F₁ s q) x) 1 = _
  rw [ContinuousLinearMap.integral_apply hint_f 1]
  refine setIntegral_congr_fun hK_meas fun q hq ↦ ?_
  rw [(hF₁_deriv x hx q hq).hasFDerivAt.fderiv]; simp [F₂]

private lemma exists_ball_pos_of_continuous_nonneg_ne_zero {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) :
    ∃ q₀ : Euclid2, ∃ δ > 0, ∃ c₀ > 0,
      ∀ q ∈ Metric.ball q₀ δ, c₀ ≤ ρ q ∧ q ∈ tsupport ρ := by
  have hne : ∃ q₀ : Euclid2, ρ q₀ ≠ 0 := by by_contra h; push Not at h; exact hρ_ne (funext h)
  obtain ⟨q₀, hq₀⟩ := hne
  have hpos : 0 < ρ q₀ := lt_of_le_of_ne (hρ_nn q₀) hq₀.symm
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hρ_cont.continuousAt (ρ q₀ / 2) (half_pos hpos)
  refine ⟨q₀, δ, hδ, ρ q₀ / 2, half_pos hpos, fun q hq ↦ ?_⟩
  have hdist : |ρ q - ρ q₀| < ρ q₀ / 2 := by simpa [Real.dist_eq] using hball hq
  have hq_ge : ρ q₀ / 2 ≤ ρ q := by linarith [(abs_lt.mp hdist).1]
  exact ⟨hq_ge, subset_tsupport ρ (Function.mem_support.mpr (by linarith [half_pos hpos]))⟩

private lemma integral_mul_quad_rpow_pos {ρ : Euclid2 → ℝ} (hρ_cont : Continuous ρ)
    (hρ_supp : HasCompactSupport ρ) (hρ_nn : ∀ q, 0 ≤ ρ q) {q₀ : Euclid2} {δ c₀ : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hball : ∀ q ∈ Metric.ball q₀ δ, c₀ ≤ ρ q ∧ q ∈ tsupport ρ)
    {y x M r m : ℝ} (hm : 0 < m) (hKM : tsupport ρ ⊆ Metric.ball 0 M)
    (hpos : ∀ q ∈ tsupport ρ, 0 < (x - q 0) ^ 2 + (y - q 1) ^ 2)
    {num : Euclid2 → ℝ} (hnum_cont : Continuous num)
    (hnum_ge : ∀ q ∈ tsupport ρ, m ≤ num q) (hr : r ≤ 0) :
    0 < ∫ q in tsupport ρ, ρ q * (num q * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ r) := by
  let D : ℝ := (|x| + M) ^ 2 + (|y| + M) ^ 2 + 1
  have hD : 0 < D := by positivity
  let g : Euclid2 → ℝ := fun q ↦ num q * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ r
  have hg_cont : ContinuousOn g (tsupport ρ) := hnum_cont.continuousOn.mul
    ((((continuous_const.sub (PiLp.continuous_apply 2 _ 0)).pow 2).add
      ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2)).continuousOn.rpow_const
      fun q hq ↦ Or.inl (hpos q hq).ne')
  have hg_ge : ∀ q ∈ tsupport ρ, m * D ^ r ≤ g q := fun q hq ↦ by
    have hqM : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hq
    have h1 : |x - q 0| ≤ |x| + M :=
      (abs_sub x (q 0)).trans (by linarith [(abs_coord2_le_norm q 0).trans_lt hqM])
    have h2 : |y - q 1| ≤ |y| + M :=
      (abs_sub y (q 1)).trans (by linarith [(abs_coord2_le_norm q 1).trans_lt hqM])
    have hD_le : (x - q 0) ^ 2 + (y - q 1) ^ 2 ≤ D := by
      rw [← sq_abs (x - q 0), ← sq_abs (y - q 1)]
      linarith [pow_le_pow_left₀ (abs_nonneg _) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2]
    exact mul_le_mul (hnum_ge q hq) (Real.rpow_le_rpow_of_nonpos (hpos q hq) hD_le hr)
      (Real.rpow_nonneg hD.le _) (by linarith [hnum_ge q hq])
  have hc₁ : 0 < c₀ * (m * D ^ r) := by positivity
  have hint : IntegrableOn (fun q ↦ ρ q * g q) (tsupport ρ) :=
    (hρ_cont.continuousOn.mul hg_cont).integrableOn_compact hρ_supp
  have hvol : 0 < volume.real (Metric.ball q₀ δ) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ),
      Metric.isBounded_ball.measure_lt_top⟩
  have hconst : 0 < ∫ _ in Metric.ball q₀ δ, c₀ * (m * D ^ r) := by
    rw [setIntegral_const, smul_eq_mul]; exact mul_pos hvol hc₁
  have hsub : Metric.ball q₀ δ ⊆ tsupport ρ := fun q hq ↦ (hball q hq).2
  have h1 : ∫ _ in Metric.ball q₀ δ, c₀ * (m * D ^ r) ≤ ∫ q in Metric.ball q₀ δ, ρ q * g q :=
    setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hint.mono_set hsub) measurableSet_ball fun q hq ↦
      mul_le_mul (hball q hq).1 (hg_ge q (hsub hq)) (by positivity) (hρ_nn q)
  have h2 : ∫ q in Metric.ball q₀ δ, ρ q * g q ≤ ∫ q in tsupport ρ, ρ q * g q :=
    setIntegral_mono_set hint (ae_restrict_mem (isClosed_tsupport _).measurableSet |>.mono
      fun q hq ↦ mul_nonneg (hρ_nn q) (by linarith [hg_ge q hq, (by positivity : 0 < m * D ^ r)]))
      (Eventually.of_forall fun q hq ↦ hsub hq)
  exact hconst.trans_le (h1.trans h2)

private lemma sliceY2_boundedZeroIntervals_newtonianPotential2D {ρ : Euclid2 → ℝ}
    {W : Set Euclid2} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0) (hWb : Bornology.IsBounded W)
    (hKW : tsupport ρ ⊆ W) :
    ∃ R₀ > 0, ∃ B > 0, ∀ y : ℝ, R₀ < |y| → ∀ k ≤ 2, ∃ a ≥ 0, ∃ L ∈ Ioc 0 B,
      {x ∈ (sliceSetY2 W y)ᶜ | iteratedDeriv k (sliceY2 (newtonianPotential2D ρ) y) x = 0} ⊆
        Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L) := by
  obtain ⟨M₀, hWM₀⟩ := hWb.subset_ball 0
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hKM : tsupport ρ ⊆ Metric.ball 0 M := hKW.trans fun q hq ↦ by
    have hlt : ‖q‖ < M₀ := by simpa [Metric.mem_ball, dist_zero_right] using hWM₀ hq
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (le_max_left M₀ 1)
  obtain ⟨q₀, δ, hδ, c₀, hc₀, hball⟩ :=
    exists_ball_pos_of_continuous_nonneg_ne_zero hρ_cont hρ_nn hρ_ne
  refine ⟨2 * M + 1, by positivity, 2 * M + 1, by positivity, fun y hy k hk ↦ ?_⟩
  have hyM : M < |y| := by linarith
  have hslice_compl : ∀ x : ℝ, x ∈ (sliceSetY2 (tsupport ρ) y)ᶜ := fun x hx ↦ by
    have hxM : ‖vec2 x y‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hx
    have := (abs_coord2_le_norm (vec2 x y) 1).trans_lt hxM
    simp only [vec2_apply_one] at this; linarith
  have hq_bds : ∀ q ∈ tsupport ρ, |q 0| < M ∧ |q 1| < M := fun q hq ↦ by
    have hqM : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hq
    exact ⟨(abs_coord2_le_norm q 0).trans_lt hqM, (abs_coord2_le_norm q 1).trans_lt hqM⟩
  have hpos : ∀ x : ℝ, ∀ q ∈ tsupport ρ, 0 < (x - q 0) ^ 2 + (y - q 1) ^ 2 := fun x q hq ↦ by
    have hne : vec2 x y - q ≠ 0 := sub_ne_zero.mpr fun h ↦
      hslice_compl x (by change vec2 x y ∈ tsupport ρ; rw [h]; exact hq)
    have hsq := norm_vec2_sub_sq x y q 0
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · refine ⟨0, le_rfl, 1, ⟨zero_lt_one, by linarith⟩, fun x hx ↦ ?_⟩
    exfalso
    have h0 : newtonianPotential2D ρ (vec2 x y) = 0 := by simpa [sliceY2_def] using hx.2
    have hpos_int := integral_mul_quad_rpow_pos hρ_cont hρ_supp hρ_nn hδ hc₀ hball
      (y := y) (x := x) (M := M) (r := -(1 / 2 : ℝ)) (m := 1) zero_lt_one hKM (hpos x)
      (num := fun _ ↦ 1) continuous_const (fun _ _ ↦ le_rfl) (by norm_num)
    have heq : ∫ q in tsupport ρ, ρ q * (1 * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(1 / 2 : ℝ))) =
        newtonianPotential2D ρ (vec2 x y) := by
      rw [newtonianPotential2D_eq_setIntegral]; refine setIntegral_congr_fun hK_meas fun q _ ↦ ?_
      have hsq : ‖vec2 x y - q‖ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := by
        have := norm_vec2_sub_sq x y q 0; simpa using this
      rw [one_mul, ← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    linarith
  · refine ⟨0, le_rfl, M + 1, ⟨by positivity, by linarith⟩, fun x hx ↦ ?_⟩
    have hder0 : deriv (sliceY2 (newtonianPotential2D ρ) y) x = 0 := by simpa using hx.2
    rw [deriv_sliceY2_newtonianPotential2D hρ_cont hρ_supp (hslice_compl x)] at hder0
    have hltM : |x| < M + 1 := by
      by_contra hge; push Not at hge
      rcases le_or_gt 0 x with hx_nn | hx_neg
      · have hx_ge : M + 1 ≤ x := by rwa [abs_of_nonneg hx_nn] at hge
        have hpos_int := integral_mul_quad_rpow_pos hρ_cont hρ_supp hρ_nn hδ hc₀ hball
          (y := y) (x := x) (M := M) (r := -(3 / 2 : ℝ)) (m := 1) zero_lt_one hKM (hpos x)
          (num := fun q ↦ x - q 0) (by fun_prop)
          (fun q hq ↦ by linarith [(abs_lt.mp (hq_bds q hq).1).2]) (by norm_num)
        have heq : EqOn (fun q ↦ -ρ q * (x - q 0) * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^
              (-(3 / 2 : ℝ))) (fun q ↦ -(ρ q * ((x - q 0) * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^
              (-(3 / 2 : ℝ))))) (tsupport ρ) := fun q _ ↦ by ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at hder0; linarith
      · have hx_le : x ≤ -(M + 1) := by rw [abs_of_neg hx_neg] at hge; linarith
        have hpos_int := integral_mul_quad_rpow_pos hρ_cont hρ_supp hρ_nn hδ hc₀ hball
          (y := y) (x := x) (M := M) (r := -(3 / 2 : ℝ)) (m := 1) zero_lt_one hKM (hpos x)
          (num := fun q ↦ q 0 - x) (by fun_prop)
          (fun q hq ↦ by linarith [(abs_lt.mp (hq_bds q hq).1).1]) (by norm_num)
        have heq : EqOn (fun q ↦ -ρ q * (x - q 0) * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^
              (-(3 / 2 : ℝ))) (fun q ↦ ρ q * ((q 0 - x) * ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^
              (-(3 / 2 : ℝ)))) (tsupport ρ) := fun q _ ↦ by ring
        rw [setIntegral_congr_fun hK_meas heq] at hder0; linarith
    exact Or.inl ⟨by linarith [(abs_lt.mp hltM).1], by linarith [(abs_lt.mp hltM).2]⟩
  · let a : ℝ := |y| / Real.sqrt 2; let L : ℝ := 2 * M + 1
    refine ⟨a, by positivity, L, ⟨by positivity, le_rfl⟩, fun x hx ↦ ?_⟩
    have hder2 := hx.2
    rw [iteratedDeriv2_sliceY2_newtonianPotential2D hρ_cont hρ_supp (hslice_compl x)] at hder2
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hMsqrt : M / Real.sqrt 2 < M := div_lt_self (by positivity) hsqrt2_gt1
    have hgt : a - L < |x| ∧ |x| < a + L := by
      constructor
      · by_contra hle; push Not at hle
        have hpos_int := integral_mul_quad_rpow_pos hρ_cont hρ_supp hρ_nn hδ hc₀ hball
          (y := y) (x := x) (M := M) (r := -(5 / 2 : ℝ)) (m := 2) zero_lt_two hKM (hpos x)
          (num := fun q ↦ (y - q 1) ^ 2 - 2 * (x - q 0) ^ 2) (by fun_prop)
          (fun q hq ↦ by
            have hx0 : |x - q 0| < |x| + M :=
              (abs_sub x (q 0)).trans_lt (by linarith [(hq_bds q hq).1])
            have hy1 : |y| - M < |y - q 1| := by
              linarith [abs_sub_abs_le_abs_sub y (q 1), (hq_bds q hq).2]
            have h1 : |x - q 0| + 1 ≤ (|y| - M) / Real.sqrt 2 := by
              have : (|y| - M) / Real.sqrt 2 = |y| / Real.sqrt 2 - M / Real.sqrt 2 := by ring
              dsimp [a, L] at hle; linarith
            have hb : Real.sqrt 2 * (|x - q 0| + 1) ≤ |y - q 1| := calc
              Real.sqrt 2 * (|x - q 0| + 1) ≤ Real.sqrt 2 * ((|y| - M) / Real.sqrt 2) := by gcongr
              _ = |y| - M := mul_div_cancel₀ _ (by positivity)
              _ ≤ |y - q 1| := hy1.le
            have hsq : 2 * (|x - q 0| + 1) ^ 2 ≤ (y - q 1) ^ 2 := by
              rw [← sq_abs (y - q 1)]; calc
                2 * (|x - q 0| + 1) ^ 2 = (Real.sqrt 2 * (|x - q 0| + 1)) ^ 2 := by
                  rw [mul_pow, hsqrt2_sq]
                _ ≤ |y - q 1| ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
            rw [← sq_abs (x - q 0)]; nlinarith [abs_nonneg (x - q 0)]) (by norm_num)
        have heq : EqOn (fun q ↦ ρ q * ((2 * (x - q 0) ^ 2 - (y - q 1) ^ 2) *
              ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(5 / 2 : ℝ))))
            (fun q ↦ -(ρ q * (((y - q 1) ^ 2 - 2 * (x - q 0) ^ 2) *
              ((x - q 0) ^ 2 + (y - q 1) ^ 2) ^ (-(5 / 2 : ℝ))))) (tsupport ρ) :=
          fun q _ ↦ by ring
        rw [setIntegral_congr_fun hK_meas heq, integral_neg] at hder2; linarith
      · by_contra hge; push Not at hge
        have hpos_int := integral_mul_quad_rpow_pos hρ_cont hρ_supp hρ_nn hδ hc₀ hball
          (y := y) (x := x) (M := M) (r := -(5 / 2 : ℝ)) (m := 2) zero_lt_two hKM (hpos x)
          (num := fun q ↦ 2 * (x - q 0) ^ 2 - (y - q 1) ^ 2) (by fun_prop)
          (fun q hq ↦ by
            have hx0 : |x| - M < |x - q 0| := by
              linarith [abs_sub_abs_le_abs_sub x (q 0), (hq_bds q hq).1]
            have hy1 : |y - q 1| ≤ |y| + M :=
              (abs_sub y (q 1)).trans (by linarith [(hq_bds q hq).2])
            have hgap : (|y| + M) / Real.sqrt 2 + 1 ≤ |x| - M := by
              have : (|y| + M) / Real.sqrt 2 = |y| / Real.sqrt 2 + M / Real.sqrt 2 := by ring
              dsimp [a, L] at hge; linarith
            have hb : |y - q 1| / Real.sqrt 2 + 1 ≤ |x - q 0| := by
              have h1 : |y - q 1| / Real.sqrt 2 ≤ (|y| + M) / Real.sqrt 2 := by gcongr
              linarith
            have hsq : 2 * (|y - q 1| / Real.sqrt 2 + 1) ^ 2 ≤ 2 * (x - q 0) ^ 2 := by
              rw [← sq_abs (x - q 0)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) zero_le_two
            have hsq1 : 2 * (|y - q 1| / Real.sqrt 2) ^ 2 = (y - q 1) ^ 2 := by
              rw [div_pow, hsqrt2_sq, sq_abs]; ring
            nlinarith [div_nonneg (abs_nonneg (y - q 1)) (Real.sqrt_nonneg 2)]) (by norm_num)
        linarith
    rcases le_or_gt 0 x with hx_nn | hx_neg
    · rw [abs_of_nonneg hx_nn] at hgt; exact Or.inl hgt
    · rw [abs_of_neg hx_neg] at hgt; exact Or.inr ⟨by linarith, by linarith⟩

private lemma sliceY2_isAnalyticAtInfinity_newtonianPotential2D {ρ : Euclid2 → ℝ}
    {W : Set Euclid2} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hWc : IsClosed W) (hWb : Bornology.IsBounded W) (y : ℝ)
    (hsmooth : ContDiffOn ℝ ∞ (sliceY2 (newtonianPotential2D ρ) y) (sliceSetY2 W y)ᶜ) :
    IsAnalyticAtInfinity (sliceSetY2 W y) (sliceY2 (newtonianPotential2D ρ) y) := by
  have hsb := isClosed_isBounded_sliceSetY2 hWc hWb y
  obtain ⟨M, hKM⟩ := hρ_supp.isBounded.subset_ball 0
  have hq0 : ∃ M₁ : ℝ, ∀ q ∈ tsupport ρ, |q 0| ≤ M₁ := ⟨max M 0, fun q hq ↦
    (abs_coord2_le_norm q 0).trans
      ((lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hKM hq)
        (le_max_left M 0)).le)⟩
  have hq1 : ∃ M₂ : ℝ, ∀ q ∈ tsupport ρ, (y - q 1) ^ 2 ≤ M₂ :=
    ⟨(|y| + max M 0) ^ 2, fun q hq ↦ by
      have hq1_le : |q 1| ≤ max M 0 := (abs_coord2_le_norm q 1).trans
        ((lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hKM hq)
          (le_max_left M 0)).le)
      rw [← sq_abs (y - q 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub y (q 1)).trans (by linarith)) 2⟩
  refine isAnalyticAtInfinity_integral_inv_sqrt_quad (μ := volume) (K := tsupport ρ)
    (isClosed_tsupport _).measurableSet (c := fun q : Euclid2 ↦ q 0)
    (sSq := fun q : Euclid2 ↦ (y - q 1) ^ 2) hsb.1 hsb.2 hsmooth
    (hρ_cont.continuousOn.integrableOn_compact hρ_supp)
    (PiLp.continuous_apply 2 _ 0).aestronglyMeasurable
    ((continuous_const.sub (PiLp.continuous_apply 2 _ 1)).pow 2).aestronglyMeasurable
    hq0 (fun _ _ ↦ sq_nonneg _) hq1 ⟨0, fun x _ ↦ ?_⟩
  rw [sliceY2_def, newtonianPotential2D_eq_setIntegral]
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun q _ ↦ ?_
  have hsq : ‖vec2 x y - q‖ ^ 2 = (x - q 0) ^ 2 + (y - q 1) ^ 2 := by
    have := norm_vec2_sub_sq x y q 0; simpa using this
  rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma newtonianPotential2D_isQuasiNormal2D_of_decay {ρ : Euclid2 → ℝ} {W : Set Euclid2}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ q, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hWc : IsClosed W) (hWb : Bornology.IsBounded W) (hKW : tsupport ρ ⊆ W)
    (hvmd : IsVeryModerateDecrease2D W (newtonianPotential2D ρ))
    (hdx : IsModerateDecrease2D W (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e20))
    (hdy : IsModerateDecrease2D W (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e21)) :
    IsQuasiNormal2D W (newtonianPotential2D ρ) := by
  have hρ_sc : Continuous (ρ ∘ swap2) := hρ_cont.comp swap2.continuous
  have hρ_ss : HasCompactSupport (ρ ∘ swap2) := by
    rw [HasCompactSupport, tsupport_comp_swap2]
    exact swap2.toHomeomorph.isCompact_preimage.mpr hρ_supp
  have hρ_snn : ∀ q, 0 ≤ (ρ ∘ swap2) q := fun q ↦ hρ_nn (swap2 q)
  have hρ_sne : (ρ ∘ swap2) ≠ 0 := fun h ↦ hρ_ne (funext fun q ↦ by
    have := congr_fun h (swap2.symm q); simpa using this)
  have hW'_cl : IsClosed (swap2 ⁻¹' W) := hWc.preimage swap2.continuous
  have hW'_bd : Bornology.IsBounded (swap2 ⁻¹' W) := by
    obtain ⟨R, hR⟩ := hWb.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun q hq ↦ ?_⟩
    rw [← swap2.norm_map]; simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
  have hKW' : tsupport (ρ ∘ swap2) ⊆ swap2 ⁻¹' W := by
    rw [tsupport_comp_swap2]; exact preimage_mono hKW
  have hset : ∀ x : ℝ, sliceSetX2 W x = sliceSetY2 (swap2 ⁻¹' W) x := fun x ↦ by
    ext y; simp [sliceSetX2_def, sliceSetY2_def, swap2_apply]
  have hX_ana : ∀ x, IsAnalyticAtInfinity (sliceSetX2 W x)
      (sliceX2 (newtonianPotential2D ρ) x) := fun x ↦ by
    rw [sliceX2_newtonianPotential2D, hset x]
    exact sliceY2_isAnalyticAtInfinity_newtonianPotential2D hρ_sc hρ_ss hW'_cl hW'_bd x
      (((contDiffOn_newtonianPotential2D hρ_sc hρ_ss).mono (compl_subset_compl.mpr hKW')).comp
        (contDiff_vec2_left x).contDiffOn fun _ hx ↦ hx)
  obtain ⟨R₀Y, hR₀Y, BY, hBY, hZY⟩ := sliceY2_boundedZeroIntervals_newtonianPotential2D
    hρ_cont hρ_supp hρ_nn hρ_ne hWb hKW
  obtain ⟨R₀X, hR₀X, BX, hBX, hZX⟩ := sliceY2_boundedZeroIntervals_newtonianPotential2D
    hρ_sc hρ_ss hρ_snn hρ_sne hW'_bd hKW'
  refine ⟨hWc, hWb, (contDiffOn_newtonianPotential2D hρ_cont hρ_supp).mono
      (compl_subset_compl.mpr hKW), hX_ana, fun y ↦
    sliceY2_isAnalyticAtInfinity_newtonianPotential2D hρ_cont hρ_supp hWc hWb y
      (((contDiffOn_newtonianPotential2D hρ_cont hρ_supp).mono (compl_subset_compl.mpr hKW)).comp
        (contDiff_vec2_left y).contDiffOn fun _ hx ↦ hx),
    hvmd, hdx, hdy, max R₀X R₀Y, lt_max_of_lt_left hR₀X, max BX BY, lt_max_of_lt_left hBX,
    fun x hx k hk ↦ ?_, fun y hy k hk ↦ ?_⟩
  · rw [sliceX2_newtonianPotential2D, hset x]
    obtain ⟨a, ha, L, ⟨hL0, hLB⟩, hsub⟩ := hZX x ((le_max_left R₀X R₀Y).trans_lt hx) k hk
    exact ⟨a, ha, L, ⟨hL0, hLB.trans (le_max_left BX BY)⟩, hsub⟩
  · obtain ⟨a, ha, L, ⟨hL0, hLB⟩, hsub⟩ := hZY y ((le_max_right R₀X R₀Y).trans_lt hy) k hk
    exact ⟨a, ha, L, ⟨hL0, hLB.trans (le_max_right BX BY)⟩, hsub⟩

private lemma newtonianPotential2D_decay_of_lower {ρ : Euclid2 → ℝ} {W : Set Euclid2} {c : ℝ}
    (hc : 0 < c) (hKW : tsupport ρ ⊆ W) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hdist : ∀ p ∈ Wᶜ, 1 < ‖p‖ → ∀ q ∈ tsupport ρ, c * ‖p‖ ≤ ‖p - q‖) :
    IsVeryModerateDecrease2D W (newtonianPotential2D ρ) ∧
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e20) ∧
    IsModerateDecrease2D W (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e21) := by
  let I : ℝ := ∫ q in tsupport ρ, |ρ q|
  have hI_nn : 0 ≤ I :=
    setIntegral_nonneg (isClosed_tsupport _).measurableSet fun _ _ ↦ abs_nonneg _
  have hρ_int : IntegrableOn (fun q ↦ |ρ q|) (tsupport ρ) :=
    hρ_cont.abs.continuousOn.integrableOn_compact hρ_supp
  have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport _).measurableSet
  have hvmd : IsVeryModerateDecrease2D W (newtonianPotential2D ρ) := by
    refine ⟨(I + 1) / c, by positivity, fun p hp hp1 ↦ ?_⟩
    have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    rw [newtonianPotential2D_eq_setIntegral, ← Real.norm_eq_abs]
    calc ‖∫ q in tsupport ρ, ρ q * ‖p - q‖⁻¹‖
        ≤ ∫ q in tsupport ρ, ‖ρ q * ‖p - q‖⁻¹‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in tsupport ρ, |ρ q| * (c * ‖p‖)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hρ_int.mul_const _)
            (ae_restrict_mem hK_meas |>.mono fun q hq ↦ by
              dsimp only
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_left
                (inv_anti₀ (mul_pos hc hp_pos) (hdist p hp hp1 q hq)) (abs_nonneg _))
      _ = I * (c * ‖p‖)⁻¹ := integral_mul_const _ _
      _ ≤ (I + 1) / c / ‖p‖ := by
          rw [show I * (c * ‖p‖)⁻¹ = (I / c) / ‖p‖ by ring]; gcongr; linarith
  have hder : ∀ v : Euclid2, ‖v‖ ≤ 1 →
      IsModerateDecrease2D W (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p v) := fun v hv ↦ by
    refine ⟨(I + 1) / c ^ 2, by positivity, fun p hp hp1 ↦ ?_⟩
    have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
    dsimp only
    rw [fderiv_newtonianPotential2D_apply hρ_cont hρ_supp (compl_subset_compl.mpr hKW hp) v,
      ← Real.norm_eq_abs]
    calc ‖∫ q in tsupport ρ, -ρ q * inner ℝ (p - q) v * (‖p - q‖ ^ 2) ^ (-(3 / 2 : ℝ))‖
        ≤ ∫ q in tsupport ρ,
            ‖-ρ q * inner ℝ (p - q) v * (‖p - q‖ ^ 2) ^ (-(3 / 2 : ℝ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in tsupport ρ, |ρ q| * (c * ‖p‖) ^ (-2 : ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hρ_int.mul_const _)
            (ae_restrict_mem hK_meas |>.mono fun q hq ↦ by
              have hpq_pos : 0 < ‖p - q‖ := (mul_pos hc hp_pos).trans_le (hdist p hp hp1 q hq)
              have h1 : |inner ℝ (p - q) v| ≤ ‖p - q‖ := (abs_real_inner_le_norm (p - q) v).trans
                (mul_le_of_le_one_right (norm_nonneg _) hv)
              have h2 : (‖p - q‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖p - q‖ ^ (-3 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
              have h3 : ‖p - q‖ * ‖p - q‖ ^ (-3 : ℝ) = ‖p - q‖ ^ (-2 : ℝ) := by
                calc ‖p - q‖ * ‖p - q‖ ^ (-3 : ℝ)
                    = ‖p - q‖ ^ (1 : ℝ) * ‖p - q‖ ^ (-3 : ℝ) := by rw [Real.rpow_one]
                  _ = ‖p - q‖ ^ (-2 : ℝ) := by rw [← Real.rpow_add hpq_pos]; norm_num
              have h4 : ‖p - q‖ ^ (-2 : ℝ) ≤ (c * ‖p‖) ^ (-2 : ℝ) := by
                rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity) (by
                  simpa [Real.rpow_two] using
                    pow_le_pow_left₀ (by positivity) (hdist p hp hp1 q hq) 2)
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |inner ℝ (p - q) v| * (‖p - q‖ ^ 2) ^ (-(3 / 2 : ℝ))
                  ≤ ‖p - q‖ * ‖p - q‖ ^ (-3 : ℝ) := by
                      rw [h2]
                      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
                _ = ‖p - q‖ ^ (-2 : ℝ) := h3
                _ ≤ (c * ‖p‖) ^ (-2 : ℝ) := h4)
      _ = I * (c * ‖p‖) ^ (-2 : ℝ) := integral_mul_const _ _
      _ ≤ (I + 1) / c ^ 2 / ‖p‖ ^ 2 := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two,
            show I * ((c * ‖p‖) ^ 2)⁻¹ = (I / c ^ 2) / ‖p‖ ^ 2 by ring]; gcongr; linarith
  have he20 : ‖e20‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), e20_def, norm_vec2_sq]; norm_num
  have he21 : ‖e21‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), e21_def, norm_vec2_sq]; norm_num
  exact ⟨hvmd, hder e20 he20, hder e21 he21⟩

/-- Lemma `\label{example}`, part 2a: If $\rho \ge 0$ is continuous, nonzero, and supported in
`Metric.ball 0 (R₀ / 2)` for $R_0 > 0$, then `newtonianPotential2D ρ` is quasi-normal outside
`Metric.closedBall 0 R₀`. -/
theorem newtonianPotential2D_isQuasiNormal2D_closedBall {ρ : Euclid2 → ℝ} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ q : Euclid2, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hsub : tsupport ρ ⊆ Metric.ball 0 (R₀ / 2)) :
    IsQuasiNormal2D (Metric.closedBall 0 R₀) (newtonianPotential2D ρ) := by
  have hKW : tsupport ρ ⊆ Metric.closedBall 0 R₀ := hsub.trans fun q hq ↦ by
    have h1 : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖q‖ ≤ R₀)
  obtain ⟨hvmd, hdx, hdy⟩ := newtonianPotential2D_decay_of_lower (c := 1 / 2) (by norm_num)
    hKW hρ_cont hρ_supp fun p hp _ q hq ↦ by
      have hpR : R₀ < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hqR : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hq
      linarith [norm_sub_norm_le p q]
  exact newtonianPotential2D_isQuasiNormal2D_of_decay hρ_cont hρ_supp hρ_nonneg hρ_ne
    Metric.isClosed_closedBall Metric.isBounded_closedBall hKW hvmd hdx hdy

/-- Lemma 0.8, part 2b: If $\rho \ge 0$ is continuous, nonzero, and
satisfies `tsupport ρ ⊆ Metric.ball 0 1`, then `newtonianPotential2D ρ` is quasi-normal outside
`tsupport ρ`. -/
theorem newtonianPotential2D_isQuasiNormal2D {ρ : Euclid2 → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ q : Euclid2, 0 ≤ ρ q) (hρ_ne : ρ ≠ 0)
    (hsub : tsupport ρ ⊆ Metric.ball 0 1) :
    IsQuasiNormal2D (tsupport ρ) (newtonianPotential2D ρ) := by
  obtain ⟨q₀, δ, hδ, _, _, hball⟩ :=
    exists_ball_pos_of_continuous_nonneg_ne_zero hρ_cont hρ_nonneg hρ_ne
  have hKne : (tsupport ρ).Nonempty := ⟨q₀, (hball q₀ (Metric.mem_ball_self hδ)).2⟩
  obtain ⟨q₁, hq₁K, hmax⟩ := hρ_supp.exists_isMaxOn hKne continuous_norm.continuousOn
  have hq₁_lt : ‖q₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hq₁K
  obtain ⟨hvmd, hdx, hdy⟩ := newtonianPotential2D_decay_of_lower (sub_pos.mpr hq₁_lt)
    Subset.rfl hρ_cont hρ_supp fun p _ hp1 q hq ↦ by
      have htri := norm_sub_norm_le p q
      have hqn : ‖q‖ ≤ ‖q₁‖ := isMaxOn_iff.mp hmax q hq
      nlinarith [norm_nonneg q₁]
  exact newtonianPotential2D_isQuasiNormal2D_of_decay hρ_cont hρ_supp hρ_nonneg hρ_ne
    (isClosed_tsupport _) hρ_supp.isBounded Subset.rfl hvmd hdx hdy

/-- Negating a 1D function analytic at infinity preserves `IsAnalyticAtInfinity`. -/
lemma isAnalyticAtInfinity_neg {W₁ : Set ℝ} {g : ℝ → ℝ} (hg : IsAnalyticAtInfinity W₁ g) :
    IsAnalyticAtInfinity W₁ (fun t ↦ -g t) := by
  obtain ⟨h1, h2, h3, ⟨ε₁, hε₁, a, ha⟩, ⟨ε₂, hε₂, b, hb⟩⟩ := hg
  refine ⟨h1, h2, h3.neg,
    ⟨ε₁, hε₁, fun n ↦ -a n, fun x hx ↦ ⟨(ha x hx).1,
      (ha x hx).2.1.congr (fun n ↦ by simp only [Real.norm_eq_abs, neg_mul, abs_neg]),
      by dsimp only; rw [(ha x hx).2.2, ← tsum_neg]; exact tsum_congr fun n ↦ by ring⟩⟩,
    ⟨ε₂, hε₂, fun n ↦ -b n, fun x hx ↦ ⟨(hb x hx).1,
      (hb x hx).2.1.congr (fun n ↦ by simp only [Real.norm_eq_abs, neg_mul, abs_neg]),
      by dsimp only; rw [(hb x hx).2.2, ← tsum_neg]; exact tsum_congr fun n ↦ by ring⟩⟩⟩

/-- Negating a 2D quasi-normal function preserves `IsQuasiNormal2D`. -/
lemma isQuasiNormal2D_neg {W : Set Euclid2} {f : Euclid2 → ℝ}
    (hf : IsQuasiNormal2D W f) : IsQuasiNormal2D W (fun p ↦ -f p) := by
  obtain ⟨hWc, hWb, hsm, hXa, hYa, ⟨C₀, hC₀, hvmd⟩, ⟨C₁, hC₁, hdx⟩, ⟨C₂, hC₂, hdy⟩,
    ⟨R₀, hR₀, B, hB, hZX, hZY⟩⟩ := hf
  have hfd_neg : ∀ v p, p ∈ Wᶜ → fderiv ℝ (fun q ↦ -f q) p v = -fderiv ℝ f p v := fun v p _ ↦ by
    change fderiv ℝ (-f) p v = _; rw [fderiv_neg]; rfl
  refine ⟨hWc, hWb, hsm.neg, fun x ↦ isAnalyticAtInfinity_neg (hXa x),
    fun y ↦ isAnalyticAtInfinity_neg (hYa y),
    ⟨C₀, hC₀, fun p hp hp1 ↦ by simpa using hvmd p hp hp1⟩,
    ⟨C₁, hC₁, fun p hp hp1 ↦ by dsimp only; rw [hfd_neg e20 p hp, abs_neg]; exact hdx p hp hp1⟩,
    ⟨C₂, hC₂, fun p hp hp1 ↦ by dsimp only; rw [hfd_neg e21 p hp, abs_neg]; exact hdy p hp hp1⟩,
    R₀, hR₀, B, hB, fun x hx k hk ↦ ?_, fun y hy k hk ↦ ?_⟩
  · obtain ⟨a, ha, L, hL, hsub⟩ := hZX x hx k hk
    refine ⟨a, ha, L, hL, fun y ⟨hyW, hyz⟩ ↦ hsub ⟨hyW, ?_⟩⟩
    change iteratedDeriv k (-sliceX2 f x) y = 0 at hyz
    rw [iteratedDeriv_neg] at hyz; exact neg_eq_zero.mp hyz
  · obtain ⟨a, ha, L, hL, hsub⟩ := hZY y hy k hk
    refine ⟨a, ha, L, hL, fun x ⟨hxW, hxz⟩ ↦ hsub ⟨hxW, ?_⟩⟩
    change iteratedDeriv k (-sliceY2 f y) x = 0 at hxz
    rw [iteratedDeriv_neg] at hxz; exact neg_eq_zero.mp hxz

/-- Lemma `\label{example}`, part 3: If $\rho : \mathbb{R}^2 \to \mathbb{R}$ is smooth and
compactly supported (including $\rho \neq 0$ as stated in the paper), then `newtonianPotential2D ρ`
is globally quasi-split normal ($W = \emptyset$). -/
theorem newtonianPotential2D_isQuasiSplitNormal2D {ρ : Euclid2 → ℝ}
    (hρ_smooth : ContDiff ℝ ∞ ρ) (hρ_supp : HasCompactSupport ρ) :
    IsQuasiSplitNormal2D ∅ (newtonianPotential2D ρ) := by
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  obtain ⟨M₀, hKM₀⟩ := hρ_supp.isBounded.subset_ball 0
  let M : ℝ := max M₀ 2
  have hKM : tsupport ρ ⊆ Metric.ball 0 M := fun q hq ↦ by
    have hlt : ‖q‖ < M₀ := by simpa [Metric.mem_ball, dist_zero_right] using hKM₀ hq
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hlt (le_max_left M₀ 2)
  let f := newtonianPotential2D ρ
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro p₀
    let R : ℝ := ‖p₀‖ + 1; let K_R : Set Euclid2 := Metric.closedBall 0 (M + R)
    let μ : Measure Euclid2 := volume.withDensity (fun z : Euclid2 ↦ ENNReal.ofReal ‖z‖⁻¹)
    have hμ_fin : μ K_R ≠ ⊤ := by
      rw [withDensity_apply _ measurableSet_closedBall]
      have hfin2 : (Module.finrank ℝ Euclid2 : ℝ) = 2 := by simp
      have hint := (TauCeti.integrableOn_norm_rpow_ball (E := Euclid2) (mu := volume)
        (s := -1) (by rw [hfin2]; norm_num) (R := M + R + 1)).setLIntegral_lt_top
      have hsub : K_R ⊆ Metric.ball (0 : Euclid2) (M + R + 1) := fun z hz ↦ by
        have h : ‖z‖ ≤ M + R := by simpa [K_R, Metric.mem_closedBall, dist_zero_right] using hz
        simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖z‖ < M + R + 1)
      have hle1 : ∫⁻ z in K_R, ENNReal.ofReal ‖z‖⁻¹ ≤
          ∫⁻ z in Metric.ball (0 : Euclid2) (M + R + 1), ENNReal.ofReal ‖z‖⁻¹ :=
        lintegral_mono_set hsub
      have heq2 : ∫⁻ z in Metric.ball (0 : Euclid2) (M + R + 1), ENNReal.ofReal ‖z‖⁻¹ =
          ∫⁻ z in Metric.ball (0 : Euclid2) (M + R + 1), ENNReal.ofReal (‖z‖ ^ (-1 : ℝ)) :=
        setLIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [Real.rpow_neg_one]
      exact ((hle1.trans_eq heq2).trans_lt hint).ne
    have hF_eq : EqOn f (fun p ↦ ∫ z in K_R, ρ (p - z) ∂μ) (Metric.ball 0 R) := fun p hp ↦ by
      dsimp [f, newtonianPotential2D_def]
      rw [← integral_sub_left_eq_self (fun q ↦ ρ q * ‖p - q‖⁻¹) volume p]
      simp_rw [sub_sub_cancel]
      have hcomp0 : ∀ z ∈ K_Rᶜ, ρ (p - z) * ‖z‖⁻¹ = 0 := fun z hz ↦ by
        have hz_gt : M + R < ‖z‖ := by
          simpa [K_R, Metric.mem_closedBall, dist_zero_right] using hz
        have hp_lt : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hp
        have hnz : p - z ∉ tsupport ρ := fun hm ↦ by
          have hpm : ‖p - z‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hKM hm
          rw [norm_sub_rev] at hpm; linarith [norm_sub_norm_le z p]
        simp [image_eq_zero_of_notMem_tsupport hnz]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun z ↦ ρ (p - z))
          measurableSet_closedBall]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)), smul_eq_mul, mul_comm]
    have hf_ball : ContDiffOn ℝ ∞ f (Metric.ball 0 R) :=
      (contDiffOn_integral_of_continuousOn_iteratedFDeriv (F := fun p z ↦ ρ (p - z))
        Metric.isOpen_ball (isCompact_closedBall 0 (M + R)) hμ_fin
        (hρ_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
        (fun _ _ ↦ (hρ_smooth.comp (contDiff_id.sub contDiff_const)).contDiffOn) fun m ↦ by
          have hm : Continuous (iteratedFDeriv ℝ m ρ) := continuous_iff_continuousAt.mpr fun x ↦
            ((ContinuousOn.continuousOn_iteratedFDeriv hρ_smooth.contDiffOn isOpen_univ (by simp))
              x (mem_univ x)).continuousAt (isOpen_univ.mem_nhds (mem_univ x))
          refine (hm.comp (continuous_fst.sub continuous_snd)).continuousOn.congr fun pz _ ↦ ?_
          change iteratedFDeriv ℝ m (fun x ↦ ρ (x - pz.2)) pz.1 =
            iteratedFDeriv ℝ m ρ (pz.1 - pz.2)
          exact iteratedFDeriv_comp_sub _ _ _).congr hF_eq
    exact hf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (by
      simp [Metric.mem_ball, dist_zero_right, R]))
  let R₀ : ℝ := 2 * M + 1
  have hR₀ : 0 < R₀ := by positivity
  have hsub_R₀ : tsupport ρ ⊆ Metric.ball 0 (R₀ / 2) := hKM.trans fun q hq ↦ by
    have : ‖q‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hq
    simpa [Metric.mem_ball, dist_zero_right, R₀] using (by linarith : ‖q‖ < (2 * M + 1) / 2)
  obtain ⟨⟨C₀, hC₀, hvmd_out⟩, ⟨C₁, hC₁, hdx_out⟩, ⟨C₂, hC₂, hdy_out⟩⟩ :=
    newtonianPotential2D_decay_of_lower (W := Metric.closedBall 0 R₀) (c := 1 / 2) (by norm_num)
      (hsub_R₀.trans fun q hq ↦ by
        have : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hq
        simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖q‖ ≤ R₀))
      hρ_cont hρ_supp fun p hp _ q hq ↦ by
        have hpR : R₀ < ‖p‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
        have hqR : ‖q‖ < R₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hsub_R₀ hq
        linarith [norm_sub_norm_le p q]
  have hmod_ext : ∀ (n : ℕ) (g : Euclid2 → ℝ) (Cg : ℝ), 0 < Cg →
      (∀ p ∈ (Metric.closedBall (0 : Euclid2) R₀)ᶜ, 1 < ‖p‖ → |g p| ≤ Cg / ‖p‖ ^ n) →
      Continuous g → ∃ C > 0, ∀ p : Euclid2, 1 < ‖p‖ → |g p| ≤ C / ‖p‖ ^ n :=
    fun n g Cg _ hg_out hg_cont ↦ by
      obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (0 : Euclid2) R₀).exists_bound_of_continuousOn
        hg_cont.continuousOn
      refine ⟨max Cg (max Bg 0 * R₀ ^ n) + 1, by positivity, fun p hp1 ↦ ?_⟩
      by_cases hpR : R₀ < ‖p‖
      · exact (hg_out p (by simpa [Metric.mem_closedBall, dist_zero_right] using hpR) hp1).trans
          (div_le_div_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
      · push Not at hpR
        have hpB : |g p| ≤ max Bg 0 := by
          have hb := hBg p (by simpa [Metric.mem_closedBall, dist_zero_right] using hpR)
          rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
        rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hp1) n)]
        calc |g p| * ‖p‖ ^ n ≤ max Bg 0 * R₀ ^ n :=
              mul_le_mul hpB (pow_le_pow_left₀ (norm_nonneg _) hpR n) (by positivity)
                (le_max_right _ _)
          _ ≤ max Cg (max Bg 0 * R₀ ^ n) + 1 :=
              (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C₀', hC₀', hvmd_p⟩ := hmod_ext 1 f C₀ hC₀
    (fun p hp hp1 ↦ by simpa using hvmd_out p hp hp1) hf_smooth.continuous
  obtain ⟨C₁', hC₁', hdx_p⟩ := hmod_ext 2 _ C₁ hC₁ hdx_out
    ((hf_smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C₂', hC₂', hdy_p⟩ := hmod_ext 2 _ C₂ hC₂ hdy_out
    ((hf_smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
  have hX_ana : ∀ x, IsAnalyticAtInfinity (sliceSetX2 ∅ x) (sliceX2 f x) := fun x ↦ by
    have hsmX : ContDiffOn ℝ ∞ (sliceY2 (newtonianPotential2D (ρ ∘ swap2)) x)
        (sliceSetY2 ∅ x)ᶜ := by
      rw [← sliceX2_newtonianPotential2D]
      exact (hf_smooth.comp (contDiff_vec2_right x)).contDiffOn
    have hset : sliceSetX2 (∅ : Set Euclid2) x = sliceSetY2 ∅ x := by
      ext; simp [sliceSetX2_def, sliceSetY2_def]
    rw [sliceX2_newtonianPotential2D, hset]
    exact sliceY2_isAnalyticAtInfinity_newtonianPotential2D (hρ_cont.comp swap2.continuous)
      (by rw [HasCompactSupport, tsupport_comp_swap2]
          exact swap2.toHomeomorph.isCompact_preimage.mpr hρ_supp)
      isClosed_empty Bornology.isBounded_empty x hsmX
  let ψ : Euclid2 → ℝ := fun q ↦ max 0 (1 - ‖q‖)
  let ρs : ℝ → Euclid2 → ℝ := fun s q ↦ max (s * ρ q) 0 + ψ q
  have hM2 : 2 ≤ M := le_max_right _ _
  have hsupp_s_sub : ∀ s : ℝ, Function.support (ρs s) ⊆ tsupport ρ ∪ Metric.closedBall 0 1 :=
    fun s q hq ↦ by
      by_cases h1 : q ∈ tsupport ρ
      · exact Or.inl h1
      · refine Or.inr ?_
        have hρ0 : ρ q = 0 := image_eq_zero_of_notMem_tsupport h1
        have hψ0 : ψ q ≠ 0 := by intro h; exact hq (by simp [ρs, hρ0, h])
        have hq1 : ‖q‖ ≤ 1 := by
          by_contra hlt; push Not at hlt; exact hψ0 (max_eq_left (by linarith))
        simpa [Metric.mem_closedBall, dist_zero_right] using hq1
  have hsupp_s : ∀ s : ℝ, HasCompactSupport (ρs s) := fun s ↦
    HasCompactSupport.of_support_subset_isCompact (hρ_supp.union (isCompact_closedBall 0 1))
      (hsupp_s_sub s)
  have hbranch :
      ∀ s : ℝ, IsQuasiNormal2D (Metric.closedBall 0 R₀) (newtonianPotential2D (ρs s)) :=
    fun s ↦ by
      have hts_sub : tsupport (ρs s) ⊆ Metric.ball 0 (R₀ / 2) :=
        (closure_minimal (hsupp_s_sub s)
          ((isClosed_tsupport _).union Metric.isClosed_closedBall)).trans
          (by rintro q (hq | hq)
              · exact hsub_R₀ hq
              · have hq1 : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
                simpa [Metric.mem_ball, dist_zero_right, R₀] using
                  (by linarith : ‖q‖ < (2 * M + 1) / 2))
      have hne_s : ρs s ≠ 0 := fun h ↦ by
        have h0 := congr_fun h 0; simp only [Pi.zero_apply] at h0
        have hψ0 : ψ 0 = 1 := by simp [ψ]
        have hge : 1 ≤ ρs s 0 := by dsimp [ρs]; linarith [le_max_right (s * ρ 0) 0]
        linarith
      exact newtonianPotential2D_isQuasiNormal2D_closedBall hR₀ (by fun_prop) (hsupp_s s)
        (fun q ↦ add_nonneg (le_max_right _ _) (le_max_left _ _)) hne_s hts_sub
  refine ⟨isClosed_empty, Bornology.isBounded_empty, hf_smooth.contDiffOn, hX_ana,
    fun y ↦ sliceY2_isAnalyticAtInfinity_newtonianPotential2D hρ_cont hρ_supp
      isClosed_empty Bornology.isBounded_empty y
      (hf_smooth.comp (contDiff_vec2_left y)).contDiffOn,
    ⟨C₀', hC₀', fun p _ hp1 ↦ by simpa using hvmd_p p hp1⟩,
    ⟨C₁', hC₁', fun p _ hp1 ↦ hdx_p p hp1⟩, ⟨C₂', hC₂', fun p _ hp1 ↦ hdy_p p hp1⟩,
    R₀, hR₀, newtonianPotential2D (ρs 1), fun p ↦ -newtonianPotential2D (ρs (-1)) p,
    hbranch 1, isQuasiNormal2D_neg (hbranch (-1)), fun p _ ↦ ?_⟩
  dsimp only [f, newtonianPotential2D_def]
  have heq : (fun q ↦ ρ q * ‖p - q‖⁻¹) =
      fun q ↦ ρs 1 q * ‖p - q‖⁻¹ - ρs (-1) q * ‖p - q‖⁻¹ := funext fun q ↦ by
    dsimp [ρs]; rcases le_or_gt 0 (ρ q) with h | h
    · rw [one_mul, neg_one_mul, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [one_mul, neg_one_mul, max_eq_right h.le, max_eq_left (by linarith)]; ring
  rw [heq, integral_sub (integrable_newtonianKernel (by fun_prop) (hsupp_s 1) p)
    (integrable_newtonianKernel (by fun_prop) (hsupp_s (-1)) p)]
  ring

end Papers.arxiv_2403_09584
