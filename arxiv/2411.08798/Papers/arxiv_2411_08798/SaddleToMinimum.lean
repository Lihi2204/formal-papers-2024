module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2411_08798.EquiangularCurvature

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Saddle-to-Minimum Transition for Equiangular Multi-Index Models

Formalizes Section 3 and Appendix C
(`\label{sec:app-saddle-to-min}`, and the $k = 3$ non-equiangular counterexample) of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`).

## Main declarations

* `criticalBeta`, `thm_saddle_min`, `thm_saddle_min_normHermite`, `thm_saddle_min_poly`: sharp
  curvature transition of $\bar{w}$ between a strict saddle
  ($\beta < \frac{p^* - 2}{k + p^* - 2}$, $k \ge 2$, $k < \dim E$) and a strict local minimum on
  `Metric.sphere (0 : E) 1` ($\frac{P - 2}{k + P - 2} < \beta \le 1$), with sharp critical
  threshold $\beta_c = \frac{p^* - 2}{k + p^* - 2}$ for $\sigma^* = h_{p^*}$ and general degree-$P$
  polynomial activations `q : Polynomial ℝ` (`dualSphereLoss_poly_eq_dualLossTrunc`).
* `not_fixedPoint_avgVec_nonEquiangular_k3`, `not_fixedPoint_avgVec_nonEquiangular_k3_of_indep`,
  `isSphericalFixedPoint_avgVec_singular_k3`: for $k = 3$ and $\sigma = \sigma^* = h_3$,
  $\bar{w}$ fails to be a spherical fixed point whenever $\beta_1 \neq \beta_2$ and the Gram
  matrix is non-collinear ($1 + \beta_1 \neq 2 \beta_2^2$), realized concretely at
  $\beta_1 = 0, \beta_2 = 1/2$ in $\mathbb{R}^3$.

## Source correspondence

`aistats.tex` (`arXiv:2411.08798v1`): Section 3 and Appendix C
(`\label{sec:app-saddle-to-min}`, and lines 1138–1147).

## Formalization Notes

* In `thm:saddle-min` / `thm:saddle-min-app`, the strict-saddle regime requires multi-index
  multiplicity $k \ge 2$: for $k = 1$, $\mathrm{span}(v_1) \cap \bar{w}^\perp = \{0\}$ has
  dimension $k - 1 = 0$, and $\bar{w} = v_1$ is a minimum rather than a saddle.
* In the Appendix C $k = 3$ remark (L1138–1147), non-parallelism of $\nabla L(\bar{w})$ and
  $\bar{w}$ for $\beta_1 \neq \beta_2$ requires the index Gram matrix not to satisfy the
  degenerate collinearity relation $1 + \beta_1 = 2 \beta_2^2$ (automatic when $v_1, v_2, v_3$
  are linearly independent); at the singular boundary $\beta_1 = 0, \beta_2 = 1 / \sqrt{2}$,
  $v_1 + v_2 = \sqrt{2} v_3$ makes $\bar{w}$ a spherical fixed point
  (`isSphericalFixedPoint_avgVec_singular_k3`).
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Private Helpers -/

section Helpers

private lemma one_add_beta_mul_sub_pos' {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    0 < 1 + β * ((k : ℝ) - 1) := by
  linarith [mul_nonneg hβ0 (sub_nonneg.mpr (Nat.one_le_cast.mpr hk))]

private lemma hasGradientAt_dualSphereLoss_complete {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {σ σ_star : ℝ → ℝ} {v : Fin k → E}
    {C : ℝ} {w : E} {g₀ : EuclideanSpace ℝ (Fin k)}
    (hg₀ : HasGradientAt (fun x : EuclideanSpace ℝ (Fin k) ↦ dualLoss σ σ_star k C x.ofLp)
      g₀ (WithLp.toLp 2 (projVec v w))) :
    HasGradientAt (dualSphereLoss σ σ_star v C) (∑ j : Fin k, g₀.ofLp j • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg₀ ⊢
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ∑ j : Fin k, (innerSL ℝ (v j)).smulRight (EuclideanSpace.single j (1 : ℝ))
  have hP_eq : ∀ x : E, P x = WithLp.toLp 2 (projVec v x) := fun x ↦ by
    ext i; simp [P, Pi.single_apply]
  have hcomp : HasFDerivAt (dualSphereLoss σ σ_star v C)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k)) g₀).comp P) w :=
    ((hP_eq w).symm ▸ hg₀).comp w P.hasFDerivAt |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [hP_eq x])
  refine hcomp.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hP_eq dx,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_inner, real_inner_smul_left,
    projVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Helpers

/-! ### Saddle-to-Minimum Transition Theorem -/

section SaddleToMinimum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Critical correlation threshold $\beta_c = \frac{p^* - 2}{k + p^* - 2}$ separating the
strict-saddle and local-minimum regimes for single-mode degree-$p^*$ targets. -/
noncomputable def criticalBeta (k p_star : ℕ) : ℝ :=
  ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2)

/-- Definitional expansion of `criticalBeta`. -/
theorem criticalBeta_def (k p_star : ℕ) :
    criticalBeta k p_star = ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2) := by
  rfl

/-- Pointwise evaluation of `criticalBeta`. -/
@[simp, grind =]
theorem criticalBeta_apply (k p_star : ℕ) :
    criticalBeta k p_star = ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2) := by
  rfl

/-- For $k \ge 1$ and $p^* \ge 3$, the critical threshold $\beta_c$ lies strictly in $(0, 1)$. -/
theorem criticalBeta_mem_Ioo {k p_star : ℕ} (hk : 1 ≤ k) (hp3 : 3 ≤ p_star) :
    criticalBeta k p_star ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [criticalBeta_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp_cast : (3 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp3
  have hden_pos : 0 < (k : ℝ) + (p_star : ℝ) - 2 := by linarith
  exact ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

private lemma finrank_span_orth_avgVec {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} {β : ℝ}
    (hequi : IsEquiangularFrame v β) (hβ1 : β < 1) :
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v) ⊓
      (Submodule.span ℝ ({avgVec v} : Set E))ᗮ) = k - 1 := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hlin : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_posDef_gram (equiangular_gram_posDef hequi hβ1)
  have hS_fin : Module.Finite ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have hS_dim : Module.finrank ℝ S = k := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  let φ : S →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪avgVec v, x.1⟫_ℝ
      map_add' := fun x y ↦ inner_add_right _ _ _
      map_smul' := fun r x ↦ by simp [real_inner_smul_right] }
  have havg_mem : avgVec v ∈ S := by
    rw [avgVec_def]
    exact S.smul_mem _ (S.sum_mem fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩)
  have hφ_surj : Function.Surjective φ := fun r ↦
    ⟨⟨r • avgVec v, S.smul_mem r havg_mem⟩,
      by simp [φ, real_inner_smul_right, norm_avgVec_eq_one hk hequi]⟩
  have hrank_ker : Module.finrank ℝ (LinearMap.ker φ) = k - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hS_dim] at hsum
    omega
  let W : Submodule ℝ E := S ⊓ (Submodule.span ℝ ({avgVec v} : Set E))ᗮ
  have hequiv : LinearMap.ker φ ≃ₗ[ℝ] W :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, (Submodule.mem_orthogonal' _ _).mpr fun u hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hx0 : ⟪avgVec v, x.1.1⟫_ℝ = 0 := LinearMap.mem_ker.mp x.2
        rw [real_inner_smul_right, real_inner_comm, hx0, mul_zero]⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr (by
        change ⟪avgVec v, y.1⟫_ℝ = 0
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp y.2.2 _ (Submodule.subset_span rfl))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← hequiv.finrank_eq, hrank_ker]

/-- **Saddle-to-Minimum Transition (`thm:saddle-min`, `thm:saddle-min-app`)**:
1. **Local minimum regime**: if $\frac{P - 2}{k + P - 2} < \beta$ ($k \ge 1$), then $\bar{w}$ is a
   spherical fixed point (when `[CompleteSpace E]`), a strict local minimum of `dualLossTrunc ∘
   projVec` on `Metric.sphere (0 : E) 1`, and has strictly positive second derivative and strict
   1D local minimum at $\theta = 0$ along every unit tangent great circle $v_{\mathrm{dir}} \perp
   \bar{w}$.
2. **Strict saddle regime**: if $k \ge 2$, $k < \mathrm{finrank}\;\mathbb{R}\;E$, and
   $\beta < \frac{p^* - 2}{k + p^* - 2}$, then the subspace
   $\mathrm{span}(v) \cap (\mathbb{R}\bar{w})^\perp$ has dimension $k - 1 \ge 1$, every unit
   direction in it has strictly negative second derivative (strict local maximum at $\theta = 0$),
   there exists a unit direction in it realizing negative curvature, and there exists a unit
   direction $v^\perp \perp \mathrm{span}(v)$ with strictly positive second derivative (strict
   local minimum at $\theta = 0$). -/
theorem thm_saddle_min {c : ℕ → ℝ} {p_star P : ℕ} (hp2 : 2 ≤ p_star) (hpP : p_star ≤ P)
    (hc_pstar : 0 < c p_star) (hc_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p) (C : ℝ)
    {k : ℕ} {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β) :
    (∀ (hk : 1 ≤ k), ((P : ℝ) - 2) / ((k : ℝ) + (P : ℝ) - 2) < β →
      (∀ [CompleteSpace E],
        IsSphericalFixedPoint (fun w' ↦ dualLossTrunc c p_star P k C (projVec v w')) (avgVec v)) ∧
      IsLocalMin (fun w : Metric.sphere (0 : E) 1 ↦
        dualLossTrunc c p_star P k C (projVec v (w : E)))
        ⟨avgVec v, mem_sphere_zero_iff_norm.mpr (norm_avgVec_eq_one hk hequi)⟩ ∧
      (∃ δ > 0, ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
        dualLossTrunc c p_star P k C (projVec v (avgVec v)) <
          dualLossTrunc c p_star P k C (projVec v w)) ∧
      (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
        0 < deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 ∧
        (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          greatCircleLoss c p_star P v C v_dir 0 < greatCircleLoss c p_star P v C v_dir θ) ∧
        IsLocalMin (greatCircleLoss c p_star P v C v_dir) 0)) ∧
    (∀ [FiniteDimensional ℝ E], 2 ≤ k → k < Module.finrank ℝ E →
      β < ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2) →
        Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v) ⊓
          (Submodule.span ℝ ({avgVec v} : Set E))ᗮ) = k - 1 ∧
        (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
          v_dir ∈ Submodule.span ℝ (Set.range v) →
            deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0 ∧
            (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
              greatCircleLoss c p_star P v C v_dir θ < greatCircleLoss c p_star P v C v_dir 0)) ∧
        (∃ v_dir : E, ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0 ∧
          v_dir ∈ Submodule.span ℝ (Set.range v) ∧
          deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0) ∧
        (∃ v_perp : E, ‖v_perp‖ = 1 ∧ v_perp ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧
          ⟪avgVec v, v_perp⟫_ℝ = 0 ∧
          0 < deriv (deriv (greatCircleLoss c p_star P v C v_perp)) 0 ∧
          (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
            greatCircleLoss c p_star P v C v_perp 0 <
              greatCircleLoss c p_star P v C v_perp θ))) := by
  refine ⟨?_, ?_⟩
  · intro hk hβ_gt
    obtain ⟨hloc_sph, hstrict_sph⟩ :=
      sphere_local_min_of_beta_gt hk hp2 hpP hc_pstar hc_nn C hequi hβ_gt
    refine ⟨?_, hloc_sph, hstrict_sph, fun v_dir hv_dir horth ↦ ?_⟩
    · intro _
      exact isSphericalFixedPoint_dualLossTrunc_avgVec c p_star P hk hequi C
    · have hsq_le := (equiangular_sum_inner_sq_bounds hequi hv_dir horth).2
      have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hp2.trans hpP)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hP_den : 0 < (k : ℝ) + (P : ℝ) - 2 := by linarith
      have hβP : ((P : ℝ) - 1) * (1 - β) < 1 + β * ((k : ℝ) - 1) := by
        have hmul := (div_lt_iff₀ hP_den).mp hβ_gt; nlinarith
      have hlt : ((P : ℝ) - 1) * ∑ j : Fin k, ⟪v_dir, v j⟫_ℝ ^ 2 < 1 + β * ((k : ℝ) - 1) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq_le (by linarith)) hβP
      have hd2_pos := secondDeriv_pos_of_sum_sq_lt hk hp2 hpP hc_pstar hc_nn C hequi hlt
      have hmin := greatCircle_local_min_of_d2_pos hequi C horth hd2_pos
      exact ⟨hd2_pos, hmin.1, hmin.2⟩
  · intro _ hk2 hdim hβ_lt
    have hk1 : 1 ≤ k := by omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hp_ge2 : (2 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp2
    have hp_den : 0 < (k : ℝ) + (p_star : ℝ) - 2 := by linarith
    have hβ1 : β < 1 := hβ_lt.trans ((div_lt_one hp_den).mpr (by linarith))
    have hβ_pstar : 1 + β * ((k : ℝ) - 1) < ((p_star : ℝ) - 1) * (1 - β) := by
      have hmul := (lt_div_iff₀ hp_den).mp hβ_lt; nlinarith
    have hα_pos : 0 < Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos' hk1 hequi.1) (by linarith))
    have hneg_all : ∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
        v_dir ∈ Submodule.span ℝ (Set.range v) →
          deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0 ∧
          (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
            greatCircleLoss c p_star P v C v_dir θ < greatCircleLoss c p_star P v C v_dir 0) := by
      intro v_dir hv_dir horth hmem
      have hsq_eq := equiangular_sum_inner_sq_of_mem_span hequi hv_dir horth hmem
      have hd2_neg : deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0 := by
        rw [secondDeriv_greatCircleLoss_zero]
        have hneg_sum : 0 < ∑ p ∈ Finset.Icc p_star P,
            -(c p * (p : ℝ) * ∑ j : Fin k,
              (-((p : ℝ) - 1) * ⟪avgVec v, v j⟫_ℝ ^ (p - 2) * ⟪v_dir, v j⟫_ℝ ^ 2 +
                ⟪avgVec v, v j⟫_ℝ ^ p)) := by
          refine Finset.sum_pos' (fun p hp_mem ↦ ?_) ⟨p_star, Finset.mem_Icc.mpr ⟨le_rfl, hpP⟩, ?_⟩
          · have hp_ge_pstar : (p_star : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Finset.mem_Icc.mp hp_mem).1
            rw [mode_curvature_eq hk1 (hp2.trans (Finset.mem_Icc.mp hp_mem).1) hequi v_dir, hsq_eq,
              neg_nonneg]
            have hle : ((p_star : ℝ) - 1) * (1 - β) ≤ ((p : ℝ) - 1) * (1 - β) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hβ1).le
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (hc_nn p hp_mem) (Nat.cast_nonneg p))
              (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hα_pos.le _) (by linarith))
          · rw [mode_curvature_eq hk1 hp2 hequi v_dir, hsq_eq, neg_pos]
            exact mul_neg_of_pos_of_neg (mul_pos hc_pstar (by linarith))
              (mul_neg_of_pos_of_neg (pow_pos hα_pos _) (by linarith))
        rw [Finset.sum_neg_distrib] at hneg_sum; linarith
      exact ⟨hd2_neg, greatCircle_local_max_of_d2_neg hequi C horth hd2_neg⟩
    have hex_neg : ∃ v_dir : E, ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0 ∧
        v_dir ∈ Submodule.span ℝ (Set.range v) ∧
        deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0 := by
      let i₀ : Fin k := ⟨0, by omega⟩
      let i₁ : Fin k := ⟨1, by omega⟩
      let z : E := v i₀ - v i₁
      have hz_sq : ‖z‖ ^ 2 = 2 * (1 - β) := by
        rw [norm_sub_sq_real, hequi.2.2.1 i₀, hequi.2.2.1 i₁, hequi.2.2.2 i₀ i₁ (by simp [i₀, i₁])]
        ring
      have hz_pos : 0 < ‖z‖ := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) (norm_nonneg z)] at hz_sq; linarith [sub_pos.mpr hβ1]
      let v_dir : E := ‖z‖⁻¹ • z
      have hv_norm : ‖v_dir‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
          inv_mul_cancel₀ hz_pos.ne']
      have hv_orth : ⟪avgVec v, v_dir⟫_ℝ = 0 := by
        rw [real_inner_smul_right, inner_sub_right, inner_avgVec_eq hequi i₀,
          inner_avgVec_eq hequi i₁, sub_self, mul_zero]
      have hv_mem : v_dir ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨i₀, rfl⟩)
          (Submodule.subset_span ⟨i₁, rfl⟩))
      exact ⟨v_dir, hv_norm, hv_orth, hv_mem, (hneg_all v_dir hv_norm hv_orth hv_mem).1⟩
    have hex_pos : ∃ v_perp : E, ‖v_perp‖ = 1 ∧
        v_perp ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧ ⟪avgVec v, v_perp⟫_ℝ = 0 ∧
        0 < deriv (deriv (greatCircleLoss c p_star P v C v_perp)) 0 ∧
        (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          greatCircleLoss c p_star P v C v_perp 0 < greatCircleLoss c p_star P v C v_perp θ) := by
      let S : Submodule ℝ E := Submodule.span ℝ (Set.range v)
      have hS_dim : Module.finrank ℝ S ≤ k :=
        (finrank_range_le_card v).trans_eq (Fintype.card_fin k)
      have hOrth_pos : 0 < Module.finrank ℝ Sᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal S; omega
      have : Nontrivial Sᗮ := Module.finrank_pos_iff.mp hOrth_pos
      obtain ⟨⟨e₀, he₀_mem⟩, he₀_ne_sub⟩ := exists_ne (0 : Sᗮ)
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ he₀_ne_sub (Subtype.ext h0)
      let v_perp : E := ‖e₀‖⁻¹ • e₀
      have hv_norm : ‖v_perp‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr he₀_ne)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
      have hv_mem_orth : v_perp ∈ Sᗮ := Sᗮ.smul_mem _ he₀_mem
      obtain ⟨hv_orth_avg, hv_sq_zero⟩ := sum_inner_sq_eq_zero_of_mem_orthogonal v hv_mem_orth
      have hd2_pos := secondDeriv_pos_of_sum_sq_lt hk1 hp2 hpP hc_pstar hc_nn C hequi
        (v_dir := v_perp)
        (by rw [hv_sq_zero, mul_zero]; exact one_add_beta_mul_sub_pos' hk1 hequi.1)
      exact ⟨v_perp, hv_norm, hv_mem_orth, hv_orth_avg, hd2_pos,
        (greatCircle_local_min_of_d2_pos hequi C hv_orth_avg hd2_pos).1⟩
    exact ⟨finrank_span_orth_avgVec hk1 hequi hβ1, hneg_all, hex_neg, hex_pos⟩

/-- For target activation $\sigma^* = h_{p^*}$, `dualSphereLoss` coincides identically with
`dualLossTrunc` of degree $P = p^*$. -/
theorem dualSphereLoss_normHermite_eq_dualLossTrunc {k : ℕ} (σ : ℝ → ℝ) (p_star : ℕ)
    (v : Fin k → E) (C : ℝ) (w : E) :
    dualSphereLoss σ (normHermite p_star) v C w =
      dualLossTrunc (corrCoeff σ (normHermite p_star)) p_star p_star k C (projVec v w) := by
  simp [dualSphereLoss_apply, dualLossTrunc_apply, corrCoeff_apply,
    dualActivation_normHermite_right, Finset.mul_sum]

/-- Sharp threshold corollary for $\sigma^* = h_{p^*}$ ($P = p^*$): for $k \ge 2$,
$k < \mathrm{finrank}\;\mathbb{R}\;E$, and $p^* \ge 3$, $\beta_c = \frac{p^* - 2}{k + p^* - 2}$
lies in $(0, 1)$, $\bar{w}$ is a strict saddle for $\beta \in [0, \beta_c)$, and $\bar{w}$ is a
spherical fixed point and strict local minimum on `Metric.sphere (0 : E) 1` for
$\beta \in (\beta_c, 1]$. -/
theorem thm_saddle_min_normHermite [FiniteDimensional ℝ E] {σ : ℝ → ℝ} {p_star k : ℕ}
    (hk : 2 ≤ k) (hdim : k < Module.finrank ℝ E) (hp3 : 3 ≤ p_star)
    (ha_pos : 0 < normHermiteCoeff σ p_star) (C : ℝ) :
    criticalBeta k p_star ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ (v : Fin k → E) (β : ℝ), IsEquiangularFrame v β → β ∈ Set.Ico 0 (criticalBeta k p_star) →
      (∃ v_dir : E, ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0 ∧
        v_dir ∈ Submodule.span ℝ (Set.range v) ∧
        deriv (deriv (greatCircleLoss (corrCoeff σ (normHermite p_star)) p_star p_star v C
          v_dir)) 0 < 0) ∧
      (∃ v_perp : E, ‖v_perp‖ = 1 ∧ v_perp ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧
        0 < deriv (deriv (greatCircleLoss (corrCoeff σ (normHermite p_star)) p_star p_star v C
          v_perp)) 0)) ∧
    (∀ (v : Fin k → E) (β : ℝ) (hequi : IsEquiangularFrame v β),
      β ∈ Set.Ioc (criticalBeta k p_star) 1 →
      IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) (avgVec v) ∧
      IsLocalMin (fun w : Metric.sphere (0 : E) 1 ↦
        dualSphereLoss σ (normHermite p_star) v C (w : E))
        ⟨avgVec v, mem_sphere_zero_iff_norm.mpr (norm_avgVec_eq_one (by omega) hequi)⟩ ∧
      (∃ δ > 0, ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
        dualSphereLoss σ (normHermite p_star) v C (avgVec v) <
          dualSphereLoss σ (normHermite p_star) v C w) ∧
      (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
        0 < deriv (deriv (greatCircleLoss (corrCoeff σ (normHermite p_star)) p_star p_star v C
          v_dir)) 0 ∧
        (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          greatCircleLoss (corrCoeff σ (normHermite p_star)) p_star p_star v C v_dir 0 <
            greatCircleLoss (corrCoeff σ (normHermite p_star)) p_star p_star v C v_dir θ))) := by
  have hk1 : 1 ≤ k := by omega
  have hp2 : 2 ≤ p_star := by omega
  have hc_pos : 0 < corrCoeff σ (normHermite p_star) p_star := by
    simpa [corrCoeff_apply] using ha_pos
  have hc_nn : ∀ p ∈ Finset.Icc p_star p_star, 0 ≤ corrCoeff σ (normHermite p_star) p := by
    intro p hp_mem
    rw [Finset.Icc_self, Finset.mem_singleton] at hp_mem; subst hp_mem; exact hc_pos.le
  refine ⟨criticalBeta_mem_Ioo hk1 hp3, ?_, ?_⟩
  · intro v β hequi hβ
    have hmain := (thm_saddle_min hp2 le_rfl hc_pos hc_nn C hequi).2 hk hdim hβ.2
    obtain ⟨v_perp, hv_n, hv_o, _, hv_d, _⟩ := hmain.2.2.2
    exact ⟨hmain.2.2.1, ⟨v_perp, hv_n, hv_o, hv_d⟩⟩
  · intro v β hequi hβ
    have hmain := (thm_saddle_min hp2 le_rfl hc_pos hc_nn C hequi).1 hk1 hβ.1
    have hfun : dualSphereLoss σ (normHermite p_star) v C = fun w ↦
        dualLossTrunc (corrCoeff σ (normHermite p_star)) p_star p_star k C (projVec v w) :=
      funext (dualSphereLoss_normHermite_eq_dualLossTrunc σ p_star v C)
    refine ⟨hfun ▸ hmain.1, ?_, ?_, fun v_dir hv_dir horth ↦ ?_⟩
    · simpa only [hfun] using hmain.2.1
    · obtain ⟨δ, hδ_pos, hstrict⟩ := hmain.2.2.1
      exact ⟨δ, hδ_pos, fun w hw hdist hne ↦ by simpa only [hfun] using hstrict w hw hdist hne⟩
    · have hd := hmain.2.2.2 v_dir hv_dir horth
      exact ⟨hd.1, hd.2.1⟩

private lemma normHermiteCoeff_eval_eq_zero_of_natDegree_le :
    ∀ m : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ m → ∀ p : ℕ, q.degree < (p : WithBot ℕ) →
      normHermiteCoeff (fun x ↦ q.eval x) p = 0 := by
  intro m
  induction m with
  | zero =>
    intro q hq_le p hq_deg
    by_cases hq0 : q = 0
    · subst hq0; simp [normHermiteCoeff_apply]
    · have hp_ne : 0 ≠ p := by
        have hnat0 : q.natDegree = 0 := Nat.le_zero.mp hq_le
        rw [Polynomial.degree_eq_natDegree hq0, hnat0] at hq_deg
        exact (WithBot.coe_lt_coe.mp hq_deg).ne
      have hq_eq : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq_le)
      have hfn : (fun x ↦ q.eval x * normHermite p x) =
          fun x ↦ q.coeff 0 * (normHermite 0 x * normHermite p x) := by
        ext x; rw [hq_eq]; simp [normHermite_zero]
      rw [normHermiteCoeff_apply, hfn, integral_const_mul, ← normHermiteCoeff_apply,
        normHermiteCoeff_normHermite, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), mul_zero]
  | succ m ih =>
    intro q hq_le p hq_deg
    by_cases hq_m : q.natDegree ≤ m
    · exact ih q hq_m p hq_deg
    · have hnat : q.natDegree = m + 1 := by omega
      have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hnat
      have hp_ne : m + 1 ≠ p := by
        rw [Polynomial.degree_eq_natDegree hq0, hnat] at hq_deg
        exact (WithBot.coe_lt_coe.mp hq_deg).ne
      let hR : Polynomial ℝ := (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)
      let r : Polynomial ℝ := Polynomial.C q.leadingCoeff * hR
      let q' : Polynomial ℝ := q - r
      have hr_monic : hR.Monic := (Polynomial.hermite_monic (m + 1)).map (Int.castRingHom ℝ)
      have hR_deg : hR.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_map_eq_of_injective Int.cast_injective, Polynomial.degree_hermite]
      have hr_deg : r.degree = q.degree := by
        rw [Polynomial.degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq0),
          hR_deg, Polynomial.degree_eq_natDegree hq0, hnat]
      have hr_lc : r.leadingCoeff = q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul_monic hr_monic, Polynomial.leadingCoeff_C]
      have hq'_deg : q'.degree < q.degree :=
        Polynomial.degree_sub_lt_left hr_deg.symm hq0 hr_lc.symm
      have hq'_le : q'.natDegree ≤ m := by
        by_cases hq'0 : q' = 0
        · simp [hq'0]
        · have hlt : (q'.natDegree : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
            simpa [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hq0, hnat]
              using hq'_deg
          have hlt' : q'.natDegree < m + 1 := WithBot.coe_lt_coe.mp hlt
          omega
      have hq'_coeff := ih q' hq'_le p (hq'_deg.trans hq_deg)
      have hint1 : Integrable (fun x ↦ q'.eval x * normHermite p x) (gaussianReal 0 1) :=
        (TauCeti.memLp_two_eval_gaussianReal 0 1 q').integrable_mul
          (memLp_normHermite_gaussianReal p (p := 2) (by norm_num))
      have hint2 : Integrable
          (fun x ↦ (q.leadingCoeff * Real.sqrt ((m + 1).factorial : ℝ)) *
            (normHermite (m + 1) x * normHermite p x)) (gaussianReal 0 1) :=
        ((memLp_normHermite_gaussianReal (m + 1) (p := 2) (by norm_num)).integrable_mul
          (memLp_normHermite_gaussianReal p (p := 2) (by norm_num))).const_mul _
      have hfac : Real.sqrt ((m + 1).factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (m + 1).factorial_pos)).ne'
      have hfn : (fun x ↦ q.eval x * normHermite p x) = fun x ↦ q'.eval x * normHermite p x +
          (q.leadingCoeff * Real.sqrt ((m + 1).factorial : ℝ)) *
            (normHermite (m + 1) x * normHermite p x) := by
        ext x
        have hsub_eval : q.eval x = q'.eval x + r.eval x := by simp [q']
        have hR_eval : hR.eval x = Polynomial.aeval x (Polynomial.hermite (m + 1)) := by
          dsimp only [hR]; rw [Polynomial.eval_map, Polynomial.aeval_def]; rfl
        have hr_eval : r.eval x =
            q.leadingCoeff * Real.sqrt ((m + 1).factorial : ℝ) * normHermite (m + 1) x := by
          simp only [r, Polynomial.eval_mul, Polynomial.eval_C, hR_eval, normHermite_def]
          field_simp [hfac]
        rw [hsub_eval, hr_eval]; ring
      rw [normHermiteCoeff_apply, hfn, integral_add hint1 hint2, integral_const_mul,
        ← normHermiteCoeff_apply, hq'_coeff, ← normHermiteCoeff_apply,
        normHermiteCoeff_normHermite, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne),
        mul_zero, add_zero]

private lemma normHermiteCoeff_eval_eq_zero_of_degree_lt {q : Polynomial ℝ} {p : ℕ}
    (hq : q.degree < (p : WithBot ℕ)) :
    normHermiteCoeff (fun x ↦ q.eval x) p = 0 :=
  normHermiteCoeff_eval_eq_zero_of_natDegree_le q.natDegree q le_rfl p hq

/-- Any polynomial $q \in \mathbb{R}[X]$ with information exponent $p^*$ satisfies
$p^* \le \mathrm{natDegree}(q)$. -/
theorem informationExponent_le_natDegree_of_poly {q : Polynomial ℝ} {p_star : ℕ}
    (hp_exp : HasInformationExponent (fun x ↦ q.eval x) p_star) :
    p_star ≤ q.natDegree := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have hbp := hp_exp.2.2; simp [normHermiteCoeff_apply] at hbp
  by_contra hlt
  have hdeg : q.degree < (p_star : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr (not_le.mp hlt)
  exact hp_exp.2.2 (normHermiteCoeff_eval_eq_zero_of_degree_lt hdeg)

/-- For any polynomial target activation $q \in \mathbb{R}[X]$ of degree $\le P$, information
exponent $p^*$, and zero constant Hermite mode $b_0 = 0$, `dualSphereLoss` coincides identically
with `dualLossTrunc` of degree $P$. -/
theorem dualSphereLoss_poly_eq_dualLossTrunc {k p_star P : ℕ} (σ : ℝ → ℝ) {q : Polynomial ℝ}
    (hq_deg : q.natDegree ≤ P) (hp_exp : HasInformationExponent (fun x ↦ q.eval x) p_star)
    (h0 : normHermiteCoeff (fun x ↦ q.eval x) 0 = 0) (v : Fin k → E) (C : ℝ) (w : E) :
    dualSphereLoss σ (fun x ↦ q.eval x) v C w =
      dualLossTrunc (corrCoeff σ (fun x ↦ q.eval x)) p_star P k C (projVec v w) := by
  have hzero : ∀ p : ℕ, p ∉ Finset.Icc p_star P → corrCoeff σ (fun x ↦ q.eval x) p = 0 := by
    intro p hp_not
    rw [corrCoeff_apply]
    rcases lt_or_ge p p_star with hlt | hge
    · rcases Nat.eq_zero_or_pos p with rfl | hp1
      · rw [h0, mul_zero]
      · rw [hp_exp.2.1 p hp1 hlt, mul_zero]
    · have hp_gt : P < p := by by_contra hle; exact hp_not (Finset.mem_Icc.mpr ⟨hge, not_lt.mp hle⟩)
      have hdeg_lt : q.degree < (p : WithBot ℕ) :=
        Polynomial.degree_le_of_natDegree_le hq_deg |>.trans_lt (WithBot.coe_lt_coe.mpr hp_gt)
      rw [normHermiteCoeff_eval_eq_zero_of_degree_lt hdeg_lt, mul_zero]
  rw [dualSphereLoss_apply, dualLossTrunc_apply]
  congr 1
  calc (∑ j : Fin k, dualActivation σ (fun x ↦ q.eval x) ⟪v j, w⟫_ℝ)
      = ∑ j : Fin k, ∑ p ∈ Finset.Icc p_star P,
          corrCoeff σ (fun x ↦ q.eval x) p * projVec v w j ^ p :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [dualActivation_apply]
          refine tsum_eq_sum fun p hp_not ↦ ?_
          rw [← corrCoeff_apply, hzero p hp_not, zero_mul]
    _ = ∑ p ∈ Finset.Icc p_star P, corrCoeff σ (fun x ↦ q.eval x) p * ∑ j : Fin k,
          projVec v w j ^ p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm

/-- Sharp curvature transition (`thm:saddle-min`) for a general degree-$P$ polynomial target
activation $q \in \mathbb{R}[X]$ with information exponent $p^* \ge 2$ and $b_0(q) = 0$. -/
theorem thm_saddle_min_poly [FiniteDimensional ℝ E] {σ : ℝ → ℝ} {q : Polynomial ℝ}
    {p_star P k : ℕ} (hk : 2 ≤ k) (hdim : k < Module.finrank ℝ E) (hq_deg : q.natDegree ≤ P)
    (hp_exp : HasInformationExponent (fun x ↦ q.eval x) p_star) (hp2 : 2 ≤ p_star)
    (h0 : normHermiteCoeff (fun x ↦ q.eval x) 0 = 0)
    (hc_pos : AssumpPosInitCoeff σ (fun x ↦ q.eval x) p_star)
    (hc_nn : AssumpHermiteCoeff σ (fun x ↦ q.eval x) p_star) (C : ℝ) :
    p_star ≤ P ∧
    (∀ (v : Fin k → E) (β : ℝ), IsEquiangularFrame v β →
      IsSphericalFixedPoint (dualSphereLoss σ (fun x ↦ q.eval x) v C) (avgVec v)) ∧
    (∀ (v : Fin k → E) (β : ℝ), IsEquiangularFrame v β →
      β < ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2) →
      Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v) ⊓
        (Submodule.span ℝ ({avgVec v} : Set E))ᗮ) = k - 1 ∧
      (∃ v_dir : E, ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0 ∧
        v_dir ∈ Submodule.span ℝ (Set.range v) ∧
        deriv (deriv (fun θ ↦ dualSphereLoss σ (fun x ↦ q.eval x) v C
          (greatCirclePath v v_dir θ))) 0 < 0) ∧
      (∃ v_perp : E, ‖v_perp‖ = 1 ∧ v_perp ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧
        0 < deriv (deriv (fun θ ↦ dualSphereLoss σ (fun x ↦ q.eval x) v C
          (greatCirclePath v v_perp θ))) 0)) ∧
    (∀ (v : Fin k → E) (β : ℝ) (hequi : IsEquiangularFrame v β),
      ((P : ℝ) - 2) / ((k : ℝ) + (P : ℝ) - 2) < β →
      IsSphericalFixedPoint (dualSphereLoss σ (fun x ↦ q.eval x) v C) (avgVec v) ∧
      IsLocalMin (fun w : Metric.sphere (0 : E) 1 ↦
        dualSphereLoss σ (fun x ↦ q.eval x) v C (w : E))
        ⟨avgVec v, mem_sphere_zero_iff_norm.mpr (norm_avgVec_eq_one (by omega) hequi)⟩ ∧
      (∃ δ > 0, ∀ w : E, ‖w‖ = 1 → ‖w - avgVec v‖ < δ → w ≠ avgVec v →
        dualSphereLoss σ (fun x ↦ q.eval x) v C (avgVec v) <
          dualSphereLoss σ (fun x ↦ q.eval x) v C w) ∧
      (∀ v_dir : E, ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
        0 < deriv (deriv (fun θ ↦ dualSphereLoss σ (fun x ↦ q.eval x) v C
          (greatCirclePath v v_dir θ))) 0 ∧
        (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          dualSphereLoss σ (fun x ↦ q.eval x) v C (greatCirclePath v v_dir 0) <
            dualSphereLoss σ (fun x ↦ q.eval x) v C (greatCirclePath v v_dir θ)))) := by
  have hpP : p_star ≤ P := (informationExponent_le_natDegree_of_poly hp_exp).trans hq_deg
  have hfun : ∀ (v : Fin k → E), dualSphereLoss σ (fun x ↦ q.eval x) v C = fun w ↦
      dualLossTrunc (corrCoeff σ (fun x ↦ q.eval x)) p_star P k C (projVec v w) := fun v ↦
    funext (dualSphereLoss_poly_eq_dualLossTrunc σ hq_deg hp_exp h0 v C)
  have hmain := fun (v : Fin k → E) {β : ℝ} (hequi : IsEquiangularFrame v β) ↦
    thm_saddle_min hp2 hpP hc_pos (fun p hp ↦ hc_nn p (Finset.mem_Icc.mp hp).1) C hequi
  refine ⟨hpP, fun v β hequi ↦ ?_, fun v β hequi hβ ↦ ?_, fun v β hequi hβ ↦ ?_⟩
  · rw [hfun v]
    exact isSphericalFixedPoint_dualLossTrunc_avgVec _ _ _ (by omega) hequi C
  · have hs := (hmain v hequi).2 hk hdim hβ
    obtain ⟨v_dir, hn, ho, hm, hd⟩ := hs.2.2.1
    obtain ⟨v_perp, hpn, hpo, hpoa, hpd, _⟩ := hs.2.2.2
    refine ⟨hs.1, ⟨v_dir, hn, ho, hm, ?_⟩, ⟨v_perp, hpn, hpo, ?_⟩⟩
    · simpa only [hfun v, ← greatCircleLoss_apply] using hd
    · simpa only [hfun v, ← greatCircleLoss_apply] using hpd
  · have hm := (hmain v hequi).1 (by omega) hβ
    refine ⟨hfun v ▸ hm.1, ?_, ?_, fun v_dir hv_dir horth ↦ ?_⟩
    · simpa only [hfun v] using hm.2.1
    · obtain ⟨δ, hδ_pos, hstrict⟩ := hm.2.2.1
      exact ⟨δ, hδ_pos, fun w hw hdist hne ↦ by simpa only [hfun v] using hstrict w hw hdist hne⟩
    · have hd := hm.2.2.2 v_dir hv_dir horth
      exact ⟨by simpa only [hfun v, ← greatCircleLoss_apply] using hd.1,
        by simpa only [hfun v, ← greatCircleLoss_apply] using hd.2.1⟩

end SaddleToMinimum

/-! ### Counterexample for Non-Equiangular $k = 3$ Gram Matrices -/

section NonEquiangularCounterexample

/-- Symmetric three-by-three index Gram matrix with off-diagonal parameters $(\beta_1, \beta_2)$:
$A = \begin{pmatrix} 1 & \beta_1 & \beta_2 \\ \beta_1 & 1 & \beta_2 \\
\beta_2 & \beta_2 & 1 \end{pmatrix}$ (correcting the asymmetric $(3,1)$ typographical entry
$\beta_1$ in `aistats.tex` line 1144). -/
def nonEquiangularGram3 (β₁ β₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then β₁ else β₂

/-- Entrywise evaluation of `nonEquiangularGram3`. -/
@[simp, grind =]
theorem nonEquiangularGram3_apply (β₁ β₂ : ℝ) (i j : Fin 3) :
    nonEquiangularGram3 β₁ β₂ i j =
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then β₁ else β₂ := by
  rfl

/-- Exact determinant factorization
$\det A(\beta_1, \beta_2) = (1 - \beta_1)(1 + \beta_1 - 2\beta_2^2)$. -/
theorem det_nonEquiangularGram3 (β₁ β₂ : ℝ) :
    (nonEquiangularGram3 β₁ β₂).det = (1 - β₁) * (1 + β₁ - 2 * β₂ ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [nonEquiangularGram3_apply, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
    or_self, or_false, false_or, ↓reduceIte]
  ring

private lemma hasGradientAt_dualSphereLoss_normHermite_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} (v : Fin k → E) (C : ℝ) (w : E) :
    HasGradientAt (dualSphereLoss (normHermite 3) (normHermite 3) v C)
      (∑ j : Fin k, (-3 * ⟪v j, w⟫_ℝ ^ 2) • v j) w := by
  let R : ℝ := max (∑ j : Fin k, |⟪v j, w⟫_ℝ| + 1) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hconv : AssumpSeriesConvergence (normHermite 3) (normHermite 3) 3 (R ^ 2) := by
    rw [assumpSeriesConvergence_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_
    simp [corrCoeff_apply, Finset.notMem_singleton.mp hr]
  have hu : ∀ j : Fin k, |(WithLp.toLp 2 (projVec v w)).ofLp j| < Real.sqrt (R ^ 2) := fun j ↦ by
    rw [Real.sqrt_sq hR_pos.le]
    change |⟪v j, w⟫_ℝ| < R
    have hj_le := Finset.single_le_sum (f := fun i : Fin k ↦ |⟪v i, w⟫_ℝ|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hg := hasGradientAt_dualSphereLoss_complete
    (hasGradientAt_dualLoss (sq_pos_of_pos hR_pos)
      (hasInformationExponent_normHermite (by omega)) hconv k C hu)
  have heq : (∑ j : Fin k,
      (-(∑' r : ℕ, corrCoeff (normHermite 3) (normHermite 3) (r + 3) *
          ((r + 3 : ℕ) : ℝ) * (WithLp.toLp 2 (projVec v w)).ofLp j ^ (r + 3 - 1))) • v j) =
      ∑ j : Fin k, (-3 * ⟪v j, w⟫_ℝ ^ 2) • v j := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • v j) ?_
    rw [tsum_eq_single 0]
    · simp [corrCoeff_apply, projVec_apply]
    · intro r hr; simp [corrCoeff_apply, hr]
  exact heq ▸ hg

/-- General $k = 3$ non-equiangular counterexample: for any $v : \mathrm{Fin}\;3 \to E$ with
Gram matrix `nonEquiangularGram3 β₁ β₂` where $\beta_1, \beta_2 \ge 0$, $\beta_1 \neq \beta_2$,
and $1 + \beta_1 \neq 2 \beta_2^2$, $\bar{w}$ is not a spherical fixed point for
$\sigma = \sigma^* = h_3$. -/
theorem not_fixedPoint_avgVec_nonEquiangular_k3_of_indep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : Fin 3 → E} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hne : β₁ ≠ β₂) (hindep : 1 + β₁ ≠ 2 * β₂ ^ 2)
    (hgram : Matrix.gram ℝ v = nonEquiangularGram3 β₁ β₂) (C : ℝ) :
    ¬ IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (avgVec v) := by
  have hg_entry : ∀ i j : Fin 3, ⟪v i, v j⟫_ℝ = nonEquiangularGram3 β₁ β₂ i j := fun i j ↦ by
    rw [← Matrix.gram_apply, hgram]
  have h00 : ⟪v 0, v 0⟫_ℝ = 1 := by simpa using hg_entry 0 0
  have h01 : ⟪v 0, v 1⟫_ℝ = β₁ := by simpa using hg_entry 0 1
  have h02 : ⟪v 0, v 2⟫_ℝ = β₂ := by simpa using hg_entry 0 2
  have h10 : ⟪v 1, v 0⟫_ℝ = β₁ := by simpa using hg_entry 1 0
  have h11 : ⟪v 1, v 1⟫_ℝ = 1 := by simpa using hg_entry 1 1
  have h12 : ⟪v 1, v 2⟫_ℝ = β₂ := by simpa using hg_entry 1 2
  have h20 : ⟪v 2, v 0⟫_ℝ = β₂ := by simpa using hg_entry 2 0
  have h21 : ⟪v 2, v 1⟫_ℝ = β₂ := by simpa using hg_entry 2 1
  have h22 : ⟪v 2, v 2⟫_ℝ = 1 := by simpa using hg_entry 2 2
  let S : E := ∑ j : Fin 3, v j
  have hS_def : S = v 0 + v 1 + v 2 := Fin.sum_univ_three v
  have hv0S : ⟪v 0, S⟫_ℝ = 1 + β₁ + β₂ := by
    rw [hS_def, inner_add_right, inner_add_right, h00, h01, h02]
  have hv1S : ⟪v 1, S⟫_ℝ = 1 + β₁ + β₂ := by
    rw [hS_def, inner_add_right, inner_add_right, h10, h11, h12]; ring
  have hv2S : ⟪v 2, S⟫_ℝ = 1 + 2 * β₂ := by
    rw [hS_def, inner_add_right, inner_add_right, h20, h21, h22]; ring
  have hS_sq : ‖S‖ ^ 2 = 3 + 2 * β₁ + 4 * β₂ := by
    rw [← real_inner_self_eq_norm_sq, show ⟪S, S⟫_ℝ = ⟪v 0 + v 1 + v 2, S⟫_ℝ by rw [← hS_def],
      inner_add_left, inner_add_left, hv0S, hv1S, hv2S]; ring
  have hS_pos : 0 < ‖S‖ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg S)] at hS_sq; linarith
  have hv0w : ⟪v 0, avgVec v⟫_ℝ = ‖S‖⁻¹ * (1 + β₁ + β₂) := by
    rw [avgVec_def, real_inner_smul_right, hv0S]
  have hv1w : ⟪v 1, avgVec v⟫_ℝ = ‖S‖⁻¹ * (1 + β₁ + β₂) := by
    rw [avgVec_def, real_inner_smul_right, hv1S]
  have hv2w : ⟪v 2, avgVec v⟫_ℝ = ‖S‖⁻¹ * (1 + 2 * β₂) := by
    rw [avgVec_def, real_inner_smul_right, hv2S]
  intro hfp
  have hproj0 := hfp.2
  rw [(hasGradientAt_dualSphereLoss_normHermite_three v C (avgVec v)).gradient,
    sphereProj_apply, sub_eq_zero] at hproj0
  let μ : ℝ := ⟪avgVec v, ∑ j : Fin 3, (-3 * ⟪v j, avgVec v⟫_ℝ ^ 2) • v j⟫_ℝ
  have h0_in := congrArg (fun x : E ↦ ⟪v 0 + v 1, x⟫_ℝ) hproj0
  have h2_in := congrArg (fun x : E ↦ ⟪v 2, x⟫_ℝ) hproj0
  change ⟪v 0 + v 1, ∑ j : Fin 3, (-3 * ⟪v j, avgVec v⟫_ℝ ^ 2) • v j⟫_ℝ =
    ⟪v 0 + v 1, μ • avgVec v⟫_ℝ at h0_in
  change ⟪v 2, ∑ j : Fin 3, (-3 * ⟪v j, avgVec v⟫_ℝ ^ 2) • v j⟫_ℝ =
    ⟪v 2, μ • avgVec v⟫_ℝ at h2_in
  rw [Fin.sum_univ_three, hv0w, hv1w, hv2w] at h0_in h2_in
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, hv0w, hv1w, hv2w] at h0_in h2_in
  have hrel : (-3 * (‖S‖⁻¹ * (1 + β₁ + β₂)) ^ 2 * (2 + 2 * β₁) +
        -3 * (‖S‖⁻¹ * (1 + 2 * β₂)) ^ 2 * (2 * β₂)) * (‖S‖⁻¹ * (1 + 2 * β₂)) =
      (-3 * (‖S‖⁻¹ * (1 + β₁ + β₂)) ^ 2 * (2 * β₂) +
        -3 * (‖S‖⁻¹ * (1 + 2 * β₂)) ^ 2) * (‖S‖⁻¹ * (2 * (1 + β₁ + β₂))) := by
    calc (-3 * (‖S‖⁻¹ * (1 + β₁ + β₂)) ^ 2 * (2 + 2 * β₁) +
            -3 * (‖S‖⁻¹ * (1 + 2 * β₂)) ^ 2 * (2 * β₂)) * (‖S‖⁻¹ * (1 + 2 * β₂))
        = (μ * (‖S‖⁻¹ * (1 + β₁ + β₂)) + μ * (‖S‖⁻¹ * (1 + β₁ + β₂))) *
            (‖S‖⁻¹ * (1 + 2 * β₂)) := by congr 1; linarith [h0_in]
      _ = (μ * (‖S‖⁻¹ * (1 + 2 * β₂))) * (‖S‖⁻¹ * (2 * (1 + β₁ + β₂))) := by ring
      _ = (-3 * (‖S‖⁻¹ * (1 + β₁ + β₂)) ^ 2 * (2 * β₂) +
            -3 * (‖S‖⁻¹ * (1 + 2 * β₂)) ^ 2) * (‖S‖⁻¹ * (2 * (1 + β₁ + β₂))) := by
          congr 1; linarith [h2_in]
  have hpoly : ‖S‖⁻¹ ^ 3 * (-6) * (1 + β₁ - 2 * β₂ ^ 2) * (β₁ - β₂) * (2 + β₁ + 3 * β₂) = 0 := by
    linear_combination hrel
  have hinv_ne : ‖S‖⁻¹ ^ 3 * (-6) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hS_pos.ne')) (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hinv_ne (sub_ne_zero.mpr hindep))
    (sub_ne_zero.mpr hne)) (by linarith) hpoly

/-- Under the standing linear-independence assumption (`aistats.tex` line 130), the non-collinearity
condition $1 + \beta_1 \neq 2 \beta_2^2$ holds automatically for `nonEquiangularGram3 β₁ β₂`, so
$\bar{w}$ is never a spherical fixed point for $\sigma = \sigma^* = h_3$ whenever
$\beta_1 \neq \beta_2$. -/
theorem not_fixedPoint_avgVec_nonEquiangular_k3_of_linearIndependent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v : Fin 3 → E} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hne : β₁ ≠ β₂) (hlin : LinearIndependent ℝ v)
    (hgram : Matrix.gram ℝ v = nonEquiangularGram3 β₁ β₂) (C : ℝ) :
    ¬ IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (avgVec v) := by
  have hindep : 1 + β₁ ≠ 2 * β₂ ^ 2 := by
    intro heq
    have hg : ∀ i j : Fin 3, ⟪v i, v j⟫_ℝ = nonEquiangularGram3 β₁ β₂ i j := fun i j ↦ by
      rw [← Matrix.gram_apply, hgram]
    have h00 : ⟪v 0, v 0⟫_ℝ = 1 := by simpa using hg 0 0
    have h01 : ⟪v 0, v 1⟫_ℝ = β₁ := by simpa using hg 0 1
    have h02 : ⟪v 0, v 2⟫_ℝ = β₂ := by simpa using hg 0 2
    have h10 : ⟪v 1, v 0⟫_ℝ = β₁ := by simpa using hg 1 0
    have h11 : ⟪v 1, v 1⟫_ℝ = 1 := by simpa using hg 1 1
    have h12 : ⟪v 1, v 2⟫_ℝ = β₂ := by simpa using hg 1 2
    have h20 : ⟪v 2, v 0⟫_ℝ = β₂ := by simpa using hg 2 0
    have h21 : ⟪v 2, v 1⟫_ℝ = β₂ := by simpa using hg 2 1
    have h22 : ⟪v 2, v 2⟫_ℝ = 1 := by simpa using hg 2 2
    let z : E := v 0 + v 1 - (2 * β₂) • v 2
    have hz_sq : ‖z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [z, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      nlinarith
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz_sq)
    have hcomb : (∑ j : Fin 3, (![1, 1, -(2 * β₂)] : Fin 3 → ℝ) j • v j) = 0 := by
      rw [Fin.sum_univ_three]
      simpa [z, sub_eq_add_neg] using hz0
    have hc0 : (![1, 1, -(2 * β₂)] : Fin 3 → ℝ) 0 = 0 :=
      Fintype.linearIndependent_iff.mp hlin _ hcomb 0
    norm_num at hc0
  exact not_fixedPoint_avgVec_nonEquiangular_k3_of_indep hβ₁ hβ₂ hne hindep hgram C

private lemma inner_toLp_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![b₀, b₁, b₂]⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma toLp_three_add (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    (WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) +
      WithLp.toLp 2 ![b₀, b₁, b₂] =
      WithLp.toLp 2 ![a₀ + b₀, a₁ + b₁, a₂ + b₂] := by
  ext k; fin_cases k <;> simp

private lemma toLp_three_smul (c a₀ a₁ a₂ : ℝ) :
    c • (WithLp.toLp 2 ![a₀, a₁, a₂] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![c * a₀, c * a₁, c * a₂] := by
  ext k; fin_cases k <;> simp

/-- Concrete realization in $\mathbb{R}^3$ ($\beta_1 = 0 \neq 1/2 = \beta_2$): there exist unit
index vectors $v : \mathrm{Fin}\;3 \to \mathbb{R}^3$ with non-negative pairwise dot products and
Gram matrix `nonEquiangularGram3 0 (1 / 2)` for which $\bar{w}$ is not a spherical fixed point of
`dualSphereLoss (normHermite 3) (normHermite 3) v C`. -/
theorem not_fixedPoint_avgVec_nonEquiangular_k3 (C : ℝ) :
    ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (β₁ β₂ : ℝ),
      0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₁ ≠ β₂ ∧ AssumpIndexVectors v ∧
      Matrix.gram ℝ v = nonEquiangularGram3 β₁ β₂ ∧
      ¬ IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (avgVec v) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then WithLp.toLp 2 ![1, 0, 0]
    else if i = 1 then WithLp.toLp 2 ![0, 1, 0]
    else WithLp.toLp 2 ![1 / 2, 1 / 2, Real.sqrt 2 / 2]
  have hgram : Matrix.gram ℝ v = nonEquiangularGram3 0 (1 / 2) := by
    ext i j
    rw [Matrix.gram_apply, nonEquiangularGram3_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [v, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte];
        rw [inner_toLp_three]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  refine ⟨v, 0, 1 / 2, le_rfl, by norm_num, by norm_num, ?_, hgram, ?_⟩
  · intro i j; rw [← Matrix.gram_apply, hgram]; fin_cases i <;> fin_cases j <;> simp
  · exact not_fixedPoint_avgVec_nonEquiangular_k3_of_indep le_rfl (by norm_num) (by norm_num)
      (by norm_num) hgram C

/-- Boundary counterexample at $1 + \beta_1 = 2 \beta_2^2$ ($\beta_1 = 0$,
$\beta_2 = 1 / \sqrt{2}$): $v_1 = e_1$, $v_2 = e_2$, $v_3 = \frac{1}{\sqrt{2}}(e_1 + e_2)$ in
$\mathbb{R}^3$ has $\beta_1 \neq \beta_2$, yet $v_1 + v_2 = \sqrt{2} v_3$ makes $\bar{w}$ a
spherical fixed point for $\sigma = \sigma^* = h_3$. -/
theorem isSphericalFixedPoint_avgVec_singular_k3 (C : ℝ) :
    ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (β₁ β₂ : ℝ),
      0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₁ ≠ β₂ ∧
      Matrix.gram ℝ v = nonEquiangularGram3 β₁ β₂ ∧
      IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (avgVec v) := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then WithLp.toLp 2 ![1, 0, 0]
    else if i = 1 then WithLp.toLp 2 ![0, 1, 0]
    else WithLp.toLp 2 ![s, s, 0]
  refine ⟨v, 0, s, le_rfl, hs_pos.le, hs_pos.ne, ?_, ?_⟩
  · ext i j
    rw [Matrix.gram_apply, nonEquiangularGram3_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [v, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte];
        rw [inner_toLp_three]; nlinarith [hs_sq])
  · let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![s, s, 0]
    have hw₀_norm : ‖w₀‖ = 1 := by
      have hsq : ‖w₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_three]; nlinarith [hs_sq]
      nlinarith [norm_nonneg w₀]
    have hS_eq : ∑ j : Fin 3, v j = (Real.sqrt 2 + 1) • w₀ := by
      have hrs : Real.sqrt 2 * s = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [Fin.sum_univ_three]
      simp only [v, w₀, Fin.isValue, Fin.reduceEq, ↓reduceIte, toLp_three_add, toLp_three_smul]
      refine congrArg (WithLp.toLp 2) (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_ rfl))) <;> linarith [hrs]
    have havg : avgVec v = w₀ := by
      have hc_pos : 0 < Real.sqrt 2 + 1 := by positivity
      rw [avgVec_def, hS_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hw₀_norm, mul_one,
        smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    refine ⟨havg ▸ hw₀_norm, ?_⟩
    rw [(hasGradientAt_dualSphereLoss_normHermite_three v C (avgVec v)).gradient, havg]
    have hpar : ∑ j : Fin 3, (-3 * ⟪v j, w₀⟫_ℝ ^ 2) • v j = (-3 * (s + 1)) • w₀ := by
      rw [Fin.sum_univ_three]
      have h0 : ⟪v 0, w₀⟫_ℝ = s := by simp [v, w₀, inner_toLp_three]
      have h1 : ⟪v 1, w₀⟫_ℝ = s := by simp [v, w₀, inner_toLp_three]
      have h2 : ⟪v 2, w₀⟫_ℝ = 1 := by simp [v, w₀, hw₀_norm]
      rw [h0, h1, h2]
      simp only [v, w₀, Fin.isValue, Fin.reduceEq, ↓reduceIte, toLp_three_smul, toLp_three_add]
      refine congrArg (WithLp.toLp 2) (congrArg₂ Matrix.vecCons ?_
        (congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_ rfl))) <;> nlinarith [hs_sq]
    rw [hpar, sphereProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hw₀_norm,
      one_pow, mul_one, sub_self]

end NonEquiangularCounterexample

end Papers.arxiv_2411_08798
