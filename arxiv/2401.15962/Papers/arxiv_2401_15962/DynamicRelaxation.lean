module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v1), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Implicit Staggered Dynamic Relaxation Algorithm

This module formalizes Section 5 of Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno
Silvestre, *An implicit staggered algorithm for CPFEM-based analysis of aluminum*,
`arXiv:2401.15962v1`.

To strongly couple the flow-law increment $\Delta\boldsymbol{\gamma} = \Gamma(\boldsymbol{\xi})$ and
the linear hardening evolution $\widetilde{\boldsymbol{\xi}} = \Xi(\Delta\boldsymbol{\gamma},
\boldsymbol{\xi})$ without solving the full monolithic constitutive Newton system, Section 5
introduces the staggered composition operator $\Xi_\star(\boldsymbol{\xi}) =
\Xi(\Gamma(\boldsymbol{\xi}), \boldsymbol{\xi})$, the substep residual $\boldsymbol{r}_i =
\Xi_\star(\boldsymbol{\xi}^i) - \boldsymbol{\xi}^i$, linear relaxation updates, and the Aitken
secant dynamic relaxation heuristic for the relaxation weights $\omega_i$.

All operators, least-squares secant characterizations, iteration trajectories, affine two-step
exact termination theorems, contraction convergence guarantees, and explicit vs. implicit drift
comparisons are proved on general real normed and inner product spaces `[NormedAddCommGroup E]
[InnerProductSpace ℝ E]`, specializing directly to `EuclideanSpace ℝ (Fin 12)` (the twelve FCC slip
hardening variables) and `ℝ`.

## Main declarations

* `CrystalPlasticity.staggeredOp`, `CrystalPlasticity.staggeredResidual`: the staggered composition
  operator $\Xi_\star(\xi) = \Xi(\Gamma(\xi), \xi)$ and substep residual $r(\xi) = T(\xi) - \xi$,
  together with fixed-point and strong-coupling equivalences (`staggeredResidual_eq_zero_iff`,
  `staggeredResidual_staggeredOp_eq_zero_iff`).
* `CrystalPlasticity.relaxUpdate`, `CrystalPlasticity.aitkenOmega`: linear relaxation update
  $(1 - \omega)\xi + \omega T(\xi)$ and Aitken dynamic relaxation parameter update, together with
  residual increment identities, fixed-point preservation, alternative inner-product form
  (`aitkenOmega_eq_inner_prev`), and exact secant least-squares optimality and uniqueness in any
  real inner product space (`inner_sub_aitkenOmega_secant_eq_zero`, `norm_aitkenOmega_secant_le`,
  `norm_aitkenOmega_secant_eq_iff`).
* `CrystalPlasticity.DynamicRelaxState`, `CrystalPlasticity.dynamicRelaxInit`,
  `CrystalPlasticity.dynamicRelaxStep`, `CrystalPlasticity.dynamicRelaxIter`,
  `CrystalPlasticity.meetsStoppingCriterion`: full state machine and trajectory of the dynamic
  relaxation algorithm with $\omega_0 = 1/2$ and relative residual stopping test
  $\|r_k\| \le \varepsilon \|r_0\|$.
* `CrystalPlasticity.dynamicRelaxIter_fixedPoint`,
  `CrystalPlasticity.dynamicRelaxIter_affine_one_omega`,
  `CrystalPlasticity.dynamicRelaxIter_affine_two_xi`,
  `CrystalPlasticity.dynamicRelaxIter_affine_two_r`,
  `CrystalPlasticity.meetsStoppingCriterion_affine_two`: exact stationarity at fixed points and
  exact 2-step convergence to the unique fixed point $(1 - a)^{-1} b$ for any scalar-multiple affine
  map $T(\xi) = a \xi + b$ ($a \ne 1$, including $|a| > 1$) in any real inner product space.
* `CrystalPlasticity.dynamicRelaxIter_omega_eq_two`,
  `CrystalPlasticity.dynamicRelaxIter_omega_eq_four`,
  `CrystalPlasticity.dynamicRelaxIter_omega_eq_neg_one`: concrete 1D affine boundary witnesses
  demonstrating that the unclipped Aitken formula can hit $2$, exceed $2$, or become negative.
* `CrystalPlasticity.relaxedIter`, `CrystalPlasticity.relaxedContractionFactor`,
  `CrystalPlasticity.norm_relaxedIter_sub_fixedPoint_le`,
  `CrystalPlasticity.norm_staggeredResidual_relaxedIter_le`,
  `CrystalPlasticity.tendsto_relaxedIter_fixedPoint`,
  `CrystalPlasticity.exists_staggeredResidual_relaxedIter_le_mul_init`: geometric convergence and
  finite-time stopping guarantee for bounded-relaxation fixed-point iteration on $L$-contractions
  with $\omega_k \in [\omega_{\min}, \omega_{\max}] \subset (0, 2 / (1 + L))$.
* `CrystalPlasticity.norm_uncoupledPass_sub_fixedPoint_le`,
  `CrystalPlasticity.coupledLinearGamma`, `CrystalPlasticity.coupledLinearXi`,
  `CrystalPlasticity.coupledLinearStaggeredOp`,
  `CrystalPlasticity.uncoupled_drift_vs_dynamicRelax_two_step`,
  `CrystalPlasticity.uncoupled_drift_vs_dynamicRelax_concrete_example`: comparison between
  single-pass explicit staggered drift and multi-substep / two-step Aitken dynamic relaxation
  elimination of drift on coupled linear systems.

## Source correspondence

* Eq. (34) (`eq:xitil`): `staggeredOp`, `staggeredOp_def`,
  `staggeredResidual_staggeredOp_eq_zero_iff`.
* Eq. (35) (`eq:xisi`): `relaxUpdate`, `relaxUpdate_def`, `relaxUpdate_eq_add_smul_residual`,
  `relaxUpdate_sub_self`, `relaxUpdate_eq_self_of_fixedPoint`, `fixedPoint_of_relaxUpdate_eq_self`.
* Eq. (36) (`eq:ri`): `staggeredResidual`, `staggeredResidual_def`, `staggeredResidual_eq_zero_iff`.
* Eq. (37) (`eq:wii`): `aitkenOmega`, `aitkenOmega_def`, `aitkenOmega_eq_inner_prev`,
  `inner_sub_aitkenOmega_secant_eq_zero`, `norm_aitkenOmega_secant_le`,
  `norm_aitkenOmega_secant_eq_iff`.
* Algorithm 1 (`alg:Anderson-algorithm-for`, lines 846–873): `DynamicRelaxState`,
  `dynamicRelaxInit`, `dynamicRelaxStep`, `dynamicRelaxIter`, `meetsStoppingCriterion`,
  `dynamicRelaxIter_fixedPoint`, `dynamicRelaxIter_affine_one_omega`,
  `dynamicRelaxIter_affine_two_xi`, `dynamicRelaxIter_affine_two_r`,
  `meetsStoppingCriterion_affine_two`.
* Section 5 relaxation range remark (`\omega_i \in ]0, 2[`, line 829) & drift discussion
  (lines 795–802, 876–880): `dynamicRelaxIter_omega_eq_two`, `dynamicRelaxIter_omega_eq_four`,
  `dynamicRelaxIter_omega_eq_neg_one`, `relaxedIter`, `norm_relaxedIter_sub_fixedPoint_le`,
  `tendsto_relaxedIter_fixedPoint`, `exists_staggeredResidual_relaxedIter_le_mul_init`,
  `uncoupled_drift_vs_dynamicRelax_two_step`.

## Formalization Notes

* Section 5, line 829 states $\omega_i \in ]0, 2[$ after introducing the linear relaxation update
  (which is the classical stability interval for stationary relaxation of nonexpansive/symmetric
  contractions), whereas the unclipped Aitken secant update Eq. (37) (`eq:wii`) in Algorithm 1 step
  7.4 does not automatically keep $\omega_i$ inside $(0, 2)$: see `dynamicRelaxIter_omega_eq_two`
  ($\omega_1 = 2$ for $T(x) = \tfrac{1}{2} x + 1$), `dynamicRelaxIter_omega_eq_four` ($\omega_1 = 4$
  for $T(x) = \tfrac{3}{4} x + 1$), and `dynamicRelaxIter_omega_eq_neg_one` ($\omega_1 = -1$ for
  $T(x) = 2x + 1$). Note also a minor index typo in Algorithm 1 line 860
  (`until ‖r_{i+1}‖ ≤ ε ‖r_0‖` in the loop header vs. the actual step 7.3 exit test
  `‖r_i‖ ≤ ε ‖r_0‖` on line 863).
-/

public section

namespace Papers.arxiv_2401_15962.CrystalPlasticity

/-! ### 1. Staggered Composition Operator and Substep Residual -/

section StaggeredOp

variable {E F : Type*}

/-- The staggered composition operator $\Xi_\star(\xi) = \Xi(\Gamma(\xi), \xi)$ coupling the
nonlinear flow-law solver $\Gamma : E \to F$ with the hardening solver $\Xi : F \to E \to E$. -/
def staggeredOp (Γ : E → F) (Ξ : F → E → E) (ξ : E) : E :=
  Ξ (Γ ξ) ξ

theorem staggeredOp_def (Γ : E → F) (Ξ : F → E → E) (ξ : E) :
    staggeredOp Γ Ξ ξ = Ξ (Γ ξ) ξ := by
  rfl

@[simp, grind =]
theorem staggeredOp_apply (Γ : E → F) (Ξ : F → E → E) (ξ : E) :
    staggeredOp Γ Ξ ξ = Ξ (Γ ξ) ξ := by
  rfl

end StaggeredOp

section Residual

variable {E F : Type*} [AddCommGroup E]

/-- The substep fixed-point residual $r(\xi) = T(\xi) - \xi$ of an operator $T : E \to E$. -/
def staggeredResidual (T : E → E) (ξ : E) : E :=
  T ξ - ξ

theorem staggeredResidual_def (T : E → E) (ξ : E) :
    staggeredResidual T ξ = T ξ - ξ := by
  rfl

@[simp, grind =]
theorem staggeredResidual_apply (T : E → E) (ξ : E) :
    staggeredResidual T ξ = T ξ - ξ := by
  rfl

/-- Zero substep residual is equivalent to `ξ` being a fixed point of `T`. -/
@[grind =]
theorem staggeredResidual_eq_zero_iff (T : E → E) (ξ : E) :
    staggeredResidual T ξ = 0 ↔ T ξ = ξ :=
  sub_eq_zero

/-- Strong-coupling equivalence: the staggered residual of `staggeredOp Γ Ξ` vanishes at `ξ` if and
only if there exists an intermediate increment `Δγ = Γ ξ` satisfying the coupled fixed-point
relation `Ξ Δγ ξ = ξ`. -/
theorem staggeredResidual_staggeredOp_eq_zero_iff (Γ : E → F) (Ξ : F → E → E) (ξ : E) :
    staggeredResidual (staggeredOp Γ Ξ) ξ = 0 ↔ ∃ Δγ, Δγ = Γ ξ ∧ Ξ Δγ ξ = ξ := by
  rw [staggeredResidual_eq_zero_iff, staggeredOp_apply]
  exact ⟨fun h ↦ ⟨Γ ξ, rfl, h⟩, fun ⟨_, hγ, hξ⟩ ↦ hγ ▸ hξ⟩

end Residual

section RelaxUpdate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Linear relaxation update $(1 - \omega) \xi + \omega T(\xi)$ combining the previous iterate and
the operator evaluation with weight $\omega \in \mathbb{R}$. -/
def relaxUpdate (T : E → E) (ω : ℝ) (ξ : E) : E :=
  (1 - ω) • ξ + ω • T ξ

theorem relaxUpdate_def (T : E → E) (ω : ℝ) (ξ : E) :
    relaxUpdate T ω ξ = (1 - ω) • ξ + ω • T ξ := by
  rfl

@[simp, grind =]
theorem relaxUpdate_zero (T : E → E) (ξ : E) :
    relaxUpdate T 0 ξ = ξ := by
  simp [relaxUpdate]

@[simp, grind =]
theorem relaxUpdate_one (T : E → E) (ξ : E) :
    relaxUpdate T 1 ξ = T ξ := by
  simp [relaxUpdate]

/-- Incremental residual representation $\mathrm{relaxUpdate}(T, \omega, \xi) =
\xi + \omega (T(\xi) - \xi)$. -/
theorem relaxUpdate_eq_add_smul_residual (T : E → E) (ω : ℝ) (ξ : E) :
    relaxUpdate T ω ξ = ξ + ω • staggeredResidual T ξ := by
  rw [relaxUpdate, staggeredResidual, sub_smul, one_smul, smul_sub]
  abel

/-- The step increment of `relaxUpdate` equals $\omega$ times the substep residual. -/
@[simp, grind =]
theorem relaxUpdate_sub_self (T : E → E) (ω : ℝ) (ξ : E) :
    relaxUpdate T ω ξ - ξ = ω • staggeredResidual T ξ := by
  rw [relaxUpdate_eq_add_smul_residual, add_sub_cancel_left]

/-- Every fixed point of `T` is preserved by `relaxUpdate T ω` for arbitrary relaxation weight
`ω`. -/
theorem relaxUpdate_eq_self_of_fixedPoint {T : E → E} {ξ : E} (h : T ξ = ξ) (ω : ℝ) :
    relaxUpdate T ω ξ = ξ := by
  rw [relaxUpdate_eq_add_smul_residual, staggeredResidual, h, sub_self, smul_zero, add_zero]

/-- Conversely, for any nonzero weight `ω ≠ 0`, a fixed point of `relaxUpdate T ω` is a fixed point
of `T`. -/
theorem fixedPoint_of_relaxUpdate_eq_self {T : E → E} {ω : ℝ} {ξ : E} (hω : ω ≠ 0)
    (h : relaxUpdate T ω ξ = ξ) : T ξ = ξ := by
  have hsub : ω • staggeredResidual T ξ = 0 := by
    rw [← relaxUpdate_sub_self, h, sub_self]
  rcases smul_eq_zero.mp hsub with hω0 | hr0
  · exact absurd hω0 hω
  · exact (staggeredResidual_eq_zero_iff T ξ).mp hr0

end RelaxUpdate

/-! ### 2. Aitken Dynamic Relaxation Parameter and Secant Least-Squares Optimality -/

section AitkenOmega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Aitken's dynamic relaxation update formula
$\omega_i = \omega_{i-1} \left(1 + \frac{\langle r_{i-1} - r_i, r_i\rangle}
{\|r_{i-1} - r_i\|^2}\right)$. -/
noncomputable def aitkenOmega (ωPrev : ℝ) (rPrev rCurr : E) : ℝ :=
  ωPrev * (1 + inner ℝ (rPrev - rCurr) rCurr / ‖rPrev - rCurr‖ ^ 2)

theorem aitkenOmega_def (ωPrev : ℝ) (rPrev rCurr : E) :
    aitkenOmega ωPrev rPrev rCurr =
      ωPrev * (1 + inner ℝ (rPrev - rCurr) rCurr / ‖rPrev - rCurr‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem aitkenOmega_zero_left (rPrev rCurr : E) :
    aitkenOmega 0 rPrev rCurr = 0 := by
  simp [aitkenOmega]

@[simp, grind =]
theorem aitkenOmega_self_right (ωPrev : ℝ) (r : E) :
    aitkenOmega ωPrev r r = ωPrev := by
  simp [aitkenOmega]

/-- Equivalent inner-product representation of Aitken's relaxation parameter when consecutive
residuals are distinct:
$\omega_i = \omega_{i-1} \frac{\langle r_{i-1} - r_i, r_{i-1}\rangle}{\|r_{i-1} - r_i\|^2}$. -/
theorem aitkenOmega_eq_inner_prev (ωPrev : ℝ) {rPrev rCurr : E} (hne : rPrev ≠ rCurr) :
    aitkenOmega ωPrev rPrev rCurr =
      ωPrev * (inner ℝ (rPrev - rCurr) rPrev / ‖rPrev - rCurr‖ ^ 2) := by
  have hdiff : rPrev - rCurr ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖rPrev - rCurr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff)
  have hnorm_ne : ‖rPrev - rCurr‖ ^ 2 ≠ 0 := ne_of_gt hnorm_pos
  have hinner : inner ℝ (rPrev - rCurr) rPrev =
      ‖rPrev - rCurr‖ ^ 2 + inner ℝ (rPrev - rCurr) rCurr := by
    have h1 : inner ℝ (rPrev - rCurr) (rPrev - rCurr + rCurr) =
        ‖rPrev - rCurr‖ ^ 2 + inner ℝ (rPrev - rCurr) rCurr := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]
    rwa [sub_add_cancel] at h1
  rw [aitkenOmega, hinner, add_div, div_self hnorm_ne]

/-- Normal-equation orthogonality for Aitken's secant choice: the secant discrepancy
$\omega_{\mathrm{Aitken}} (r_{i-1} - r_i) - \omega_{i-1} r_{i-1}$ is orthogonal to the residual
difference $r_{i-1} - r_i$. -/
theorem inner_sub_aitkenOmega_secant_eq_zero (ωPrev : ℝ) {rPrev rCurr : E} (hne : rPrev ≠ rCurr) :
    inner ℝ (rPrev - rCurr) (aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev) =
      0 := by
  have hdiff : rPrev - rCurr ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_ne : ‖rPrev - rCurr‖ ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hdiff))
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    aitkenOmega_eq_inner_prev ωPrev hne]
  field_simp [hnorm_ne]
  ring

/-- Exact Pythagorean decomposition of the secant least-squares objective around `aitkenOmega`. -/
theorem norm_secant_sub_sq_eq (ωPrev : ℝ) {rPrev rCurr : E} (hne : rPrev ≠ rCurr) (ω : ℝ) :
    ‖ω • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 =
      ‖aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 +
        (ω - aitkenOmega ωPrev rPrev rCurr) ^ 2 * ‖rPrev - rCurr‖ ^ 2 := by
  set ωA := aitkenOmega ωPrev rPrev rCurr
  set d := rPrev - rCurr
  set v := ωA • d - ωPrev • rPrev
  have hdecomp : ω • d - ωPrev • rPrev = v + (ω - ωA) • d := by
    simp only [v, sub_smul]
    abel
  have horth : inner ℝ v ((ω - ωA) • d) = 0 := by
    rw [inner_smul_right, real_inner_comm, inner_sub_aitkenOmega_secant_eq_zero ωPrev hne, mul_zero]
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- **Secant Least-Squares Optimality**: among all scalar weights $\omega \in \mathbb{R}$,
`aitkenOmega ωPrev rPrev rCurr` minimizes the Euclidean secant residual norm
$\|\omega (r_{i-1} - r_i) - \omega_{i-1} r_{i-1}\|$. -/
theorem norm_aitkenOmega_secant_le (ωPrev : ℝ) {rPrev rCurr : E} (hne : rPrev ≠ rCurr) (ω : ℝ) :
    ‖aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev‖ ≤
      ‖ω • (rPrev - rCurr) - ωPrev • rPrev‖ := by
  have hsq : ‖aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 ≤
      ‖ω • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 := by
    rw [norm_secant_sub_sq_eq ωPrev hne ω]
    have hnonneg : 0 ≤ (ω - aitkenOmega ωPrev rPrev rCurr) ^ 2 * ‖rPrev - rCurr‖ ^ 2 := by
      positivity
    linarith
  nlinarith [norm_nonneg (aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev),
    norm_nonneg (ω • (rPrev - rCurr) - ωPrev • rPrev)]

/-- **Secant Least-Squares Uniqueness**: `aitkenOmega ωPrev rPrev rCurr` is the unique scalar
minimizer of $\|\omega (r_{i-1} - r_i) - \omega_{i-1} r_{i-1}\|$ whenever `rPrev ≠ rCurr`. -/
theorem norm_aitkenOmega_secant_eq_iff (ωPrev : ℝ) {rPrev rCurr : E} (hne : rPrev ≠ rCurr)
    (ω : ℝ) :
    ‖ω • (rPrev - rCurr) - ωPrev • rPrev‖ =
      ‖aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev‖ ↔
      ω = aitkenOmega ωPrev rPrev rCurr := by
  constructor
  · intro h
    have hsq : ‖ω • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 =
        ‖aitkenOmega ωPrev rPrev rCurr • (rPrev - rCurr) - ωPrev • rPrev‖ ^ 2 := by
      rw [h]
    rw [norm_secant_sub_sq_eq ωPrev hne ω] at hsq
    have hprod : (ω - aitkenOmega ωPrev rPrev rCurr) ^ 2 * ‖rPrev - rCurr‖ ^ 2 = 0 := by
      linarith
    have hnorm_ne : ‖rPrev - rCurr‖ ^ 2 ≠ 0 :=
      ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have hsub_sq : (ω - aitkenOmega ωPrev rPrev rCurr) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hnorm_ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq)
  · intro h
    rw [h]

end AitkenOmega

/-! ### 3. Full Dynamic Relaxation Algorithm Trajectory and Exact 2-Step Affine Convergence -/

/-- Substep state $(\xi^i, r_i, \omega_i)$ of the dynamic relaxation algorithm, storing the current
constitutive iterate $\xi$, its substep residual $r = T(\xi) - \xi$, and the relaxation parameter
$\omega$ to be applied at the next relaxation step. -/
@[ext]
structure DynamicRelaxState (E : Type*) where
  /-- Current hardening/constitutive iterate $\xi^i$. -/
  ξ : E
  /-- Substep residual $r_i = T(\xi^i) - \xi^i$. -/
  r : E
  /-- Dynamic relaxation weight $\omega_i$ for producing $\xi^{i+1}$. -/
  ω : ℝ

section DynamicRelaxInit

variable {E : Type*} [AddCommGroup E]

/-- Initial dynamic relaxation state $(\xi^0, r_0, \omega_0) = (\xi_0, T(\xi_0) - \xi_0, 1/2)$. -/
noncomputable def dynamicRelaxInit (T : E → E) (ξ₀ : E) : DynamicRelaxState E :=
  ⟨ξ₀, staggeredResidual T ξ₀, 1 / 2⟩

theorem dynamicRelaxInit_def (T : E → E) (ξ₀ : E) :
    dynamicRelaxInit T ξ₀ = ⟨ξ₀, staggeredResidual T ξ₀, 1 / 2⟩ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxInit_xi (T : E → E) (ξ₀ : E) :
    (dynamicRelaxInit T ξ₀).ξ = ξ₀ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxInit_r (T : E → E) (ξ₀ : E) :
    (dynamicRelaxInit T ξ₀).r = staggeredResidual T ξ₀ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxInit_omega (T : E → E) (ξ₀ : E) :
    (dynamicRelaxInit T ξ₀).ω = 1 / 2 := by
  rfl

end DynamicRelaxInit

section DynamicRelaxAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One substep transition of the dynamic relaxation algorithm: updates $\xi^{i+1} =
(1 - \omega_i)\xi^i + \omega_i T(\xi^i)$, evaluates $r_{i+1} = T(\xi^{i+1}) - \xi^{i+1}$, and
computes $\omega_{i+1} = \mathrm{aitkenOmega}(\omega_i, r_i, r_{i+1})$. -/
noncomputable def dynamicRelaxStep (T : E → E) (st : DynamicRelaxState E) : DynamicRelaxState E :=
  let ξNext := relaxUpdate T st.ω st.ξ
  let rNext := staggeredResidual T ξNext
  ⟨ξNext, rNext, aitkenOmega st.ω st.r rNext⟩

theorem dynamicRelaxStep_def (T : E → E) (st : DynamicRelaxState E) :
    dynamicRelaxStep T st =
      let ξNext := relaxUpdate T st.ω st.ξ
      let rNext := staggeredResidual T ξNext
      ⟨ξNext, rNext, aitkenOmega st.ω st.r rNext⟩ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxStep_xi (T : E → E) (st : DynamicRelaxState E) :
    (dynamicRelaxStep T st).ξ = relaxUpdate T st.ω st.ξ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxStep_r (T : E → E) (st : DynamicRelaxState E) :
    (dynamicRelaxStep T st).r = staggeredResidual T (relaxUpdate T st.ω st.ξ) := by
  rfl

@[simp, grind =]
theorem dynamicRelaxStep_omega (T : E → E) (st : DynamicRelaxState E) :
    (dynamicRelaxStep T st).ω =
      aitkenOmega st.ω st.r (staggeredResidual T (relaxUpdate T st.ω st.ξ)) := by
  rfl

/-- Full substep trajectory $k \mapsto (\xi^k, r_k, \omega_k)$ of the dynamic relaxation algorithm
starting from $\xi_0$. -/
noncomputable def dynamicRelaxIter (T : E → E) (ξ₀ : E) : ℕ → DynamicRelaxState E
  | 0 => dynamicRelaxInit T ξ₀
  | k + 1 => dynamicRelaxStep T (dynamicRelaxIter T ξ₀ k)

theorem dynamicRelaxIter_def (T : E → E) (ξ₀ : E) :
    ∀ k, dynamicRelaxIter T ξ₀ k =
      Nat.rec (dynamicRelaxInit T ξ₀) (fun _ st ↦ dynamicRelaxStep T st) k
  | 0 => by rfl
  | k + 1 => congrArg (dynamicRelaxStep T) (dynamicRelaxIter_def T ξ₀ k)

@[simp, grind =]
theorem dynamicRelaxIter_zero (T : E → E) (ξ₀ : E) :
    dynamicRelaxIter T ξ₀ 0 = dynamicRelaxInit T ξ₀ := by
  rfl

@[simp, grind =]
theorem dynamicRelaxIter_succ (T : E → E) (ξ₀ : E) (k : ℕ) :
    dynamicRelaxIter T ξ₀ (k + 1) = dynamicRelaxStep T (dynamicRelaxIter T ξ₀ k) := by
  rfl

/-- At every substep $k$, the stored residual field equals `staggeredResidual T` at the stored
iterate. -/
@[simp, grind =]
theorem dynamicRelaxIter_r_eq (T : E → E) (ξ₀ : E) :
    ∀ k, (dynamicRelaxIter T ξ₀ k).r = staggeredResidual T (dynamicRelaxIter T ξ₀ k).ξ
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Relative residual stopping criterion $\|r_k\| \le \varepsilon \|r_0\|$ with tolerance
$\varepsilon$. -/
def meetsStoppingCriterion (T : E → E) (ξ₀ : E) (ε : ℝ) (k : ℕ) : Prop :=
  ‖(dynamicRelaxIter T ξ₀ k).r‖ ≤ ε * ‖(dynamicRelaxIter T ξ₀ 0).r‖

theorem meetsStoppingCriterion_def (T : E → E) (ξ₀ : E) (ε : ℝ) (k : ℕ) :
    meetsStoppingCriterion T ξ₀ ε k ↔
      ‖(dynamicRelaxIter T ξ₀ k).r‖ ≤ ε * ‖(dynamicRelaxIter T ξ₀ 0).r‖ := by
  rfl

/-- If the initial guess `ξ₀` is already a fixed point of `T`, the dynamic relaxation trajectory
remains stationary at `(ξ₀, 0, 1/2)` and satisfies the stopping criterion at every step for all
`ε ≥ 0`. -/
theorem dynamicRelaxIter_fixedPoint {T : E → E} {ξ₀ : E} (hfix : T ξ₀ = ξ₀) (k : ℕ) :
    (dynamicRelaxIter T ξ₀ k).ξ = ξ₀ ∧
      (dynamicRelaxIter T ξ₀ k).r = 0 ∧
      (dynamicRelaxIter T ξ₀ k).ω = 1 / 2 ∧
      ∀ ε : ℝ, 0 ≤ ε → meetsStoppingCriterion T ξ₀ ε k := by
  have hstate : dynamicRelaxIter T ξ₀ k = ⟨ξ₀, 0, 1 / 2⟩ := by
    induction k with
    | zero =>
      ext <;> simp [dynamicRelaxInit, staggeredResidual, hfix]
    | succ n ih =>
      rw [dynamicRelaxIter_succ, ih]
      ext
      · simp [dynamicRelaxStep, relaxUpdate_eq_self_of_fixedPoint hfix]
      · simp [dynamicRelaxStep, relaxUpdate_eq_self_of_fixedPoint hfix, staggeredResidual, hfix]
      · simp [dynamicRelaxStep, relaxUpdate_eq_self_of_fixedPoint hfix, staggeredResidual, hfix]
  refine ⟨by rw [hstate], by rw [hstate], by rw [hstate], fun ε _ ↦ ?_⟩
  rw [meetsStoppingCriterion, hstate]
  simp [staggeredResidual, hfix]

/-! #### Exact 2-Step Convergence on Scalar-Multiple Affine Operators -/

private lemma affine_fixedPoint {a : ℝ} (ha : a ≠ 1) (b : E) :
    a • ((1 - a)⁻¹ • b) + b = (1 - a)⁻¹ • b := by
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hcoef : a * (1 - a)⁻¹ + 1 = (1 - a)⁻¹ := by
    field_simp [h1ma]
    ring
  calc
    a • ((1 - a)⁻¹ • b) + b = (a * (1 - a)⁻¹) • b + (1 : ℝ) • b := by
      rw [smul_smul, one_smul]
    _ = (a * (1 - a)⁻¹ + 1) • b := (add_smul _ _ _).symm
    _ = (1 - a)⁻¹ • b := by rw [hcoef]

private lemma affine_staggeredResidual_eq {a : ℝ} (ha : a ≠ 1) (b ξ : E) :
    staggeredResidual (fun x ↦ a • x + b) ξ = (a - 1) • (ξ - (1 - a)⁻¹ • b) := by
  set ξStar : E := (1 - a)⁻¹ • b
  have hfix : a • ξStar + b = ξStar := affine_fixedPoint ha b
  have hdiff : (a • ξ + b) - (a • ξStar + b) = a • (ξ - ξStar) := by
    rw [smul_sub]
    abel
  calc
    staggeredResidual (fun x ↦ a • x + b) ξ = (a • ξ + b) - ξ := rfl
    _ = (a • ξ + b) - (a • ξStar + b) + (a • ξStar + b - ξ) := by abel
    _ = a • (ξ - ξStar) + (ξStar - ξ) := by rw [hdiff, hfix]
    _ = a • (ξ - ξStar) - (1 : ℝ) • (ξ - ξStar) := by rw [one_smul]; abel
    _ = (a - 1) • (ξ - ξStar) := (sub_smul a 1 (ξ - ξStar)).symm

/-- On any scalar-multiple affine operator $T(\xi) = a \xi + b$ with $a \ne 1$ and unique fixed
point $\xi^\star = (1 - a)^{-1} b$ in any real inner product space, starting from any $\xi_0 \ne
\xi^\star$, the first Aitken update recovers the exact inverse eigenvalue weight
$\omega_1 = (1 - a)^{-1}$. -/
theorem dynamicRelaxIter_affine_one_omega {a : ℝ} (ha : a ≠ 1) (b ξ₀ : E)
    (hξ₀ : ξ₀ ≠ (1 - a)⁻¹ • b) :
    (dynamicRelaxIter (fun ξ ↦ a • ξ + b) ξ₀ 1).ω = (1 - a)⁻¹ := by
  set T : E → E := fun ξ ↦ a • ξ + b
  set ξStar : E := (1 - a)⁻¹ • b
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  set e₀ : E := ξ₀ - ξStar
  have he₀ : e₀ ≠ 0 := sub_ne_zero.mpr hξ₀
  set r₀ : E := (a - 1) • e₀
  have hr₀_ne : r₀ ≠ 0 := smul_ne_zero ha1 he₀
  have hr₀ : (dynamicRelaxIter T ξ₀ 0).r = r₀ := by
    simpa [T, r₀, e₀, ξStar] using affine_staggeredResidual_eq ha b ξ₀
  have hξ₁ : (dynamicRelaxIter T ξ₀ 1).ξ = ξ₀ + (1 / 2 : ℝ) • r₀ := by
    rw [dynamicRelaxIter_succ, dynamicRelaxStep_xi, dynamicRelaxIter_zero, dynamicRelaxInit_omega,
      dynamicRelaxInit_xi, relaxUpdate_eq_add_smul_residual]
    have h0 : staggeredResidual T ξ₀ = r₀ := hr₀
    rw [h0]
  have hr₁ : (dynamicRelaxIter T ξ₀ 1).r = ((1 + a) / 2) • r₀ := by
    rw [dynamicRelaxIter_r_eq, hξ₁]
    have hres := affine_staggeredResidual_eq ha b (ξ₀ + (1 / 2 : ℝ) • r₀)
    change staggeredResidual (fun x ↦ a • x + b) (ξ₀ + (1 / 2 : ℝ) • r₀) = ((1 + a) / 2) • r₀
    rw [hres]
    have hsub : ξ₀ + (1 / 2 : ℝ) • r₀ - ξStar = ((1 + a) / 2) • e₀ := by
      calc
        ξ₀ + (1 / 2 : ℝ) • ((a - 1) • e₀) - ξStar =
            (1 : ℝ) • e₀ + ((1 / 2 : ℝ) * (a - 1)) • e₀ := by
          rw [one_smul, smul_smul]
          simp only [e₀]
          abel
        _ = (1 + (1 / 2 : ℝ) * (a - 1)) • e₀ := (add_smul _ _ _).symm
        _ = ((1 + a) / 2) • e₀ := by
          congr 1
          ring
    change (a - 1) • (ξ₀ + (1 / 2 : ℝ) • r₀ - ξStar) = ((1 + a) / 2) • r₀
    rw [hsub, smul_smul]
    simp only [r₀, smul_smul]
    congr 1
    ring
  have hdiff : r₀ - ((1 + a) / 2) • r₀ = ((1 - a) / 2) • r₀ := by
    calc
      r₀ - ((1 + a) / 2) • r₀ = (1 : ℝ) • r₀ - ((1 + a) / 2) • r₀ := by rw [one_smul]
      _ = (1 - (1 + a) / 2) • r₀ := (sub_smul _ _ _).symm
      _ = ((1 - a) / 2) • r₀ := by congr 1; ring
  have hcoef_ne : (1 - a) / 2 ≠ 0 := div_ne_zero h1ma two_ne_zero
  have hne_r : r₀ ≠ ((1 + a) / 2) • r₀ := by
    intro heq
    have hzero : ((1 - a) / 2) • r₀ = 0 := by rw [← hdiff, sub_eq_zero.mpr heq]
    exact hr₀_ne ((smul_eq_zero.mp hzero).resolve_left hcoef_ne)
  have hstep_r : staggeredResidual T (relaxUpdate T (dynamicRelaxIter T ξ₀ 0).ω
      (dynamicRelaxIter T ξ₀ 0).ξ) = (dynamicRelaxIter T ξ₀ 1).r := by
    rw [dynamicRelaxIter_succ, dynamicRelaxStep_r]
  have hω₀ : (dynamicRelaxIter T ξ₀ 0).ω = 1 / 2 := by
    rw [dynamicRelaxIter_zero, dynamicRelaxInit_omega]
  have hnorm_sq_ne : ‖r₀‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hr₀_ne))
  have hinner_diff : inner ℝ (r₀ - ((1 + a) / 2) • r₀) r₀ = ((1 - a) / 2) * ‖r₀‖ ^ 2 := by
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnorm_diff : ‖r₀ - ((1 + a) / 2) • r₀‖ ^ 2 = ((1 - a) / 2) ^ 2 * ‖r₀‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [dynamicRelaxIter_succ, dynamicRelaxStep_omega, hstep_r, hω₀, hr₀, hr₁,
    aitkenOmega_eq_inner_prev (1 / 2) hne_r, hinner_diff, hnorm_diff]
  field_simp [h1ma, hnorm_sq_ne]

/-- Exact 2-step iterate convergence: on $T(\xi) = a \xi + b$ ($a \ne 1$), for any initial guess
$\xi_0 \ne (1 - a)^{-1} b$, the second dynamic relaxation iterate hits the exact fixed point
$(1 - a)^{-1} b$. -/
theorem dynamicRelaxIter_affine_two_xi {a : ℝ} (ha : a ≠ 1) (b ξ₀ : E)
    (hξ₀ : ξ₀ ≠ (1 - a)⁻¹ • b) :
    (dynamicRelaxIter (fun ξ ↦ a • ξ + b) ξ₀ 2).ξ = (1 - a)⁻¹ • b := by
  set T : E → E := fun ξ ↦ a • ξ + b
  set ξStar : E := (1 - a)⁻¹ • b
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hω₁ : (dynamicRelaxIter T ξ₀ 1).ω = (1 - a)⁻¹ :=
    dynamicRelaxIter_affine_one_omega ha b ξ₀ hξ₀
  change relaxUpdate T (dynamicRelaxIter T ξ₀ 1).ω (dynamicRelaxIter T ξ₀ 1).ξ = ξStar
  rw [hω₁, relaxUpdate_eq_add_smul_residual]
  have hres : staggeredResidual T (dynamicRelaxIter T ξ₀ 1).ξ =
      (a - 1) • ((dynamicRelaxIter T ξ₀ 1).ξ - ξStar) :=
    affine_staggeredResidual_eq ha b (dynamicRelaxIter T ξ₀ 1).ξ
  rw [hres, smul_smul]
  have hprod : (1 - a)⁻¹ * (a - 1) = -1 := by
    field_simp [h1ma]
    ring
  rw [hprod, neg_one_smul]
  abel

/-- Regardless of whether $\xi_0 = (1 - a)^{-1} b$ or $\xi_0 \ne (1 - a)^{-1} b$, the second iterate
of dynamic relaxation on $T(\xi) = a \xi + b$ ($a \ne 1$) equals $(1 - a)^{-1} b$. -/
theorem dynamicRelaxIter_affine_two_xi_all {a : ℝ} (ha : a ≠ 1) (b ξ₀ : E) :
    (dynamicRelaxIter (fun ξ ↦ a • ξ + b) ξ₀ 2).ξ = (1 - a)⁻¹ • b := by
  by_cases hξ₀ : ξ₀ = (1 - a)⁻¹ • b
  · subst hξ₀
    have hfix : (fun ξ : E ↦ a • ξ + b) ((1 - a)⁻¹ • b) = (1 - a)⁻¹ • b :=
      affine_fixedPoint ha b
    exact (dynamicRelaxIter_fixedPoint hfix 2).1
  · exact dynamicRelaxIter_affine_two_xi ha b ξ₀ hξ₀

/-- Exact 2-step residual vanishing on any scalar-multiple affine operator $T(\xi) = a \xi + b$
($a \ne 1$). -/
theorem dynamicRelaxIter_affine_two_r {a : ℝ} (ha : a ≠ 1) (b ξ₀ : E) :
    (dynamicRelaxIter (fun ξ ↦ a • ξ + b) ξ₀ 2).r = 0 := by
  rw [dynamicRelaxIter_r_eq, dynamicRelaxIter_affine_two_xi_all ha b ξ₀, staggeredResidual_apply,
    affine_fixedPoint ha b, sub_self]

/-- For every tolerance $\varepsilon \ge 0$, the dynamic relaxation algorithm satisfies the stopping
criterion $\|r_2\| \le \varepsilon \|r_0\|$ in at most two substeps on any scalar-multiple affine
operator $T(\xi) = a \xi + b$ ($a \ne 1$). -/
theorem meetsStoppingCriterion_affine_two {a : ℝ} (ha : a ≠ 1) (b ξ₀ : E) {ε : ℝ} (hε : 0 ≤ ε) :
    meetsStoppingCriterion (fun ξ ↦ a • ξ + b) ξ₀ ε 2 := by
  rw [meetsStoppingCriterion, dynamicRelaxIter_affine_two_r ha b ξ₀, norm_zero]
  exact mul_nonneg hε (norm_nonneg _)

end DynamicRelaxAlgorithm

/-! ### 4. Explicit Range Boundary Witnesses for the Aitken Weight $\omega_i$ -/

section OmegaRangeWitnesses

/-- Boundary witness 1: for the 1D contraction $T(x) = \tfrac{1}{2} x + 1$ starting from $x_0 = 0$,
Aitken's update yields $\omega_1 = 2$, hitting the right endpoint of $(0, 2)$. -/
theorem dynamicRelaxIter_omega_eq_two :
    (dynamicRelaxIter (fun x : ℝ ↦ (1 / 2 : ℝ) * x + 1) 0 1).ω = 2 := by
  have h := dynamicRelaxIter_affine_one_omega (E := ℝ) (a := 1 / 2) (by norm_num) 1 0 (by norm_num)
  have hfun : (fun x : ℝ ↦ (1 / 2 : ℝ) * x + 1) = fun ξ : ℝ ↦ (1 / 2 : ℝ) • ξ + (1 : ℝ) := by
    ext x
    simp [smul_eq_mul]
  rw [hfun, h]
  norm_num

/-- Boundary witness 2: for the 1D contraction $T(x) = \tfrac{3}{4} x + 1$ starting from $x_0 = 0$,
Aitken's update yields $\omega_1 = 4 > 2$, strictly exceeding the interval $(0, 2)$. -/
theorem dynamicRelaxIter_omega_eq_four :
    (dynamicRelaxIter (fun x : ℝ ↦ (3 / 4 : ℝ) * x + 1) 0 1).ω = 4 := by
  have h := dynamicRelaxIter_affine_one_omega (E := ℝ) (a := 3 / 4) (by norm_num) 1 0 (by norm_num)
  have hfun : (fun x : ℝ ↦ (3 / 4 : ℝ) * x + 1) = fun ξ : ℝ ↦ (3 / 4 : ℝ) • ξ + (1 : ℝ) := by
    ext x
    simp [smul_eq_mul]
  rw [hfun, h]
  norm_num

/-- Boundary witness 3: for the 1D expansive affine map $T(x) = 2 x + 1$ starting from $x_0 = 0$,
Aitken's update yields $\omega_1 = -1 < 0$ (and still reaches the exact fixed point $-1$ at step
$2$). -/
theorem dynamicRelaxIter_omega_eq_neg_one :
    (dynamicRelaxIter (fun x : ℝ ↦ (2 : ℝ) * x + 1) 0 1).ω = -1 := by
  have h := dynamicRelaxIter_affine_one_omega (E := ℝ) (a := 2) (by norm_num) 1 0 (by norm_num)
  have hfun : (fun x : ℝ ↦ (2 : ℝ) * x + 1) = fun ξ : ℝ ↦ (2 : ℝ) • ξ + (1 : ℝ) := by
    ext x
    simp [smul_eq_mul]
  rw [hfun, h]
  norm_num

end OmegaRangeWitnesses

/-! ### 5. Geometric Convergence of Bounded-Relaxation Iteration on Contractions -/

section RelaxedIterDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General non-stationary relaxed fixed-point iteration trajectory $\xi^{k+1} =
(1 - \omega_k)\xi^k + \omega_k T(\xi^k)$ driven by a weight sequence $\omega : \mathbb{N} \to
\mathbb{R}$. -/
def relaxedIter (T : E → E) (ω : ℕ → ℝ) (ξ₀ : E) : ℕ → E
  | 0 => ξ₀
  | k + 1 => relaxUpdate T (ω k) (relaxedIter T ω ξ₀ k)

theorem relaxedIter_def (T : E → E) (ω : ℕ → ℝ) (ξ₀ : E) :
    ∀ k, relaxedIter T ω ξ₀ k =
      Nat.rec ξ₀ (fun n ξ ↦ relaxUpdate T (ω n) ξ) k
  | 0 => by rfl
  | k + 1 => congrArg (relaxUpdate T (ω k)) (relaxedIter_def T ω ξ₀ k)

@[simp, grind =]
theorem relaxedIter_zero (T : E → E) (ω : ℕ → ℝ) (ξ₀ : E) :
    relaxedIter T ω ξ₀ 0 = ξ₀ := by
  rfl

@[simp, grind =]
theorem relaxedIter_succ (T : E → E) (ω : ℕ → ℝ) (ξ₀ : E) (k : ℕ) :
    relaxedIter T ω ξ₀ (k + 1) = relaxUpdate T (ω k) (relaxedIter T ω ξ₀ k) := by
  rfl

end RelaxedIterDefs

section BoundedRelaxationConvergence

/-- The iterates of `dynamicRelaxIter` coincide with `relaxedIter` driven by the Aitken weight
sequence `k ↦ (dynamicRelaxIter T ξ₀ k).ω`. -/
theorem dynamicRelaxIter_xi_eq_relaxedIter {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : F → F) (ξ₀ : F) :
    ∀ k, (dynamicRelaxIter T ξ₀ k).ξ = relaxedIter T (fun n ↦ (dynamicRelaxIter T ξ₀ n).ω) ξ₀ k
  | 0 => by rfl
  | k + 1 => by
    rw [dynamicRelaxIter_succ, dynamicRelaxStep_xi, relaxedIter_succ,
      dynamicRelaxIter_xi_eq_relaxedIter T ξ₀ k]

/-- Uniform contraction factor $\rho = \max(1 - \omega_{\min}(1 - L), \omega_{\max}(1 + L) - 1)$
for relaxed fixed-point iteration with weights in $[\omega_{\min}, \omega_{\max}]$ on an
$L$-Lipschitz contraction. -/
def relaxedContractionFactor (L ωMin ωMax : ℝ) : ℝ :=
  max (1 - ωMin * (1 - L)) (ωMax * (1 + L) - 1)

theorem relaxedContractionFactor_def (L ωMin ωMax : ℝ) :
    relaxedContractionFactor L ωMin ωMax = max (1 - ωMin * (1 - L)) (ωMax * (1 + L) - 1) := by
  rfl

/-- Under $0 \le L < 1$, $0 < \omega_{\min} \le \omega_{\max}$, and $\omega_{\max} < 2 / (1 + L)$,
the uniform contraction factor `relaxedContractionFactor L ωMin ωMax` lies strictly in $[0, 1)$. -/
theorem relaxedContractionFactor_mem_Ico {L ωMin ωMax : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hωMin : 0 < ωMin) (hωLe : ωMin ≤ ωMax) (hωMax : ωMax < 2 / (1 + L)) :
    0 ≤ relaxedContractionFactor L ωMin ωMax ∧ relaxedContractionFactor L ωMin ωMax < 1 := by
  have h1pL : 0 < 1 + L := by linarith
  constructor
  · have hsum : 0 ≤ (1 - ωMin * (1 - L)) + (ωMax * (1 + L) - 1) := by
      have hdiff : 0 ≤ (ωMax - ωMin) * (1 - L) + 2 * L * ωMin := by
        have hsub : 0 ≤ ωMax - ωMin := sub_nonneg.mpr hωLe
        have h1mL : 0 ≤ 1 - L := by linarith
        positivity
      have hid : (1 - ωMin * (1 - L)) + (ωMax * (1 + L) - 1) =
          (ωMax - ωMin) * (1 - L) + 2 * L * ωMin + 2 * L * (ωMax - ωMin) := by ring
      have hextra : 0 ≤ 2 * L * (ωMax - ωMin) := by
        have hsub : 0 ≤ ωMax - ωMin := sub_nonneg.mpr hωLe
        positivity
      linarith
    by_cases hle : 1 - ωMin * (1 - L) ≤ ωMax * (1 + L) - 1
    · have hnonneg : 0 ≤ ωMax * (1 + L) - 1 := by linarith
      exact le_trans hnonneg (le_max_right _ _)
    · have hnonneg : 0 ≤ 1 - ωMin * (1 - L) := by linarith
      exact le_trans hnonneg (le_max_left _ _)
  · apply max_lt
    · have hpos : 0 < ωMin * (1 - L) := mul_pos hωMin (by linarith)
      linarith
    · have hlt : ωMax * (1 + L) < 2 := (lt_div_iff₀ h1pL).mp hωMax
      linarith

private lemma abs_one_sub_add_mul_le_relaxedContractionFactor {L ωMin ωMax ω : ℝ}
    (hω₁ : ωMin ≤ ω) (hω₂ : ω ≤ ωMax) (hL₀ : 0 ≤ L) (hL₁ : L ≤ 1) :
    |1 - ω| + ω * L ≤ relaxedContractionFactor L ωMin ωMax := by
  rw [relaxedContractionFactor]
  by_cases h1 : ω ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have hstep : 1 - ω + ω * L ≤ 1 - ωMin * (1 - L) := by
      have hsub : ωMin * (1 - L) ≤ ω * (1 - L) :=
        mul_le_mul_of_nonneg_right hω₁ (sub_nonneg.mpr hL₁)
      linarith
    exact le_trans hstep (le_max_left _ _)
  · push Not at h1
    rw [abs_of_neg (sub_neg.mpr h1)]
    have hstep : -(1 - ω) + ω * L ≤ ωMax * (1 + L) - 1 := by
      have h1pL : 0 ≤ 1 + L := by linarith
      have hmul : ω * (1 + L) ≤ ωMax * (1 + L) := mul_le_mul_of_nonneg_right hω₂ h1pL
      linarith
    exact le_trans hstep (le_max_right _ _)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step contraction bound for `relaxUpdate` toward a fixed point `ξStar`. -/
theorem norm_relaxUpdate_sub_fixedPoint_le {T : E → E} {ξStar : E} {L : ℝ}
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hfix : T ξStar = ξStar) (ω : ℝ) (hω : 0 ≤ ω)
    (ξ : E) :
    ‖relaxUpdate T ω ξ - ξStar‖ ≤ (|1 - ω| + ω * L) * ‖ξ - ξStar‖ := by
  have hsplit : relaxUpdate T ω ξ - ξStar = (1 - ω) • (ξ - ξStar) + ω • (T ξ - T ξStar) := by
    calc
      relaxUpdate T ω ξ - ξStar = ((1 - ω) • ξ + ω • T ξ) - ((1 - ω) • ξStar + ω • ξStar) := by
        rw [relaxUpdate, ← add_smul, sub_add_cancel, one_smul]
      _ = (1 - ω) • (ξ - ξStar) + ω • (T ξ - ξStar) := by
        rw [smul_sub, smul_sub]
        abel
      _ = (1 - ω) • (ξ - ξStar) + ω • (T ξ - T ξStar) := by rw [hfix]
  rw [hsplit]
  calc
    ‖(1 - ω) • (ξ - ξStar) + ω • (T ξ - T ξStar)‖
      ≤ ‖(1 - ω) • (ξ - ξStar)‖ + ‖ω • (T ξ - T ξStar)‖ := norm_add_le _ _
    _ = |1 - ω| * ‖ξ - ξStar‖ + ω * ‖T ξ - T ξStar‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hω]
    _ ≤ |1 - ω| * ‖ξ - ξStar‖ + ω * (L * ‖ξ - ξStar‖) := by
      gcongr
      exact hLip ξ ξStar
    _ = (|1 - ω| + ω * L) * ‖ξ - ξStar‖ := by ring

/-- **Geometric Error Bound**: for an $L$-contraction ($0 \le L < 1$) with fixed point $\xi^\star$
and bounded relaxation weights $\omega_k \in [\omega_{\min}, \omega_{\max}] \subset
(0, 2 / (1 + L))$, the distance $\|\xi^k - \xi^\star\|$ decays geometrically at rate
`relaxedContractionFactor L ωMin ωMax`. -/
theorem norm_relaxedIter_sub_fixedPoint_le {T : E → E} {ω : ℕ → ℝ} (ξ₀ : E) {ξStar : E}
    {L ωMin ωMax : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hfix : T ξStar = ξStar)
    (hωMin : 0 < ωMin) (hωMax : ωMax < 2 / (1 + L))
    (hω : ∀ k, ωMin ≤ ω k ∧ ω k ≤ ωMax) (k : ℕ) :
    ‖relaxedIter T ω ξ₀ k - ξStar‖ ≤
      relaxedContractionFactor L ωMin ωMax ^ k * ‖ξ₀ - ξStar‖ := by
  set ρ := relaxedContractionFactor L ωMin ωMax
  have hωLe : ωMin ≤ ωMax := le_trans (hω 0).1 (hω 0).2
  have hρ₀ : 0 ≤ ρ := (relaxedContractionFactor_mem_Ico hL₀ hL₁ hωMin hωLe hωMax).1
  induction k with
  | zero => simp
  | succ n ih =>
    rw [relaxedIter_succ, pow_succ', mul_assoc]
    have hωn_nonneg : 0 ≤ ω n := le_trans (le_of_lt hωMin) (hω n).1
    have hstep := norm_relaxUpdate_sub_fixedPoint_le hLip hfix (ω n) hωn_nonneg
      (relaxedIter T ω ξ₀ n)
    have hfac := abs_one_sub_add_mul_le_relaxedContractionFactor (hω n).1 (hω n).2 hL₀
      (le_of_lt hL₁)
    calc
      ‖relaxUpdate T (ω n) (relaxedIter T ω ξ₀ n) - ξStar‖
        ≤ (|1 - ω n| + ω n * L) * ‖relaxedIter T ω ξ₀ n - ξStar‖ := hstep
      _ ≤ ρ * ‖relaxedIter T ω ξ₀ n - ξStar‖ :=
        mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
      _ ≤ ρ * (ρ ^ n * ‖ξ₀ - ξStar‖) :=
        mul_le_mul_of_nonneg_left ih hρ₀

/-- `LipschitzWith` specialization of `norm_relaxedIter_sub_fixedPoint_le`. -/
theorem norm_relaxedIter_sub_fixedPoint_le_of_lipschitzWith {T : E → E} {ω : ℕ → ℝ} (ξ₀ : E)
    {ξStar : E} {L : NNReal} {ωMin ωMax : ℝ} (hL₁ : (L : ℝ) < 1) (hLip : LipschitzWith L T)
    (hfix : T ξStar = ξStar) (hωMin : 0 < ωMin) (hωMax : ωMax < 2 / (1 + (L : ℝ)))
    (hω : ∀ k, ωMin ≤ ω k ∧ ω k ≤ ωMax) (k : ℕ) :
    ‖relaxedIter T ω ξ₀ k - ξStar‖ ≤
      relaxedContractionFactor (L : ℝ) ωMin ωMax ^ k * ‖ξ₀ - ξStar‖ :=
  norm_relaxedIter_sub_fixedPoint_le ξ₀ L.coe_nonneg hL₁ hLip.norm_sub_le hfix hωMin hωMax hω k

omit [NormedSpace ℝ E] in
/-- Two-sided equivalence between fixed-point error $\|\xi - \xi^\star\|$ and substep residual norm
$\|T(\xi) - \xi\|$ for an $L$-contraction: $(1 - L)\|\xi - \xi^\star\| \le \|r(\xi)\| \le
(1 + L)\|\xi - \xi^\star\|$. -/
theorem norm_staggeredResidual_bounds_of_contraction {T : E → E} {ξStar : E} {L : ℝ}
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hfix : T ξStar = ξStar) (ξ : E) :
    (1 - L) * ‖ξ - ξStar‖ ≤ ‖staggeredResidual T ξ‖ ∧
      ‖staggeredResidual T ξ‖ ≤ (1 + L) * ‖ξ - ξStar‖ := by
  have hsplit1 : staggeredResidual T ξ = (T ξ - T ξStar) - (ξ - ξStar) := by
    rw [staggeredResidual, hfix]
    abel
  have hsplit2 : ξ - ξStar = (T ξ - T ξStar) - staggeredResidual T ξ := by
    rw [staggeredResidual, hfix]
    abel
  constructor
  · have htri : ‖ξ - ξStar‖ ≤ ‖T ξ - T ξStar‖ + ‖staggeredResidual T ξ‖ := by
      conv_lhs => rw [hsplit2]
      exact norm_sub_le _ _
    have hLbound : ‖T ξ - T ξStar‖ ≤ L * ‖ξ - ξStar‖ := hLip ξ ξStar
    linarith
  · rw [hsplit1]
    have hLbound : ‖T ξ - T ξStar‖ ≤ L * ‖ξ - ξStar‖ := hLip ξ ξStar
    have htri : ‖(T ξ - T ξStar) - (ξ - ξStar)‖ ≤ ‖T ξ - T ξStar‖ + ‖ξ - ξStar‖ :=
      norm_sub_le _ _
    linarith

/-- **Geometric Residual Bound**: under the hypotheses of `norm_relaxedIter_sub_fixedPoint_le`, the
substep residual norm $\|r(\xi^k)\|$ decays as $(1 + L) \rho^k \|\xi_0 - \xi^\star\|$. -/
theorem norm_staggeredResidual_relaxedIter_le {T : E → E} {ω : ℕ → ℝ} (ξ₀ : E) {ξStar : E}
    {L ωMin ωMax : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hfix : T ξStar = ξStar)
    (hωMin : 0 < ωMin) (hωMax : ωMax < 2 / (1 + L))
    (hω : ∀ k, ωMin ≤ ω k ∧ ω k ≤ ωMax) (k : ℕ) :
    ‖staggeredResidual T (relaxedIter T ω ξ₀ k)‖ ≤
      (1 + L) * relaxedContractionFactor L ωMin ωMax ^ k * ‖ξ₀ - ξStar‖ := by
  have hr := (norm_staggeredResidual_bounds_of_contraction hLip hfix (relaxedIter T ω ξ₀ k)).2
  have herr := norm_relaxedIter_sub_fixedPoint_le ξ₀ hL₀ hL₁ hLip hfix hωMin hωMax hω k
  have h1pL : 0 ≤ 1 + L := by linarith
  calc
    ‖staggeredResidual T (relaxedIter T ω ξ₀ k)‖
      ≤ (1 + L) * ‖relaxedIter T ω ξ₀ k - ξStar‖ := hr
    _ ≤ (1 + L) * (relaxedContractionFactor L ωMin ωMax ^ k * ‖ξ₀ - ξStar‖) :=
      mul_le_mul_of_nonneg_left herr h1pL
    _ = (1 + L) * relaxedContractionFactor L ωMin ωMax ^ k * ‖ξ₀ - ξStar‖ := by ring

/-- **Convergence to the Fixed Point**: in any normed space, bounded-relaxation fixed-point
iteration on an $L$-contraction converges in norm to the fixed point $\xi^\star$. -/
theorem tendsto_relaxedIter_fixedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F → F} {ω : ℕ → ℝ} (ξ₀ : F) {ξStar : F} {L ωMin ωMax : ℝ} (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hfix : T ξStar = ξStar)
    (hωMin : 0 < ωMin) (hωMax : ωMax < 2 / (1 + L))
    (hω : ∀ k, ωMin ≤ ω k ∧ ω k ≤ ωMax) :
    Filter.Tendsto (fun k ↦ relaxedIter T ω ξ₀ k) Filter.atTop (nhds ξStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set ρ := relaxedContractionFactor L ωMin ωMax
  have hωLe : ωMin ≤ ωMax := le_trans (hω 0).1 (hω 0).2
  obtain ⟨hρ₀, hρ₁⟩ := relaxedContractionFactor_mem_Ico hL₀ hL₁ hωMin hωLe hωMax
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * ‖ξ₀ - ξStar‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const ‖ξ₀ - ξStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_relaxedIter_sub_fixedPoint_le ξ₀ hL₀ hL₁ hLip hfix hωMin hωMax hω) hpow

/-- **Finite-Time Stopping Termination**: for every relative tolerance $\varepsilon > 0$, bounded
relaxation on an $L$-contraction ($0 \le L < 1$) satisfies the relative residual criterion
$\|r(\xi^k)\| \le \varepsilon \|r(\xi_0)\|$ for all sufficiently large substeps $k$. -/
theorem exists_staggeredResidual_relaxedIter_le_mul_init {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : F → F} {ω : ℕ → ℝ} (ξ₀ : F) {ξStar : F} {L ωMin ωMax : ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hfix : T ξStar = ξStar) (hωMin : 0 < ωMin) (hωMax : ωMax < 2 / (1 + L))
    (hω : ∀ k, ωMin ≤ ω k ∧ ω k ≤ ωMax) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      ‖staggeredResidual T (relaxedIter T ω ξ₀ k)‖ ≤ ε * ‖staggeredResidual T ξ₀‖ := by
  by_cases hr₀ : staggeredResidual T ξ₀ = 0
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hξ₀_fix : T ξ₀ = ξ₀ := (staggeredResidual_eq_zero_iff T ξ₀).mp hr₀
    have hstay : ∀ n, relaxedIter T ω ξ₀ n = ξ₀ := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => rw [relaxedIter_succ, ih, relaxUpdate_eq_self_of_fixedPoint hξ₀_fix]
    rw [hstay k, hr₀, norm_zero, mul_zero]
  · have hr₀_pos : 0 < ‖staggeredResidual T ξ₀‖ := norm_pos_iff.mpr hr₀
    have h1mL_pos : 0 < 1 - L := by linarith
    have hlow₀ := (norm_staggeredResidual_bounds_of_contraction hLip hfix ξ₀).1
    have herr₀_le : ‖ξ₀ - ξStar‖ ≤ ‖staggeredResidual T ξ₀‖ / (1 - L) :=
      (le_div_iff₀ h1mL_pos).mpr (by linarith)
    set ρ := relaxedContractionFactor L ωMin ωMax
    have hωLe : ωMin ≤ ωMax := le_trans (hω 0).1 (hω 0).2
    obtain ⟨hρ₀, hρ₁⟩ := relaxedContractionFactor_mem_Ico hL₀ hL₁ hωMin hωLe hωMax
    have htend : Filter.Tendsto
        (fun k : ℕ ↦ (1 + L) / (1 - L) * ρ ^ k * ‖staggeredResidual T ξ₀‖)
        Filter.atTop (nhds 0) := by
      have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul
        ((1 + L) / (1 - L))).mul_const ‖staggeredResidual T ξ₀‖
      simpa using hp
    have hev : ∀ᶠ k in Filter.atTop,
        (1 + L) / (1 - L) * ρ ^ k * ‖staggeredResidual T ξ₀‖ <
          ε * ‖staggeredResidual T ξ₀‖ :=
      htend.eventually (gt_mem_nhds (mul_pos hε hr₀_pos))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun k hk ↦ ?_⟩
    have hres_k := norm_staggeredResidual_relaxedIter_le ξ₀ hL₀ hL₁ hLip hfix hωMin hωMax hω k
    have hcoef_nonneg : 0 ≤ (1 + L) * ρ ^ k := by
      have h1pL : 0 ≤ 1 + L := by linarith
      exact mul_nonneg h1pL (pow_nonneg hρ₀ k)
    calc
      ‖staggeredResidual T (relaxedIter T ω ξ₀ k)‖
        ≤ (1 + L) * ρ ^ k * ‖ξ₀ - ξStar‖ := hres_k
      _ ≤ (1 + L) * ρ ^ k * (‖staggeredResidual T ξ₀‖ / (1 - L)) :=
        mul_le_mul_of_nonneg_left herr₀_le hcoef_nonneg
      _ = (1 + L) / (1 - L) * ρ ^ k * ‖staggeredResidual T ξ₀‖ := by ring
      _ ≤ ε * ‖staggeredResidual T ξ₀‖ := le_of_lt (hK k hk)

end BoundedRelaxationConvergence

/-! ### 6. Uncoupled Staggered Drift vs. Implicit Staggered Convergence -/

section DriftComparison

/-- One-pass uncoupled (explicit staggered) update error vs. $k$-substep implicit relaxed error on a
coupled system $\Xi_\star = \mathrm{staggeredOp}(\Gamma, \Xi)$ with fixed point $\xi^\star$: one
uncoupled pass only guarantees $\|\Xi(\Gamma(\xi_0), \xi_0) - \xi^\star\| \le L \|\xi_0 -
\xi^\star\|$, whereas $k$ relaxed substeps contract the error by $\rho^k$. -/
theorem norm_uncoupledPass_sub_fixedPoint_le {E F : Type*} [SeminormedAddCommGroup E]
    {Γ : E → F} {Ξ : F → E → E} (ξ₀ : E) {ξStar : E} {L : ℝ}
    (hLip : ∀ x y, ‖staggeredOp Γ Ξ x - staggeredOp Γ Ξ y‖ ≤ L * ‖x - y‖)
    (hfix : staggeredOp Γ Ξ ξStar = ξStar) :
    ‖Ξ (Γ ξ₀) ξ₀ - ξStar‖ ≤ L * ‖ξ₀ - ξStar‖ := by
  have h := hLip ξ₀ ξStar
  rwa [hfix, staggeredOp_apply] at h

/-- Explicit linear slip-increment map $\Gamma(\xi) = c_\gamma \xi + d_\gamma$ modeling a coupled
flow step. -/
def coupledLinearGamma (cγ dγ ξ : ℝ) : ℝ :=
  cγ * ξ + dγ

theorem coupledLinearGamma_def (cγ dγ ξ : ℝ) :
    coupledLinearGamma cγ dγ ξ = cγ * ξ + dγ := by
  rfl

/-- Explicit linear hardening-evolution map $\Xi(\Delta\gamma, \xi) = b_\xi \Delta\gamma + a_\xi \xi
+ d_\xi$ modeling a coupled hardening step. -/
def coupledLinearXi (bξ aξ dξ Δγ ξ : ℝ) : ℝ :=
  bξ * Δγ + aξ * ξ + dξ

theorem coupledLinearXi_def (bξ aξ dξ Δγ ξ : ℝ) :
    coupledLinearXi bξ aξ dξ Δγ ξ = bξ * Δγ + aξ * ξ + dξ := by
  rfl

/-- Staggered composition operator $\Xi_\star(\xi) = \Xi(\Gamma(\xi), \xi)$ for the coupled linear
constitutive prototype. -/
def coupledLinearStaggeredOp (cγ dγ bξ aξ dξ : ℝ) : ℝ → ℝ :=
  staggeredOp (coupledLinearGamma cγ dγ) (coupledLinearXi bξ aξ dξ)

theorem coupledLinearStaggeredOp_def (cγ dγ bξ aξ dξ : ℝ) :
    coupledLinearStaggeredOp cγ dγ bξ aξ dξ =
      staggeredOp (coupledLinearGamma cγ dγ) (coupledLinearXi bξ aξ dξ) := by
  rfl

@[simp, grind =]
theorem coupledLinearStaggeredOp_apply (cγ dγ bξ aξ dξ ξ : ℝ) :
    coupledLinearStaggeredOp cγ dγ bξ aξ dξ ξ =
      (bξ * cγ + aξ) * ξ + (bξ * dγ + dξ) := by
  simp only [coupledLinearStaggeredOp, staggeredOp_apply, coupledLinearGamma, coupledLinearXi]
  ring

/-- **Uncoupled Drift vs. Implicit Dynamic Relaxation Elimination of Drift**: for any coupled linear
system $(\Gamma, \Xi)$ with effective coupling gain $a = b_\xi c_\gamma + a_\xi \notin \{0, 1\}$,
unique strongly coupled fixed point $\xi^\star = (1 - a)^{-1}(b_\xi d_\gamma + d_\xi)$, and non-
equilibrium initial state $\xi_0 \ne \xi^\star$:
1. The unique strongly coupled solution $(\Delta\gamma^\star, \xi^\star)$ satisfies
   $\Delta\gamma^\star = \Gamma(\xi^\star)$ and $\Xi(\Delta\gamma^\star, \xi^\star) = \xi^\star$.
2. A single uncoupled pass $\xi_{\mathrm{uncoupled}} = \Xi(\Gamma(\xi_0), \xi_0)$ leaves strictly
   positive constitutive drift $|\xi_{\mathrm{uncoupled}} - \xi^\star| = |a| |\xi_0 - \xi^\star| >
   0$.
3. Dynamic relaxation (`dynamicRelaxIter`) eliminates the drift completely in 2 substeps:
   $(\text{iter } 2).\xi = \xi^\star$ and $(\text{iter } 2).r = 0$. -/
theorem uncoupled_drift_vs_dynamicRelax_two_step {cγ dγ bξ aξ dξ ξ₀ : ℝ}
    (ha₀ : bξ * cγ + aξ ≠ 0) (ha₁ : bξ * cγ + aξ ≠ 1)
    (hξ₀ : ξ₀ ≠ (1 - (bξ * cγ + aξ))⁻¹ * (bξ * dγ + dξ)) :
    let a := bξ * cγ + aξ
    let b := bξ * dγ + dξ
    let ξStar := (1 - a)⁻¹ * b
    let T := coupledLinearStaggeredOp cγ dγ bξ aξ dξ
    (coupledLinearXi bξ aξ dξ (coupledLinearGamma cγ dγ ξStar) ξStar = ξStar) ∧
      |T ξ₀ - ξStar| = |a| * |ξ₀ - ξStar| ∧
      0 < |T ξ₀ - ξStar| ∧
      (dynamicRelaxIter T ξ₀ 2).ξ = ξStar ∧
      (dynamicRelaxIter T ξ₀ 2).r = 0 := by
  intro a b ξStar T
  have h1ma : 1 - a ≠ 0 := sub_ne_zero.mpr ha₁.symm
  have hT_eq : T = fun ξ : ℝ ↦ a • ξ + b := by
    ext ξ
    simp [T, a, b, smul_eq_mul]
  have hfix : coupledLinearXi bξ aξ dξ (coupledLinearGamma cγ dγ ξStar) ξStar = ξStar := by
    change T ξStar = ξStar
    rw [hT_eq]
    simp only [ξStar, smul_eq_mul]
    field_simp [h1ma]
    ring
  have hdrift_eq : |T ξ₀ - ξStar| = |a| * |ξ₀ - ξStar| := by
    have hdiff : T ξ₀ - ξStar = a * (ξ₀ - ξStar) := by
      have h1 : T ξ₀ - T ξStar = a * (ξ₀ - ξStar) := by
        rw [hT_eq]
        simp only [smul_eq_mul]
        ring
      have hTfix : T ξStar = ξStar := hfix
      rwa [hTfix] at h1
    rw [hdiff, abs_mul]
  have hdrift_pos : 0 < |T ξ₀ - ξStar| := by
    rw [hdrift_eq]
    exact mul_pos (abs_pos.mpr ha₀) (abs_pos.mpr (sub_ne_zero.mpr hξ₀))
  have hξ2 : (dynamicRelaxIter T ξ₀ 2).ξ = ξStar := by
    rw [hT_eq]
    simpa [ξStar, smul_eq_mul] using dynamicRelaxIter_affine_two_xi_all (E := ℝ) ha₁ b ξ₀
  have hr2 : (dynamicRelaxIter T ξ₀ 2).r = 0 := by
    rw [hT_eq]
    exact dynamicRelaxIter_affine_two_r (E := ℝ) ha₁ b ξ₀
  exact ⟨hfix, hdrift_eq, hdrift_pos, hξ2, hr2⟩

/-- Concrete coupled benchmark: for $\Gamma(\xi) = -\tfrac{1}{2}\xi + 1$ and
$\Xi(\Delta\gamma, \xi) = \Delta\gamma + \tfrac{3}{4}\xi + \tfrac{1}{2}$ (effective gain
$a = \tfrac{1}{4}$, unique coupled solution $\xi^\star = 2$, $\Delta\gamma^\star = 0$) starting from
$\xi_0 = 0$, one uncoupled pass yields $\Xi(\Gamma(0), 0) = \tfrac{3}{2}$ with nonzero drift
$|\tfrac{3}{2} - 2| = \tfrac{1}{2} > 0$, whereas the dynamic relaxation algorithm reaches exact
equilibrium $\xi^2 = 2$ with $r_2 = 0$ in $2$ substeps. -/
theorem uncoupled_drift_vs_dynamicRelax_concrete_example :
    let T := coupledLinearStaggeredOp (-1 / 2) 1 1 (3 / 4) (1 / 2)
    coupledLinearXi 1 (3 / 4) (1 / 2) (coupledLinearGamma (-1 / 2) 1 2) 2 = 2 ∧
      T 0 = 3 / 2 ∧
      |T 0 - 2| = 1 / 2 ∧
      (dynamicRelaxIter T 0 2).ξ = 2 ∧
      (dynamicRelaxIter T 0 2).r = 0 := by
  intro T
  have hgen := uncoupled_drift_vs_dynamicRelax_two_step
    (cγ := -1 / 2) (dγ := 1) (bξ := 1) (aξ := 3 / 4) (dξ := 1 / 2) (ξ₀ := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have hT0 : T 0 = 3 / 2 := by
    simp [T]
    norm_num
  refine ⟨?_, hT0, ?_, ?_, hgen.2.2.2.2⟩
  · simp [coupledLinearXi, coupledLinearGamma]
    norm_num
  · rw [hT0]
    norm_num
  · rw [hgen.2.2.2.1]
    norm_num

end DriftComparison

end Papers.arxiv_2401_15962.CrystalPlasticity
end
