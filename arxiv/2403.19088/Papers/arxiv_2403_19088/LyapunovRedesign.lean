module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Marchi, Jonathan Bunton,
   João Pedro Silvestre, and Paulo Tabuada, "A Framework for Time-Varying Optimization via
   Derivative Estimation", arXiv:2403.19088, https://arxiv.org/abs/2403.19088. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2403_19088.NonlinearISS

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Strong Convexity, ISS Lyapunov Families, and Lyapunov Redesign

Formalization of Sections 2 and 3 of Marchi–Bunton–Silvestre–Tabuada
(`main.tex`, `arXiv:2403.19088`):

1. **Section 2 — Strong convexity & minimizing trajectories**:
   first-order tangent-paraboloid criterion `strongConvexOn_of_tangent_le`, existence
   and uniqueness of minimizers `existsUnique_minimizer_of_strongConvexOn` (plus
   differentiable and tangent variants) on closed convex subsets of proper real normed spaces, and
   the canonical trajectory `timeVaryingMinimizer` with `_spec` / `_eq` API.
2. **Section 3 — Optimization ODE, ISS Lyapunov family (`\eqref{eq:iss_lyapunov}`), and Lemma 1**:
   `IsOptODESolFrom`, `IsISSLyapunovFamily`, the fixed-parameter ISS
   theorem `hasISSBound_of_isISSLyapunovFamily_fixed`, explicit gains
   `lyapunovRedesignBeta` and `lyapunovRedesignGain`, and Lemma 1 in both
   continuous-disturbance (`lyapunov_redesign`, `lyapunov_redesign_zero`)
   and a.e./essentially-bounded-disturbance (`lyapunov_redesign_ae`) forms valid from
   any `t₀ ≥ 0`.
3. **Counterexample to unguarded class-$\mathcal{K}$ Lemma 1**:
   `exists_counterexample_lyapunov_redesign_classK_not_kInf` on `n = 1, p = 1`
   showing that when the dissipation rate $\alpha_3$ is merely class $\mathcal{K}$ (bounded) rather
   than $\mathcal{K}_\infty$, all remaining hypotheses of Lemma 1 and `\eqref{eq:input_condition}`
   can hold while `HasISSBound` fails.
4. **Remarks 1 and 2**:
   input existence `exists_input_of_fderiv_ne_zero`, continuous-time Newton Lyapunov
   identities (`\eqref{eq:newton_ode}`, `\eqref{eq:newton_correction}`), and the practical stability
   (ISpS) extension `lyapunov_redesign_isps`.

## Main declarations

* `strongConvexOn_of_tangent_le`,
  `existsUnique_minimizer_of_strongConvexOn`,
  `existsUnique_minimizer_of_strongConvexOn_of_hasFDerivWithinAt`,
  `existsUnique_minimizer_of_tangent_le`,
  `timeVaryingMinimizer`, `timeVaryingMinimizer_spec`,
  `timeVaryingMinimizer_eq`.
* `IsOptODESolFrom`, `IsOptODESolFrom.continuousOn`,
  `IsOptODESolFrom.shift`, `IsISSLyapunovFamily`,
  `hasISSBound_of_isISSLyapunovFamily_fixed`.
* `lyapunovRedesignBeta`, `lyapunovRedesignGain`,
  `hasISSBound_lyapunovRedesign`, `lyapunov_redesign`,
  `lyapunov_redesign_zero`, `hasISSBound_lyapunovRedesign_ae`,
  `lyapunov_redesign_ae`.
* `exists_counterexample_lyapunov_redesign_classK_not_kInf`.
* `exists_input_of_fderiv_ne_zero`,
  `mul_norm_sq_le_inner_fderiv_gradX`,
  `isSymmetric_fderiv_gradX`, `isInvertible_fderiv_gradX`,
  `newtonHessianEquiv`, `fderiv_newtonLyapunov_left`,
  `fderiv_newtonLyapunov_right`,
  `fderiv_newtonLyapunov_left_ne_zero_of_right`,
  `fderiv_newtonLyapunov_left_newtonField`,
  `fderiv_newtonLyapunov_newtonCorrection`,
  `lyapunov_redesign_isps`.

## Source correspondence

* Source preprint: `arXiv:2403.19088` (`main.tex`).
* Section 2, Assumption 1:
  `strongConvexOn_of_tangent_le`,
  `existsUnique_minimizer_of_strongConvexOn`,
  `existsUnique_minimizer_of_tangent_le`, `timeVaryingMinimizer`.
* Section 3, `\eqref{eq:optimization_ode}` and `\eqref{eq:iss_lyapunov}`:
  `IsOptODESolFrom`, `IsISSLyapunovFamily`,
  `hasISSBound_of_isISSLyapunovFamily_fixed`.
* Section 3, Lemma 1 (`\label{lem:lyapunov_redesign}`, `\eqref{eq:input_condition}`,
  `\eqref{eq:lemma_optimization_iss}`): `lyapunovRedesignBeta`,
  `lyapunovRedesignGain`, `lyapunov_redesign`,
  `lyapunov_redesign_zero`, `lyapunov_redesign_ae`.
* Section 3, Remark 1 (`\eqref{eq:newton_ode}`, `\eqref{eq:newton_correction}`):
  `exists_input_of_fderiv_ne_zero` and the Newton Lyapunov/Hessian lemmas.
* Section 3, Remark 2 (ISpS): `lyapunov_redesign_isps`.

## Formalization Notes

* In Section 3 (`\eqref{eq:iss_lyapunov}` and `\label{lem:lyapunov_redesign}`), the preprint states
  $\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in \mathcal{K}$ with $V$ radially unbounded
  (corresponding to $\alpha_1 \in \mathcal{K}_\infty$) without requiring $\alpha_3 \in
  \mathcal{K}_\infty$. When $\alpha_3 \in \mathcal{K}$ is bounded above, Lemma 1 does not hold
  without strengthening $\alpha_3$ to $\mathcal{K}_\infty$ (or restricting the disturbance bound),
  as demonstrated by `exists_counterexample_lyapunov_redesign_classK_not_kInf`.
* In Section 2, the parameter quantifier at the end of the
  display writes $\theta \in \Theta$ where the fixed parameter $\overline{\theta} \in \Theta$ is
  intended, and existence of a constrained minimizer on a closed convex set $\mathcal{X}$ requires
  $\mathcal{X}$ to be nonempty.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_19088

/-! ## 1. Strong Convexity and Unique Time-Varying Minimizers -/

section SectionTwo

/-- **First-order tangent-paraboloid sufficiency for strong convexity**: if `X` is convex and
`f` lies above its tangent paraboloid `f x + f' x (y - x) + (μ / 2) * ‖y - x‖ ^ 2` for all
`x, y ∈ X`, then `f` is `μ`-strongly convex on `X`. -/
theorem strongConvexOn_of_tangent_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {μ : ℝ} {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hX : Convex ℝ X)
    (hle : ∀ x ∈ X, ∀ y ∈ X, f x + f' x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) :
    StrongConvexOn X μ f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : E := a • x + b • y
  have hz : z ∈ X := hX hx hy ha hb hab
  have hzx := hle z hz x hx
  have hzy := hle z hz y hy
  have hxz : x - z = b • (x - y) := by
    dsimp [z]
    calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    dsimp [z]
    calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hlin : a * f' z (x - z) + b * f' z (y - z) = 0 := by
    rw [hxz, hyz, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hnorm : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2)
      _ = a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
  have hcomb : a * (f z + f' z (x - z) + μ / 2 * ‖x - z‖ ^ 2) +
      b * (f z + f' z (y - z) + μ / 2 * ‖y - z‖ ^ 2) ≤ a * f x + b * f y :=
    add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
  have hlhs : a * (f z + f' z (x - z) + μ / 2 * ‖x - z‖ ^ 2) +
      b * (f z + f' z (y - z) + μ / 2 * ‖y - z‖ ^ 2) =
      f z + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    calc a * (f z + f' z (x - z) + μ / 2 * ‖x - z‖ ^ 2) +
          b * (f z + f' z (y - z) + μ / 2 * ‖y - z‖ ^ 2)
      _ = (a + b) * f z + (a * f' z (x - z) + b * f' z (y - z)) +
            μ / 2 * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by ring
      _ = f z + a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [hab, one_mul, hlin, add_zero, hnorm]; ring
  simp only [smul_eq_mul]
  linarith

/-- **Existence and uniqueness of constrained minimizers under strong convexity**: on any nonempty
closed convex subset `X` of a proper real normed space `E`, a continuous `μ`-strongly convex
function `f` (`μ > 0`) attains a unique global minimum on `X`. -/
theorem existsUnique_minimizer_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {X : Set E} {μ : ℝ} {f : E → ℝ}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f X) (hf : StrongConvexOn X μ f) :
    ∃! xStar ∈ X, IsMinOn f X xStar := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let K₁ : Set E := X ∩ Metric.closedBall x₀ 1
  have hK₁_ne : K₁.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self zero_le_one⟩
  have hK₁_comp : IsCompact K₁ :=
    (isCompact_closedBall x₀ 1).of_isClosed_subset
      (hX_cl.inter Metric.isClosed_closedBall) Set.inter_subset_right
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    hK₁_comp.exists_isMinOn hK₁_ne (hf_cont.mono Set.inter_subset_left)
  let m₀ : ℝ := f y₀
  have hm₀_le : m₀ ≤ f x₀ := hy₀_min ⟨hx₀, Metric.mem_closedBall_self zero_le_one⟩
  let R : ℝ := 1 + 2 * (f x₀ - m₀) / μ
  have hR : 1 ≤ R := by
    have hnonneg : 0 ≤ 2 * (f x₀ - m₀) / μ :=
      div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hm₀_le)) hμ.le
    linarith
  have hsublevel : ∀ x ∈ X, f x ≤ f x₀ → ‖x - x₀‖ ≤ R := by
    intro x hx hfx
    by_cases hx1 : ‖x - x₀‖ ≤ 1
    · exact hx1.trans hR
    · push Not at hx1
      have hpos : 0 < ‖x - x₀‖ := zero_lt_one.trans hx1
      let t : ℝ := ‖x - x₀‖⁻¹
      have ht0 : 0 < t := inv_pos.mpr hpos
      have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hx1
      let y : E := (1 - t) • x₀ + t • x
      have hyX : y ∈ X := hf.1 hx₀ hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hyB : y ∈ Metric.closedBall x₀ 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hy_sub : y - x₀ = t • (x - x₀) := by dsimp [y]; module
        rw [hy_sub, norm_smul, Real.norm_of_nonneg ht0.le]
        simp [t, hpos.ne']
      have hm₀_y : m₀ ≤ f y := hy₀_min ⟨hyX, hyB⟩
      have hsc := hf.2 hx₀ hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, norm_sub_rev x₀ x] at hsc
      have hmul_f : (1 - t) * f x₀ + t * f x ≤ f x₀ :=
        by linarith [mul_le_mul_of_nonneg_left hfx ht0.le]
      have htx : t * ‖x - x₀‖ = 1 := inv_mul_cancel₀ hpos.ne'
      have hquad : (1 - t) * t * (μ / 2 * ‖x - x₀‖ ^ 2) = μ / 2 * (‖x - x₀‖ - 1) := by
        calc (1 - t) * t * (μ / 2 * ‖x - x₀‖ ^ 2)
          _ = μ / 2 * ((1 - t) * (t * ‖x - x₀‖) * ‖x - x₀‖) := by ring
          _ = μ / 2 * ((1 - t) * 1 * ‖x - x₀‖) := by rw [htx]
          _ = μ / 2 * (‖x - x₀‖ - t * ‖x - x₀‖) := by ring
          _ = μ / 2 * (‖x - x₀‖ - 1) := by rw [htx]
      have hineq : μ / 2 * (‖x - x₀‖ - 1) ≤ f x₀ - m₀ := by linarith
      have hdiv : ‖x - x₀‖ - 1 ≤ 2 * (f x₀ - m₀) / μ := by rw [le_div_iff₀ hμ]; linarith
      dsimp [R]; linarith
  let K : Set E := X ∩ Metric.closedBall x₀ R
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, Metric.mem_closedBall_self (zero_le_one.trans hR)⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall x₀ R).of_isClosed_subset
      (hX_cl.inter Metric.isClosed_closedBall) Set.inter_subset_right
  obtain ⟨xStar, hxStar_mem, hxStar_Kmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (hf_cont.mono Set.inter_subset_left)
  have hxStar_min : IsMinOn f X xStar := by
    intro y hy
    by_cases hy0 : f y ≤ f x₀
    · refine hxStar_Kmin ⟨hy, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_eq_norm]
      exact hsublevel y hy hy0
    · push Not at hy0
      exact (hxStar_Kmin ⟨hx₀, Metric.mem_closedBall_self (zero_le_one.trans hR)⟩).trans hy0.le
  refine ⟨xStar, ⟨hxStar_mem.1, hxStar_min⟩, fun y ⟨hyX, hy_min⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := (hf.strictConvexOn hμ).2 hxStar_mem.1 hyX (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_ge : f xStar ≤ f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) :=
    hxStar_min (hf.1 hxStar_mem.1 hyX (by norm_num) (by norm_num) (by norm_num))
  have heq : f xStar = f y := le_antisymm (hxStar_min hyX) (hy_min hxStar_mem.1)
  simp only [smul_eq_mul] at hstrict
  linarith

/-- **Existence and uniqueness of constrained minimizers for differentiable strongly convex
functions**: deriving continuity on `X` from `HasFDerivWithinAt`. -/
theorem existsUnique_minimizer_of_strongConvexOn_of_hasFDerivWithinAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {X : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hμ : 0 < μ)
    (hf : StrongConvexOn X μ f)
    (hd : ∀ x ∈ X, HasFDerivWithinAt f (innerSL ℝ (g x)) X x) :
    ∃! xStar ∈ X, IsMinOn f X xStar :=
  existsUnique_minimizer_of_strongConvexOn hX_ne hX_cl hμ
    (fun x hx ↦ (hd x hx).continuousWithinAt) hf

/-- **Existence and uniqueness of constrained minimizers from the first-order tangent
paraboloid inequality**. -/
theorem existsUnique_minimizer_of_tangent_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {X : Set E} {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hμ : 0 < μ)
    (hf_cont : ContinuousOn f X)
    (hle : ∀ x ∈ X, ∀ y ∈ X, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) :
    ∃! xStar ∈ X, IsMinOn f X xStar :=
  existsUnique_minimizer_of_strongConvexOn hX_ne hX_cl hμ hf_cont
    (strongConvexOn_of_tangent_le (f' := fun x ↦ innerSL ℝ (g x)) hX_conv
      (by simpa only [innerSL_apply_apply] using hle))

/-- Canonical time-varying minimizer trajectory `θ ↦ argmin_{x ∈ X} f x θ` selected via
`Classical.choose` on `Θ`, defaulting to `0` off `Θ`. -/
noncomputable def timeVaryingMinimizer {E P : Type*} [Zero E] (X : Set E) (Θ : Set P)
    (f : E → P → ℝ) (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    (θ : P) : E := by
  classical
  exact if hθ : θ ∈ Θ then (h θ hθ).exists.choose else 0

/-- Outside the parameter domain `Θ`, `timeVaryingMinimizer` defaults to `0`. -/
@[simp]
theorem timeVaryingMinimizer_of_notMem {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∉ Θ) :
    timeVaryingMinimizer X Θ f h θ = 0 := by
  classical
  unfold timeVaryingMinimizer
  split_ifs
  rfl

/-- Specification of `timeVaryingMinimizer` on `Θ`: it lies in `X` and minimizes
`x ↦ f x θ` over `X`. -/
theorem timeVaryingMinimizer_spec {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∈ Θ) :
    timeVaryingMinimizer X Θ f h θ ∈ X ∧
      IsMinOn (fun x ↦ f x θ) X (timeVaryingMinimizer X Θ f h θ) := by
  classical
  unfold timeVaryingMinimizer
  split_ifs
  exact (h θ hθ).exists.choose_spec

/-- Feasibility of `timeVaryingMinimizer` on `Θ`. -/
theorem timeVaryingMinimizer_mem {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∈ Θ) :
    timeVaryingMinimizer X Θ f h θ ∈ X :=
  (timeVaryingMinimizer_spec h hθ).1

/-- Optimality of `timeVaryingMinimizer` on `Θ`. -/
theorem timeVaryingMinimizer_isMinOn {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∈ Θ) :
    IsMinOn (fun x ↦ f x θ) X (timeVaryingMinimizer X Θ f h θ) :=
  (timeVaryingMinimizer_spec h hθ).2

/-- Uniqueness characterization of `timeVaryingMinimizer` on `Θ`. -/
theorem timeVaryingMinimizer_eq {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∈ Θ) {xStar : E} (hx : xStar ∈ X)
    (hmin : IsMinOn (fun x ↦ f x θ) X xStar) :
    timeVaryingMinimizer X Θ f h θ = xStar :=
  (h θ hθ).unique (timeVaryingMinimizer_spec h hθ) ⟨hx, hmin⟩

/-- Equivalence characterization of `timeVaryingMinimizer` on `Θ`. -/
theorem timeVaryingMinimizer_eq_iff {E P : Type*} [Zero E] {X : Set E} {Θ : Set P}
    {f : E → P → ℝ} (h : ∀ θ ∈ Θ, ∃! xStar ∈ X, IsMinOn (fun x ↦ f x θ) X xStar)
    {θ : P} (hθ : θ ∈ Θ) {xStar : E} :
    timeVaryingMinimizer X Θ f h θ = xStar ↔
      xStar ∈ X ∧ IsMinOn (fun x ↦ f x θ) X xStar :=
  ⟨fun heq ↦ heq ▸ timeVaryingMinimizer_spec h hθ,
    fun ⟨hx, hmin⟩ ↦ timeVaryingMinimizer_eq h hθ hx hmin⟩

end SectionTwo

/-! ## 2. Optimization ODE, ISS Lyapunov Family, and Lemma 1 -/

section OptODEAndISSLyapunov

/-- Solution predicate for the driven optimization ODE `\dot{x}(t) = g(x(t), \theta(t)) + u(t)`
(`t ≥ t₀`, `\eqref{eq:optimization_ode}`). -/
def IsOptODESolFrom {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → P → E) (θ : ℝ → P) (u : ℝ → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ≥ t₀, HasDerivAt x (g (x t) (θ t) + u t) t

/-- Definitional unfolding of `IsOptODESolFrom`. -/
theorem isOptODESolFrom_def {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → P → E) (θ : ℝ → P) (u : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsOptODESolFrom g θ u t₀ x =
      (∀ t ≥ t₀, HasDerivAt x (g (x t) (θ t) + u t) t) := rfl

/-- Characterization of `IsOptODESolFrom`. -/
@[simp, grind =]
theorem isOptODESolFrom_iff {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P → E} {θ : ℝ → P} {u : ℝ → E} {t₀ : ℝ} {x : ℝ → E} :
    IsOptODESolFrom g θ u t₀ x ↔ ∀ t ≥ t₀, HasDerivAt x (g (x t) (θ t) + u t) t :=
  Iff.rfl

namespace IsOptODESolFrom

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → P → E} {θ : ℝ → P} {u : ℝ → E} {t₀ : ℝ} {x : ℝ → E}

/-- Pointwise derivative of an `IsOptODESolFrom` trajectory at `t ≥ t₀`. -/
theorem hasDerivAt (hx : IsOptODESolFrom g θ u t₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt x (g (x t) (θ t) + u t) t :=
  hx t ht

/-- Continuity of an `IsOptODESolFrom` trajectory on `[t₀, ∞)`. -/
theorem continuousOn (hx : IsOptODESolFrom g θ u t₀ x) : ContinuousOn x (Set.Ici t₀) :=
  fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt

/-- Shifting the basepoint of an `IsOptODESolFrom` trajectory forward to `t₁ ≥ t₀`. -/
theorem shift (hx : IsOptODESolFrom g θ u t₀ x) {t₁ : ℝ} (ht₁ : t₀ ≤ t₁) :
    IsOptODESolFrom g θ u t₁ x :=
  fun t ht ↦ hx t (ht₁.trans ht)

/-- Time-translation of an `IsOptODESolFrom` trajectory by `τ : ℝ`. -/
theorem translate (hx : IsOptODESolFrom g θ u t₀ x) (τ : ℝ) :
    IsOptODESolFrom g (fun s ↦ θ (s + τ)) (fun s ↦ u (s + τ)) (t₀ - τ) (fun s ↦ x (s + τ)) :=
  fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ r + τ) 1 s := by simpa using (hasDerivAt_id s).add_const τ
    simpa only [Function.comp_def, one_smul] using (hx (s + τ) (by linarith)).scomp s hlin

end IsOptODESolFrom

/-- **ISS Lyapunov family predicate (`\eqref{eq:iss_lyapunov}`)** parameterized by `θ ∈ Θ`:
`α₁, α₃ ∈ \mathcal{K}_\infty`, `α₂, α₄ ∈ \mathcal{K}`, `V(x, θ) ≥ 0`, `V(x^*(θ), θ) = 0`,
`α₁ ‖x - x^*(θ)‖ ≤ V(x, θ) ≤ α₂ ‖x - x^*(θ)‖`, and
`D_x V(x, θ)(g(x, θ) + v) ≤ -α₃(V(x, θ)) + α₄(‖v‖)`. -/
def IsISSLyapunovFamily {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → P → E) (Θ : Set P) (xStar : P → E) (V : E → P → ℝ)
    (α₁ α₂ α₃ α₄ : ℝ → ℝ) : Prop :=
  ODE.IsClassKInf α₁ ∧ ODE.IsClassK α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK α₄ ∧
    ∀ x : E, ∀ θ ∈ Θ,
      0 ≤ V x θ ∧ V (xStar θ) θ = 0 ∧ α₁ ‖x - xStar θ‖ ≤ V x θ ∧
        V x θ ≤ α₂ ‖x - xStar θ‖ ∧
        ∀ v : E, fderiv ℝ (fun z ↦ V z θ) x (g x θ + v) ≤ -α₃ (V x θ) + α₄ ‖v‖

/-- Definitional unfolding of `IsISSLyapunovFamily`. -/
theorem isISSLyapunovFamily_def {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → P → E) (Θ : Set P) (xStar : P → E) (V : E → P → ℝ)
    (α₁ α₂ α₃ α₄ : ℝ → ℝ) :
    IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄ =
      (ODE.IsClassKInf α₁ ∧ ODE.IsClassK α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK α₄ ∧
        ∀ x : E, ∀ θ ∈ Θ,
          0 ≤ V x θ ∧ V (xStar θ) θ = 0 ∧ α₁ ‖x - xStar θ‖ ≤ V x θ ∧
            V x θ ≤ α₂ ‖x - xStar θ‖ ∧
            ∀ v : E, fderiv ℝ (fun z ↦ V z θ) x (g x θ + v) ≤ -α₃ (V x θ) + α₄ ‖v‖) := rfl

/-- Characterization of `IsISSLyapunovFamily`. -/
@[grind =]
theorem isISSLyapunovFamily_iff {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} :
    IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄ ↔
      ODE.IsClassKInf α₁ ∧ ODE.IsClassK α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK α₄ ∧
        ∀ x : E, ∀ θ ∈ Θ,
          0 ≤ V x θ ∧ V (xStar θ) θ = 0 ∧ α₁ ‖x - xStar θ‖ ≤ V x θ ∧
            V x θ ≤ α₂ ‖x - xStar θ‖ ∧
            ∀ v : E, fderiv ℝ (fun z ↦ V z θ) x (g x θ + v) ≤ -α₃ (V x θ) + α₄ ‖v‖ :=
  Iff.rfl

namespace IsISSLyapunovFamily

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
  {α₁ α₂ α₃ α₄ : ℝ → ℝ}

theorem isClassKInf_alpha1 (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) :
    ODE.IsClassKInf α₁ := h.1

theorem isClassK_alpha2 (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) :
    ODE.IsClassK α₂ := h.2.1

theorem isClassKInf_alpha3 (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) :
    ODE.IsClassKInf α₃ := h.2.2.1

theorem isClassK_alpha4 (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) :
    ODE.IsClassK α₄ := h.2.2.2.1

theorem nonneg (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) (x : E) {θ : P} (hθ : θ ∈ Θ) :
    0 ≤ V x θ :=
  (h.2.2.2.2 x θ hθ).1

theorem eq_zero (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) {θ : P} (hθ : θ ∈ Θ) :
    V (xStar θ) θ = 0 :=
  (h.2.2.2.2 (xStar θ) θ hθ).2.1

theorem lower (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) (x : E) {θ : P} (hθ : θ ∈ Θ) :
    α₁ ‖x - xStar θ‖ ≤ V x θ :=
  (h.2.2.2.2 x θ hθ).2.2.1

theorem upper (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) (x : E) {θ : P} (hθ : θ ∈ Θ) :
    V x θ ≤ α₂ ‖x - xStar θ‖ :=
  (h.2.2.2.2 x θ hθ).2.2.2.1

theorem fderiv_le (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) (x : E) {θ : P} (hθ : θ ∈ Θ)
    (v : E) : fderiv ℝ (fun z ↦ V z θ) x (g x θ + v) ≤ -α₃ (V x θ) + α₄ ‖v‖ :=
  (h.2.2.2.2 x θ hθ).2.2.2.2 v

/-- Autonomous dissipation inequality `D_x V(x, θ)(g(x, θ)) ≤ -α₃(V(x, θ))` obtained at
`v = 0`. -/
theorem fderiv_zero_le (h : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄) (x : E) {θ : P}
    (hθ : θ ∈ Θ) : fderiv ℝ (fun z ↦ V z θ) x (g x θ) ≤ -α₃ (V x θ) := by
  simpa only [add_zero, norm_zero, h.isClassK_alpha4.map_zero] using h.fderiv_le x hθ 0

end IsISSLyapunovFamily

/-- **Fixed-parameter ISS trajectory bound**: for any fixed `θ₀ ∈ Θ`, any `IsOptODESolFrom`
trajectory `x` driven by a continuous input `u` on `[t₀, ∞)` satisfies `HasISSBound` around
`xStar θ₀` with explicit gains depending only on `(α₁, α₂, α₃, α₄)`. -/
theorem hasISSBound_of_isISSLyapunovFamily_fixed {E P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) (hV_diff : Differentiable ℝ (fun z ↦ V z θ₀))
    {u : ℝ → E} {x : ℝ → E} {t₀ : ℝ} (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx : IsOptODESolFrom g (fun _ ↦ θ₀) u t₀ x) :
    let β : ℝ → ℝ → ℝ := fun r s ↦
      Dynamics.invClassKInf α₁ hV.isClassKInf_alpha1
        (2 * lyapunovDecayBeta α₃ hV.isClassKInf_alpha3 (α₂ r) s)
    let κ : ℝ → ℝ := fun r ↦
      Dynamics.invClassKInf α₁ hV.isClassKInf_alpha1
        (2 * Dynamics.invClassKInf α₃ hV.isClassKInf_alpha3 (2 * α₄ r))
    ODE.IsClassKL β ∧ ODE.IsClassK κ ∧ HasISSBound β κ (fun _ ↦ xStar θ₀) u x t₀ := by
  let W : ℝ → ℝ := fun s ↦ V (x s) θ₀
  let W' : ℝ → ℝ := fun s ↦ fderiv ℝ (fun z ↦ V z θ₀) (x s) (g (x s) θ₀ + u s)
  have hWd_at : ∀ s ≥ t₀, HasDerivAt W (W' s) s := fun s hs ↦
    (hV_diff (x s)).hasFDerivAt.comp_hasDerivAt s (hx s hs)
  exact hasISSBound_of_lyapunov hV.isClassKInf_alpha1 hV.isClassK_alpha2
    hV.isClassKInf_alpha3 hV.isClassK_alpha4
    (fun s _ ↦ hV.lower (x s) hθ₀)
    (fun s _ ↦ hV.upper (x s) hθ₀)
    (fun s hs ↦ (hWd_at s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hWd_at s hs).hasDerivWithinAt)
    hu_cont
    (fun s _ ↦ hV.fderiv_le (x s) hθ₀ (u s))

/-- Explicit class-$\mathcal{KL}$ decay function for Lemma 1,
depending only on `(α₁, α₂, α₃)`. -/
noncomputable def lyapunovRedesignBeta (α₁ α₂ α₃ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r s : ℝ) : ℝ :=
  Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s)

/-- Definitional unfolding of `lyapunovRedesignBeta`. -/
theorem lyapunovRedesignBeta_def (α₁ α₂ α₃ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r s : ℝ) :
    lyapunovRedesignBeta α₁ α₂ α₃ hα₁ hα₃ r s =
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s) := rfl

/-- Evaluation formula for `lyapunovRedesignBeta`. -/
@[simp, grind =]
theorem lyapunovRedesignBeta_apply (α₁ α₂ α₃ : ℝ → ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r s : ℝ) :
    lyapunovRedesignBeta α₁ α₂ α₃ hα₁ hα₃ r s =
      Dynamics.invClassKInf α₁ hα₁ (2 * lyapunovDecayBeta α₃ hα₃ (α₂ r) s) := rfl

/-- `lyapunovRedesignBeta` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_lyapunovRedesignBeta {α₁ α₂ α₃ : ℝ → ℝ} (hα₁ : ODE.IsClassKInf α₁)
    (hα₂ : ODE.IsClassK α₂) (hα₃ : ODE.IsClassKInf α₃) :
    ODE.IsClassKL (lyapunovRedesignBeta α₁ α₂ α₃ hα₁ hα₃) :=
  (((isClassKL_lyapunovDecayBeta hα₃).comp_left hα₂).const_mul zero_lt_two).comp_outer
    (Dynamics.isClassKInf_invClassKInf hα₁).isClassK

/-- Explicit class-$\mathcal{K}$ disturbance gain for Lemma 1,
depending only on `(α₁, α₃, M)`. Using `M + 1` ensures strict monotonicity even when `M = 0`. -/
noncomputable def lyapunovRedesignGain (α₁ α₃ : ℝ → ℝ) (M : ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r : ℝ) : ℝ :=
  Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * ((M + 1) * r)))

/-- Definitional unfolding of `lyapunovRedesignGain`. -/
theorem lyapunovRedesignGain_def (α₁ α₃ : ℝ → ℝ) (M : ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r : ℝ) :
    lyapunovRedesignGain α₁ α₃ M hα₁ hα₃ r =
      Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * ((M + 1) * r))) := rfl

/-- Evaluation formula for `lyapunovRedesignGain`. -/
@[simp, grind =]
theorem lyapunovRedesignGain_apply (α₁ α₃ : ℝ → ℝ) (M : ℝ) (hα₁ : ODE.IsClassKInf α₁)
    (hα₃ : ODE.IsClassKInf α₃) (r : ℝ) :
    lyapunovRedesignGain α₁ α₃ M hα₁ hα₃ r =
      Dynamics.invClassKInf α₁ hα₁ (2 * Dynamics.invClassKInf α₃ hα₃ (2 * ((M + 1) * r))) := rfl

/-- `lyapunovRedesignGain` belongs to `ODE.IsClassK` for every `0 ≤ M`. -/
theorem isClassK_lyapunovRedesignGain {α₁ α₃ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hα₁ : ODE.IsClassKInf α₁) (hα₃ : ODE.IsClassKInf α₃) :
    ODE.IsClassK (lyapunovRedesignGain α₁ α₃ M hα₁ hα₃) :=
  ((Dynamics.isClassKInf_invClassKInf hα₁).isClassK.comp (ODE.isClassK_mul_left zero_lt_two)).comp
    (((Dynamics.isClassKInf_invClassKInf hα₃).isClassK.comp
      (ODE.isClassK_mul_left zero_lt_two)).comp
      (ODE.isClassK_mul_left (by linarith : (0 : ℝ) < M + 1)))

private lemma fderiv_uncurry_eq_add {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {V : E → P → ℝ}
    (hV_diff : Differentiable ℝ (Function.uncurry V)) (x : E) (θ : P) (v : E) (w : P) :
    fderiv ℝ (Function.uncurry V) (x, θ) (v, w) =
      fderiv ℝ (fun z ↦ V z θ) x v + fderiv ℝ (fun τ ↦ V x τ) θ w := by
  have h1 : HasFDerivAt (Function.uncurry V ∘ fun z : E ↦ (z, θ))
      ((fderiv ℝ (Function.uncurry V) (x, θ)).comp (ContinuousLinearMap.inl ℝ E P)) x :=
    (hV_diff (x, θ)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x θ)
  have h2 : HasFDerivAt (Function.uncurry V ∘ fun τ : P ↦ (x, τ))
      ((fderiv ℝ (Function.uncurry V) (x, θ)).comp (ContinuousLinearMap.inr ℝ E P)) θ :=
    (hV_diff (x, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)
  change HasFDerivAt (fun z ↦ V z θ) _ x at h1
  change HasFDerivAt (fun τ ↦ V x τ) _ θ at h2
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma lyapunov_redesign_dissipation_bound {E P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M)
    {x : E} {θ : P} (hθ : θ ∈ Θ) (u : E) (θ' d : P)
    (hinput : fderiv ℝ (fun z ↦ V z θ) x u + fderiv ℝ (fun τ ↦ V x τ) θ (θ' + d) ≤ 0) :
    fderiv ℝ (Function.uncurry V) (x, θ) (g x θ + u, θ') ≤ -α₃ (V x θ) + (M + 1) * ‖d‖ := by
  rw [fderiv_uncurry_eq_add hV_diff x θ (g x θ + u) θ']
  have hlin_x : fderiv ℝ (fun z ↦ V z θ) x (g x θ + u) =
      fderiv ℝ (fun z ↦ V z θ) x (g x θ) + fderiv ℝ (fun z ↦ V z θ) x u :=
    map_add _ _ _
  have hlin_θ : fderiv ℝ (fun τ ↦ V x τ) θ θ' =
      fderiv ℝ (fun τ ↦ V x τ) θ (θ' + d) - fderiv ℝ (fun τ ↦ V x τ) θ d := by
    rw [← map_sub, add_sub_cancel_right]
  have haut := hV.fderiv_zero_le x hθ
  have hnorm_d : -fderiv ℝ (fun τ ↦ V x τ) θ d ≤ M * ‖d‖ := by
    have h1 : -fderiv ℝ (fun τ ↦ V x τ) θ d ≤ ‖fderiv ℝ (fun τ ↦ V x τ) θ d‖ := by
      rw [Real.norm_eq_abs]; exact neg_le_abs _
    have h2 : ‖fderiv ℝ (fun τ ↦ V x τ) θ d‖ ≤ ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ * ‖d‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h3 : ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ * ‖d‖ ≤ M * ‖d‖ :=
      mul_le_mul_of_nonneg_right (hM x θ hθ) (norm_nonneg _)
    linarith
  have hM1 : M * ‖d‖ ≤ (M + 1) * ‖d‖ := by nlinarith [norm_nonneg d]
  linarith

private lemma hasDerivAt_lyapunov_traj {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {V : E → P → ℝ} (hV_diff : Differentiable ℝ (Function.uncurry V))
    {θ θ' : ℝ → P} {u x : ℝ → E} {t₀ s : ℝ} (hs : t₀ ≤ s)
    (hθ : ∀ t ≥ t₀, HasDerivAt θ (θ' t) t) (hx : IsOptODESolFrom g θ u t₀ x) :
    HasDerivAt (fun t ↦ V (x t) (θ t))
      (fderiv ℝ (Function.uncurry V) (x s, θ s) (g (x s) (θ s) + u s, θ' s)) s := by
  have h1 : HasDerivAt (Function.uncurry V ∘ fun t ↦ (x t, θ t))
      (fderiv ℝ (Function.uncurry V) (x s, θ s) (g (x s) (θ s) + u s, θ' s)) s :=
    (hV_diff (x s, θ s)).hasFDerivAt.comp_hasDerivAt s ((hx s hs).prodMk (hθ s hs))
  exact h1

/-- **Explicit-gain Lemma 1**: under `IsISSLyapunovFamily`,
differentiability of `V`, and a uniform bound `‖D_θ V(x, θ)‖ ≤ M` (`0 ≤ M`), any `IsOptODESolFrom`
trajectory satisfying the input condition `\eqref{eq:input_condition}` for `t ≥ t₀` satisfies
`HasISSBound` with the explicit gains `lyapunovRedesignBeta` and
`lyapunovRedesignGain`. -/
theorem hasISSBound_lyapunovRedesign {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M)
    {θ θ' : ℝ → P} {u : ℝ → E} {d : ℝ → P} {x : ℝ → E} {t₀ : ℝ}
    (hθ_mem : ∀ t ≥ t₀, θ t ∈ Θ)
    (hθ_deriv : ∀ t ≥ t₀, HasDerivAt θ (θ' t) t)
    (hd_cont : ContinuousOn d (Set.Ici t₀))
    (hx : IsOptODESolFrom g θ u t₀ x)
    (hinput : ∀ t ≥ t₀, fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
      fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) :
    HasISSBound
      (lyapunovRedesignBeta α₁ α₂ α₃ hV.isClassKInf_alpha1 hV.isClassKInf_alpha3)
      (lyapunovRedesignGain α₁ α₃ M hV.isClassKInf_alpha1 hV.isClassKInf_alpha3)
      (fun t ↦ xStar (θ t)) d x t₀ := by
  let W : ℝ → ℝ := fun t ↦ V (x t) (θ t)
  let W' : ℝ → ℝ := fun t ↦ fderiv ℝ (Function.uncurry V) (x t, θ t) (g (x t) (θ t) + u t, θ' t)
  have hWd : ∀ s ≥ t₀, HasDerivAt W (W' s) s :=
    fun s hs ↦ hasDerivAt_lyapunov_traj hV_diff hs hθ_deriv hx
  have hαd : ODE.IsClassK (fun r : ℝ ↦ (M + 1) * r) :=
    ODE.isClassK_mul_left (by linarith : (0 : ℝ) < M + 1)
  exact (hasISSBound_of_lyapunov hV.isClassKInf_alpha1 hV.isClassK_alpha2
    hV.isClassKInf_alpha3 hαd
    (fun s hs ↦ hV.lower (x s) (hθ_mem s hs))
    (fun s hs ↦ hV.upper (x s) (hθ_mem s hs))
    (fun s hs ↦ (hWd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hWd s hs).hasDerivWithinAt)
    hd_cont
    (fun s hs ↦ lyapunov_redesign_dissipation_bound hV hV_diff hM (hθ_mem s hs) (u s) (θ' s)
      (d s) (hinput s hs))).2.2

/-- **Lemma 1**: universal-gain ISS Lyapunov redesign from any
initial time `t₀ ≥ 0`. There exist `β ∈ \mathcal{KL}` and `κ ∈ \mathcal{K}` depending solely on
`(α₁, α₂, α₃, M)` such that every continuous-input optimization trajectory satisfying
`\eqref{eq:input_condition}` for `t ≥ t₀` satisfies
`HasISSBound β κ (fun t ↦ xStar (θ t)) d x t₀`. -/
theorem lyapunov_redesign {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M) :
    ∃ β : ℝ → ℝ → ℝ, ∃ κ : ℝ → ℝ, ODE.IsClassKL β ∧ ODE.IsClassK κ ∧
      ∀ (θ θ' : ℝ → P) (u : ℝ → E) (d : ℝ → P) (x : ℝ → E) (t₀ : ℝ),
        0 ≤ t₀ →
        (∀ t ≥ t₀, θ t ∈ Θ) →
        (∀ t ≥ t₀, HasDerivAt θ (θ' t) t) →
        ContinuousOn u (Set.Ici t₀) →
        ContinuousOn d (Set.Ici t₀) →
        IsOptODESolFrom g θ u t₀ x →
        (∀ t ≥ t₀, fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) →
        HasISSBound β κ (fun t ↦ xStar (θ t)) d x t₀ :=
  ⟨lyapunovRedesignBeta α₁ α₂ α₃ hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    lyapunovRedesignGain α₁ α₃ M hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    isClassKL_lyapunovRedesignBeta hV.isClassKInf_alpha1 hV.isClassK_alpha2 hV.isClassKInf_alpha3,
    isClassK_lyapunovRedesignGain hM_nn hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    fun _ _ _ _ _ _ _ hθ_mem hθ_deriv _ hd_cont hx hinput ↦
      hasISSBound_lyapunovRedesign hV hV_diff hM_nn hM hθ_mem hθ_deriv hd_cont hx hinput⟩

/-- **Lemma 1 at `t₀ = 0` (`\eqref{eq:lemma_optimization_iss}`)**: specialization of
`lyapunov_redesign` to initial time `t₀ = 0`. -/
theorem lyapunov_redesign_zero {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M) :
    ∃ β : ℝ → ℝ → ℝ, ∃ κ : ℝ → ℝ, ODE.IsClassKL β ∧ ODE.IsClassK κ ∧
      ∀ (θ θ' : ℝ → P) (u : ℝ → E) (d : ℝ → P) (x : ℝ → E),
        (∀ t ≥ (0 : ℝ), θ t ∈ Θ) →
        (∀ t ≥ (0 : ℝ), HasDerivAt θ (θ' t) t) →
        ContinuousOn u (Set.Ici 0) →
        ContinuousOn d (Set.Ici 0) →
        IsOptODESolFrom g θ u 0 x →
        (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
          fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) →
        ∀ t ≥ (0 : ℝ), essSupNormOn d 0 t ≠ ⊤ →
          ‖x t - xStar (θ t)‖ ≤
            β ‖x 0 - xStar (θ 0)‖ t + κ (essSupNormOn d 0 t).toReal := by
  obtain ⟨β, κ, hβ, hκ, hmain⟩ := lyapunov_redesign hV hV_diff hM_nn hM
  refine ⟨β, κ, hβ, hκ, fun θ θ' u d x hθ hθ' hu hd hx hinput t ht hfin ↦ ?_⟩
  simpa only [sub_zero] using hmain θ θ' u d x 0 le_rfl hθ hθ' hu hd hx hinput t ht hfin

/-- **Explicit-gain Lemma 1 (a.e./essentially-bounded disturbance form)**: drops continuity of `d`
and allows the input condition `\eqref{eq:input_condition}` to hold Lebesgue-a.e. on `[t₀, ∞)` when
`V` is `C¹` and `t ↦ g (x t) (θ t)` is continuous on `[t₀, ∞)`. -/
theorem hasISSBound_lyapunovRedesign_ae {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_c1 : ContDiff ℝ 1 (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M)
    {θ θ' : ℝ → P} {u : ℝ → E} {d : ℝ → P} {x : ℝ → E} {t₀ : ℝ}
    (hθ_mem : ∀ t ≥ t₀, θ t ∈ Θ)
    (hθ_deriv : ∀ t ≥ t₀, HasDerivAt θ (θ' t) t)
    (hθ'_cont : ContinuousOn θ' (Set.Ici t₀))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hgc : ContinuousOn (fun t ↦ g (x t) (θ t)) (Set.Ici t₀))
    (hx : IsOptODESolFrom g θ u t₀ x)
    (hinput_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
        fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) :
    HasISSBound
      (lyapunovRedesignBeta α₁ α₂ α₃ hV.isClassKInf_alpha1 hV.isClassKInf_alpha3)
      (lyapunovRedesignGain α₁ α₃ M hV.isClassKInf_alpha1 hV.isClassKInf_alpha3)
      (fun t ↦ xStar (θ t)) d x t₀ := by
  have hV_diff : Differentiable ℝ (Function.uncurry V) := hV_c1.differentiable one_ne_zero
  let W : ℝ → ℝ := fun t ↦ V (x t) (θ t)
  let W' : ℝ → ℝ := fun t ↦ fderiv ℝ (Function.uncurry V) (x t, θ t) (g (x t) (θ t) + u t, θ' t)
  have hWd : ∀ s ≥ t₀, HasDerivAt W (W' s) s :=
    fun s hs ↦ hasDerivAt_lyapunov_traj hV_diff hs hθ_deriv hx
  have hθ_cont : ContinuousOn θ (Set.Ici t₀) :=
    fun t ht ↦ (hθ_deriv t ht).continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Ici t₀) :=
    ((hV_c1.continuous_fderiv one_ne_zero).comp_continuousOn
      (hx.continuousOn.prodMk hθ_cont)).clm_apply ((hgc.add hu_cont).prodMk hθ'_cont)
  have hW'_int : ∀ t ≥ t₀, IntervalIntegrable W' MeasureTheory.volume t₀ t := fun t ht ↦
    (hW'_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hdec_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀),
      W' s ≤ -α₃ (W s) + (M + 1) * ‖d s‖ := by
    filter_upwards [hinput_ae, ae_restrict_mem measurableSet_Ici] with s hs_in hs_mem
    exact lyapunov_redesign_dissipation_bound hV hV_diff hM (hθ_mem s hs_mem) (u s) (θ' s)
      (d s) hs_in
  have hαd : ODE.IsClassK (fun r : ℝ ↦ (M + 1) * r) :=
    ODE.isClassK_mul_left (by linarith : (0 : ℝ) < M + 1)
  exact (hasISSBound_of_lyapunov_ae hV.isClassKInf_alpha1 hV.isClassK_alpha2
    hV.isClassKInf_alpha3 hαd
    (fun s hs ↦ hV.lower (x s) (hθ_mem s hs))
    (fun s hs ↦ hV.upper (x s) (hθ_mem s hs))
    (fun s hs ↦ (hWd s hs).continuousAt.continuousWithinAt)
    hWd hW'_int hdec_ae).2.2

/-- **Lemma 1 (a.e./essentially-bounded disturbance form)**: universal-gain ISS Lyapunov redesign
from any `t₀ ≥ 0` without requiring continuity of `d`. -/
theorem lyapunov_redesign_ae {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_c1 : ContDiff ℝ 1 (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M) :
    ∃ β : ℝ → ℝ → ℝ, ∃ κ : ℝ → ℝ, ODE.IsClassKL β ∧ ODE.IsClassK κ ∧
      ∀ (θ θ' : ℝ → P) (u : ℝ → E) (d : ℝ → P) (x : ℝ → E) (t₀ : ℝ),
        0 ≤ t₀ →
        (∀ t ≥ t₀, θ t ∈ Θ) →
        (∀ t ≥ t₀, HasDerivAt θ (θ' t) t) →
        ContinuousOn θ' (Set.Ici t₀) →
        ContinuousOn u (Set.Ici t₀) →
        ContinuousOn (fun t ↦ g (x t) (θ t)) (Set.Ici t₀) →
        IsOptODESolFrom g θ u t₀ x →
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
          fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
            fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) →
        HasISSBound β κ (fun t ↦ xStar (θ t)) d x t₀ :=
  ⟨lyapunovRedesignBeta α₁ α₂ α₃ hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    lyapunovRedesignGain α₁ α₃ M hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    isClassKL_lyapunovRedesignBeta hV.isClassKInf_alpha1 hV.isClassK_alpha2 hV.isClassKInf_alpha3,
    isClassK_lyapunovRedesignGain hM_nn hV.isClassKInf_alpha1 hV.isClassKInf_alpha3,
    fun _ _ _ _ _ _ _ hθ_mem hθ_deriv hθ'_cont hu_cont hgc hx hinput_ae ↦
      hasISSBound_lyapunovRedesign_ae hV hV_c1 hM_nn hM hθ_mem hθ_deriv hθ'_cont hu_cont
        hgc hx hinput_ae⟩

end OptODEAndISSLyapunov

/-! ## 3. Counterexample to Unguarded Class-$\mathcal{K}$ Lemma 1 -/

section Counterexample

private noncomputable def ceV (x θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.log (1 + ‖x‖ ^ 2) + (1 / 2 : ℝ) * Real.sin (θ 0) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))

private noncomputable def ceAlpha1 (r : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + r ^ 2)
private noncomputable def ceAlpha2 (r : ℝ) : ℝ := (3 / 2 : ℝ) * Real.log (1 + r ^ 2)
private noncomputable def ceAlpha3 (y : ℝ) : ℝ := (1 / 2 : ℝ) * (1 - Real.exp (-(2 * y / 3)))

private lemma one_sub_inv_one_add_le_log {s : ℝ} (hs : 0 ≤ s) :
    s / (1 + s) ≤ Real.log (1 + s) := by
  have h1 : 0 < (1 + s)⁻¹ := inv_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos h1
  rw [Real.log_inv] at hlog
  have hpos : 0 < 1 + s := by linarith
  have heq : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp; ring
  linarith

private lemma ce_alpha1_isClassKInf : ODE.IsClassKInf ceAlpha1 := by
  have hlog_k : ODE.IsClassK (fun r : ℝ ↦ Real.log (1 + r ^ 2)) := by
    refine ⟨?_, by simp, ?_⟩
    · refine ContinuousOn.log (continuousOn_const.add (continuousOn_id.pow 2)) fun r _ ↦ ?_
      exact (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    · intro a ha b _ hab
      refine Real.log_lt_log (by positivity) ?_
      have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
      linarith
  refine ⟨hlog_k.const_mul (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
  have hquad : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
    change r ≤ 1 + r ^ 2
    nlinarith [sq_nonneg (r - 1 / 2)]
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.tendsto_log_atTop.comp hquad)

private lemma ce_alpha3_isClassK : ODE.IsClassK ceAlpha3 := by
  have hcont : Continuous ceAlpha3 :=
    continuous_const.mul
      (continuous_const.sub (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const (3 : ℝ)).neg))
  refine ⟨hcont.continuousOn, by simp [ceAlpha3], ?_⟩
  intro a _ b _ hab
  have hlt : Real.exp (-(2 * b / 3)) < Real.exp (-(2 * a / 3)) :=
    Real.exp_lt_exp.mpr (by linarith)
  dsimp [ceAlpha3]; linarith

private lemma ce_hasFDerivAt_V_x (x θ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z ↦ ceV z θ)
      ((2 / (1 + ‖x‖ ^ 2) +
        2 * ((1 / 2 : ℝ) * Real.sin (θ 0)) / (1 + ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
  let c : ℝ := (1 / 2 : ℝ) * Real.sin (θ 0)
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hlog : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + ‖z‖ ^ 2))
      ((1 + ‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt
      (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + ‖z‖ ^ 2) x hs
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖z‖ ^ 2)⁻¹)
      ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt
      (f := fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 + ‖z‖ ^ 2) x hs
  have hfrac : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2))
      ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) -
        ((-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x))) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) =
        fun z ↦ 1 - (1 + ‖z‖ ^ 2)⁻¹ := by
      ext z
      have hz : 1 + ‖z‖ ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
      field_simp; ring
    rw [heq]
    exact (hasFDerivAt_const (1 : ℝ) x).sub hinv
  have htot := hlog.add (hfrac.const_mul c)
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, zero_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  dsimp [c]; ring

private lemma ce_hasFDerivAt_V_theta (x θ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun τ ↦ ceV x τ)
      (((1 / 2 : ℝ) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) * Real.cos (θ 0)) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) θ := by
  have hproj : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 1) ↦ τ 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) θ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hsin : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (τ 0))
      (Real.cos (θ 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) θ :=
    (Real.hasDerivAt_sin (θ 0)).comp_hasFDerivAt
      (f := fun τ : EuclideanSpace ℝ (Fin 1) ↦ τ 0) θ hproj
  have hmul : HasFDerivAt
      (fun τ : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * Real.sin (τ 0) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)))
      (((1 / 2 : ℝ) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) •
        (Real.cos (θ 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))) θ := by
    have heq : (fun τ : EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * Real.sin (τ 0) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) =
        fun τ ↦ ((1 / 2 : ℝ) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) * Real.sin (τ 0) := by
      ext τ; ring
    rw [heq]; exact hsin.const_mul _
  refine ((hasFDerivAt_const (Real.log (1 + ‖x‖ ^ 2)) θ).add hmul).congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, PiLp.proj_apply, zero_add]
  ring

private lemma ce_g_iss :
    ∃ β₀ κ₀, ODE.IsClassKL β₀ ∧ ODE.IsClassK κ₀ ∧
      ∀ (θ₀ : EuclideanSpace ℝ (Fin 1)) (u₀ y : ℝ → EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ),
        ContinuousOn u₀ (Set.Ici t₀) →
        IsOptODESolFrom (fun x _ ↦ -x) (fun _ ↦ θ₀) u₀ t₀ y →
        HasISSBound β₀ κ₀ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) u₀ y t₀ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Vq : E → E → ℝ := fun z _ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hq_kinf : ODE.IsClassKInf (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) :=
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num : (0 : ℝ) < 1 / 2)
  have hVq_fam : IsISSLyapunovFamily (fun x (_ : E) ↦ -x) Set.univ (fun _ ↦ (0 : E)) Vq
      (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (fun r ↦ (1 / 2 : ℝ) * r ^ 2) id
      (fun r ↦ (1 / 2 : ℝ) * r ^ 2) := by
    refine ⟨hq_kinf, hq_kinf.isClassK, ODE.isClassKInf_id, hq_kinf.isClassK, fun z _ _ ↦ ?_⟩
    have hfd : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ z) z := by
      refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w; simp [smul_apply, smul_eq_mul, nsmul_eq_mul]
    refine ⟨by dsimp [Vq]; positivity, by simp [Vq], by simp [Vq], by simp [Vq], fun v ↦ ?_⟩
    rw [hfd.fderiv]
    simp only [innerSL_apply_apply, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪z, v⟫_ℝ ≤ ‖z‖ * ‖v‖ := real_inner_le_norm z v
    have hsq : 2 * (‖z‖ * ‖v‖) ≤ ‖z‖ ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - ‖v‖)]
    dsimp [Vq, id]; linarith
  have hVq_diff : ∀ θ₀ : E, Differentiable ℝ (fun z ↦ Vq z θ₀) := fun _ ↦
    (Differentiable.norm_sq ℝ differentiable_id).const_mul _
  refine ⟨_, _,
    ((isClassKL_lyapunovDecayBeta ODE.isClassKInf_id).comp_left hq_kinf.isClassK).const_mul
      zero_lt_two |>.comp_outer (Dynamics.isClassKInf_invClassKInf hq_kinf).isClassK,
    ((Dynamics.isClassKInf_invClassKInf hq_kinf).isClassK.comp
      (ODE.isClassK_mul_left zero_lt_two)).comp
      ((Dynamics.isClassKInf_invClassKInf ODE.isClassKInf_id).isClassK.comp
        ((ODE.isClassK_mul_left zero_lt_two).comp hq_kinf.isClassK)),
    fun θ₀ u₀ y t₀ hu hy ↦ ?_⟩
  exact (hasISSBound_of_isISSLyapunovFamily_fixed hVq_fam (Set.mem_univ θ₀) (hVq_diff θ₀)
    hu hy).2.2

private lemma ce_V_diff : Differentiable ℝ (Function.uncurry ceV) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hnsq : Differentiable ℝ (fun p : E × E ↦ ‖p.1‖ ^ 2) := differentiable_fst.norm_sq ℝ
  have hden : ∀ p : E × E, 1 + ‖p.1‖ ^ 2 ≠ 0 := fun p ↦ (by positivity : 0 < 1 + ‖p.1‖ ^ 2).ne'
  have h1nsq : Differentiable ℝ (fun p : E × E ↦ 1 + ‖p.1‖ ^ 2) :=
    (differentiable_const (1 : ℝ)).add hnsq
  have hlog : Differentiable ℝ (fun p : E × E ↦ Real.log (1 + ‖p.1‖ ^ 2)) := h1nsq.log hden
  have hsin : Differentiable ℝ (fun p : E × E ↦ Real.sin (p.2 0)) :=
    ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).differentiable.comp differentiable_snd).sin
  have hfrac : Differentiable ℝ (fun p : E × E ↦ ‖p.1‖ ^ 2 / (1 + ‖p.1‖ ^ 2)) := by
    simp_rw [div_eq_mul_inv]
    exact hnsq.mul (h1nsq.inv hden)
  exact hlog.add (((differentiable_const (1 / 2 : ℝ)).mul hsin).mul hfrac)

private lemma ce_V_conds (x₀ θ₀ : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ ceV x₀ θ₀ ∧ ceV 0 θ₀ = 0 ∧
      ceAlpha1 ‖x₀ - 0‖ ≤ ceV x₀ θ₀ ∧ ceV x₀ θ₀ ≤ ceAlpha2 ‖x₀ - 0‖ ∧
      ∀ v : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun z ↦ ceV z θ₀) x₀ (-x₀ + v) ≤ -ceAlpha3 (ceV x₀ θ₀) + 2 * ‖v‖ := by
  have hlog_bd := one_sub_inv_one_add_le_log (sq_nonneg ‖x₀‖)
  have hsin_bd : |Real.sin (θ₀ 0)| ≤ 1 := Real.abs_sin_le_one (θ₀ 0)
  have hfrac_nn : 0 ≤ ‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2) := by positivity
  have hterm_bd : |(1 / 2 : ℝ) * Real.sin (θ₀ 0) * (‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2))| ≤
      (1 / 2 : ℝ) * Real.log (1 + ‖x₀‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hfrac_nn]
    nlinarith
  have hlow : ceAlpha1 ‖x₀ - 0‖ ≤ ceV x₀ θ₀ := by
    dsimp [ceAlpha1, ceV]; rw [sub_zero]; linarith [(abs_le.mp hterm_bd).1]
  have hupp : ceV x₀ θ₀ ≤ ceAlpha2 ‖x₀ - 0‖ := by
    dsimp [ceAlpha2, ceV]; rw [sub_zero]; linarith [(abs_le.mp hterm_bd).2]
  refine ⟨(ce_alpha1_isClassKInf.isClassK.nonneg (norm_nonneg _)).trans hlow,
    by simp [ceV], hlow, hupp, fun v ↦ ?_⟩
  rw [(ce_hasFDerivAt_V_x x₀ θ₀).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_right, inner_neg_right,
    real_inner_self_eq_norm_sq]
  let c : ℝ := (1 / 2 : ℝ) * Real.sin (θ₀ 0)
  let denom : ℝ := 1 + ‖x₀‖ ^ 2
  have hdenom_pos : 0 < denom := by positivity
  have h1d : 1 ≤ denom := by dsimp [denom]; linarith [sq_nonneg ‖x₀‖]
  have hc_lo : -(1 / 2 : ℝ) ≤ c := by dsimp [c]; linarith [(abs_le.mp hsin_bd).1]
  have hc_hi : c ≤ 1 / 2 := by dsimp [c]; linarith [(abs_le.mp hsin_bd).2]
  have hcoeff_pos : 0 ≤ 2 / denom + 2 * c / denom ^ 2 := by
    rw [show 2 / denom + 2 * c / denom ^ 2 = (2 * denom + 2 * c) / denom ^ 2 by field_simp]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hdrift : (2 / denom + 2 * c / denom ^ 2) * (-‖x₀‖ ^ 2) ≤ -(‖x₀‖ ^ 2 / denom) := by
    have hle1 : 1 / denom ≤ 2 / denom + 2 * c / denom ^ 2 := by
      rw [show 1 / denom = denom / denom ^ 2 by field_simp,
        show 2 / denom + 2 * c / denom ^ 2 = (2 * denom + 2 * c) / denom ^ 2 by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hle1 (sq_nonneg ‖x₀‖)
    linarith [show 1 / denom * ‖x₀‖ ^ 2 = ‖x₀‖ ^ 2 / denom by ring]
  have hα₃_le : ceAlpha3 (ceV x₀ θ₀) ≤ ‖x₀‖ ^ 2 / denom := by
    have hV_le : 2 * ceV x₀ θ₀ / 3 ≤ Real.log denom := by
      dsimp [ceAlpha2] at hupp; rw [sub_zero] at hupp
      change ceV x₀ θ₀ ≤ 3 / 2 * Real.log denom at hupp; linarith
    have hexp : denom⁻¹ ≤ Real.exp (-(2 * ceV x₀ θ₀ / 3)) := by
      rw [← Real.exp_log hdenom_pos, ← Real.exp_neg, Real.exp_le_exp]; linarith
    have h2 : 1 - denom⁻¹ = ‖x₀‖ ^ 2 / denom := by dsimp [denom]; field_simp; ring
    dsimp [ceAlpha3]; linarith [show (0 : ℝ) ≤ ‖x₀‖ ^ 2 / denom by positivity]
  have hpert : (2 / denom + 2 * c / denom ^ 2) * ⟪x₀, v⟫_ℝ ≤ 2 * ‖v‖ := by
    have h1 : (2 / denom + 2 * c / denom ^ 2) * ⟪x₀, v⟫_ℝ ≤
        (2 / denom + 2 * c / denom ^ 2) * (‖x₀‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm x₀ v) hcoeff_pos
    have h2x : 2 * ‖x₀‖ ≤ denom := by
      dsimp [denom]
      have hsq : 2 * ‖x₀‖ ≤ 1 + ‖x₀‖ ^ 2 := by nlinarith [sq_nonneg (‖x₀‖ - 1)]
      exact hsq
    have hcoeff_ub : 2 / denom + 2 * c / denom ^ 2 ≤ 3 / denom := by
      rw [show 2 / denom + 2 * c / denom ^ 2 = (2 * denom + 2 * c) / denom ^ 2 by field_simp,
        show 3 / denom = (3 * denom) / denom ^ 2 by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have h3 : (2 / denom + 2 * c / denom ^ 2) * ‖x₀‖ ≤ 2 := by
      have hmul1 := mul_le_mul_of_nonneg_right hcoeff_ub (norm_nonneg x₀)
      have hmul2 : (3 / denom) * ‖x₀‖ ≤ 3 / 2 := by
        rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hdenom_pos zero_lt_two]; linarith
      linarith
    have h4 : (2 / denom + 2 * c / denom ^ 2) * (‖x₀‖ * ‖v‖) ≤ 2 * ‖v‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    linarith
  have hsplit : (2 / denom + 2 * c / denom ^ 2) * (-‖x₀‖ ^ 2 + ⟪x₀, v⟫_ℝ) =
      (2 / denom + 2 * c / denom ^ 2) * (-‖x₀‖ ^ 2) +
        (2 / denom + 2 * c / denom ^ 2) * ⟪x₀, v⟫_ℝ := by ring
  rw [hsplit]; linarith

private lemma ce_M_bd (x₀ θ₀ : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fun τ ↦ ceV x₀ τ) θ₀‖ ≤ 1 / 2 := by
  rw [(ce_hasFDerivAt_V_theta x₀ θ₀).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [smul_apply, smul_eq_mul, PiLp.proj_apply, Real.norm_eq_abs, abs_mul]
  have hfrac_le : |‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2)), div_le_one (by positivity)]
    linarith
  have hcos_le : |Real.cos (θ₀ 0)| ≤ 1 := Real.abs_cos_le_one (θ₀ 0)
  have hw_le : |w 0| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 1)
  calc |1 / 2| * |‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2)| * |Real.cos (θ₀ 0)| * |w 0|
    _ = (1 / 2 : ℝ) * |‖x₀‖ ^ 2 / (1 + ‖x₀‖ ^ 2)| * |Real.cos (θ₀ 0)| * |w 0| := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * 1 * 1 * ‖w‖ := by gcongr
    _ = (1 / 2 : ℝ) * ‖w‖ := by ring

/-- **Counterexample to unguarded class-$\mathcal{K}$ Lemma 1**:
on `E = EuclideanSpace ℝ (Fin 1)` with `f(x, θ) = (1/2)‖x‖²` (`1`-strongly convex, `xStar = 0`)
and `g(x, θ) = -x` (globally ISS with respect to `u`), the function
`V(x, θ) = log (1 + ‖x‖²) + (1/2) sin(θ₀) ‖x‖² / (1 + ‖x‖²)`
satisfies `α₁ ‖x‖ ≤ V x θ ≤ α₂ ‖x‖` (`α₁, α₂ ∈ \mathcal{K}_\infty`),
`D_x V(x, θ)(-x + v) ≤ -α₃(V(x, θ)) + α₄(‖v‖)` with bounded class-$\mathcal{K}$ rate
`α₃(y) = (1/2)(1 - exp(-2y/3))` (`α₄ ∈ \mathcal{K}_\infty`), and `‖D_θ V(x, θ)‖ ≤ 1/2`. Yet for
`θ ≡ 0`, `θ' ≡ 0`, constant `d ≡ (-10) e₀`, `u(t) = (5/2) exp(3t/2) e₀`, and
`x(t) = exp(3t/2) e₀`, both the optimization ODE and `\eqref{eq:input_condition}` hold for all
`t ≥ 0` while `x(t)` diverges, so no `HasISSBound` can hold. -/
theorem exists_counterexample_lyapunov_redesign_classK_not_kInf :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → E → ℝ := fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : E → E → E := fun x _ ↦ -x
    let xStar : E → E := fun _ ↦ 0
    let V : E → E → ℝ := fun x θ ↦
      Real.log (1 + ‖x‖ ^ 2) + (1 / 2 : ℝ) * Real.sin (θ 0) * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))
    let α₁ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.log (1 + r ^ 2)
    let α₂ : ℝ → ℝ := fun r ↦ (3 / 2 : ℝ) * Real.log (1 + r ^ 2)
    let α₃ : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (1 - Real.exp (-(2 * y / 3)))
    let α₄ : ℝ → ℝ := fun r ↦ 2 * r
    let e₀ : E := EuclideanSpace.single 0 1
    let θ : ℝ → E := fun _ ↦ 0
    let θ' : ℝ → E := fun _ ↦ 0
    let d : ℝ → E := fun _ ↦ (-10 : ℝ) • e₀
    let u : ℝ → E := fun t ↦ ((5 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) • e₀
    let x : ℝ → E := fun t ↦ Real.exp ((3 / 2 : ℝ) * t) • e₀
    (∀ θ₀ : E, StrongConvexOn Set.univ 1 (fun z ↦ f z θ₀) ∧ IsMinOn (fun z ↦ f z θ₀) Set.univ 0) ∧
    (∃ β₀ κ₀, ODE.IsClassKL β₀ ∧ ODE.IsClassK κ₀ ∧
      ∀ (θ₀ : E) (u₀ y : ℝ → E) (t₀ : ℝ), ContinuousOn u₀ (Set.Ici t₀) →
        IsOptODESolFrom g (fun _ ↦ θ₀) u₀ t₀ y →
        HasISSBound β₀ κ₀ (fun _ ↦ (0 : E)) u₀ y t₀) ∧
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK α₃ ∧ ODE.IsClassKInf α₄ ∧
    Differentiable ℝ (Function.uncurry V) ∧
    (∀ x₀ θ₀ : E, 0 ≤ V x₀ θ₀ ∧ V (xStar θ₀) θ₀ = 0 ∧
      α₁ ‖x₀ - xStar θ₀‖ ≤ V x₀ θ₀ ∧ V x₀ θ₀ ≤ α₂ ‖x₀ - xStar θ₀‖ ∧
      ∀ v : E, fderiv ℝ (fun z ↦ V z θ₀) x₀ (g x₀ θ₀ + v) ≤ -α₃ (V x₀ θ₀) + α₄ ‖v‖) ∧
    (∀ x₀ θ₀ : E, ‖fderiv ℝ (fun τ ↦ V x₀ τ) θ₀‖ ≤ 1 / 2) ∧
    (∀ t ≥ (0 : ℝ), HasDerivAt θ (θ' t) t) ∧
    ContinuousOn u (Set.Ici 0) ∧ ContinuousOn d (Set.Ici 0) ∧
    IsOptODESolFrom g θ u 0 x ∧
    (∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
      fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) ∧
    ¬ ∃ β κ, ODE.IsClassKL β ∧ ODE.IsClassK κ ∧ HasISSBound β κ (fun _ ↦ (0 : E)) d x 0 := by
  intro E f g xStar V α₁ α₂ α₃ α₄ e₀ θ θ' d u x
  have hα₂ : ODE.IsClassKInf α₂ := by
    have heq : α₂ = fun r ↦ 3 * ceAlpha1 r := by ext r; dsimp [α₂, ceAlpha1]; ring
    rw [heq]; exact ce_alpha1_isClassKInf.const_mul (by norm_num : (0 : ℝ) < 3)
  have hf_sc : ∀ θ₀ : E,
      StrongConvexOn Set.univ 1 (fun z ↦ f z θ₀) ∧ IsMinOn (fun z ↦ f z θ₀) Set.univ 0 := by
    intro θ₀
    refine ⟨TauCeti.strongConvexOn_half_mul_norm_sq 1, fun z _ ↦ ?_⟩
    dsimp [f]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]; positivity
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hx_ode : IsOptODESolFrom g θ u 0 x := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s) (3 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    have hscal : HasDerivAt (fun s : ℝ ↦ Real.exp ((3 / 2 : ℝ) * s))
        ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp ((3 / 2 : ℝ) * t)).comp t hlin
    refine (hscal.smul_const e₀).congr_deriv ?_
    dsimp [g, x, u]; rw [← neg_smul, ← add_smul]; congr 1; ring
  have hinput : ∀ t ≥ (0 : ℝ), fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
      fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0 := by
    intro t _
    change fderiv ℝ (fun z ↦ ceV z (θ t)) (x t) (u t) +
      fderiv ℝ (fun τ ↦ ceV (x t) τ) (θ t) (θ' t + d t) ≤ 0
    rw [(ce_hasFDerivAt_V_x (x t) (θ t)).fderiv, (ce_hasFDerivAt_V_theta (x t) (θ t)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, PiLp.proj_apply, θ, θ', d, zero_add]
    have hnorm_xt : ‖x t‖ = Real.exp ((3 / 2 : ℝ) * t) := by
      dsimp [x]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hin : ⟪x t, u t⟫_ℝ = (5 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t) ^ 2 := by
      dsimp [x, u]; rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      simp [sq]; ring
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    have hd0 : ((-10 : ℝ) • e₀) 0 = -10 := by
      rw [WithLp.ofLp_smul, Pi.smul_apply, he₀_0, smul_eq_mul, mul_one]
    change (2 / (1 + ‖x t‖ ^ 2) + 2 * (1 / 2 * Real.sin ((0 : E) 0)) / (1 + ‖x t‖ ^ 2) ^ 2) *
          ⟪x t, u t⟫_ℝ +
        1 / 2 * (‖x t‖ ^ 2 / (1 + ‖x t‖ ^ 2)) * Real.cos ((0 : E) 0) * ((-10 : ℝ) • e₀) 0 ≤ 0
    rw [hnorm_xt, hin, hd0]
    have h0 : (0 : E) 0 = 0 := rfl
    rw [h0, Real.sin_zero, Real.cos_zero]
    simp only [mul_zero, zero_div, add_zero, mul_one]
    linarith [show 2 / (1 + Real.exp (3 / 2 * t) ^ 2) *
          (5 / 2 * Real.exp (3 / 2 * t) ^ 2) +
        1 / 2 * (Real.exp (3 / 2 * t) ^ 2 / (1 + Real.exp (3 / 2 * t) ^ 2)) * -10 = 0 by ring]
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul continuous_const).continuousOn
  refine ⟨hf_sc, ce_g_iss, ce_alpha1_isClassKInf, hα₂, ce_alpha3_isClassK,
    ODE.isClassKInf_mul_left zero_lt_two, ce_V_diff, ce_V_conds, ce_M_bd,
    fun t _ ↦ hasDerivAt_const t (0 : E), hu_cont, continuousOn_const, hx_ode, hinput, ?_⟩
  rintro ⟨β, κ, hβ, hκ, hiss⟩
  have hd_bd : ∀ t ≥ (0 : ℝ), essSupNormOn d 0 t ≠ ⊤ ∧
      (essSupNormOn d 0 t).toReal ≤ 10 := by
    intro t _
    have hae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc 0 t), ‖d s‖ ≤ 10 :=
      ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
        dsimp [d]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
    exact ⟨essSupNormOn_ne_top_of_ae_bound hae,
      toReal_essSupNormOn_le_of_ae_bound (by norm_num) hae⟩
  let B : ℝ := β ‖x 0 - 0‖ 0 + κ 10
  have hbound : ∀ t ≥ (0 : ℝ), Real.exp ((3 / 2 : ℝ) * t) ≤ B := by
    intro t ht
    obtain ⟨hfin, hess_le⟩ := hd_bd t ht
    have h1 := hiss t ht hfin
    rw [sub_zero] at h1
    have hxt : ‖x t‖ = Real.exp ((3 / 2 : ℝ) * t) := by
      dsimp [x]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hβ_le : β ‖x 0 - 0‖ (t - 0) ≤ β ‖x 0 - 0‖ 0 := by
      simpa only [sub_zero] using
        hβ.antitoneOn_right (norm_nonneg _) le_rfl (Set.mem_Ici.mpr ht) ht
    have hκ_le : κ (essSupNormOn d 0 t).toReal ≤ κ 10 :=
      hκ.monotoneOn ENNReal.toReal_nonneg (by norm_num) hess_le
    dsimp [B]; linarith
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((3 / 2 : ℝ) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  obtain ⟨t, ht_B, ht0⟩ := (hlim.eventually_gt_atTop B |>.and (eventually_ge_atTop (0 : ℝ))).exists
  linarith [hbound t ht0]

end Counterexample

/-! ## 4. Remarks 1 and 2: Input Selection, Newton ODE Lyapunov Identities, and ISpS -/

section Remarks

/-- **Remark 1 (Input existence from gradient nondegeneracy)**: whenever
`D_θ V(x, θ) ≠ 0 → D_x V(x, θ) ≠ 0`, there exists `u : E` satisfying `\eqref{eq:input_condition}`
for any `(θ', d)`. -/
theorem exists_input_of_fderiv_ne_zero {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (V : E → P → ℝ) (x : E) (θ θ' d : P)
    (h : fderiv ℝ (fun τ ↦ V x τ) θ ≠ 0 → fderiv ℝ (fun z ↦ V z θ) x ≠ 0) :
    ∃ u : E, fderiv ℝ (fun z ↦ V z θ) x u + fderiv ℝ (fun τ ↦ V x τ) θ (θ' + d) ≤ 0 := by
  by_cases hθ : fderiv ℝ (fun τ ↦ V x τ) θ = 0
  · exact ⟨0, by simp [hθ]⟩
  · obtain ⟨v, hv⟩ : ∃ v : E, fderiv ℝ (fun z ↦ V z θ) x v ≠ 0 := by
      by_contra hnot; push Not at hnot; exact h hθ (ContinuousLinearMap.ext hnot)
    let c : ℝ := -(fderiv ℝ (fun τ ↦ V x τ) θ (θ' + d) / fderiv ℝ (fun z ↦ V z θ) x v)
    refine ⟨c • v, ?_⟩
    rw [map_smul, smul_eq_mul]
    have hmul : c * fderiv ℝ (fun z ↦ V z θ) x v = -fderiv ℝ (fun τ ↦ V x τ) θ (θ' + d) := by
      dsimp [c]; field_simp [hv]
    linarith

/-- On a Hilbert space, the spatial gradient `gradX · θ` of a `C²` potential `f · θ` is
differentiable at `x`. -/
theorem differentiableAt_gradX_of_contDiffAt {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E}
    {x : E} {θ : P} (hf_c2 : ContDiffAt ℝ 2 (fun z ↦ f z θ) x)
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z) :
    DifferentiableAt ℝ (fun z ↦ gradX z θ) x := by
  have heq : (fun z ↦ gradX z θ) = fun z ↦ (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun w ↦ f w θ) z) := by
    ext z; apply (InnerProductSpace.toDual ℝ E).injective
    rw [LinearIsometryEquiv.apply_symm_apply, (hf_grad z).fderiv]; ext w; simp
  rw [heq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ f w θ)) x :=
    (hf_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.differentiableAt.comp x hdf

/-- **Coercivity of the spatial Hessian of a `μ`-strongly convex potential**:
`μ * ‖v‖ ^ 2 ≤ ⟪Hxx v, v⟫_ℝ` where `Hxx = fderiv ℝ (fun z ↦ gradX z θ) x`. -/
theorem mul_norm_sq_le_inner_fderiv_gradX {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) (v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun z ↦ gradX z θ) x v, v⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ ⟪gradX (x + t • v) θ, v⟫_ℝ)
      ⟪fderiv ℝ (fun z ↦ gradX z θ) x v, v⟫_ℝ 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ gradX (x + t • v) θ)
        (fderiv ℝ (fun z ↦ gradX z θ) x v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hHxx.hasFDerivAt hline (by simp)
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp)
  have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      μ * ‖v‖ ^ 2 ≤ t⁻¹ •
        (⟪gradX (x + (0 + t) • v) θ, v⟫_ℝ - ⟪gradX (x + (0 : ℝ) • v) θ, v⟫_ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf_sc hf_grad
      (x + t • v) x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      inner_sub_left, real_inner_smul_right] at hmono
    have hdiv1 : μ * ‖v‖ ^ 2 * t ≤ ⟪gradX (x + t • v) θ, v⟫_ℝ - ⟪gradX x θ, v⟫_ℝ :=
      le_of_mul_le_mul_left (by linarith) ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [← div_eq_inv_mul, le_div_iff₀ ht]
    exact hdiv1
  exact ge_of_tendsto hφ.tendsto_slope_zero_right hslope

/-- **Symmetry of the spatial Hessian**: `⟪Hxx v, w⟫_ℝ = ⟪v, Hxx w⟫_ℝ` for
`Hxx = fderiv ℝ (fun z ↦ gradX z θ) x`. -/
theorem isSymmetric_fderiv_gradX {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → P → ℝ} {gradX : E → P → E} {x : E} {θ : P}
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) :
    (fderiv ℝ (fun z ↦ gradX z θ) x : E →ₗ[ℝ] E).IsSymmetric := by
  have hcomp : HasFDerivAt (fun z ↦ innerSL ℝ (gradX z θ))
      ((innerSL ℝ (E := E)).comp (fderiv ℝ (fun z ↦ gradX z θ) x)) x :=
    (innerSL ℝ (E := E)).hasFDerivAt.comp x hHxx.hasFDerivAt
  intro v w
  have hsym := second_derivative_symmetric hf_grad hcomp v w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hsym
  change ⟪fderiv ℝ (fun z ↦ gradX z θ) x v, w⟫_ℝ = ⟪v, fderiv ℝ (fun z ↦ gradX z θ) x w⟫_ℝ
  rw [hsym, real_inner_comm]

/-- **Invertibility of the spatial Hessian** of a `μ`-strongly convex potential (`μ > 0`) on a
Hilbert space. -/
theorem isInvertible_fderiv_gradX {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) :
    (fderiv ℝ (fun z ↦ gradX z θ) x).IsInvertible := by
  have hunit : IsUnit (fderiv ℝ (fun z ↦ gradX z θ) x) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
      (c := ⟨μ, hμ.le⟩) hμ fun v ↦ ?_
    have hcoer := mul_norm_sq_le_inner_fderiv_gradX hf_sc hf_grad hHxx v
    calc ‖v‖ ^ 2 * (⟨μ, hμ.le⟩ : ℝ≥0) = μ * ‖v‖ ^ 2 := by simp [mul_comm]
      _ ≤ ⟪fderiv ℝ (fun z ↦ gradX z θ) x v, v⟫_ℝ := hcoer
      _ ≤ ‖⟪fderiv ℝ (fun z ↦ gradX z θ) x v, v⟫_ℝ‖ := Real.le_norm_self _
  obtain ⟨u, hu⟩ := hunit
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, ?_⟩
  ext v
  simpa using DFunLike.congr_fun hu v

/-- Bijectivity of the spatial Hessian `fderiv ℝ (fun z ↦ gradX z θ) x` under strong convexity
(`μ > 0`) on a Hilbert space. -/
theorem bijective_fderiv_gradX {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) :
    Function.Bijective (fderiv ℝ (fun z ↦ gradX z θ) x) :=
  (isInvertible_fderiv_gradX hμ hf_sc hf_grad hHxx).bijective

/-- Continuous linear equivalence realizing the invertible spatial Hessian
`fderiv ℝ (fun z ↦ gradX z θ) x` of a `μ`-strongly convex potential (`μ > 0`). -/
noncomputable def newtonHessianEquiv {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) : E ≃L[ℝ] E :=
  Classical.choose (isInvertible_fderiv_gradX hμ hf_sc hf_grad hHxx)

/-- Definitional characterization: the underlying continuous linear map of
`newtonHessianEquiv` equals `fderiv ℝ (fun z ↦ gradX z θ) x`. -/
@[simp]
theorem coe_newtonHessianEquiv {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) :
    (newtonHessianEquiv hμ hf_sc hf_grad hHxx : E →L[ℝ] E) =
      fderiv ℝ (fun z ↦ gradX z θ) x :=
  Classical.choose_spec (isInvertible_fderiv_gradX hμ hf_sc hf_grad hHxx)

/-- Spatial Fréchet derivative of the Newton Lyapunov function
`V_N(z, θ) = (1 / 2) * ‖gradX z θ‖ ^ 2`:
`D_x V_N(x, θ) v = ⟪Hxx (gradX x θ), v⟫_ℝ`. -/
theorem fderiv_newtonLyapunov_left {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → P → ℝ} {gradX : E → P → E} {x : E} {θ : P}
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) (v : E) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖gradX z θ‖ ^ 2) x v =
      ⟪fderiv ℝ (fun z ↦ gradX z θ) x (gradX x θ), v⟫_ℝ := by
  have hd : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖gradX z θ‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (gradX x θ)).comp (fderiv ℝ (fun z ↦ gradX z θ) x))) x :=
    (hHxx.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hsym : ∀ a b : E, ⟪fderiv ℝ (fun z ↦ gradX z θ) x a, b⟫_ℝ =
      ⟪a, fderiv ℝ (fun z ↦ gradX z θ) x b⟫_ℝ := isSymmetric_fderiv_gradX hf_grad hHxx
  rw [← hsym (gradX x θ) v, real_inner_comm]
  ring

/-- Parameter Fréchet derivative of the Newton Lyapunov function
`V_N(x, τ) = (1 / 2) * ‖gradX x τ‖ ^ 2`:
`D_θ V_N(x, θ) w = ⟪gradX x θ, Hxθ w⟫_ℝ`. -/
theorem fderiv_newtonLyapunov_right {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {gradX : E → P → E} {x : E} {θ : P}
    (hHxθ : DifferentiableAt ℝ (fun τ ↦ gradX x τ) θ) (w : P) :
    fderiv ℝ (fun τ ↦ (1 / 2 : ℝ) * ‖gradX x τ‖ ^ 2) θ w =
      ⟪gradX x θ, fderiv ℝ (fun τ ↦ gradX x τ) θ w⟫_ℝ := by
  have hd : HasFDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖gradX x τ‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (gradX x θ)).comp (fderiv ℝ (fun τ ↦ gradX x τ) θ))) θ :=
    (hHxθ.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **Remark 1 nondegeneracy for the Newton Lyapunov function**:
`D_θ V_N(x, θ) ≠ 0 → D_x V_N(x, θ) ≠ 0`. -/
theorem fderiv_newtonLyapunov_left_ne_zero_of_right {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x)
    (hHxθ : DifferentiableAt ℝ (fun τ ↦ gradX x τ) θ) :
    fderiv ℝ (fun τ ↦ (1 / 2 : ℝ) * ‖gradX x τ‖ ^ 2) θ ≠ 0 →
      fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖gradX z θ‖ ^ 2) x ≠ 0 := by
  intro hθ_ne hx_zero
  have hgrad_ne : gradX x θ ≠ 0 := by
    intro hzero
    apply hθ_ne
    ext w
    rw [fderiv_newtonLyapunov_right hHxθ w, hzero, inner_zero_left]
    rfl
  have hcoer := mul_norm_sq_le_inner_fderiv_gradX hf_sc hf_grad hHxx (gradX x θ)
  have hpos : 0 < μ * ‖gradX x θ‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne))
  have hval := DFunLike.congr_fun hx_zero (gradX x θ)
  rw [fderiv_newtonLyapunov_left hf_grad hHxx (gradX x θ), zero_apply] at hval
  linarith

/-- **Newton ODE autonomous Lyapunov identity (`\eqref{eq:newton_ode}`)**:
`D_x V_N(x, θ)(-Hxx⁻¹ (gradX x θ)) = -2 * V_N(x, θ)`. -/
theorem fderiv_newtonLyapunov_left_newtonField {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → P → ℝ} {gradX : E → P → E}
    {μ : ℝ} {x : E} {θ : P}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖gradX z θ‖ ^ 2) x
        (-((fderiv ℝ (fun z ↦ gradX z θ) x).inverse (gradX x θ))) =
      -2 * ((1 / 2 : ℝ) * ‖gradX x θ‖ ^ 2) := by
  have hinv := isInvertible_fderiv_gradX hμ hf_sc hf_grad hHxx
  have hsym : ∀ a b : E, ⟪fderiv ℝ (fun z ↦ gradX z θ) x a, b⟫_ℝ =
      ⟪a, fderiv ℝ (fun z ↦ gradX z θ) x b⟫_ℝ := isSymmetric_fderiv_gradX hf_grad hHxx
  rw [fderiv_newtonLyapunov_left hf_grad hHxx, hsym (gradX x θ), map_neg,
    hinv.self_apply_inverse, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- **Newton ODE time-variation cancellation (`\eqref{eq:newton_correction}`)**:
`u = -Hxx⁻¹ (Hxθ θ')` cancels `D_x V_N(x, θ) u + D_θ V_N(x, θ) θ' = 0`. -/
theorem fderiv_newtonLyapunov_newtonCorrection {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → P → ℝ} {gradX : E → P → E} {μ : ℝ} {x : E} {θ : P} (θ' : P)
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ (fun z ↦ f z θ))
    (hf_grad : ∀ z : E, HasFDerivAt (fun w ↦ f w θ) (innerSL ℝ (gradX z θ)) z)
    (hHxx : DifferentiableAt ℝ (fun z ↦ gradX z θ) x)
    (hHxθ : DifferentiableAt ℝ (fun τ ↦ gradX x τ) θ) :
    let u : E := -((fderiv ℝ (fun z ↦ gradX z θ) x).inverse (fderiv ℝ (fun τ ↦ gradX x τ) θ θ'))
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖gradX z θ‖ ^ 2) x u +
      fderiv ℝ (fun τ ↦ (1 / 2 : ℝ) * ‖gradX x τ‖ ^ 2) θ θ' = 0 := by
  have hinv := isInvertible_fderiv_gradX hμ hf_sc hf_grad hHxx
  have hsym : ∀ a b : E, ⟪fderiv ℝ (fun z ↦ gradX z θ) x a, b⟫_ℝ =
      ⟪a, fderiv ℝ (fun z ↦ gradX z θ) x b⟫_ℝ := isSymmetric_fderiv_gradX hf_grad hHxx
  dsimp only
  rw [fderiv_newtonLyapunov_left hf_grad hHxx, fderiv_newtonLyapunov_right hHxθ θ',
    hsym (gradX x θ), map_neg, hinv.self_apply_inverse, inner_neg_right, neg_add_cancel]

/-- **Remark 2 (ISpS Lyapunov redesign)**: when the input condition `\eqref{eq:input_condition}`
holds on the superlevel set `{ (x, θ) | Vbar < V x θ }` (`0 ≤ Vbar`), any `IsOptODESolFrom`
trajectory satisfies `HasISpSBound` with gains `(β, κ)` and additive threshold offset `c₀ ≥ 0`
depending only on `(α₁, α₂, α₃, M, Vbar)`. -/
theorem lyapunov_redesign_isps {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : E → P → E} {Θ : Set P} {xStar : P → E} {V : E → P → ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {M Vbar : ℝ}
    (hV : IsISSLyapunovFamily g Θ xStar V α₁ α₂ α₃ α₄)
    (hV_diff : Differentiable ℝ (Function.uncurry V))
    (hM_nn : 0 ≤ M)
    (hM : ∀ x : E, ∀ θ ∈ Θ, ‖fderiv ℝ (fun τ ↦ V x τ) θ‖ ≤ M)
    (hVbar : 0 ≤ Vbar) :
    ∃ β : ℝ → ℝ → ℝ, ∃ κ : ℝ → ℝ, ∃ c₀ : ℝ,
      ODE.IsClassKL β ∧ ODE.IsClassK κ ∧ 0 ≤ c₀ ∧
      ∀ (θ θ' : ℝ → P) (u : ℝ → E) (d : ℝ → P) (x : ℝ → E) (t₀ : ℝ),
        0 ≤ t₀ →
        (∀ t ≥ t₀, θ t ∈ Θ) →
        (∀ t ≥ t₀, HasDerivAt θ (θ' t) t) →
        ContinuousOn u (Set.Ici t₀) →
        ContinuousOn d (Set.Ici t₀) →
        IsOptODESolFrom g θ u t₀ x →
        (∀ t ≥ t₀, Vbar < V (x t) (θ t) →
          fderiv ℝ (fun z ↦ V z (θ t)) (x t) (u t) +
            fderiv ℝ (fun τ ↦ V (x t) τ) (θ t) (θ' t + d t) ≤ 0) →
        HasISpSBound β κ c₀ (fun t ↦ xStar (θ t)) d x t₀ := by
  let β := lyapunovRedesignBeta α₁ α₂ α₃ hV.isClassKInf_alpha1 hV.isClassKInf_alpha3
  let κ := lyapunovRedesignGain α₁ α₃ M hV.isClassKInf_alpha1 hV.isClassKInf_alpha3
  let c₀ : ℝ := Dynamics.invClassKInf α₁ hV.isClassKInf_alpha1 (2 * Vbar)
  have hc₀ : 0 ≤ c₀ := Dynamics.invClassKInf_mem_Ici hV.isClassKInf_alpha1 (by positivity)
  refine ⟨β, κ, c₀,
    isClassKL_lyapunovRedesignBeta hV.isClassKInf_alpha1 hV.isClassK_alpha2 hV.isClassKInf_alpha3,
    isClassK_lyapunovRedesignGain hM_nn hV.isClassKInf_alpha1 hV.isClassKInf_alpha3, hc₀,
    fun θ θ' u d x t₀ _ hθ_mem hθ_deriv _ hd_cont hx hinput ↦ ?_⟩
  let W : ℝ → ℝ := fun t ↦ V (x t) (θ t)
  let W' : ℝ → ℝ := fun t ↦ fderiv ℝ (Function.uncurry V) (x t, θ t) (g (x t) (θ t) + u t, θ' t)
  have hWd : ∀ s ≥ t₀, HasDerivAt W (W' s) s :=
    fun s hs ↦ hasDerivAt_lyapunov_traj hV_diff hs hθ_deriv hx
  have hαd : ODE.IsClassK (fun r : ℝ ↦ (M + 1) * r) :=
    ODE.isClassK_mul_left (by linarith : (0 : ℝ) < M + 1)
  exact (hasISpSBound_of_lyapunov hVbar hV.isClassKInf_alpha1 hV.isClassK_alpha2
    hV.isClassKInf_alpha3 hαd
    (fun s hs ↦ hV.lower (x s) (hθ_mem s hs))
    (fun s hs ↦ hV.upper (x s) (hθ_mem s hs))
    (fun s hs ↦ (hWd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hWd s hs).hasDerivWithinAt)
    hd_cont
    (fun s hs hgt ↦ lyapunov_redesign_dissipation_bound hV hV_diff hM (hθ_mem s hs) (u s) (θ' s)
      (d s) (hinput s hs hgt))).2.2.2

end Remarks

end Papers.arxiv_2403_19088
