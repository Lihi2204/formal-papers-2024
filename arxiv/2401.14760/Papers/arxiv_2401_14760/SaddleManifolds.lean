module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Garcia-Sanchez, Ana Maria Mancho,
   Makrina Agaoglou, Stephen Wiggins, "New links between invariant dynamical structures and
   uncertainty quantification", arXiv:2401.14760 (v1), https://arxiv.org/abs/2401.14760v1, DOI:
   https://doi.org/10.1016/j.physd.2023.133826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14760/README.md.
-/

public import Papers.arxiv_2401_14760.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linear Hyperbolic Saddle ODE, Invariant Manifolds, and Asymptotic UQ Limits

This module establishes the exact solution, uniqueness, invariant stable and unstable manifolds
$W^s(0,0)$ and $W^u(0,0)$, and large-$\tau$ convergence/divergence behavior of $L_{UQ}$ and
$L_{BUQ}$ for the planar linear hyperbolic saddle system from Section 2 and the Appendix of
García-Sánchez, Mancho, Agaoglou, and Wiggins (`arXiv:2401.14760v1`, `P25.tex`).

## Main declarations

- `Papers.arxiv_2401_14760.saddleVectorField_eq_zero_iff`: $(0,0)$ is the unique equilibrium of
  the linear saddle system for $\lambda \neq 0$.
- `Papers.arxiv_2401_14760.hasDerivAt_saddleFlow`,
  `Papers.arxiv_2401_14760.isIntegralCurve_saddleFlow`,
  `Papers.arxiv_2401_14760.saddleFlow_unique`: existence and global uniqueness of solutions to
  the linear saddle ODE.
- `Papers.arxiv_2401_14760.saddleFlow_mem_stableManifold_iff`,
  `Papers.arxiv_2401_14760.saddleFlow_mem_unstableManifold_iff`: flow invariance of
  $W^s(0,0)$ and $W^u(0,0)$.
- `Papers.arxiv_2401_14760.tendsto_saddleFlow_forward_zero_iff`,
  `Papers.arxiv_2401_14760.tendsto_saddleFlow_backward_zero_iff`: dynamical characterization of
  the stable and unstable axes as forward and backward basins of $(0,0)$.
- `Papers.arxiv_2401_14760.tendsto_saddleForwardUQ_on_stableManifold`,
  `Papers.arxiv_2401_14760.tendsto_saddleForwardUQ_atTop_off_stableManifold`: convergence of
  $L_{UQ}$ on $W^s(0,0)$ and divergence off $W^s(0,0)$ as $\tau \to +\infty$.
- `Papers.arxiv_2401_14760.tendsto_saddleBackwardUQ_on_unstableManifold`,
  `Papers.arxiv_2401_14760.tendsto_saddleBackwardUQ_atTop_off_unstableManifold`: convergence of
  $L_{BUQ}$ on $W^u(0,0)$ and divergence off $W^u(0,0)$ as $\tau \to +\infty$.
- `Papers.arxiv_2401_14760.fig3a_limit_bounds`,
  `Papers.arxiv_2401_14760.fig3b_limit_bounds`: numerical limit bounds for the two benchmark
  configurations in Section 2.

## Source correspondence

- `P25.tex` Section 2 Eqs. `\eqref{eq:saddle}`–`\eqref{eq:BUQ}`, Fig. `\ref{fig:tau}`, and
  Appendix Eqs. `\eqref{eq:saddleap}`–`\eqref{manifold: unstable saddle}`.
-/

public section

namespace Papers.arxiv_2401_14760

/-- For $\lambda \neq 0$, the origin $(0,0)$ is the unique equilibrium of the linear saddle
vector field $\mathbf{v}_\lambda(x, y) = (\lambda x, -\lambda y)$. -/
theorem saddleVectorField_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (p : ℝ × ℝ) :
    saddleVectorField lam p = (0, 0) ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  rw [saddleVectorField_apply, Prod.mk.injEq, Prod.mk.injEq]
  simp [hlam]

/-- At time $t = t_1$, the saddle flow evaluates to the prescribed state $(x_1, y_1)$. -/
theorem saddleFlow_self (lam x₁ y₁ t₁ : ℝ) :
    saddleFlow lam x₁ y₁ t₁ t₁ = (x₁, y₁) := by
  simp [saddleFlow_apply]

/-- The explicit flow $t \mapsto (x_1 e^{\lambda(t - t_1)}, y_1 e^{-\lambda(t - t_1)})$
differentiates to $\mathbf{v}_\lambda(\Phi_\lambda(t))$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_saddleFlow (lam x₁ y₁ t₁ t : ℝ) :
    HasDerivAt (saddleFlow lam x₁ y₁ t₁)
      (saddleVectorField lam (saddleFlow lam x₁ y₁ t₁ t)) t := by
  have hd1 : HasDerivAt (fun s => x₁ * Real.exp (lam * (s - t₁)))
      (lam * (x₁ * Real.exp (lam * (t - t₁)))) t := by
    have hlin : HasDerivAt (fun s => lam * (s - t₁)) lam t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).const_mul lam
    have hexp := ((Real.hasDerivAt_exp (lam * (t - t₁))).comp t hlin).const_mul x₁
    have hval : x₁ * (Real.exp (lam * (t - t₁)) * lam) =
        lam * (x₁ * Real.exp (lam * (t - t₁))) := by ring
    rwa [hval] at hexp
  have hd2 : HasDerivAt (fun s => y₁ * Real.exp (-lam * (s - t₁)))
      (-lam * (y₁ * Real.exp (-lam * (t - t₁)))) t := by
    have hlin : HasDerivAt (fun s => -lam * (s - t₁)) (-lam) t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (-lam)
    have hexp := ((Real.hasDerivAt_exp (-lam * (t - t₁))).comp t hlin).const_mul y₁
    have hval : y₁ * (Real.exp (-lam * (t - t₁)) * -lam) =
        -lam * (y₁ * Real.exp (-lam * (t - t₁))) := by ring
    rwa [hval] at hexp
  have hprod := hd1.prodMk hd2
  have hfn : (fun s => (x₁ * Real.exp (lam * (s - t₁)), y₁ * Real.exp (-lam * (s - t₁)))) =
      saddleFlow lam x₁ y₁ t₁ :=
    funext fun s => (saddleFlow_apply lam x₁ y₁ t₁ s).symm
  rw [hfn] at hprod
  simpa [saddleFlow_apply, saddleVectorField_apply] using hprod

/-- The explicit saddle flow is a global integral curve of `saddleVectorField lam`. -/
theorem isIntegralCurve_saddleFlow (lam x₁ y₁ t₁ : ℝ) :
    IsIntegralCurve (saddleFlow lam x₁ y₁ t₁) (fun _ p => saddleVectorField lam p) := by
  rw [← isIntegralCurveOn_univ]
  intro t _
  exact (hasDerivAt_saddleFlow lam x₁ y₁ t₁ t).hasDerivWithinAt

/-- Global uniqueness of solutions to the linear saddle ODE: any integral curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ passing through $(x_1, y_1)$ at time $t_1$ coincides
identically with `saddleFlow lam x₁ y₁ t₁`. -/
theorem saddleFlow_unique {lam x₁ y₁ t₁ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ p => saddleVectorField lam p)) (ht₁ : γ t₁ = (x₁, y₁)) :
    γ = saddleFlow lam x₁ y₁ t₁ := by
  have h1 : ∀ t : ℝ, (γ t).1 * Real.exp (-lam * (t - t₁)) = x₁ := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s => (γ s).1 * Real.exp (-lam * (s - t₁))) 0 t := by
      intro t
      have hd := (hγ.isIntegralCurveAt t).hasDerivAt
      rw [saddleVectorField_apply] at hd
      have hd1 : HasDerivAt (fun s => (γ s).1) (lam * (γ t).1) t :=
        HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)) hd
      have hexp : HasDerivAt (fun s => Real.exp (-lam * (s - t₁)))
          (Real.exp (-lam * (t - t₁)) * (-lam)) t := by
        have hlin : HasDerivAt (fun s => -lam * (s - t₁)) (-lam) t := by
          simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (-lam)
        exact (Real.hasDerivAt_exp (-lam * (t - t₁))).comp t hlin
      have hmul := hd1.mul hexp
      have hz : lam * (γ t).1 * Real.exp (-lam * (t - t₁)) +
          (γ t).1 * (Real.exp (-lam * (t - t₁)) * -lam) = 0 := by ring
      rwa [hz] at hmul
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t t₁
    simpa [ht₁] using hconst
  have h2 : ∀ t : ℝ, (γ t).2 * Real.exp (lam * (t - t₁)) = y₁ := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s => (γ s).2 * Real.exp (lam * (s - t₁))) 0 t := by
      intro t
      have hd := (hγ.isIntegralCurveAt t).hasDerivAt
      rw [saddleVectorField_apply] at hd
      have hd2 : HasDerivAt (fun s => (γ s).2) (-lam * (γ t).2) t :=
        HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)) hd
      have hexp : HasDerivAt (fun s => Real.exp (lam * (s - t₁)))
          (Real.exp (lam * (t - t₁)) * lam) t := by
        have hlin : HasDerivAt (fun s => lam * (s - t₁)) lam t := by
          simpa using ((hasDerivAt_id t).sub_const t₁).const_mul lam
        exact (Real.hasDerivAt_exp (lam * (t - t₁))).comp t hlin
      have hmul := hd2.mul hexp
      have hz : -lam * (γ t).2 * Real.exp (lam * (t - t₁)) +
          (γ t).2 * (Real.exp (lam * (t - t₁)) * lam) = 0 := by ring
      rwa [hz] at hmul
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t t₁
    simpa [ht₁] using hconst
  ext t
  · rw [saddleFlow_apply]
    calc
      (γ t).1 = (γ t).1 * Real.exp (-lam * (t - t₁)) * Real.exp (lam * (t - t₁)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : -lam * (t - t₁) + lam * (t - t₁) = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ = x₁ * Real.exp (lam * (t - t₁)) := by rw [h1 t]
  · rw [saddleFlow_apply]
    calc
      (γ t).2 = (γ t).2 * Real.exp (lam * (t - t₁)) * Real.exp (-lam * (t - t₁)) := by
        rw [mul_assoc, ← Real.exp_add]
        have hz : lam * (t - t₁) + -lam * (t - t₁) = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
      _ = y₁ * Real.exp (-lam * (t - t₁)) := by rw [h2 t]

/-- The stable manifold $W^s(0,0)$ is invariant under the linear saddle flow. -/
theorem saddleFlow_mem_stableManifold_iff (lam x₁ y₁ t₁ t : ℝ) :
    saddleFlow lam x₁ y₁ t₁ t ∈ saddleStableManifold ↔ (x₁, y₁) ∈ saddleStableManifold := by
  simp [mem_saddleStableManifold_iff, saddleFlow_apply, Real.exp_ne_zero]

/-- The unstable manifold $W^u(0,0)$ is invariant under the linear saddle flow. -/
theorem saddleFlow_mem_unstableManifold_iff (lam x₁ y₁ t₁ t : ℝ) :
    saddleFlow lam x₁ y₁ t₁ t ∈ saddleUnstableManifold ↔
      (x₁, y₁) ∈ saddleUnstableManifold := by
  simp [mem_saddleUnstableManifold_iff, saddleFlow_apply, Real.exp_ne_zero]

private theorem tendsto_neg_mul_atBot {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun τ : ℝ => -lam * τ) Filter.atTop Filter.atBot := by
  have h1 : Filter.Tendsto (fun τ : ℝ => lam * τ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hlam Filter.tendsto_id
  have hneg : Filter.Tendsto (fun u : ℝ => -u) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot
  have hcomp : Filter.Tendsto (fun τ : ℝ => -(lam * τ)) Filter.atTop Filter.atBot :=
    hneg.comp h1
  convert hcomp using 1
  ext τ
  ring

private theorem tendsto_exp_neg_mul_zero {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun τ : ℝ => Real.exp (-lam * τ)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atBot hlam)

private theorem tendsto_exp_mul_atTop {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun τ : ℝ => Real.exp (lam * τ)) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hlam Filter.tendsto_id)

/-- Forward-time convergence characterization of the stable invariant axis: for $\lambda > 0$,
$\Phi_\lambda(x_0, y_0, t_0, t_0 + \tau) \to (0,0)$ as $\tau \to +\infty$ if and only if
$x_0 = 0$. -/
theorem tendsto_saddleFlow_forward_zero_iff {lam : ℝ} (hlam : 0 < lam) (x₀ y₀ t₀ : ℝ) :
    Filter.Tendsto (fun τ => saddleFlow lam x₀ y₀ t₀ (t₀ + τ)) Filter.atTop (nhds (0, 0)) ↔
      x₀ = 0 := by
  have hsub : ∀ τ : ℝ, t₀ + τ - t₀ = τ := fun τ => by ring
  simp_rw [saddleFlow_apply, hsub, Prod.tendsto_iff]
  constructor
  · rintro ⟨hx, _⟩
    by_contra hx0
    have habs : Filter.Tendsto (fun τ => |x₀ * Real.exp (lam * τ)|) Filter.atTop Filter.atTop := by
      simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact Filter.Tendsto.const_mul_atTop (abs_pos.mpr hx0) (tendsto_exp_mul_atTop hlam)
    have hzero : Filter.Tendsto (fun τ => |x₀ * Real.exp (lam * τ)|) Filter.atTop (nhds 0) := by
      simpa using hx.abs
    exact not_tendsto_atTop_of_tendsto_nhds hzero habs
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp
    · simpa using (tendsto_exp_neg_mul_zero hlam).const_mul y₀

/-- Backward-time convergence characterization of the unstable invariant axis: for $\lambda > 0$,
$\Phi_\lambda(x_1, y_1, t_1, t_1 - \tau) \to (0,0)$ as $\tau \to +\infty$ if and only if
$y_1 = 0$. -/
theorem tendsto_saddleFlow_backward_zero_iff {lam : ℝ} (hlam : 0 < lam) (x₁ y₁ t₁ : ℝ) :
    Filter.Tendsto (fun τ => saddleFlow lam x₁ y₁ t₁ (t₁ - τ)) Filter.atTop (nhds (0, 0)) ↔
      y₁ = 0 := by
  have hsub : ∀ τ : ℝ, t₁ - τ - t₁ = -τ := fun τ => by ring
  simp_rw [saddleFlow_apply, hsub, mul_neg, ← neg_mul, Prod.tendsto_iff]
  constructor
  · rintro ⟨_, hy⟩
    by_contra hy0
    have habs : Filter.Tendsto (fun τ => |y₁ * Real.exp (lam * τ)|) Filter.atTop Filter.atTop := by
      simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact Filter.Tendsto.const_mul_atTop (abs_pos.mpr hy0) (tendsto_exp_mul_atTop hlam)
    have hzero : Filter.Tendsto (fun τ => |y₁ * Real.exp (lam * τ)|) Filter.atTop (nhds 0) := by
      simpa using hy.abs
    exact not_tendsto_atTop_of_tendsto_nhds hzero habs
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_exp_neg_mul_zero hlam).const_mul x₁
    · simp

/-- Along the stable invariant axis $x_0 = 0$ (in particular, at every point of $W^s(0,0)$ and at
the fixed point $(0,0)$), forward uncertainty $L_{UQ}$ converges as $\tau \to +\infty$ to the
target distance $|x^*|^p + |y^*|^p$. -/
theorem tendsto_saddleForwardUQ_on_stableManifold {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (y₀ xStar yStar t₀ : ℝ) :
    Filter.Tendsto (fun τ => saddleForwardUQ lam 0 y₀ xStar yStar t₀ τ p)
      Filter.atTop (nhds (|xStar| ^ p + |yStar| ^ p)) := by
  simp_rw [saddleForwardUQ_apply, zero_mul, zero_sub, abs_neg]
  have hlim : Filter.Tendsto (fun τ => |y₀ * Real.exp (-lam * τ) - yStar|)
      Filter.atTop (nhds |yStar|) := by
    have h1 : Filter.Tendsto (fun τ => y₀ * Real.exp (-lam * τ) - yStar)
        Filter.atTop (nhds (y₀ * 0 - yStar)) :=
      ((tendsto_exp_neg_mul_zero hlam).const_mul y₀).sub_const yStar
    simpa using h1.abs
  have hrpow : Filter.Tendsto (fun τ => |y₀ * Real.exp (-lam * τ) - yStar| ^ p)
      Filter.atTop (nhds (|yStar| ^ p)) :=
    hlim.rpow_const (Or.inr hp.le)
  exact tendsto_const_nhds.add hrpow

/-- Off the stable invariant axis ($x_0 \neq 0$), forward uncertainty $L_{UQ}$ diverges to
$+\infty$ as $\tau \to +\infty$. -/
theorem tendsto_saddleForwardUQ_atTop_off_stableManifold {lam p : ℝ} (hlam : 0 < lam)
    (hp : 0 < p) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (y₀ xStar yStar t₀ : ℝ) :
    Filter.Tendsto (fun τ => saddleForwardUQ lam x₀ y₀ xStar yStar t₀ τ p)
      Filter.atTop Filter.atTop := by
  simp_rw [saddleForwardUQ_apply]
  have h1 : Filter.Tendsto (fun τ => |x₀ * Real.exp (lam * τ) - xStar|)
      Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun τ => |x₀| * Real.exp (lam * τ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (abs_pos.mpr hx₀) (tendsto_exp_mul_atTop hlam)
    refine Filter.tendsto_atTop_mono (fun τ => ?_)
      (hmul.atTop_add (tendsto_const_nhds (x := -|xStar|)))
    have htri : |x₀ * Real.exp (lam * τ)| ≤
        |x₀ * Real.exp (lam * τ) - xStar| + |xStar| := by
      simpa [sub_add_cancel] using abs_add_le (x₀ * Real.exp (lam * τ) - xStar) xStar
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    linarith
  have h2 : Filter.Tendsto (fun τ => |x₀ * Real.exp (lam * τ) - xStar| ^ p)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp h1
  refine Filter.tendsto_atTop_mono (fun τ => ?_) h2
  linarith [Real.rpow_nonneg (abs_nonneg (y₀ * Real.exp (-lam * τ) - yStar)) p]

/-- Along the unstable invariant axis $y_1 = 0$ (in particular, at every point of $W^u(0,0)$ and
at the fixed point $(0,0)$), backward uncertainty $L_{BUQ}$ converges as $\tau \to +\infty$ to
the target distance $|x^*|^p + |y^*|^p$. -/
theorem tendsto_saddleBackwardUQ_on_unstableManifold {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p)
    (x₁ xStar yStar t₁ : ℝ) :
    Filter.Tendsto (fun τ => saddleBackwardUQ lam x₁ 0 xStar yStar t₁ τ p)
      Filter.atTop (nhds (|xStar| ^ p + |yStar| ^ p)) := by
  simp_rw [saddleBackwardUQ_apply, zero_mul, zero_sub, abs_neg]
  have hlim : Filter.Tendsto (fun τ => |x₁ * Real.exp (-lam * τ) - xStar|)
      Filter.atTop (nhds |xStar|) := by
    have h1 : Filter.Tendsto (fun τ => x₁ * Real.exp (-lam * τ) - xStar)
        Filter.atTop (nhds (x₁ * 0 - xStar)) :=
      ((tendsto_exp_neg_mul_zero hlam).const_mul x₁).sub_const xStar
    simpa using h1.abs
  have hrpow : Filter.Tendsto (fun τ => |x₁ * Real.exp (-lam * τ) - xStar| ^ p)
      Filter.atTop (nhds (|xStar| ^ p)) :=
    hlim.rpow_const (Or.inr hp.le)
  exact hrpow.add tendsto_const_nhds

/-- Off the unstable invariant axis ($y_1 \neq 0$), backward uncertainty $L_{BUQ}$ diverges to
$+\infty$ as $\tau \to +\infty$. -/
theorem tendsto_saddleBackwardUQ_atTop_off_unstableManifold {lam p : ℝ} (hlam : 0 < lam)
    (hp : 0 < p) (x₁ : ℝ) {y₁ : ℝ} (hy₁ : y₁ ≠ 0) (xStar yStar t₁ : ℝ) :
    Filter.Tendsto (fun τ => saddleBackwardUQ lam x₁ y₁ xStar yStar t₁ τ p)
      Filter.atTop Filter.atTop := by
  simp_rw [saddleBackwardUQ_apply]
  have h1 : Filter.Tendsto (fun τ => |y₁ * Real.exp (lam * τ) - yStar|)
      Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun τ => |y₁| * Real.exp (lam * τ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (abs_pos.mpr hy₁) (tendsto_exp_mul_atTop hlam)
    refine Filter.tendsto_atTop_mono (fun τ => ?_)
      (hmul.atTop_add (tendsto_const_nhds (x := -|yStar|)))
    have htri : |y₁ * Real.exp (lam * τ)| ≤
        |y₁ * Real.exp (lam * τ) - yStar| + |yStar| := by
      simpa [sub_add_cancel] using abs_add_le (y₁ * Real.exp (lam * τ) - yStar) yStar
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    linarith
  have h2 : Filter.Tendsto (fun τ => |y₁ * Real.exp (lam * τ) - yStar| ^ p)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp h1
  refine Filter.tendsto_atTop_mono (fun τ => ?_) h2
  linarith [Real.rpow_nonneg (abs_nonneg (x₁ * Real.exp (-lam * τ) - xStar)) p]

/-- Numerical limit verification for Figure 3(a) of `P25.tex`: for $\lambda = 1$, $p = 1/2$, and
target $\mathbf{x}^* = (1.5, 0.2)$, the common large-$\tau$ limit $|1.5|^{1/2} + |0.2|^{1/2}$
of $L_{UQ}$ at $(0, 2) \in W^s(0,0)$ and $(0, 0)$ lies strictly between $1.67$ and $1.673$. -/
theorem fig3a_limit_bounds :
    (167 : ℝ) / 100 < |(3 : ℝ) / 2| ^ ((1 : ℝ) / 2) + |(1 : ℝ) / 5| ^ ((1 : ℝ) / 2) ∧
    |(3 : ℝ) / 2| ^ ((1 : ℝ) / 2) + |(1 : ℝ) / 5| ^ ((1 : ℝ) / 2) < (1673 : ℝ) / 1000 := by
  have ha : |(3 : ℝ) / 2| ^ ((1 : ℝ) / 2) = Real.sqrt (3 / 2) := by
    rw [abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow]
  have hb : |(1 : ℝ) / 5| ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 5) := by
    rw [abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow]
  rw [ha, hb]
  have h1 : (1224 : ℝ) / 1000 < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt (3 / 2) < (1225 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 : (447 : ℝ) / 1000 < Real.sqrt (1 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h4 : Real.sqrt (1 / 5) < (448 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- Numerical limit verification for Figure 3(b) of `P25.tex`: for $\lambda = 1$, $p = 1/2$, and
target $\mathbf{x}^* = (0.5, 1)$, the common large-$\tau$ limit $|0.5|^{1/2} + |1|^{1/2}$
of $L_{BUQ}$ at $(2, 0) \in W^u(0,0)$ and $(0, 0)$ lies strictly between $1.707$ and $1.708$. -/
theorem fig3b_limit_bounds :
    (1707 : ℝ) / 1000 < |(1 : ℝ) / 2| ^ ((1 : ℝ) / 2) + |(1 : ℝ)| ^ ((1 : ℝ) / 2) ∧
    |(1 : ℝ) / 2| ^ ((1 : ℝ) / 2) + |(1 : ℝ)| ^ ((1 : ℝ) / 2) < (1708 : ℝ) / 1000 := by
  have ha : |(1 : ℝ) / 2| ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 2) := by
    rw [abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow]
  have hb : |(1 : ℝ)| ^ ((1 : ℝ) / 2) = 1 := by simp
  rw [ha, hb]
  have h1 : (707 : ℝ) / 1000 < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt (1 / 2) < (708 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2401_14760
