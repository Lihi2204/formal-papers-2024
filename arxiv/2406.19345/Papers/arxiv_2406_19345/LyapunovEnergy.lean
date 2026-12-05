module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2406_19345.IterativeMethods

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lyapunov Functionals and Differential Inequalities for the Third-Order Dynamical System

Formalization of the Lyapunov functional analysis and intermediate differential inequalities in
`main.tex` (`arXiv:2406.19345v1`, Section 3.3, lines 448–493),
together with the coercive third-order quadratic energy functional and differential Grönwall lemma
used to establish repaired global exponential stability in `DynamicalStability.lean`:

1. **Candidate Lyapunov functional (`main.tex`, lines 453–465)**:
   `lyapunovCandidate`, nonnegativity, exact zero characterization, and its derivative identity
   along trajectories of the third-order resolvent ODE (`lyapunovCandidate_deriv_eq_of_ode`).
2. **Routh–Hurwitz boundary oscillation counterexample (`main.tex`, lines 458–469)**:
   `cos_isThirdOrderResolventODESolution`, `not_tendsto_cos_zero`, `not_hasPositionExpDecay_cos`,
   and `not_hasThirdOrderExpDecay_cos` show that on the Routh–Hurwitz boundary $\beta\gamma =
   \alpha$ ($\alpha = \beta = \gamma = \tau = \lambda = 1$, $T = \mathrm{id}$, $K = \mathbb{R}$,
   $\varphi = I_K = 0$), $x(t) = \cos t$ solves the third-order resolvent ODE with unique
   equilibrium $x^* = 0$ and constant energy $V(x)(t) \equiv 1/2$ ($\dot{V} \equiv 0$, refuting
   $\dot{V} < 0$, asymptotic convergence, and exponential decay for arbitrary $\alpha, \beta,
   \gamma > 0$).
3. **Resolvent inner-product inequalities (`main.tex`, lines 471–493)**:
   `thirdOrderODE_resolvent_quad_ineq` and `thirdOrderODE_resolvent_cross_ineq`.
4. **Coercive quadratic energy functional and differential Grönwall decay**:
   `lyapunovEnergy`, `norm_sq_state_le_quad`, `lyapunovEnergy_lower_bound`,
   `lyapunovEnergy_upper_bound`, `hasDerivAt_lyapunovEnergy_of_ode`, `lyapunovEnergy_le_mul_exp`,
   and `hasThirdOrderExpDecay_of_lyapunov_bounds`.

## Main declarations

- `Papers.arxiv_2406_19345.lyapunovCandidate`,
  `Papers.arxiv_2406_19345.lyapunovCandidate_def`,
  `Papers.arxiv_2406_19345.lyapunovCandidate_nonneg`,
  `Papers.arxiv_2406_19345.lyapunovCandidate_eq_zero_iff`,
  `Papers.arxiv_2406_19345.hasDerivAt_lyapunovCandidate`,
  `Papers.arxiv_2406_19345.lyapunovCandidate_deriv_eq_of_ode`
- `Papers.arxiv_2406_19345.cos_isThirdOrderResolventODESolution`,
  `Papers.arxiv_2406_19345.not_tendsto_cos_zero`,
  `Papers.arxiv_2406_19345.not_hasPositionExpDecay_cos`,
  `Papers.arxiv_2406_19345.not_hasThirdOrderExpDecay_cos`
- `Papers.arxiv_2406_19345.thirdOrderODE_resolvent_quad_ineq`,
  `Papers.arxiv_2406_19345.thirdOrderODE_resolvent_cross_ineq`
- `Papers.arxiv_2406_19345.lyapunovEnergy`,
  `Papers.arxiv_2406_19345.lyapunovEnergy_def`,
  `Papers.arxiv_2406_19345.norm_sq_state_le_quad`,
  `Papers.arxiv_2406_19345.lyapunovEnergy_lower_bound`,
  `Papers.arxiv_2406_19345.lyapunovEnergy_upper_bound`,
  `Papers.arxiv_2406_19345.hasDerivAt_lyapunovEnergy_of_ode`,
  `Papers.arxiv_2406_19345.lyapunovEnergy_le_mul_exp`,
  `Papers.arxiv_2406_19345.hasThirdOrderExpDecay_of_lyapunov_bounds`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 3.3,
lines 448–493):

- Candidate Lyapunov function (lines 453–465): `lyapunovCandidate`,
  `lyapunovCandidate_nonneg`, `lyapunovCandidate_eq_zero_iff`,
  `hasDerivAt_lyapunovCandidate`, `lyapunovCandidate_deriv_eq_of_ode`,
  `cos_isThirdOrderResolventODESolution`, `not_tendsto_cos_zero`,
  `not_hasPositionExpDecay_cos`, `not_hasThirdOrderExpDecay_cos`.
- Resolvent inequalities (`\label{1sim-computations}`,
  lines 471–493): `thirdOrderODE_resolvent_quad_ineq`, `thirdOrderODE_resolvent_cross_ineq`.
- Quadratic Lyapunov energy & Grönwall lemma supporting repaired stability:
  `lyapunovEnergy`, `norm_sq_state_le_quad`, `lyapunovEnergy_lower_bound`,
  `lyapunovEnergy_upper_bound`, `hasDerivAt_lyapunovEnergy_of_ode`, `lyapunovEnergy_le_mul_exp`,
  `hasThirdOrderExpDecay_of_lyapunov_bounds`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

private lemma hasDerivAt_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {f' : H} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪f t, f'⟫_ℝ) t := by
  have hi := HasDerivAt.inner ℝ hf hf
  simp only [real_inner_self_eq_norm_sq] at hi
  convert hi using 1
  rw [real_inner_comm f' (f t)]
  ring

/-! ### 1. Candidate Lyapunov Functional and Boundary Oscillation Counterexample -/

section CandidateLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Candidate Lyapunov energy $V(x)(t) = \frac{1}{2}(\|\dot{x}(t)\|^2 + \|x(t)\|^2)$. -/
noncomputable def lyapunovCandidate (x : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (‖deriv x t‖ ^ 2 + ‖x t‖ ^ 2)

/-- Definitional formula for `lyapunovCandidate`. -/
theorem lyapunovCandidate_def (x : ℝ → H) (t : ℝ) :
    lyapunovCandidate x t = (1 / 2 : ℝ) * (‖deriv x t‖ ^ 2 + ‖x t‖ ^ 2) :=
  rfl

/-- `lyapunovCandidate x t` is everywhere nonnegative. -/
theorem lyapunovCandidate_nonneg (x : ℝ → H) (t : ℝ) : 0 ≤ lyapunovCandidate x t := by
  rw [lyapunovCandidate_def]
  positivity

/-- `lyapunovCandidate x t = 0` holds if and only if both $x(t) = 0$ and $\dot{x}(t) = 0$. -/
theorem lyapunovCandidate_eq_zero_iff (x : ℝ → H) (t : ℝ) :
    lyapunovCandidate x t = 0 ↔ x t = 0 ∧ deriv x t = 0 := by
  rw [lyapunovCandidate_def]
  constructor
  · intro h
    have hsum : ‖deriv x t‖ ^ 2 + ‖x t‖ ^ 2 = 0 := by linarith
    have hv : ‖deriv x t‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖deriv x t‖, sq_nonneg ‖x t‖]
    have hx : ‖x t‖ ^ 2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hx), norm_eq_zero.mp (sq_eq_zero_iff.mp hv)⟩
  · rintro ⟨hx, hv⟩
    simp [hx, hv]

/-- Derivative of `lyapunovCandidate x` at $t$:
$\frac{d}{dt}\big[\frac{1}{2}(\|\dot{x}(t)\|^2 + \|x(t)\|^2)\big] =
\langle \dot{x}(t), \ddot{x}(t) \rangle + \langle x(t), \dot{x}(t) \rangle$. -/
theorem hasDerivAt_lyapunovCandidate {x : ℝ → H} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t) :
    HasDerivAt (lyapunovCandidate x)
      (⟪deriv x t, deriv (deriv x) t⟫_ℝ + ⟪x t, deriv x t⟫_ℝ) t := by
  have h1 : HasDerivAt (fun s ↦ ‖deriv x s‖ ^ 2) (2 * ⟪deriv x t, deriv (deriv x) t⟫_ℝ) t :=
    hasDerivAt_norm_sq hdx.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, deriv x t⟫_ℝ) t :=
    hasDerivAt_norm_sq hx.hasDerivAt
  have hcomb :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (‖deriv x s‖ ^ 2 + ‖x s‖ ^ 2))
        ((1 / 2 : ℝ) * (2 * ⟪deriv x t, deriv (deriv x) t⟫_ℝ + 2 * ⟪x t, deriv x t⟫_ℝ)) t :=
    (h1.add h2).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (‖deriv x s‖ ^ 2 + ‖x s‖ ^ 2)) _ t
  convert hcomb using 1
  ring

/-- Along any solution of the third-order resolvent ODE with $\beta \ne 0$, the derivative of
`lyapunovCandidate` satisfies
$\dot{V}(x)(t) = -\frac{\alpha}{\beta}\langle \dot{x}(t), \dddot{x}(t)\rangle -
\frac{\gamma}{\beta}\|\dot{x}(t)\|^2 + \left(1 - \frac{1}{\beta}\right)\langle x(t),
\dot{x}(t)\rangle + \frac{1}{\beta}\langle \dot{x}(t), \mathrm{prox}_{\tau\varphi}(x(t) -
\lambda T(x(t)))\rangle$. -/
theorem lyapunovCandidate_deriv_eq_of_ode {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} (hβ : β ≠ 0) {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H}
    (hode : IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x)
    {t : ℝ} (ht : t₀ ≤ t) :
    deriv (lyapunovCandidate x) t =
      -(α / β) * ⟪deriv x t, deriv (deriv (deriv x)) t⟫_ℝ -
        (γ / β) * ‖deriv x t‖ ^ 2 +
        (1 - 1 / β) * ⟪x t, deriv x t⟫_ℝ +
        (1 / β) * ⟪deriv x t, forwardBackwardMap T φ τ lam (x t)⟫_ℝ := by
  obtain ⟨hx0, hdx0, -, heq⟩ := hode t ht
  have hx : DifferentiableAt ℝ x t := hx0 (Or.inr (Or.inl hβ))
  have hdx : DifferentiableAt ℝ (deriv x) t := hdx0 (Or.inr hβ)
  rw [(hasDerivAt_lyapunovCandidate hx hdx).deriv]
  have hacc :
      β • deriv (deriv x) t =
        forwardBackwardMap T φ τ lam (x t) -
          α • deriv (deriv (deriv x)) t - γ • deriv x t - x t := by
    rw [← heq]
    abel
  have hinner :
      β * ⟪deriv x t, deriv (deriv x) t⟫_ℝ =
        ⟪deriv x t, forwardBackwardMap T φ τ lam (x t)⟫_ℝ -
          α * ⟪deriv x t, deriv (deriv (deriv x)) t⟫_ℝ -
          γ * ‖deriv x t‖ ^ 2 - ⟪x t, deriv x t⟫_ℝ := by
    calc β * ⟪deriv x t, deriv (deriv x) t⟫_ℝ
        = ⟪deriv x t, β • deriv (deriv x) t⟫_ℝ := by rw [real_inner_smul_right]
      _ = ⟪deriv x t,
            forwardBackwardMap T φ τ lam (x t) -
              α • deriv (deriv (deriv x)) t - γ • deriv x t - x t⟫_ℝ := by rw [hacc]
      _ = ⟪deriv x t, forwardBackwardMap T φ τ lam (x t)⟫_ℝ -
            α * ⟪deriv x t, deriv (deriv (deriv x)) t⟫_ℝ -
            γ * ⟪deriv x t, deriv x t⟫_ℝ - ⟪deriv x t, x t⟫_ℝ := by
          simp only [inner_sub_right, real_inner_smul_right]
      _ = _ := by
          rw [real_inner_self_eq_norm_sq, real_inner_comm (deriv x t) (x t)]
  have hdiv :
      ⟪deriv x t, deriv (deriv x) t⟫_ℝ =
        (1 / β) * (⟪deriv x t, forwardBackwardMap T φ τ lam (x t)⟫_ℝ -
          α * ⟪deriv x t, deriv (deriv (deriv x)) t⟫_ℝ -
          γ * ‖deriv x t‖ ^ 2 - ⟪x t, deriv x t⟫_ℝ) := by
    rw [← hinner]
    field_simp [hβ]
  rw [hdiv]
  field_simp [hβ]
  ring

/-- **Routh–Hurwitz boundary oscillation counterexample**: on $H = \mathbb{R}$ with closed convex
set $K = \mathbb{R}$ ($\varphi = I_K = 0$), $1$-strongly monotone and $1$-Lipschitz operator
$T = \mathrm{id}$, and parameters $\alpha = \beta = \gamma = \tau = \lambda = 1$ (where
$\beta\gamma = \alpha$), $x(t) = \cos t$ solves the third-order resolvent ODE for all $t \ge 0$
with unique equilibrium $x^* = 0$, constant energy `lyapunovCandidate Real.cos t = 1 / 2`, and
identically zero energy derivative. -/
theorem cos_isThirdOrderResolventODESolution :
    IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      GameTheory.IsVariationalInequalitySol (Set.univ : Set ℝ) id 0 ∧
      IsThirdOrderResolventODESolution (id : ℝ → ℝ)
        (VariationalAnalysis.charIndicator (Set.univ : Set ℝ)) 1 1 1 1 1 0 Real.cos ∧
      (∀ t : ℝ, lyapunovCandidate Real.cos t = 1 / 2) ∧
      (∀ t : ℝ, deriv (lyapunovCandidate Real.cos) t = 0) := by
  have hd1 : deriv Real.cos = fun t ↦ -Real.sin t := by
    ext t
    exact (Real.hasDerivAt_cos t).deriv
  have hd2 : deriv (deriv Real.cos) = fun t ↦ -Real.cos t := by
    rw [hd1]
    ext t
    exact ((Real.hasDerivAt_sin t).neg).deriv
  have hd3 : deriv (deriv (deriv Real.cos)) = fun t ↦ Real.sin t := by
    rw [hd2]
    ext t
    change deriv (-Real.cos) t = Real.sin t
    rw [(Real.hasDerivAt_cos t).neg.deriv, neg_neg]
  have hV : lyapunovCandidate Real.cos = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
    ext t
    rw [lyapunovCandidate_def, hd1]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  refine ⟨?_, LipschitzWith.id, ?_, ?_, fun t ↦ congrFun hV t, fun t ↦ ?_⟩
  · rw [isStronglyMonotoneOperator_iff]
    intro u v
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  · rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨mem_univ 0, fun y _ ↦ by simp⟩
  · intro t _
    refine ⟨fun _ ↦ (Real.hasDerivAt_cos t).differentiableAt,
      fun _ ↦ by rw [hd1]; exact (Real.hasDerivAt_sin t).neg.differentiableAt,
      fun _ ↦ by rw [hd2]; exact (Real.hasDerivAt_cos t).neg.differentiableAt, ?_⟩
    rw [VariationalAnalysis.charIndicator_univ, hd3, hd2, hd1, forwardBackwardMap_apply,
      proximalMap_zero_eq zero_lt_one]
    simp only [one_smul, id_eq]
    ring
  · rw [hV, deriv_const]

/-- The periodic trajectory $x(t) = \cos t$ does not converge to $0$ as $t \to +\infty$. -/
theorem not_tendsto_cos_zero : ¬ Tendsto Real.cos atTop (𝓝 (0 : ℝ)) := by
  intro ht
  have hseq : Tendsto (fun k : ℕ ↦ Real.cos (2 * Real.pi * (k : ℝ))) atTop (𝓝 0) :=
    ht.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
  have hconst : (fun k : ℕ ↦ Real.cos (2 * Real.pi * (k : ℝ))) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    have hk : 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
    rw [hk]
    exact Real.cos_nat_mul_two_pi k
  rw [hconst] at hseq
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hseq)

/-- Consequently, $x(t) = \cos t$ does not satisfy `HasPositionExpDecay` toward the equilibrium
$x^* = 0$ for any $\rho \in \mathbb{R}$ and $\eta > 0$. -/
theorem not_hasPositionExpDecay_cos {ρ η : ℝ} (hη : 0 < η) :
    ¬ HasPositionExpDecay (0 : ℝ) ρ η 0 Real.cos :=
  fun hdec ↦ not_tendsto_cos_zero (hdec.tendsto_atTop hη)

/-- Likewise, $x(t) = \cos t$ does not satisfy `HasThirdOrderExpDecay` toward $x^* = 0$ for any
$\rho \in \mathbb{R}$ and $\eta > 0$. -/
theorem not_hasThirdOrderExpDecay_cos {ρ η : ℝ} (hη : 0 < η) :
    ¬ HasThirdOrderExpDecay (0 : ℝ) ρ η 0 Real.cos :=
  fun hdec ↦ not_tendsto_cos_zero (hdec.tendsto_atTop hη)

end CandidateLyapunov

/-! ### 2. Resolvent Inner-Product Differential Inequalities -/

section ResolventDifferentialIneq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **First differential resolvent inequality**: along a trajectory of the third-order resolvent
ODE with $\tau = \lambda > 0$ and MVI solution $x^*$,
$\lambda \langle T(x^*) - T(x), x^* - x \rangle -
\alpha \langle \lambda(T(x^*) - T(x)) + x^* - x, \dddot{x} \rangle -
\beta \langle \lambda(T(x^*) - T(x)) + x^* - x, \ddot{x} \rangle -
\gamma \langle \lambda(T(x^*) - T(x)) + x^* - x, \dot{x} \rangle +
\alpha^2 \|\dddot{x}\|^2 + \beta^2 \|\ddot{x}\|^2 + \gamma^2 \|\dot{x}\|^2 +
\alpha \langle \dddot{x}, \beta \ddot{x} + \gamma \dot{x} \rangle +
\beta \langle \ddot{x}, \alpha \dddot{x} + \gamma \dot{x} \rangle +
\gamma \langle \dot{x}, \alpha \dddot{x} + \beta \ddot{x} \rangle \le 0$. -/
theorem thirdOrderODE_resolvent_quad_ineq {T : H → H} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {xStar : H} (hsol : IsMVISolution T φ xStar)
    {α β γ : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {lam t₀ : ℝ} (hlam : (τ : ℝ) = lam)
    {x : ℝ → H} (hode : IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x)
    {t : ℝ} (ht : t₀ ≤ t) :
    lam * ⟪T xStar - T (x t), xStar - x t⟫_ℝ -
      α * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv (deriv x)) t⟫_ℝ -
      β * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv x) t⟫_ℝ -
      γ * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv x t⟫_ℝ +
      α ^ 2 * ‖deriv (deriv (deriv x)) t‖ ^ 2 +
      β ^ 2 * ‖deriv (deriv x) t‖ ^ 2 +
      γ ^ 2 * ‖deriv x t‖ ^ 2 +
      α * ⟪deriv (deriv (deriv x)) t, β • deriv (deriv x) t + γ • deriv x t⟫_ℝ +
      β * ⟪deriv (deriv x) t, α • deriv (deriv (deriv x)) t + γ • deriv x t⟫_ℝ +
      γ * ⟪deriv x t, α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t⟫_ℝ ≤ 0 := by
  have hlam_pos : 0 < lam := hlam ▸ NNReal.coe_pos.mpr hτ
  set j := forwardBackwardMap T φ τ lam (x t)
  have hj_top : φ j ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ (x t - lam • T (x t))
  have h1 := inner_sub_proximalMap_add_le_toReal hφ hconv hlsc hτ (x t - lam • T (x t)) hsol.ne_top
  change ⟪x t - lam • T (x t) - j, xStar - j⟫_ℝ +
    (τ : ℝ) * (φ j).toReal - (τ : ℝ) * (φ xStar).toReal ≤ 0 at h1
  have hmvi := ((isMVISolution_iff_toReal hsol.apply_ne_bot).mp hsol).2 j hj_top
  have hmvi_scaled :
      ⟪lam • T xStar, xStar - j⟫_ℝ + lam * (φ xStar).toReal - lam * (φ j).toReal ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hmvi hlam_pos.le
    rw [real_inner_smul_left, show xStar - j = -(j - xStar) by abel, inner_neg_right]
    linarith
  have hcomb : ⟪x t - lam • (T (x t) - T xStar) - j, xStar - j⟫_ℝ ≤ 0 := by
    have hvec :
        (x t - lam • T (x t) - j) + lam • T xStar = x t - lam • (T (x t) - T xStar) - j := by
      rw [smul_sub]
      abel
    rw [← hvec, inner_add_left]
    rw [hlam] at h1
    linarith
  set D := α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t + γ • deriv x t
  have hj_eq : j = D + x t := by
    simpa [j, D] using (hode t ht).2.2.2.symm
  have hrewrite :
      x t - lam • (T (x t) - T xStar) - j = lam • (T xStar - T (x t)) - D := by
    rw [hj_eq, smul_sub, smul_sub]
    abel
  have hxj : xStar - j = (xStar - x t) - D := by
    rw [hj_eq]
    abel
  rw [hrewrite, hxj] at hcomb
  have hexp_inner :
      ⟪lam • (T xStar - T (x t)) - D, (xStar - x t) - D⟫_ℝ =
        lam * ⟪T xStar - T (x t), xStar - x t⟫_ℝ -
          lam * ⟪T xStar - T (x t), D⟫_ℝ -
          ⟪D, xStar - x t⟫_ℝ + ‖D‖ ^ 2 := by
    calc ⟪lam • (T xStar - T (x t)) - D, (xStar - x t) - D⟫_ℝ
        = ⟪lam • (T xStar - T (x t)), (xStar - x t) - D⟫_ℝ -
            ⟪D, (xStar - x t) - D⟫_ℝ := inner_sub_left _ _ _
      _ = (⟪lam • (T xStar - T (x t)), xStar - x t⟫_ℝ -
            ⟪lam • (T xStar - T (x t)), D⟫_ℝ) -
            (⟪D, xStar - x t⟫_ℝ - ⟪D, D⟫_ℝ) := by
          rw [inner_sub_right (lam • (T xStar - T (x t))), inner_sub_right D]
      _ = _ := by
          rw [real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_left]
          ring
  rw [hexp_inner] at hcomb
  have hD_norm :
      ‖D‖ ^ 2 =
        α ^ 2 * ‖deriv (deriv (deriv x)) t‖ ^ 2 +
          β ^ 2 * ‖deriv (deriv x) t‖ ^ 2 +
          γ ^ 2 * ‖deriv x t‖ ^ 2 +
          α * ⟪deriv (deriv (deriv x)) t, β • deriv (deriv x) t + γ • deriv x t⟫_ℝ +
          β * ⟪deriv (deriv x) t, α • deriv (deriv (deriv x)) t + γ • deriv x t⟫_ℝ +
          γ * ⟪deriv x t, α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq D]
    simp only [D, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hD_lin :
      lam * ⟪T xStar - T (x t), D⟫_ℝ + ⟪D, xStar - x t⟫_ℝ =
        α * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv (deriv x)) t⟫_ℝ +
          β * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv x) t⟫_ℝ +
          γ * ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv x t⟫_ℝ := by
    rw [real_inner_comm (xStar - x t) D]
    simp only [D, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  linarith

/-- **Cross-product differential resolvent inequality**: dropping the nonnegative squared norms
$\alpha^2 \|\dddot{x}\|^2 + \beta^2 \|\ddot{x}\|^2 + \gamma^2 \|\dot{x}\|^2$ in
`thirdOrderODE_resolvent_quad_ineq` yields the reduced cross-product inequality. -/
theorem thirdOrderODE_resolvent_cross_ineq {T : H → H} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {xStar : H} (hsol : IsMVISolution T φ xStar)
    {α β γ : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {lam t₀ : ℝ} (hlam : (τ : ℝ) = lam)
    {x : ℝ → H} (hode : IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x)
    {t : ℝ} (ht : t₀ ≤ t) :
    lam * ⟪T xStar - T (x t), xStar - x t⟫_ℝ -
      α * ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
            (β • deriv (deriv x) t + γ • deriv x t), deriv (deriv (deriv x)) t⟫_ℝ -
      β * ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
            (α • deriv (deriv (deriv x)) t + γ • deriv x t), deriv (deriv x) t⟫_ℝ -
      γ * ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
            (α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t), deriv x t⟫_ℝ ≤ 0 := by
  have hq := thirdOrderODE_resolvent_quad_ineq hφ hconv hlsc hsol hτ hlam hode ht
  have hnn :
      0 ≤ α ^ 2 * ‖deriv (deriv (deriv x)) t‖ ^ 2 +
        β ^ 2 * ‖deriv (deriv x) t‖ ^ 2 +
        γ ^ 2 * ‖deriv x t‖ ^ 2 := by
    positivity
  have hsub1 :
      ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
          (β • deriv (deriv x) t + γ • deriv x t), deriv (deriv (deriv x)) t⟫_ℝ =
        ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv (deriv x)) t⟫_ℝ -
          ⟪deriv (deriv (deriv x)) t, β • deriv (deriv x) t + γ • deriv x t⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm (β • deriv (deriv x) t + γ • deriv x t)]
  have hsub2 :
      ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
          (α • deriv (deriv (deriv x)) t + γ • deriv x t), deriv (deriv x) t⟫_ℝ =
        ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv (deriv x) t⟫_ℝ -
          ⟪deriv (deriv x) t, α • deriv (deriv (deriv x)) t + γ • deriv x t⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm (α • deriv (deriv (deriv x)) t + γ • deriv x t)]
  have hsub3 :
      ⟪lam • (T xStar - T (x t)) + (xStar - x t) -
          (α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t), deriv x t⟫_ℝ =
        ⟪lam • (T xStar - T (x t)) + (xStar - x t), deriv x t⟫_ℝ -
          ⟪deriv x t, α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm (α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t)]
  rw [hsub1, hsub2, hsub3]
  linarith

end ResolventDifferentialIneq

/-! ### 3. Coercive Quadratic Lyapunov Energy Functional and Grönwall Decay -/

section QuadraticLyapunovEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Routh–Hurwitz quadratic energy functional for the third-order system around $x^*$ with
positive weights $(\kappa, \varepsilon)$:
$\mathcal{L}(t) = V_1(t) + \kappa V_2(t) + \varepsilon V_3(t)$, where
$V_1 = \frac{1}{2}\|\alpha\ddot{x} + \beta\dot{x}\|^2 + \frac{\alpha\gamma}{2}\|\dot{x}\|^2 +
\alpha\langle \dot{x}, x - x^*\rangle + \frac{\beta}{2}\|x - x^*\|^2$,
$V_2 = \frac{1}{2}\|\alpha\ddot{x} + \beta\dot{x} + \gamma(x - x^*)\|^2 +
\alpha\langle \dot{x}, x - x^*\rangle + \frac{\beta}{2}\|x - x^*\|^2$, and
$V_3 = -\langle \alpha\ddot{x} + \beta\dot{x}, \dot{x}\rangle$. -/
noncomputable def lyapunovEnergy (α β γ κ eps : ℝ) (xStar : H) (x : ℝ → H) (t : ℝ) : ℝ :=
  let e := x t - xStar
  let v := deriv x t
  let a := deriv (deriv x) t
  let v1 := (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 +
    α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2
  let v2 := (1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 +
    α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2
  let v3 := -⟪α • a + β • v, v⟫_ℝ
  v1 + κ * v2 + eps * v3

/-- Definitional formula for `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (α β γ κ eps : ℝ) (xStar : H) (x : ℝ → H) (t : ℝ) :
    lyapunovEnergy α β γ κ eps xStar x t =
      ((1 / 2 : ℝ) * ‖α • deriv (deriv x) t + β • deriv x t‖ ^ 2 +
          (α * γ / 2) * ‖deriv x t‖ ^ 2 + α * ⟪deriv x t, x t - xStar⟫_ℝ +
          (β / 2) * ‖x t - xStar‖ ^ 2) +
        κ * ((1 / 2 : ℝ) * ‖α • deriv (deriv x) t + β • deriv x t + γ • (x t - xStar)‖ ^ 2 +
          α * ⟪deriv x t, x t - xStar⟫_ℝ + (β / 2) * ‖x t - xStar‖ ^ 2) +
        eps * (-⟪α • deriv (deriv x) t + β • deriv x t, deriv x t⟫_ℝ) :=
  rfl

private lemma norm_smul_add_smul_sq_le (α β : ℝ) (a v : H) :
    ‖α • a + β • v‖ ^ 2 ≤ 2 * α ^ 2 * ‖a‖ ^ 2 + 2 * β ^ 2 * ‖v‖ ^ 2 := by
  have htri : ‖α • a + β • v‖ ≤ ‖α • a‖ + ‖β • v‖ := norm_add_le _ _
  have hsq : ‖α • a + β • v‖ ^ 2 ≤ (‖α • a‖ + ‖β • v‖) ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri
  have ha' : ‖α • a‖ ^ 2 = α ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv' : ‖β • v‖ ^ 2 = β ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [sq_nonneg (‖α • a‖ - ‖β • v‖)]

private lemma v1_eq_sum_squares {α β γ : ℝ} (hγ : γ ≠ 0) (e v a : H) :
    (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 +
        α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2 =
      (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v + γ⁻¹ • e‖ ^ 2 +
        ((β * γ - α) / (2 * γ)) * ‖e‖ ^ 2 := by
  have hsq : ‖v + γ⁻¹ • e‖ ^ 2 = ‖v‖ ^ 2 + 2 * γ⁻¹ * ⟪v, e⟫_ℝ + (γ⁻¹) ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsq]
  have h1 : (α * γ / 2) * (2 * γ⁻¹) = α := by field_simp [hγ]
  have h2 : (α * γ / 2) * (γ⁻¹) ^ 2 + (β * γ - α) / (2 * γ) = β / 2 := by field_simp [hγ]; ring
  calc (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 +
        α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2
      = (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 +
          ((α * γ / 2) * (2 * γ⁻¹)) * ⟪v, e⟫_ℝ +
          ((α * γ / 2) * (γ⁻¹) ^ 2 + (β * γ - α) / (2 * γ)) * ‖e‖ ^ 2 := by
        rw [h1, h2]
    _ = _ := by ring

/-- Coercivity lemma for triangular sums of squares: for positive weights $c_1, c_2, c_3 > 0$
and $\alpha > 0$, there exists $m > 0$ bounding $\|e\|^2 + \|v\|^2 + \|a\|^2$ below by
$c_1 \|\alpha a + \beta v\|^2 + c_2 \|v + s e\|^2 + c_3 \|e\|^2$. -/
theorem norm_sq_state_le_quad {c₁ c₂ c₃ α β s : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (hα : 0 < α) :
    ∃ m : ℝ, 0 < m ∧
      ∀ e v a : H,
        m * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) ≤
          c₁ * ‖α • a + β • v‖ ^ 2 + c₂ * ‖v + s • e‖ ^ 2 + c₃ * ‖e‖ ^ 2 := by
  let cquad : ℝ := min c₂ (c₃ / 2)
  let cv : ℝ := min (1 / 4 : ℝ) (cquad / (2 * max 1 (s ^ 2)))
  let ca : ℝ := min (c₁ * α ^ 2 / 2) ((cv * α ^ 2) / (4 * max 1 (β ^ 2)))
  have hcquad : 0 < cquad := lt_min hc₂ (by positivity)
  have hcv : 0 < cv := lt_min (by positivity) (by positivity)
  have hca : 0 < ca := lt_min (by positivity) (by positivity)
  refine ⟨min (c₃ / 2) (min (cv / 2) ca),
    lt_min (by positivity) (lt_min (by positivity) hca), fun e v a ↦ ?_⟩
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * (‖v + s • e‖ ^ 2 + s ^ 2 * ‖e‖ ^ 2) := by
    have htri : ‖v‖ ≤ ‖v + s • e‖ + ‖s • e‖ := by
      simpa using norm_sub_le (v + s • e) (s • e)
    have hsq1 : ‖v‖ ^ 2 ≤ (‖v + s • e‖ + ‖s • e‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri
    have hnorm_e : ‖s • e‖ ^ 2 = s ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖v + s • e‖ - ‖s • e‖)]
  have hcv_bound : cv * ‖v‖ ^ 2 ≤ c₂ * ‖v + s • e‖ ^ 2 + (c₃ / 2) * ‖e‖ ^ 2 := by
    have hcv1 : cv ≤ cquad / (2 * max 1 (s ^ 2)) := min_le_right _ _
    have hcv2 : cv * (2 * max 1 (s ^ 2)) ≤ cquad := (le_div_iff₀ (by positivity)).mp hcv1
    have hmax1 : (1 : ℝ) ≤ max 1 (s ^ 2) := le_max_left _ _
    have hmax2 : s ^ 2 ≤ max 1 (s ^ 2) := le_max_right _ _
    have h1 : 2 * cv ≤ cquad := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax1 zero_le_two) hcv.le
      linarith
    have h2 : 2 * cv * s ^ 2 ≤ cquad := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax2 zero_le_two) hcv.le
      linarith
    have hcq1 : cquad ≤ c₂ := min_le_left _ _
    have hcq2 : cquad ≤ c₃ / 2 := min_le_right _ _
    have hmul_v := mul_le_mul_of_nonneg_left hv_sq hcv.le
    have hterm1 : (2 * cv) * ‖v + s • e‖ ^ 2 ≤ c₂ * ‖v + s • e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (h1.trans hcq1) (sq_nonneg _)
    have hterm2 : (2 * cv * s ^ 2) * ‖e‖ ^ 2 ≤ (c₃ / 2) * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (h2.trans hcq2) (sq_nonneg _)
    linarith
  have ha_sq : α ^ 2 * ‖a‖ ^ 2 ≤ 2 * (‖α • a + β • v‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2) := by
    have htri : ‖α • a‖ ≤ ‖α • a + β • v‖ + ‖β • v‖ := by
      simpa using norm_sub_le (α • a + β • v) (β • v)
    have hsq1 : ‖α • a‖ ^ 2 ≤ (‖α • a + β • v‖ + ‖β • v‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri
    have hnorm_a : ‖α • a‖ ^ 2 = α ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_v : ‖β • v‖ ^ 2 = β ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖α • a + β • v‖ - ‖β • v‖)]
  have hca_bound : ca * ‖a‖ ^ 2 ≤ c₁ * ‖α • a + β • v‖ ^ 2 + (cv / 2) * ‖v‖ ^ 2 := by
    have hca1 : ca ≤ (cv * α ^ 2) / (4 * max 1 (β ^ 2)) := min_le_right _ _
    have hca2 : ca * (4 * max 1 (β ^ 2)) ≤ cv * α ^ 2 := (le_div_iff₀ (by positivity)).mp hca1
    have hca3 : ca ≤ c₁ * α ^ 2 / 2 := min_le_left _ _
    have hmax2 : β ^ 2 ≤ max 1 (β ^ 2) := le_max_right _ _
    have h1 : 4 * ca * β ^ 2 ≤ cv * α ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmax2 (by norm_num : (0 : ℝ) ≤ 4)) hca.le
      linarith
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    have hmul_a := mul_le_mul_of_nonneg_left ha_sq hca.le
    have hterm1 : (2 * ca) * ‖α • a + β • v‖ ^ 2 ≤ (α ^ 2 * c₁) * ‖α • a + β • v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hterm2 : (2 * ca * β ^ 2) * ‖v‖ ^ 2 ≤ (α ^ 2 * (cv / 2)) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hprod : α ^ 2 * (ca * ‖a‖ ^ 2) ≤
        α ^ 2 * (c₁ * ‖α • a + β • v‖ ^ 2 + (cv / 2) * ‖v‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hprod hα2
  let m := min (c₃ / 2) (min (cv / 2) ca)
  have hm1 : m ≤ c₃ / 2 := min_le_left _ _
  have hm2 : m ≤ cv / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ ca := (min_le_right _ _).trans (min_le_right _ _)
  have hme : m * ‖e‖ ^ 2 ≤ (c₃ / 2) * ‖e‖ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
  have hmv : m * ‖v‖ ^ 2 ≤ (cv / 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
  have hma : m * ‖a‖ ^ 2 ≤ ca * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
  change m * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ _
  linarith

/-- **Coercivity of `lyapunovEnergy`**: for $\alpha, \beta, \gamma > 0$ with $\beta\gamma > \alpha$
and sufficiently small positive weights $\kappa, \varepsilon$, `lyapunovEnergy` bounds the full
third-order state norm $\|x(t) - x^*\|^2 + \|\dot{x}(t)\|^2 + \|\ddot{x}(t)\|^2$ from below. -/
theorem lyapunovEnergy_lower_bound {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hRH : α < β * γ) :
    ∃ κ₀ eps₀ m : ℝ, 0 < κ₀ ∧ 0 < eps₀ ∧ 0 < m ∧
      κ₀ ≤ (β * γ - α) / (2 * α) ∧ eps₀ ≤ (β * γ - α) / (4 * γ) ∧
      ∀ {κ eps : ℝ}, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ eps → eps ≤ eps₀ →
        ∀ (xStar : H) (x : ℝ → H) (t : ℝ),
          m * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) ≤
            lyapunovEnergy α β γ κ eps xStar x t := by
  have hδ : 0 < β * γ - α := sub_pos.mpr hRH
  obtain ⟨c₁, hc₁, hquad⟩ := norm_sq_state_le_quad (H := H) (c₁ := 1 / 2) (c₂ := α * γ / 2)
    (c₃ := (β * γ - α) / (2 * γ)) (α := α) (β := β) (s := γ⁻¹)
    (by positivity) (by positivity) (by positivity) hα
  let κ₀ : ℝ := min ((β * γ - α) / (2 * α)) (c₁ / (2 * (α * γ + 1)))
  let eps₀ : ℝ := min ((β * γ - α) / (4 * γ)) (c₁ / (4 * (1 + 2 * α ^ 2 + 2 * β ^ 2)))
  have hκ₀ : 0 < κ₀ := lt_min (by positivity) (by positivity)
  have heps₀ : 0 < eps₀ := lt_min (by positivity) (by positivity)
  refine ⟨κ₀, eps₀, c₁ / 4, hκ₀, heps₀, by positivity, min_le_left _ _, min_le_left _ _,
    fun {κ eps} hκ0 hκ1 heps0 heps1 xStar x t ↦ ?_⟩
  set e := x t - xStar
  set v := deriv x t
  set a := deriv (deriv x) t
  have hv1_bound :
      c₁ * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) ≤
        (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 +
          α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2 := by
    rw [v1_eq_sum_squares hγ.ne' e v a]
    exact hquad e v a
  have hv1_pos_quad : 0 ≤ (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2 := by
    have h1 := v1_eq_sum_squares (α := α) (β := β) hγ.ne' e v a
    have h2 : 0 ≤ (α * γ / 2) * ‖v + γ⁻¹ • e‖ ^ 2 + ((β * γ - α) / (2 * γ)) * ‖e‖ ^ 2 := by
      positivity
    linarith
  have hv2_low : -(α * γ / 2) * ‖v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2 := by
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 := by positivity
    linarith
  have hv3_low : -((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) ≤
      -⟪α • a + β • v, v⟫_ℝ := by
    have hcs := real_inner_le_norm (α • a + β • v) v
    have hsq : ‖α • a + β • v‖ * ‖v‖ ≤
        (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α • a + β • v‖ - ‖v‖)]
    linarith
  have hsum_ab := norm_smul_add_smul_sq_le α β a v
  have hκ_le : κ * (α * γ / 2) ≤ c₁ / 4 := by
    have hk : κ ≤ c₁ / (2 * (α * γ + 1)) := hκ1.trans (min_le_right _ _)
    have hk' : κ * (2 * (α * γ + 1)) ≤ c₁ := (le_div_iff₀ (by positivity)).mp hk
    nlinarith
  have heps_le : eps * (1 / 2 + α ^ 2 + β ^ 2) ≤ c₁ / 4 := by
    have he : eps ≤ c₁ / (4 * (1 + 2 * α ^ 2 + 2 * β ^ 2)) := heps1.trans (min_le_right _ _)
    have he' : eps * (4 * (1 + 2 * α ^ 2 + 2 * β ^ 2)) ≤ c₁ :=
      (le_div_iff₀ (by positivity)).mp he
    nlinarith
  have hterm2 := mul_le_mul_of_nonneg_left hv2_low hκ0
  have hterm3 := mul_le_mul_of_nonneg_left hv3_low heps0
  have hκ_v : (κ * (α * γ / 2)) * ‖v‖ ^ 2 ≤ (c₁ / 4) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hκ_le (sq_nonneg ‖v‖)
    have h2 : (c₁ / 4) * ‖v‖ ^ 2 ≤ (c₁ / 4) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by
      nlinarith [sq_nonneg ‖e‖, sq_nonneg ‖a‖]
    linarith
  have heps_v : eps * ((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) ≤
      (c₁ / 4) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by
    have hsub : (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        (1 / 2 + α ^ 2 + β ^ 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by
      nlinarith [sq_nonneg ‖e‖, sq_nonneg ‖v‖, sq_nonneg ‖a‖]
    have h1 := mul_le_mul_of_nonneg_left hsub heps0
    have h2 := mul_le_mul_of_nonneg_right heps_le
      (by positivity : 0 ≤ ‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)
    linarith
  have hterm2_neg : -(κ * (α * γ / 2) * ‖v‖ ^ 2) ≤
      κ * ((1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) := by
    linarith [hterm2, show -(κ * (α * γ / 2) * ‖v‖ ^ 2) = κ * (-(α * γ / 2) * ‖v‖ ^ 2) by ring]
  have hterm3_neg : -(eps * ((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2)) ≤
      eps * (-⟪α • a + β • v, v⟫_ℝ) := by
    linarith [hterm3,
      show -(eps * ((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2)) =
        eps * -((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) by ring]
  have hS_nn : 0 ≤ c₁ * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by positivity
  have hS_quarter :
      (c₁ / 4) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) =
        (1 / 4 : ℝ) * (c₁ * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)) := by ring
  rw [lyapunovEnergy_def]
  change (c₁ / 4) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) ≤
    ((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ +
        (β / 2) * ‖e‖ ^ 2) +
      κ * ((1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) +
      eps * (-⟪α • a + β • v, v⟫_ℝ)
  linarith

/-- **Quadratic upper bound on `lyapunovEnergy`**: for nonnegative parameters
$(\alpha, \beta, \gamma, \kappa, \varepsilon)$, there exists $M > 0$ such that
$\mathcal{L}(t) \le M (\|x(t) - x^*\|^2 + \|\dot{x}(t)\|^2 + \|\ddot{x}(t)\|^2)$. -/
theorem lyapunovEnergy_upper_bound {α β γ κ eps : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (heps : 0 ≤ eps) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (xStar : H) (x : ℝ → H) (t : ℝ),
        lyapunovEnergy α β γ κ eps xStar x t ≤
          M * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) := by
  let M : ℝ := 1 + α ^ 2 + β ^ 2 + α * γ / 2 + α / 2 + β / 2 +
    κ * (3 * α ^ 2 + 3 * β ^ 2 + 3 * γ ^ 2 + α / 2 + β / 2) +
    eps * (1 / 2 + α ^ 2 + β ^ 2)
  refine ⟨M, by positivity, fun xStar x t ↦ ?_⟩
  set e := x t - xStar
  set v := deriv x t
  set a := deriv (deriv x) t
  have hsum2 := norm_smul_add_smul_sq_le α β a v
  have hsum3 :
      ‖α • a + β • v + γ • e‖ ^ 2 ≤
        3 * α ^ 2 * ‖a‖ ^ 2 + 3 * β ^ 2 * ‖v‖ ^ 2 + 3 * γ ^ 2 * ‖e‖ ^ 2 := by
    have htri1 : ‖α • a + β • v + γ • e‖ ≤ ‖α • a + β • v‖ + ‖γ • e‖ := norm_add_le _ _
    have hsq1 : ‖α • a + β • v + γ • e‖ ^ 2 ≤ (‖α • a + β • v‖ + ‖γ • e‖) ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri1
    have hsq2 : (‖α • a + β • v‖ + ‖γ • e‖) ^ 2 ≤
        (3 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + 3 * ‖γ • e‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α • a + β • v‖ - 2 * ‖γ • e‖)]
    have he' : ‖γ • e‖ ^ 2 = γ ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  have hve : ⟪v, e⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
    have hcs := real_inner_le_norm v e
    nlinarith [sq_nonneg (‖v‖ - ‖e‖)]
  have hv3 : -⟪α • a + β • v, v⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hneg : -⟪α • a + β • v, v⟫_ℝ ≤ ‖α • a + β • v‖ * ‖v‖ := by
      rw [← inner_neg_left, ← norm_neg (α • a + β • v)]
      exact real_inner_le_norm (-(α • a + β • v)) v
    nlinarith [sq_nonneg (‖α • a + β • v‖ - ‖v‖)]
  have hv1_bound :
      (1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ +
          (β / 2) * ‖e‖ ^ 2 ≤
        (1 + α ^ 2 + β ^ 2 + α * γ / 2 + α / 2 + β / 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) := by
    have hαve : α * ⟪v, e⟫_ℝ ≤ (α / 2) * ‖v‖ ^ 2 + (α / 2) * ‖e‖ ^ 2 := by nlinarith
    have hnn1 : 0 ≤ (1 + α ^ 2 + β ^ 2 + α * γ / 2) * ‖e‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 + α ^ 2 + β / 2) * ‖v‖ ^ 2 := by positivity
    have hnn3 : 0 ≤ (1 + β ^ 2 + α * γ / 2 + α / 2 + β / 2) * ‖a‖ ^ 2 := by positivity
    linarith
  have hk_bound :
      κ * ((1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) ≤
        κ * ((3 * α ^ 2 + 3 * β ^ 2 + 3 * γ ^ 2 + α / 2 + β / 2) *
          (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hκ
    nlinarith [sq_nonneg ‖e‖, sq_nonneg ‖v‖, sq_nonneg ‖a‖]
  have heps_bound :
      eps * (-⟪α • a + β • v, v⟫_ℝ) ≤
        eps * ((1 / 2 + α ^ 2 + β ^ 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ heps
    nlinarith [sq_nonneg ‖e‖, sq_nonneg ‖v‖, sq_nonneg ‖a‖]
  rw [lyapunovEnergy_def]
  change ((1 / 2 : ℝ) * ‖α • a + β • v‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ +
        (β / 2) * ‖e‖ ^ 2) +
      κ * ((1 / 2 : ℝ) * ‖α • a + β • v + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) +
      eps * (-⟪α • a + β • v, v⟫_ℝ) ≤
    M * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)
  have hM_expand :
      M * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) =
        (1 + α ^ 2 + β ^ 2 + α * γ / 2 + α / 2 + β / 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) +
          κ * ((3 * α ^ 2 + 3 * β ^ 2 + 3 * γ ^ 2 + α / 2 + β / 2) *
            (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)) +
          eps * ((1 / 2 + α ^ 2 + β ^ 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2)) := by
    dsimp only [M]
    ring
  linarith

/-- Exact derivative formula for `lyapunovEnergy` along any $C^3$ solution of the third-order
resolvent ODE. -/
theorem hasDerivAt_lyapunovEnergy_of_ode {T : H → H} {φ : H → EReal}
    {α β γ κ eps : ℝ} {τ : ℝ≥0} {lam t₀ : ℝ} {xStar : H} {x : ℝ → H}
    (hode : IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x)
    {t : ℝ} (ht : t₀ ≤ t) (hx : DifferentiableAt ℝ x t) (hdx : DifferentiableAt ℝ (deriv x) t)
    (hddx : DifferentiableAt ℝ (deriv (deriv x)) t) :
    let e := x t - xStar
    let v := deriv x t
    let a := deriv (deriv x) t
    let u := α • a + β • v
    let u2 := α • a + β • v + γ • e
    let r := forwardBackwardMap T φ τ lam (x t) - xStar
    HasDerivAt (lyapunovEnergy α β γ κ eps xStar x)
      ((-(β * γ - α) * ‖v‖ ^ 2 + ⟪u, r⟫_ℝ) +
        κ * (-γ * ‖e‖ ^ 2 + α * ‖v‖ ^ 2 + ⟪u2, r⟫_ℝ) +
        eps * (-α * ‖a‖ ^ 2 + γ * ‖v‖ ^ 2 + ⟪e, v⟫_ℝ - β * ⟪v, a⟫_ℝ - ⟪r, v⟫_ℝ)) t := by
  intro e v a u u2 r
  set j := deriv (deriv (deriv x)) t
  have he_d : HasDerivAt (fun s ↦ x s - xStar) v t := hx.hasDerivAt.sub_const xStar
  have hv_d : HasDerivAt (deriv x) a t := hdx.hasDerivAt
  have ha_d : HasDerivAt (deriv (deriv x)) j t := hddx.hasDerivAt
  have hu_d : HasDerivAt (fun s ↦ α • deriv (deriv x) s + β • deriv x s) (α • j + β • a) t :=
    (ha_d.const_smul α).add (hv_d.const_smul β)
  have hu2_d :
      HasDerivAt (fun s ↦ α • deriv (deriv x) s + β • deriv x s + γ • (x s - xStar))
        (α • j + β • a + γ • v) t :=
    hu_d.add (he_d.const_smul γ)
  have hv1_d :
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * ‖α • deriv (deriv x) s + β • deriv x s‖ ^ 2 +
          (α * γ / 2) * ‖deriv x s‖ ^ 2 + α * ⟪deriv x s, x s - xStar⟫_ℝ +
          (β / 2) * ‖x s - xStar‖ ^ 2)
        ((1 / 2 : ℝ) * (2 * ⟪u, α • j + β • a⟫_ℝ) +
          (α * γ / 2) * (2 * ⟪v, a⟫_ℝ) +
          α * (⟪v, v⟫_ℝ + ⟪a, e⟫_ℝ) +
          (β / 2) * (2 * ⟪e, v⟫_ℝ)) t :=
    ((((hasDerivAt_norm_sq hu_d).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_norm_sq hv_d).const_mul (α * γ / 2))).add
      ((HasDerivAt.inner ℝ hv_d he_d).const_mul α)).add
      ((hasDerivAt_norm_sq he_d).const_mul (β / 2))
  have hv2_d :
      HasDerivAt
        (fun s ↦ (1 / 2 : ℝ) * ‖α • deriv (deriv x) s + β • deriv x s + γ • (x s - xStar)‖ ^ 2 +
          α * ⟪deriv x s, x s - xStar⟫_ℝ + (β / 2) * ‖x s - xStar‖ ^ 2)
        ((1 / 2 : ℝ) * (2 * ⟪u2, α • j + β • a + γ • v⟫_ℝ) +
          α * (⟪v, v⟫_ℝ + ⟪a, e⟫_ℝ) +
          (β / 2) * (2 * ⟪e, v⟫_ℝ)) t :=
    (((hasDerivAt_norm_sq hu2_d).const_mul (1 / 2 : ℝ)).add
      ((HasDerivAt.inner ℝ hv_d he_d).const_mul α)).add
      ((hasDerivAt_norm_sq he_d).const_mul (β / 2))
  have hv3_d :
      HasDerivAt (fun s ↦ -⟪α • deriv (deriv x) s + β • deriv x s, deriv x s⟫_ℝ)
        (-(⟪u, a⟫_ℝ + ⟪α • j + β • a, v⟫_ℝ)) t :=
    (HasDerivAt.inner ℝ hu_d hv_d).neg
  have hL_d := (hv1_d.add (hv2_d.const_mul κ)).add (hv3_d.const_mul eps)
  have hode_e : α • j + β • a + γ • v + e = r := by
    calc α • j + β • a + γ • v + e
        = (α • j + β • a + γ • v + x t) - xStar := by simp only [e]; abel
      _ = r := by rw [(hode t ht).2.2.2]
  have hode_u : α • j + β • a = r - e - γ • v := by
    rw [← hode_e]
    abel
  have hode_u2 : α • j + β • a + γ • v = r - e := by
    rw [← hode_e]
    abel
  have hv1_val :
      (1 / 2 : ℝ) * (2 * ⟪u, α • j + β • a⟫_ℝ) +
        (α * γ / 2) * (2 * ⟪v, a⟫_ℝ) +
        α * (⟪v, v⟫_ℝ + ⟪a, e⟫_ℝ) +
        (β / 2) * (2 * ⟪e, v⟫_ℝ) =
        -(β * γ - α) * ‖v‖ ^ 2 + ⟪u, r⟫_ℝ := by
    rw [hode_u]
    simp only [u, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm a v, real_inner_comm e v]
    ring
  have hv2_val :
      (1 / 2 : ℝ) * (2 * ⟪u2, α • j + β • a + γ • v⟫_ℝ) +
        α * (⟪v, v⟫_ℝ + ⟪a, e⟫_ℝ) +
        (β / 2) * (2 * ⟪e, v⟫_ℝ) =
        -γ * ‖e‖ ^ 2 + α * ‖v‖ ^ 2 + ⟪u2, r⟫_ℝ := by
    rw [hode_u2]
    simp only [u2, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm e v]
    ring
  have hv3_val :
      -(⟪u, a⟫_ℝ + ⟪α • j + β • a, v⟫_ℝ) =
        -α * ‖a‖ ^ 2 + γ * ‖v‖ ^ 2 + ⟪e, v⟫_ℝ - β * ⟪v, a⟫_ℝ - ⟪r, v⟫_ℝ := by
    rw [hode_u]
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  rw [hv1_val, hv2_val, hv3_val] at hL_d
  exact hL_d

/-- **Differential Grönwall decay**: if $\mathcal{L}'(t) \le -2\eta \mathcal{L}(t)$ for all
$t \ge t_0$, then $\mathcal{L}(t) \le \mathcal{L}(t_0) e^{-2\eta (t - t_0)}$ for all $t \ge t_0$.
-/
theorem lyapunovEnergy_le_mul_exp {L : ℝ → ℝ} {η t₀ : ℝ}
    (hL_diff : ∀ t : ℝ, t₀ ≤ t → HasDerivAt L (deriv L t) t)
    (hL_ineq : ∀ t : ℝ, t₀ ≤ t → deriv L t ≤ -2 * η * L t)
    {t : ℝ} (ht : t₀ ≤ t) :
    L t ≤ L t₀ * Real.exp (-2 * η * (t - t₀)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * η * (s - t₀)) * L s
  have hg_deriv :
      ∀ s ∈ Ici t₀, HasDerivAt g (Real.exp (2 * η * (s - t₀)) * (2 * η * L s + deriv L s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * η * (r - t₀)))
        (Real.exp (2 * η * (s - t₀)) * (2 * η)) s := by
      have hlin : HasDerivAt (fun r ↦ 2 * η * (r - t₀)) (2 * η) s := by
        simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul (2 * η)
      simpa using hlin.exp
    convert hexp.mul (hL_diff s hs) using 1
    ring
  have hg_antitone : AntitoneOn g (Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Ici t₀ := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hL_ineq s hs'])
  have hgt : g t ≤ g t₀ := hg_antitone Set.self_mem_Ici ht ht
  dsimp [g] at hgt
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hgt
  calc L t = Real.exp (-2 * η * (t - t₀)) * (Real.exp (2 * η * (t - t₀)) * L t) := by
        rw [← mul_assoc, ← Real.exp_add]
        have hzero : -2 * η * (t - t₀) + 2 * η * (t - t₀) = 0 := by ring
        rw [hzero, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * η * (t - t₀)) * L t₀ :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_nonneg _)
    _ = L t₀ * Real.exp (-2 * η * (t - t₀)) := mul_comm _ _

/-- Grönwall-to-`HasThirdOrderExpDecay` wrapper from quadratic lower, upper, and dissipation bounds
on `lyapunovEnergy`. -/
theorem hasThirdOrderExpDecay_of_lyapunov_bounds {α β γ κ eps m M cDiss t₀ : ℝ}
    {xStar : H} {x : ℝ → H} (hm : 0 < m) (hM : 0 < M) (hcDiss : 0 < cDiss)
    (hlow : ∀ t : ℝ, t₀ ≤ t →
      m * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) ≤
        lyapunovEnergy α β γ κ eps xStar x t)
    (hupp : ∀ t : ℝ, t₀ ≤ t →
      lyapunovEnergy α β γ κ eps xStar x t ≤
        M * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2))
    (hdiss : ∀ t : ℝ, t₀ ≤ t →
      HasDerivAt (lyapunovEnergy α β γ κ eps xStar x)
        (deriv (lyapunovEnergy α β γ κ eps xStar x) t) t ∧
      deriv (lyapunovEnergy α β γ κ eps xStar x) t ≤
        -cDiss * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2)) :
    HasThirdOrderExpDecay xStar (Real.sqrt (M / m)) (cDiss / (2 * M)) t₀ x := by
  let η : ℝ := cDiss / (2 * M)
  have hgronwall : ∀ {t : ℝ}, t₀ ≤ t →
      lyapunovEnergy α β γ κ eps xStar x t ≤
        lyapunovEnergy α β γ κ eps xStar x t₀ * Real.exp (-2 * η * (t - t₀)) :=
    fun ht ↦ lyapunovEnergy_le_mul_exp (L := lyapunovEnergy α β γ κ eps xStar x) (η := η) (t₀ := t₀)
      (fun t ht ↦ (hdiss t ht).1)
      (fun t ht ↦ by
        have hdiv : lyapunovEnergy α β γ κ eps xStar x t / M ≤
            ‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2 := by
          rw [div_le_iff₀' hM]
          exact hupp t ht
        calc deriv (lyapunovEnergy α β γ κ eps xStar x) t
            ≤ -cDiss * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) :=
              (hdiss t ht).2
          _ ≤ -cDiss * (lyapunovEnergy α β γ κ eps xStar x t / M) := by nlinarith
          _ = -2 * η * lyapunovEnergy α β γ κ eps xStar x t := by
              dsimp only [η]
              field_simp [hM.ne']) ht
  intro t ht
  have hlow_t : m * ‖x t - xStar‖ ^ 2 ≤ lyapunovEnergy α β γ κ eps xStar x t := by
    have h1 := hlow t ht
    nlinarith [sq_nonneg ‖deriv x t‖, sq_nonneg ‖deriv (deriv x) t‖]
  have hupp_0 := hupp t₀ le_rfl
  have hg_t := hgronwall ht
  have hsq_bound :
      ‖x t - xStar‖ ^ 2 ≤
        (M / m) * (‖x t₀ - xStar‖ ^ 2 + ‖deriv x t₀‖ ^ 2 + ‖deriv (deriv x) t₀‖ ^ 2) *
          Real.exp (-2 * η * (t - t₀)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [Real.exp_nonneg (-2 * η * (t - t₀))]
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity)] at hsqrt
  have hexp_sqrt : Real.sqrt (Real.exp (-2 * η * (t - t₀))) = Real.exp (-η * (t - t₀)) := by
    rw [← Real.exp_half]
    congr 1
    ring
  rwa [hexp_sqrt] at hsqrt

end QuadraticLyapunovEnergy

end Papers.arxiv_2406_19345
