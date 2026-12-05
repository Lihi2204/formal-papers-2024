module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2406_19345.LyapunovEnergy

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Exponential Stability of the Third-Order Resolvent Dynamical System

Formalization of the repaired global exponential stability theorems and intended-domain non-vacuity
witnesses for `main.tex` (`arXiv:2406.19345v1`, Section 3.3,
lines 467–518):

1. **Uniform Routh–Hurwitz exponential stability**:
   `thirdOrderODE_global_exponential_stability` and `thirdOrderODE_global_exponential_stability_set`
   prove that for any fixed Routh–Hurwitz triple $\alpha, \beta, \gamma > 0$ with
   $\beta\gamma > \alpha$, there exist uniform positive constants $q_{\max}, \rho, \eta > 0$
   guaranteeing unique equilibrium existence and full third-order exponential decay whenever
   $\tau = \lambda > 0$ satisfies $\sqrt{1 - 2\lambda\mu + \lambda^2 L^2} \le q_{\max}$.
2. **Arbitrary-condition-number large-damping exponential stability**:
   `dampingThreshold`, `thirdOrderODE_global_exponential_stability_of_damping`, and
   `thirdOrderODE_global_exponential_stability_set_of_damping` establish global third-order
   exponential decay for **every** $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz ($L > 0$)
   operator $T$ (with no condition-number cap) and **every** contraction step
   $0 < \lambda < 2\mu / L^2$ once the first-order damping satisfies
   $\gamma \ge \mathrm{dampingThreshold}\;\alpha\;\beta\;\sqrt{1 - 2\lambda\mu + \lambda^2 L^2}$.
3. **Intended-domain non-vacuity witnesses**:
   `real_exponential_decay_witness` (constrained 1D MVI on $[0, \infty)$ with explicit trajectory
   $x(t) = \frac{1}{2} + e^{-t}$) and `anisotropic_damping_stability_witness` (2D nonnegative
   orthant in `EuclideanSpace ℝ (Fin 2)` with anisotropic operator $T(x_0, x_1) = (x_0, 2x_1)$
   having $\mu = 1 < 2 = L$ and $0 < q < 1$).

## Main declarations

- `Papers.arxiv_2406_19345.thirdOrderODE_global_exponential_stability`,
  `Papers.arxiv_2406_19345.thirdOrderODE_global_exponential_stability_set`
- `Papers.arxiv_2406_19345.dampingThreshold`,
  `Papers.arxiv_2406_19345.dampingThreshold_def`,
  `Papers.arxiv_2406_19345.thirdOrderODE_global_exponential_stability_of_damping`,
  `Papers.arxiv_2406_19345.thirdOrderODE_global_exponential_stability_set_of_damping`
- `Papers.arxiv_2406_19345.real_exponential_decay_witness`,
  `Papers.arxiv_2406_19345.anisotropic_damping_stability_witness`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 3.3,
lines 467–518).

## Formalization Notes

- **Global exponential stability proof and parameter conditions (`main.tex`, Section 3.3,
  lines 467–518)**: Differentiating $\|x^* - x(t)\|^2$ twice and three times produces additional
  $-\beta \|\dot{x}\|^2$ and $-3\alpha \langle \dot{x}, \ddot{x} \rangle$ terms not accounted for
  on line 494, and strong monotonicity yields $\mu \|x^* - x\|^2$ rather than $L \|x^* - x\|^2$;
  without the Routh–Hurwitz condition $\beta\gamma > \alpha$, the boundary trajectory
  $x(t) = \cos t$ in `LyapunovEnergy.lean` fails to converge. The repaired theorems here prove
  full third-order global exponential stability under either a uniform Routh–Hurwitz contraction
  bound or sufficient first-order damping for arbitrary condition number $L / \mu$.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

/-! ### 1. Uniform Routh–Hurwitz Exponential Stability -/

section ExponentialStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Uniform Routh–Hurwitz global exponential stability of the third-order resolvent ODE**:
for any fixed $\alpha, \beta, \gamma > 0$ satisfying the Routh–Hurwitz inequality
$\beta\gamma > \alpha$, there exist uniform positive constants $q_{\max}, \rho, \eta > 0$
(depending only on $\alpha, \beta, \gamma$) such that for every complete real inner product space,
every proper lower semicontinuous $\varphi$ with convex real epigraph, every $\mu$-strongly
monotone ($\mu > 0$) and $L$-Lipschitz ($L > 0$) operator $T$, and every step $\tau = \lambda > 0$
with contraction factor $\sqrt{1 - 2\lambda\mu + \lambda^2 L^2} \le q_{\max}$, there exists a
unique MVI solution $x^*$ and every $C^3$ trajectory solving the third-order resolvent ODE on
$[t_0, \infty)$ satisfies `HasThirdOrderExpDecay xStar ρ η t₀ x`, converges to $x^*$, and
converges to `mviSolutionSet T φ`. -/
theorem thirdOrderODE_global_exponential_stability [CompleteSpace H]
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hRH : α < β * γ) :
    ∃ qMax ρ η : ℝ, 0 < qMax ∧ 0 < ρ ∧ 0 < η ∧
      ∀ {T : H → H} {φ : H → EReal} {μ : ℝ} {L : ℝ≥0} {τ : ℝ≥0} {lam : ℝ},
        TauCeti.IsProper φ →
        Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} →
        LowerSemicontinuous φ →
        IsStronglyMonotoneOperator μ T → 0 < μ →
        LipschitzWith L T → 0 < L →
        0 < τ → (τ : ℝ) = lam →
        Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) ≤ qMax →
        ∃! xStar : H,
          IsMVISolution T φ xStar ∧
          ∀ {t₀ : ℝ} {x : ℝ → H},
            IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x →
            HasThirdOrderExpDecay xStar ρ η t₀ x ∧
            Tendsto x atTop (𝓝 xStar) ∧
            ConvergesToSolutionSet T φ x := by
  obtain ⟨κ₀, eps₀, m, hκ₀, heps₀, hm, hκ_RH, heps₀_RH, hlow⟩ :=
    lyapunovEnergy_lower_bound (H := H) hα hγ hRH
  have hδ : 0 < β * γ - α := sub_pos.mpr hRH
  let κ : ℝ := κ₀
  let eps : ℝ := min eps₀ (min (κ * γ / 4) ((β * γ - α) / (8 * (1 + β ^ 2 / (2 * α)))))
  have hκ : 0 < κ := hκ₀
  have heps : 0 < eps := lt_min heps₀ (lt_min (by positivity) (by positivity))
  have heps_le_eps₀ : eps ≤ eps₀ := min_le_left _ _
  have heps_RH : eps ≤ (β * γ - α) / (4 * γ) := heps_le_eps₀.trans heps₀_RH
  obtain ⟨M, hM, hupp⟩ := lyapunovEnergy_upper_bound (H := H) hα.le hβ.le hγ.le hκ.le heps.le
  let Cpert : ℝ := (1 + κ) * (α + β) + κ * γ + eps
  let cBase : ℝ := min (κ * γ / 4) (min ((β * γ - α) / 8) (eps * α / 4))
  let qMax : ℝ := min (1 / 2 : ℝ) (cBase / (4 * Cpert))
  have hcBase : 0 < cBase := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hCpert : 0 < Cpert := by positivity
  have hqMax : 0 < qMax := lt_min (by norm_num) (by positivity)
  refine ⟨qMax, Real.sqrt (M / m), (cBase / 2) / (2 * M), hqMax,
    Real.sqrt_pos.mpr (div_pos hM hm), by positivity, ?_⟩
  intro T φ μ L τ lam hφ hconv hlsc hμ hμ_pos hL hL_pos hτ hlam hq_le
  have hlam_pos : 0 < lam := hlam ▸ NNReal.coe_pos.mpr hτ
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hq_lt1 : Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) < 1 :=
    lt_of_le_of_lt (hq_le.trans (min_le_left _ _)) (by norm_num)
  have hrad_lt1 : 1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) :=
      Real.one_le_sqrt.mpr hge
    linarith
  have hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hL_real)]
    nlinarith only [hlam_pos, hrad_lt1]
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_isMVISolution_of_step hφ hconv hlsc hτ hμ hL hL_pos hlam hlam_lt
  have hfix : forwardBackwardMap T φ τ lam xStar = xStar := by
    rw [eq_comm, eq_forwardBackwardMap_iff_isMVISolution hφ hconv hlsc hτ, ← hlam,
      div_self (NNReal.coe_pos.mpr hτ).ne', one_smul]
    exact hxStar
  refine ⟨xStar, ⟨hxStar, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  intro t₀ x hode
  have hdiss : ∀ t : ℝ, t₀ ≤ t →
      HasDerivAt (lyapunovEnergy α β γ κ eps xStar x)
        (deriv (lyapunovEnergy α β γ κ eps xStar x) t) t ∧
      deriv (lyapunovEnergy α β γ κ eps xStar x) t ≤
        -(cBase / 2) * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) := by
    intro t ht
    obtain ⟨hx0, hdx0, hddx0, -⟩ := hode t ht
    have hL_d := hasDerivAt_lyapunovEnergy_of_ode (κ := κ) (eps := eps) (xStar := xStar)
      hode ht (hx0 (Or.inl hα.ne')) (hdx0 (Or.inl hα.ne')) (hddx0 hα.ne')
    refine ⟨by rwa [hL_d.deriv], ?_⟩
    rw [hL_d.deriv]
    set e := x t - xStar
    set v := deriv x t
    set a := deriv (deriv x) t
    set u := α • a + β • v
    set u2 := α • a + β • v + γ • e
    set r := forwardBackwardMap T φ τ lam (x t) - xStar
    have hr_bound : ‖r‖ ≤ qMax * ‖e‖ := by
      have hfb := norm_forwardBackwardMap_sub_le hφ hconv hlsc hτ hμ hL hlam_pos.le (x t) xStar
      rw [hfix] at hfb
      exact hfb.trans (mul_le_mul_of_nonneg_right hq_le (norm_nonneg _))
    have he_eps : eps ≤ κ * γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hve_bound : eps * ⟪e, v⟫_ℝ ≤ (κ * γ / 4) * ‖e‖ ^ 2 + eps * ‖v‖ ^ 2 := by
      have hcs := real_inner_le_norm e v
      have hsq : ⟪e, v⟫_ℝ ≤ ‖e‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
        nlinarith only [hcs, sq_nonneg (‖e‖ - (1 / 2 : ℝ) * ‖v‖)]
      have hm := mul_le_mul_of_nonneg_left hsq heps.le
      have he1 := mul_le_mul_of_nonneg_right he_eps (sq_nonneg ‖e‖)
      have hv1 : (eps / 4) * ‖v‖ ^ 2 ≤ eps * ‖v‖ ^ 2 := by nlinarith only [heps, sq_nonneg ‖v‖]
      linarith only [hm, he1, hv1,
        show eps * (‖e‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2) = eps * ‖e‖ ^ 2 + (eps / 4) * ‖v‖ ^ 2 by ring]
    have hva_bound :
        -eps * β * ⟪v, a⟫_ℝ ≤ (eps * α / 2) * ‖a‖ ^ 2 + (eps * β ^ 2 / (2 * α)) * ‖v‖ ^ 2 := by
      have hneg : -⟪v, a⟫_ℝ ≤ ‖v‖ * ‖a‖ := by
        rw [← inner_neg_left, ← norm_neg v]
        exact real_inner_le_norm (-v) a
      have hsq : β * (-⟪v, a⟫_ℝ) ≤ (α / 2) * ‖a‖ ^ 2 + (β ^ 2 / (2 * α)) * ‖v‖ ^ 2 := by
        have hid :
            (α / 2) * ‖a‖ ^ 2 + (β ^ 2 / (2 * α)) * ‖v‖ ^ 2 - β * (‖v‖ * ‖a‖) =
              (1 / (2 * α)) * (α * ‖a‖ - β * ‖v‖) ^ 2 := by
          field_simp [hα.ne']
          ring
        have hnn : 0 ≤ (1 / (2 * α)) * (α * ‖a‖ - β * ‖v‖) ^ 2 := by positivity
        have hβneg := mul_le_mul_of_nonneg_left hneg hβ.le
        linarith only [hid, hnn, hβneg]
      have hmul := mul_le_mul_of_nonneg_left hsq heps.le
      have h1 : -eps * β * ⟪v, a⟫_ℝ = eps * (β * -⟪v, a⟫_ℝ) := by ring
      have h2 : eps * ((α / 2) * ‖a‖ ^ 2 + (β ^ 2 / (2 * α)) * ‖v‖ ^ 2) =
          (eps * α / 2) * ‖a‖ ^ 2 + (eps * β ^ 2 / (2 * α)) * ‖v‖ ^ 2 := by ring
      linarith only [hmul, h1, h2]
    have hu_norm : ‖u‖ ≤ α * ‖a‖ + β * ‖v‖ := by
      calc ‖α • a + β • v‖ ≤ ‖α • a‖ + ‖β • v‖ := norm_add_le _ _
        _ = α * ‖a‖ + β * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hα, abs_of_pos hβ]
    have hu2_norm : ‖u2‖ ≤ α * ‖a‖ + β * ‖v‖ + γ * ‖e‖ := by
      calc ‖u + γ • e‖ ≤ ‖u‖ + ‖γ • e‖ := norm_add_le _ _
        _ ≤ α * ‖a‖ + β * ‖v‖ + γ * ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
          linarith
    have hpert :
        ⟪u, r⟫_ℝ + κ * ⟪u2, r⟫_ℝ - eps * ⟪r, v⟫_ℝ ≤
          Cpert * qMax * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) := by
      have h1 : ⟪u, r⟫_ℝ ≤ (α * ‖a‖ + β * ‖v‖) * (qMax * ‖e‖) :=
        (real_inner_le_norm u r).trans
          (mul_le_mul hu_norm hr_bound (norm_nonneg _) (by positivity))
      have h2 : κ * ⟪u2, r⟫_ℝ ≤ κ * ((α * ‖a‖ + β * ‖v‖ + γ * ‖e‖) * (qMax * ‖e‖)) :=
        mul_le_mul_of_nonneg_left
          ((real_inner_le_norm u2 r).trans
            (mul_le_mul hu2_norm hr_bound (norm_nonneg _) (by positivity))) hκ.le
      have h3 : -eps * ⟪r, v⟫_ℝ ≤ eps * ((qMax * ‖e‖) * ‖v‖) := by
        have hcs : -⟪r, v⟫_ℝ ≤ ‖r‖ * ‖v‖ := by
          rw [← inner_neg_left, ← norm_neg r]
          exact real_inner_le_norm (-r) v
        have hm := mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_right hr_bound (norm_nonneg _))) heps.le
        have h3eq : -eps * ⟪r, v⟫_ℝ = eps * (-⟪r, v⟫_ℝ) := by ring
        linarith
      have hae : ‖a‖ * ‖e‖ ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖a‖ - ‖e‖)]
      have hve' : ‖v‖ * ‖e‖ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖v‖ - ‖e‖)]
      have hcomb_inner :
          (1 + κ) * α * (‖a‖ * ‖e‖) + ((1 + κ) * β + eps) * (‖v‖ * ‖e‖) + κ * γ * ‖e‖ ^ 2 ≤
            Cpert * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) := by
        have ha1 := mul_le_mul_of_nonneg_left hae (by positivity : 0 ≤ (1 + κ) * α)
        have hv1 := mul_le_mul_of_nonneg_left hve' (by positivity : 0 ≤ (1 + κ) * β + eps)
        have he_coeff :
            ((1 + κ) * α / 2 + ((1 + κ) * β + eps) / 2 + κ * γ) * ‖e‖ ^ 2 ≤
              (2 * Cpert) * ‖e‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖e‖)
          dsimp only [Cpert]
          nlinarith only [hα, hβ, hγ, hκ, heps]
        have hv_coeff :
            (((1 + κ) * β + eps) / 2) * ‖v‖ ^ 2 ≤ (Cpert / 2) * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖v‖)
          dsimp only [Cpert]
          nlinarith only [hα, hβ, hγ, hκ, heps]
        have ha_coeff :
            (((1 + κ) * α) / 2) * ‖a‖ ^ 2 ≤ (Cpert / 2) * ‖a‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖a‖)
          dsimp only [Cpert]
          nlinarith only [hα, hβ, hγ, hκ, heps]
        have hsum_eq :
            (1 + κ) * α * ((1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2) +
                ((1 + κ) * β + eps) * ((1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖e‖ ^ 2) +
                κ * γ * ‖e‖ ^ 2 =
              ((1 + κ) * α / 2 + ((1 + κ) * β + eps) / 2 + κ * γ) * ‖e‖ ^ 2 +
                (((1 + κ) * β + eps) / 2) * ‖v‖ ^ 2 + (((1 + κ) * α) / 2) * ‖a‖ ^ 2 := by ring
        have hrhs_eq :
            Cpert * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) =
              (2 * Cpert) * ‖e‖ ^ 2 + (Cpert / 2) * ‖v‖ ^ 2 + (Cpert / 2) * ‖a‖ ^ 2 := by ring
        linarith
      have hcomb_q := mul_le_mul_of_nonneg_left hcomb_inner hqMax.le
      have hlhs_q :
          (α * ‖a‖ + β * ‖v‖) * (qMax * ‖e‖) +
              κ * ((α * ‖a‖ + β * ‖v‖ + γ * ‖e‖) * (qMax * ‖e‖)) +
              eps * ((qMax * ‖e‖) * ‖v‖) =
            qMax * ((1 + κ) * α * (‖a‖ * ‖e‖) + ((1 + κ) * β + eps) * (‖v‖ * ‖e‖) +
              κ * γ * ‖e‖ ^ 2) := by ring
      have hrhs_q :
          qMax * (Cpert * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2)) =
            Cpert * qMax * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) := by ring
      linarith
    have hCq : Cpert * qMax ≤ cBase / 4 := by
      have h1 : qMax ≤ cBase / (4 * Cpert) := min_le_right _ _
      have h2 : qMax * (4 * Cpert) ≤ cBase := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hc1 : cBase ≤ κ * γ / 4 := min_le_left _ _
    have hc2 : cBase ≤ (β * γ - α) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : cBase ≤ eps * α / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hκ_RH' : κ * α ≤ (β * γ - α) / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * α)).mp hκ_RH
      linarith only [h, show κ * (2 * α) = 2 * (κ * α) by ring]
    have heps_RH' : eps * γ ≤ (β * γ - α) / 4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4 * γ)).mp heps_RH
      linarith only [h, show eps * (4 * γ) = 4 * (eps * γ) by ring]
    have heps_v : eps + eps * β ^ 2 / (2 * α) ≤ (β * γ - α) / 8 := by
      have h2 : eps ≤ (β * γ - α) / (8 * (1 + β ^ 2 / (2 * α))) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h3 : eps * (8 * (1 + β ^ 2 / (2 * α))) ≤ β * γ - α :=
        (le_div_iff₀ (by positivity)).mp h2
      have h4 : eps * (8 * (1 + β ^ 2 / (2 * α))) = 8 * (eps + eps * β ^ 2 / (2 * α)) := by ring
      linarith only [h3, h4]
    have hpert_c :
        ⟪u, r⟫_ℝ + κ * ⟪u2, r⟫_ℝ - eps * ⟪r, v⟫_ℝ ≤
          (cBase / 4) * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) :=
      hpert.trans (mul_le_mul_of_nonneg_right hCq (by positivity))
    have hce_bound : (-κ * γ + κ * γ / 4 + cBase / 2) * ‖e‖ ^ 2 ≤ -(cBase / 2) * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hc1, hcBase, show -κ * γ = -(κ * γ) by ring]) (sq_nonneg ‖e‖)
    have hcv_bound :
        (-(β * γ - α) + κ * α + eps * γ + eps + eps * β ^ 2 / (2 * α) + cBase / 8) * ‖v‖ ^ 2 ≤
          -(cBase / 2) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hc2, hcBase, hκ_RH', heps_RH', heps_v]) (sq_nonneg ‖v‖)
    have hca_bound : (-eps * α + eps * α / 2 + cBase / 8) * ‖a‖ ^ 2 ≤ -(cBase / 2) * ‖a‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by linarith only [hc3, hcBase, show -eps * α = -(eps * α) by ring]) (sq_nonneg ‖a‖)
    have hsplit_main :
        (-(β * γ - α) * ‖v‖ ^ 2 + ⟪u, r⟫_ℝ) +
            κ * (-γ * ‖e‖ ^ 2 + α * ‖v‖ ^ 2 + ⟪u2, r⟫_ℝ) +
            eps * (-α * ‖a‖ ^ 2 + γ * ‖v‖ ^ 2 + ⟪e, v⟫_ℝ - β * ⟪v, a⟫_ℝ - ⟪r, v⟫_ℝ) =
          (-κ * γ) * ‖e‖ ^ 2 + (-(β * γ - α) + κ * α + eps * γ) * ‖v‖ ^ 2 + (-eps * α) * ‖a‖ ^ 2 +
            eps * ⟪e, v⟫_ℝ + (-eps * β * ⟪v, a⟫_ℝ) +
            (⟪u, r⟫_ℝ + κ * ⟪u2, r⟫_ℝ - eps * ⟪r, v⟫_ℝ) := by ring
    have hsum_rhs :
        (-κ * γ + κ * γ / 4 + cBase / 2) * ‖e‖ ^ 2 +
            (-(β * γ - α) + κ * α + eps * γ + eps + eps * β ^ 2 / (2 * α) + cBase / 8) * ‖v‖ ^ 2 +
            (-eps * α + eps * α / 2 + cBase / 8) * ‖a‖ ^ 2 =
          (-κ * γ) * ‖e‖ ^ 2 + (-(β * γ - α) + κ * α + eps * γ) * ‖v‖ ^ 2 + (-eps * α) * ‖a‖ ^ 2 +
            ((κ * γ / 4) * ‖e‖ ^ 2 + eps * ‖v‖ ^ 2) +
            ((eps * α / 2) * ‖a‖ ^ 2 + (eps * β ^ 2 / (2 * α)) * ‖v‖ ^ 2) +
            (cBase / 4) * (2 * ‖e‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖a‖ ^ 2) := by ring
    have hgoal_rhs :
        -(cBase / 2) * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) =
          -(cBase / 2) * ‖e‖ ^ 2 + -(cBase / 2) * ‖v‖ ^ 2 + -(cBase / 2) * ‖a‖ ^ 2 := by ring
    linarith only [hsplit_main, hve_bound, hva_bound, hpert_c, hsum_rhs, hce_bound, hcv_bound,
      hca_bound, hgoal_rhs]
  have hdecay := hasThirdOrderExpDecay_of_lyapunov_bounds hm hM (by positivity : 0 < cBase / 2)
    (fun t _ ↦ hlow hκ.le le_rfl heps.le heps_le_eps₀ xStar x t)
    (fun t _ ↦ hupp xStar x t) hdiss
  exact ⟨hdecay, hdecay.tendsto_atTop (by positivity),
    hdecay.convergesToSolutionSet hxStar (by positivity)⟩

/-- Specialization of `thirdOrderODE_global_exponential_stability` to the characteristic indicator
$\varphi = I_K$ of any nonempty closed convex subset $K \subseteq H$. -/
theorem thirdOrderODE_global_exponential_stability_set [CompleteSpace H]
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hRH : α < β * γ) :
    ∃ qMax ρ η : ℝ, 0 < qMax ∧ 0 < ρ ∧ 0 < η ∧
      ∀ {T : H → H} {K : Set H} {μ : ℝ} {L : ℝ≥0} {τ : ℝ≥0} {lam : ℝ},
        K.Nonempty → IsClosed K → Convex ℝ K →
        IsStronglyMonotoneOperator μ T → 0 < μ →
        LipschitzWith L T → 0 < L →
        0 < τ → (τ : ℝ) = lam →
        Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2) ≤ qMax →
        ∃! xStar : H,
          GameTheory.IsVariationalInequalitySol K T xStar ∧
          ∀ {t₀ : ℝ} {x : ℝ → H},
            IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K)
              α β γ τ lam t₀ x →
            HasThirdOrderExpDecay xStar ρ η t₀ x ∧
            Tendsto x atTop (𝓝 xStar) ∧
            ConvergesToSolutionSet T (VariationalAnalysis.charIndicator K) x := by
  obtain ⟨qMax, ρ, η, hqMax, hρ, hη, hmain⟩ :=
    thirdOrderODE_global_exponential_stability (H := H) hα hβ hγ hRH
  refine ⟨qMax, ρ, η, hqMax, hρ, hη,
    fun hK_ne hK_cl hK_conv hμ hμ_pos hL hL_pos hτ hlam hq ↦ ?_⟩
  obtain ⟨xStar, ⟨hmvi, hall⟩, huniq⟩ :=
    hmain (isProper_charIndicator_iff.mpr hK_ne)
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hK_conv)
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hK_cl)
      hμ hμ_pos hL hL_pos hτ hlam hq
  exact ⟨xStar, ⟨isMVISolution_charIndicator_iff.mp hmvi, hall⟩,
    fun y hy ↦ huniq y ⟨isMVISolution_charIndicator_iff.mpr hy.1, hy.2⟩⟩

/-! ### 2. Arbitrary-Condition-Number Stability Under Sufficient First-Order Damping -/

/-- Explicit lower threshold on the first-order damping coefficient $\gamma$ guaranteeing global
exponential stability of the third-order resolvent dynamical system for any contraction factor
$q \in [0, 1)$ and any $\alpha, \beta > 0$:
$\gamma_0(\alpha, \beta, q) = \max\big(1, \frac{8\alpha}{\beta}, \frac{2\beta^2}{\alpha},
\frac{64\alpha}{\beta(1 - q)}, \frac{72\beta}{1 - q}\big)$. -/
noncomputable def dampingThreshold (α β q : ℝ) : ℝ :=
  max 1 (max (8 * α / β) (max (2 * β ^ 2 / α)
    (max (64 * α / (β * (1 - q))) (72 * β / (1 - q)))))

/-- Definitional formula for `dampingThreshold`. -/
theorem dampingThreshold_def (α β q : ℝ) :
    dampingThreshold α β q =
      max 1 (max (8 * α / β) (max (2 * β ^ 2 / α)
        (max (64 * α / (β * (1 - q))) (72 * β / (1 - q))))) :=
  rfl

/-- **Global exponential stability for arbitrary strongly monotone Lipschitz operators under
sufficient first-order damping**: for any proper lower semicontinuous $\varphi$ with convex real
epigraph, any $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz ($L > 0$) operator $T$ (with
no restriction on the condition number $L / \mu$), any contraction step $\tau = \lambda$ satisfying
$0 < \lambda < 2\mu / L^2$, and any $\alpha, \beta > 0$ with
$\gamma \ge \mathrm{dampingThreshold}\;\alpha\;\beta\;\sqrt{1 - 2\lambda\mu + \lambda^2 L^2}$,
there exist $\rho, \eta > 0$ and a unique MVI equilibrium $x^*$ such that every $C^3$ trajectory
solving the third-order resolvent ODE on $[t_0, \infty)$ satisfies
`HasThirdOrderExpDecay xStar ρ η t₀ x`, converges to $x^*$, and converges to
`mviSolutionSet T φ`. -/
theorem thirdOrderODE_global_exponential_stability_of_damping [CompleteSpace H]
    {T : H → H} {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {μ : ℝ} {L : ℝ≥0} (hμ : IsStronglyMonotoneOperator μ T)
    (hL : LipschitzWith L T) (hL_pos : 0 < L)
    {τ : ℝ≥0} {lam : ℝ} (hτ : 0 < τ) (hlam : (τ : ℝ) = lam) (hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ_ge : dampingThreshold α β (Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2)) ≤ γ) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
      ∃! xStar : H,
        IsMVISolution T φ xStar ∧
        ∀ {t₀ : ℝ} {x : ℝ → H},
          IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x →
          HasThirdOrderExpDecay xStar ρ η t₀ x ∧
          Tendsto x atTop (𝓝 xStar) ∧
          ConvergesToSolutionSet T φ x := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · obtain ⟨_, y₀, hy₀_top⟩ := TauCeti.isProper_iff.mp hφ
    have h0_top : φ 0 ≠ ⊤ := Subsingleton.elim (0 : H) y₀ ▸ hy₀_top
    have hxStar : IsMVISolution T φ 0 := by
      refine ⟨hφ.ne_bot 0, h0_top, fun y ↦ ?_⟩
      rw [Subsingleton.elim y 0, sub_self, inner_zero_right]
      simp
    refine ⟨1, 1, zero_lt_one, zero_lt_one, 0, ⟨hxStar, fun {t₀ x} _ ↦ ?_⟩,
      fun y _ ↦ Subsingleton.elim y 0⟩
    have hdec : HasThirdOrderExpDecay (0 : H) 1 1 t₀ x := fun t _ ↦ by
      rw [Subsingleton.elim (x t) 0, sub_self, norm_zero]
      positivity
    exact ⟨hdec, hdec.tendsto_atTop zero_lt_one, hdec.convergesToSolutionSet hxStar zero_lt_one⟩
  have hlam_pos : 0 < lam := hlam ▸ NNReal.coe_pos.mpr hτ
  set q := Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := sqrt_one_sub_two_mul_add_sq_lt_one hL_pos hlam_pos hlam_lt
    (one_sub_two_mul_add_sq_nonneg hμ hL hlam_pos.le)
  set p := 1 - q
  have hp_pos : 0 < p := sub_pos.mpr hq_lt1
  have hp_le1 : p ≤ 1 := by linarith
  have hγ1 : (1 : ℝ) ≤ γ := (le_max_left _ _).trans hγ_ge
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  have hγ_8α : 8 * α / β ≤ γ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hγ_ge
  have hγ_2β2 : 2 * β ^ 2 / α ≤ γ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hγ_ge
  have hγ_64α : 64 * α / (β * p) ≤ γ :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hγ_ge
  have hγ_72β : 72 * β / p ≤ γ :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hγ_ge
  have h8α : 8 * α ≤ β * γ := by
    rw [mul_comm β γ]
    exact (div_le_iff₀ hβ).mp hγ_8α
  have h2β2 : 2 * β ^ 2 ≤ α * γ := by
    rw [mul_comm α γ]
    exact (div_le_iff₀ hα).mp hγ_2β2
  have h64α : 64 * α ≤ β * p * γ := by
    have h := (div_le_iff₀ (mul_pos hβ hp_pos)).mp hγ_64α
    linarith [show β * p * γ = γ * (β * p) by ring]
  have h72β : 72 * β ≤ p * γ := by
    rw [mul_comm p γ]
    exact (div_le_iff₀ hp_pos).mp hγ_72β
  have h72β_le : 72 * β ≤ γ := by nlinarith only [h72β, hp_le1, hγ_pos]
  have hγsq_ge : 2 * β ≤ γ ^ 2 := by nlinarith only [h72β_le, hγ1, hβ]
  let eps : ℝ := β / 4
  have heps : 0 < eps := by positivity
  obtain ⟨m, hm, hquad_m⟩ := norm_sq_state_le_quad (H := H) (c₁ := 1 / 4) (c₂ := α * γ / 4)
    (c₃ := β / 2) (α := α) (β := β) (s := 2 / γ)
    (by positivity) (by positivity) (by positivity) hα
  obtain ⟨M, hM, hupp⟩ :=
    lyapunovEnergy_upper_bound (H := H) hα.le hβ.le hγ_pos.le zero_le_one heps.le
  let cDiss : ℝ := min (γ * p / 2) (min (β * γ / 4) (α * β / 8))
  have hcDiss : 0 < cDiss := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlow_d : ∀ (xStar : H) (x : ℝ → H) (t : ℝ),
      m * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) ≤
        lyapunovEnergy α β γ 1 eps xStar x t := by
    intro xStar x t
    set e := x t - xStar
    set v := deriv x t
    set a := deriv (deriv x) t
    set u := α • a + β • v
    have hsq_ve :
        (α * γ / 2) * ‖v‖ ^ 2 + 2 * α * ⟪v, e⟫_ℝ + β * ‖e‖ ^ 2 =
          (α * γ / 2) * ‖v + (2 / γ) • e‖ ^ 2 + (β - 2 * α / γ) * ‖e‖ ^ 2 := by
      have hsq : ‖v + (2 / γ) • e‖ ^ 2 =
          ‖v‖ ^ 2 + 2 * (2 / γ) * ⟪v, e⟫_ℝ + (2 / γ) ^ 2 * ‖e‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hsq]
      field_simp [hγ_pos.ne']
      ring
    have hv3_low : -((1 / 4 : ℝ) * ‖u‖ ^ 2 + (β ^ 2 / 16) * ‖v‖ ^ 2) ≤ -(β / 4) * ⟪u, v⟫_ℝ := by
      have hcs := real_inner_le_norm u v
      nlinarith only [hcs, hβ, sq_nonneg ((1 / 2 : ℝ) * ‖u‖ - (β / 4) * ‖v‖)]
    have hv_sq : ‖v‖ ^ 2 ≤ 2 * ‖v + (2 / γ) • e‖ ^ 2 + (8 / γ ^ 2) * ‖e‖ ^ 2 := by
      have htri : ‖v‖ ≤ ‖v + (2 / γ) • e‖ + ‖(2 / γ) • e‖ := by
        simpa using norm_sub_le (v + (2 / γ) • e) ((2 / γ) • e)
      have hsq1 : ‖v‖ ^ 2 ≤ (‖v + (2 / γ) • e‖ + ‖(2 / γ) • e‖) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) htri
      have hnorm_e : ‖(2 / γ) • e‖ ^ 2 = (4 / γ ^ 2) * ‖e‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have h2_eq : 2 * ((4 / γ ^ 2) * ‖e‖ ^ 2) = (8 / γ ^ 2) * ‖e‖ ^ 2 := by ring
      nlinarith only [hsq1, hnorm_e, h2_eq, sq_nonneg (‖v + (2 / γ) • e‖ - ‖(2 / γ) • e‖)]
    have h2αγ : 2 * α / γ ≤ β / 4 := by
      rw [div_le_iff₀ hγ_pos]
      linarith
    have hβ2γ2 : β ^ 2 / (2 * γ ^ 2) ≤ β / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hγsq_ge, hβ]
    have hcoeff_v : β ^ 2 / 8 ≤ α * γ / 4 := by
      have hαγ_nn : 0 ≤ α * γ := by positivity
      linarith
    have hE_ge :
        (1 / 4 : ℝ) * ‖u‖ ^ 2 + (α * γ / 4) * ‖v + (2 / γ) • e‖ ^ 2 + (β / 2) * ‖e‖ ^ 2 ≤
          lyapunovEnergy α β γ 1 eps xStar x t := by
      rw [lyapunovEnergy_def]
      change _ ≤ ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ +
          (β / 2) * ‖e‖ ^ 2) +
        1 * ((1 / 2 : ℝ) * ‖u + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) +
        eps * (-⟪u, v⟫_ℝ)
      have hβ_vsq : (β ^ 2 / 16) * ‖v‖ ^ 2 ≤
          (β ^ 2 / 8) * ‖v + (2 / γ) • e‖ ^ 2 + (β ^ 2 / (2 * γ ^ 2)) * ‖e‖ ^ 2 := by
        have hm' := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ β ^ 2 / 16)
        have hmul_eq :
            (β ^ 2 / 16) * (2 * ‖v + (2 / γ) • e‖ ^ 2 + (8 / γ ^ 2) * ‖e‖ ^ 2) =
              (β ^ 2 / 8) * ‖v + (2 / γ) • e‖ ^ 2 + (β ^ 2 / (2 * γ ^ 2)) * ‖e‖ ^ 2 := by ring
        linarith only [hm', hmul_eq]
      have hcv_sub : (α * γ / 4) * ‖v + (2 / γ) • e‖ ^ 2 ≤
          (α * γ / 2 - β ^ 2 / 8) * ‖v + (2 / γ) • e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hce_sub : (β / 2) * ‖e‖ ^ 2 ≤ (β - 2 * α / γ - β ^ 2 / (2 * γ ^ 2)) * ‖e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hu2_nn : 0 ≤ (1 / 2 : ℝ) * ‖u + γ • e‖ ^ 2 := by positivity
      have heps_eq : eps * (-⟪u, v⟫_ℝ) = -(β / 4) * ⟪u, v⟫_ℝ := by
        dsimp only [eps]
        ring
      have hE_ident :
          ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (α * γ / 2) * ‖v‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) +
              1 * ((1 / 2 : ℝ) * ‖u + γ • e‖ ^ 2 + α * ⟪v, e⟫_ℝ + (β / 2) * ‖e‖ ^ 2) +
              eps * (-⟪u, v⟫_ℝ) =
            (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖u + γ • e‖ ^ 2 +
              ((α * γ / 2) * ‖v‖ ^ 2 + 2 * α * ⟪v, e⟫_ℝ + β * ‖e‖ ^ 2) + (-(β / 4) * ⟪u, v⟫_ℝ) := by
        rw [heps_eq]
        ring
      have hlin_comb :
          (α * γ / 2 - β ^ 2 / 8) * ‖v + (2 / γ) • e‖ ^ 2 +
              (β - 2 * α / γ - β ^ 2 / (2 * γ ^ 2)) * ‖e‖ ^ 2 =
            (α * γ / 2) * ‖v + (2 / γ) • e‖ ^ 2 + (β - 2 * α / γ) * ‖e‖ ^ 2 -
              ((β ^ 2 / 8) * ‖v + (2 / γ) • e‖ ^ 2 + (β ^ 2 / (2 * γ ^ 2)) * ‖e‖ ^ 2) := by ring
      linarith only [hE_ident, hsq_ve, hv3_low, hβ_vsq, hcv_sub, hce_sub, hu2_nn, hlin_comb]
    exact (hquad_m e v a).trans hE_ge
  obtain ⟨xStar, hxStar, huniq⟩ :=
    existsUnique_isMVISolution_of_step hφ hconv hlsc hτ hμ hL hL_pos hlam hlam_lt
  have hfix : forwardBackwardMap T φ τ lam xStar = xStar := by
    rw [eq_comm, eq_forwardBackwardMap_iff_isMVISolution hφ hconv hlsc hτ, ← hlam,
      div_self (NNReal.coe_pos.mpr hτ).ne', one_smul]
    exact hxStar
  refine ⟨Real.sqrt (M / m), cDiss / (2 * M),
    Real.sqrt_pos.mpr (div_pos hM hm), by positivity, xStar, ⟨hxStar, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  intro t₀ x hode
  have hdiss : ∀ t : ℝ, t₀ ≤ t →
      HasDerivAt (lyapunovEnergy α β γ 1 eps xStar x)
        (deriv (lyapunovEnergy α β γ 1 eps xStar x) t) t ∧
      deriv (lyapunovEnergy α β γ 1 eps xStar x) t ≤
        -cDiss * (‖x t - xStar‖ ^ 2 + ‖deriv x t‖ ^ 2 + ‖deriv (deriv x) t‖ ^ 2) := by
    intro t ht
    obtain ⟨hx0, hdx0, hddx0, -⟩ := hode t ht
    have hL_d := hasDerivAt_lyapunovEnergy_of_ode (κ := 1) (eps := eps) (xStar := xStar)
      hode ht (hx0 (Or.inl hα.ne')) (hdx0 (Or.inl hα.ne')) (hddx0 hα.ne')
    refine ⟨by rwa [hL_d.deriv], ?_⟩
    rw [hL_d.deriv]
    set e := x t - xStar
    set v := deriv x t
    set a := deriv (deriv x) t
    set u := α • a + β • v
    set u2 := α • a + β • v + γ • e
    set r := forwardBackwardMap T φ τ lam (x t) - xStar
    have hr_bound : ‖r‖ ≤ q * ‖e‖ := by
      have hfb := norm_forwardBackwardMap_sub_le hφ hconv hlsc hτ hμ hL hlam_pos.le (x t) xStar
      rwa [hfix] at hfb
    have hr_le_e : ‖r‖ ≤ ‖e‖ :=
      hr_bound.trans (by nlinarith only [hq_lt1, norm_nonneg e])
    have hu2_split : ⟪u2, r⟫_ℝ = ⟪u, r⟫_ℝ + γ * ⟪e, r⟫_ℝ := by
      simp only [u2, u, inner_add_left, real_inner_smul_left]
    have hu_split : ⟪u, r⟫_ℝ = α * ⟪a, r⟫_ℝ + β * ⟪v, r⟫_ℝ := by
      simp only [u, inner_add_left, real_inner_smul_left]
    have her_bound : γ * ⟪e, r⟫_ℝ ≤ γ * q * ‖e‖ ^ 2 := by
      have hcs : ⟪e, r⟫_ℝ ≤ q * ‖e‖ ^ 2 := by
        have h1 := real_inner_le_norm e r
        have h2 := mul_le_mul_of_nonneg_left hr_bound (norm_nonneg e)
        nlinarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hcs hγ_pos.le
      linarith only [hmul, show γ * (q * ‖e‖ ^ 2) = γ * q * ‖e‖ ^ 2 by ring]
    have har_bound : 2 * α * ⟪a, r⟫_ℝ ≤ (α * β / 16) * ‖a‖ ^ 2 + (16 * α / β) * ‖e‖ ^ 2 := by
      have hcs : ⟪a, r⟫_ℝ ≤ ‖a‖ * ‖e‖ :=
        (real_inner_le_norm a r).trans (mul_le_mul_of_nonneg_left hr_le_e (norm_nonneg a))
      have hid :
          (α * β / 16) * ‖a‖ ^ 2 + (16 * α / β) * ‖e‖ ^ 2 - 2 * α * (‖a‖ * ‖e‖) =
            (α / (16 * β)) * (β * ‖a‖ - 16 * ‖e‖) ^ 2 := by
        field_simp [hβ.ne']
        ring
      have hnn : 0 ≤ (α / (16 * β)) * (β * ‖a‖ - 16 * ‖e‖) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * α)
      linarith only [hid, hnn, hmul]
    have hve_combined :
        2 * β * ⟪v, r⟫_ℝ + eps * ⟪e, v⟫_ℝ - eps * ⟪r, v⟫_ℝ ≤
          (β * γ / 8) * ‖v‖ ^ 2 + (18 * β / γ) * ‖e‖ ^ 2 := by
      have h1 : ⟪v, r⟫_ℝ ≤ ‖v‖ * ‖e‖ :=
        (real_inner_le_norm v r).trans (mul_le_mul_of_nonneg_left hr_le_e (norm_nonneg v))
      have h2 : ⟪e, v⟫_ℝ ≤ ‖v‖ * ‖e‖ := by
        rw [real_inner_comm]
        exact real_inner_le_norm v e
      have h3 : -⟪r, v⟫_ℝ ≤ ‖v‖ * ‖e‖ := by
        rw [← inner_neg_left]
        have hcs := real_inner_le_norm (-r) v
        rw [norm_neg] at hcs
        have hm := mul_le_mul_of_nonneg_right hr_le_e (norm_nonneg v)
        linarith only [hcs, hm, show ‖e‖ * ‖v‖ = ‖v‖ * ‖e‖ by ring]
      have hsum_ve : 2 * β * ⟪v, r⟫_ℝ + eps * ⟪e, v⟫_ℝ - eps * ⟪r, v⟫_ℝ ≤
          3 * β * (‖v‖ * ‖e‖) := by
        have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β)
        have hm2 := mul_le_mul_of_nonneg_left h2 heps.le
        have hm3 := mul_le_mul_of_nonneg_left h3 heps.le
        have hnn_ve : 0 ≤ β * (‖v‖ * ‖e‖) := by positivity
        have heps_val : eps = β / 4 := rfl
        have hlin3 : -eps * ⟪r, v⟫_ℝ = eps * (-⟪r, v⟫_ℝ) := by ring
        rw [heps_val] at hm2 hm3 ⊢
        linarith only [hm1, hm2, hm3, hnn_ve,
          show -((β / 4) * ⟪r, v⟫_ℝ) = (β / 4) * (-⟪r, v⟫_ℝ) by ring]
      have hid :
          (β * γ / 8) * ‖v‖ ^ 2 + (18 * β / γ) * ‖e‖ ^ 2 - 3 * β * (‖v‖ * ‖e‖) =
            (β / (8 * γ)) * (γ * ‖v‖ - 12 * ‖e‖) ^ 2 := by
        field_simp [hγ_pos.ne']
        ring
      have hnn : 0 ≤ (β / (8 * γ)) * (γ * ‖v‖ - 12 * ‖e‖) ^ 2 := by positivity
      linarith only [hsum_ve, hid, hnn]
    have hva_bound :
        -eps * β * ⟪v, a⟫_ℝ ≤ (α * β / 16) * ‖a‖ ^ 2 + (β ^ 3 / (4 * α)) * ‖v‖ ^ 2 := by
      have hneg : -⟪v, a⟫_ℝ ≤ ‖v‖ * ‖a‖ := by
        rw [← inner_neg_left, ← norm_neg v]
        exact real_inner_le_norm (-v) a
      have hid :
          (α * β / 16) * ‖a‖ ^ 2 + (β ^ 3 / (4 * α)) * ‖v‖ ^ 2 - (β ^ 2 / 4) * (‖v‖ * ‖a‖) =
            (β / (16 * α)) * (α * ‖a‖ - 2 * β * ‖v‖) ^ 2 := by
        field_simp [hα.ne']
        ring
      have hnn : 0 ≤ (β / (16 * α)) * (α * ‖a‖ - 2 * β * ‖v‖) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ β ^ 2 / 4)
      have hlhs : -eps * β * ⟪v, a⟫_ℝ = (β ^ 2 / 4) * (-⟪v, a⟫_ℝ) := by
        dsimp only [eps]
        ring
      linarith only [hid, hnn, hmul, hlhs]
    have h16α : 16 * α / β ≤ γ * p / 4 := by
      rw [div_le_iff₀ hβ]
      linarith [show γ * p / 4 * β = (β * p * γ) / 4 by ring]
    have h18β : 18 * β / γ ≤ γ * p / 4 := by
      rw [div_le_iff₀ hγ_pos]
      have h1 : 18 * β ≤ p * γ / 4 := by linarith
      have h2 : p * γ / 4 ≤ γ * p / 4 * γ := by
        have hpγ : 0 ≤ p * γ / 4 := by positivity
        nlinarith only [hγ1, hpγ, show γ * p / 4 * γ = (p * γ / 4) * γ by ring]
      linarith
    have hβ3 : β ^ 3 / (4 * α) ≤ β * γ / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h2β2 hβ.le
      linarith only [hmul, show β * γ / 8 * (4 * α) = β * (α * γ) / 2 by ring,
        show β * (2 * β ^ 2) = 2 * β ^ 3 by ring]
    have hc1 : cDiss ≤ γ * p / 2 := min_le_left _ _
    have hc2 : cDiss ≤ β * γ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : cDiss ≤ α * β / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hce : (-γ + γ * q + 16 * α / β + 18 * β / γ) * ‖e‖ ^ 2 ≤ -cDiss * ‖e‖ ^ 2 := by
      have hp_eq : -γ + γ * q = -(γ * p) := by dsimp only [p]; ring
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖e‖)
    have hcv :
        (-(β * γ - α) + α + β * γ / 4 + β * γ / 8 + β ^ 3 / (4 * α)) * ‖v‖ ^ 2 ≤
          -cDiss * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)
    have hca : (-(α * β / 4) + α * β / 16 + α * β / 16) * ‖a‖ ^ 2 ≤ -cDiss * ‖a‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖a‖)
    rw [hu2_split, hu_split]
    have hsplit_d :
        (-(β * γ - α) * ‖v‖ ^ 2 + (α * ⟪a, r⟫_ℝ + β * ⟪v, r⟫_ℝ)) +
            1 * (-γ * ‖e‖ ^ 2 + α * ‖v‖ ^ 2 + (α * ⟪a, r⟫_ℝ + β * ⟪v, r⟫_ℝ + γ * ⟪e, r⟫_ℝ)) +
            eps * (-α * ‖a‖ ^ 2 + γ * ‖v‖ ^ 2 + ⟪e, v⟫_ℝ - β * ⟪v, a⟫_ℝ - ⟪r, v⟫_ℝ) =
          (-γ) * ‖e‖ ^ 2 + γ * ⟪e, r⟫_ℝ +
            (-(β * γ - α) + α + β * γ / 4) * ‖v‖ ^ 2 + (-(α * β / 4)) * ‖a‖ ^ 2 +
            2 * α * ⟪a, r⟫_ℝ + (2 * β * ⟪v, r⟫_ℝ + eps * ⟪e, v⟫_ℝ - eps * ⟪r, v⟫_ℝ) +
            (-eps * β * ⟪v, a⟫_ℝ) := by
      dsimp only [eps]
      ring
    have hsum_d :
        (-γ + γ * q + 16 * α / β + 18 * β / γ) * ‖e‖ ^ 2 +
            (-(β * γ - α) + α + β * γ / 4 + β * γ / 8 + β ^ 3 / (4 * α)) * ‖v‖ ^ 2 +
            (-(α * β / 4) + α * β / 16 + α * β / 16) * ‖a‖ ^ 2 =
          (-γ) * ‖e‖ ^ 2 + γ * q * ‖e‖ ^ 2 +
            (-(β * γ - α) + α + β * γ / 4) * ‖v‖ ^ 2 + (-(α * β / 4)) * ‖a‖ ^ 2 +
            ((α * β / 16) * ‖a‖ ^ 2 + (16 * α / β) * ‖e‖ ^ 2) +
            ((β * γ / 8) * ‖v‖ ^ 2 + (18 * β / γ) * ‖e‖ ^ 2) +
            ((α * β / 16) * ‖a‖ ^ 2 + (β ^ 3 / (4 * α)) * ‖v‖ ^ 2) := by ring
    have hgoal_d :
        -cDiss * (‖e‖ ^ 2 + ‖v‖ ^ 2 + ‖a‖ ^ 2) =
          -cDiss * ‖e‖ ^ 2 + -cDiss * ‖v‖ ^ 2 + -cDiss * ‖a‖ ^ 2 := by ring
    linarith only [hsplit_d, her_bound, har_bound, hve_combined, hva_bound, hsum_d, hce, hcv, hca,
      hgoal_d]
  have hdecay := hasThirdOrderExpDecay_of_lyapunov_bounds hm hM hcDiss
    (fun t _ ↦ hlow_d xStar x t) (fun t _ ↦ hupp xStar x t) hdiss
  exact ⟨hdecay, hdecay.tendsto_atTop (by positivity),
    hdecay.convergesToSolutionSet hxStar (by positivity)⟩

/-- Specialization of `thirdOrderODE_global_exponential_stability_of_damping` to the indicator
regularizer $\varphi = I_K$ of any nonempty closed convex subset $K \subseteq H$. -/
theorem thirdOrderODE_global_exponential_stability_set_of_damping [CompleteSpace H]
    {T : H → H} {K : Set H} (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    {μ : ℝ} {L : ℝ≥0} (hμ : IsStronglyMonotoneOperator μ T)
    (hL : LipschitzWith L T) (hL_pos : 0 < L)
    {τ : ℝ≥0} {lam : ℝ} (hτ : 0 < τ) (hlam : (τ : ℝ) = lam) (hlam_lt : lam < 2 * μ / (L : ℝ) ^ 2)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ_ge : dampingThreshold α β (Real.sqrt (1 - 2 * lam * μ + lam ^ 2 * (L : ℝ) ^ 2)) ≤ γ) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
      ∃! xStar : H,
        GameTheory.IsVariationalInequalitySol K T xStar ∧
        ∀ {t₀ : ℝ} {x : ℝ → H},
          IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K)
            α β γ τ lam t₀ x →
          HasThirdOrderExpDecay xStar ρ η t₀ x ∧
          Tendsto x atTop (𝓝 xStar) ∧
          ConvergesToSolutionSet T (VariationalAnalysis.charIndicator K) x := by
  obtain ⟨ρ, η, hρ, hη, xStar, ⟨hmvi, hall⟩, huniq⟩ :=
    thirdOrderODE_global_exponential_stability_of_damping (isProper_charIndicator_iff.mpr hK_ne)
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hK_conv)
      (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hK_cl)
      hμ hL hL_pos hτ hlam hlam_lt hα hβ hγ_ge
  exact ⟨ρ, η, hρ, hη, xStar, ⟨isMVISolution_charIndicator_iff.mp hmvi, hall⟩,
    fun y hy ↦ huniq y ⟨isMVISolution_charIndicator_iff.mpr hy.1, hy.2⟩⟩

/-! ### 3. Hurwitz-Stable Counterexample to Position-Only Decay & Non-Vacuity Witnesses -/

/-- **Hurwitz-stable counterexample to position-only exponential decay (`HasPositionExpDecay`)**:
on $H = \mathbb{R}$ with $K = \mathbb{R}$ ($\varphi = I_K = 0$), $1$-strongly monotone and
$1$-Lipschitz operator $T = \mathrm{id}$, strictly Routh–Hurwitz parameters
$(\alpha, \beta, \gamma) = (1/6, 1, 11/6)$ ($\alpha = 1/6 < 11/6 = \beta\gamma$), and step
$\tau = \lambda = 1$ (contraction factor $q = 0$), the trajectory $x(t) = e^{-t} - e^{-2t}$ solves
the third-order resolvent ODE on $[0, \infty)$ and satisfies `HasThirdOrderExpDecay 0 1 1 0 x`, yet
fails `HasPositionExpDecay 0 ρ η 0 x` for **every** $\rho, \eta \in \mathbb{R}$ because
$x(0) = 0 = x^*$ while $\dot{x}(0) = 1 \ne 0$ drives $x(1) = e^{-1} - e^{-2} > 0$. -/
theorem hurwitz_stable_not_hasPositionExpDecay_counterexample :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t) - Real.exp (-(2 : ℝ) * t)
    IsStronglyMonotoneOperator 1 (id : ℝ → ℝ) ∧
      LipschitzWith 1 (id : ℝ → ℝ) ∧
      GameTheory.IsVariationalInequalitySol (Set.univ : Set ℝ) id 0 ∧
      (1 / 6 : ℝ) < 1 * (11 / 6 : ℝ) ∧
      IsThirdOrderResolventODESolution (id : ℝ → ℝ)
        (VariationalAnalysis.charIndicator (Set.univ : Set ℝ)) (1 / 6) 1 (11 / 6) 1 1 0 x ∧
      HasThirdOrderExpDecay (0 : ℝ) 1 1 0 x ∧
      ∀ ρ η : ℝ, ¬ HasPositionExpDecay (0 : ℝ) ρ η 0 x := by
  intro x
  have hd0 : ∀ t : ℝ, HasDerivAt x (-Real.exp (-t) + 2 * Real.exp (-(2 : ℝ) * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 : ℝ) * s))
        (-(2 : ℝ) * Real.exp (-(2 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(2 : ℝ) * s) (-(2 : ℝ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(2 : ℝ))
      convert hlin.exp using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hd1_eq : deriv x = fun t ↦ -Real.exp (-t) + 2 * Real.exp (-(2 : ℝ) * t) := by
    ext t
    exact (hd0 t).deriv
  have hd1 : ∀ t : ℝ, HasDerivAt (deriv x) (Real.exp (-t) - 4 * Real.exp (-(2 : ℝ) * t)) t :=
    fun t ↦ by
      rw [hd1_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id' t).neg.exp
        have hm := he.const_mul (-1 : ℝ)
        have hfn : (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-s)) = fun s ↦ -Real.exp (-s) :=
          funext fun s ↦ by ring
        have hval : (-1 : ℝ) * -Real.exp (-t) = Real.exp (-t) := by ring
        rwa [hfn, hval] at hm
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-(2 : ℝ) * s))
          (-4 * Real.exp (-(2 : ℝ) * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(2 : ℝ) * s) (-(2 : ℝ)) t := by
          simpa using (hasDerivAt_id' t).const_mul (-(2 : ℝ))
        convert (hlin.exp.const_mul 2) using 1
        ring
      convert h1.add h2 using 1
      ring
  have hd2_eq : deriv (deriv x) = fun t ↦ Real.exp (-t) - 4 * Real.exp (-(2 : ℝ) * t) := by
    ext t
    exact (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (deriv x))
      (-Real.exp (-t) + 8 * Real.exp (-(2 : ℝ) * t)) t := fun t ↦ by
    rw [hd2_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * Real.exp (-(2 : ℝ) * s))
        (-8 * Real.exp (-(2 : ℝ) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(2 : ℝ) * s) (-(2 : ℝ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(2 : ℝ))
      convert (hlin.exp.const_mul 4) using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hd3_eq : deriv (deriv (deriv x)) =
      fun t ↦ -Real.exp (-t) + 8 * Real.exp (-(2 : ℝ) * t) := by
    ext t
    exact (hd2 t).deriv
  refine ⟨?_, LipschitzWith.id, ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [isStronglyMonotoneOperator_iff]
    intro u v
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  · rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨mem_univ 0, fun y _ ↦ by simp⟩
  · intro t _
    refine ⟨fun _ ↦ (hd0 t).differentiableAt, fun _ ↦ (hd1 t).differentiableAt,
      fun _ ↦ (hd2 t).differentiableAt, ?_⟩
    rw [VariationalAnalysis.charIndicator_univ, hd3_eq, hd2_eq, hd1_eq,
      forwardBackwardMap_apply, proximalMap_zero_eq zero_lt_one]
    dsimp [x, id]
    ring
  · intro t ht
    rw [hd2_eq, hd1_eq]
    dsimp [x]
    have hexp_le : Real.exp (-(2 : ℝ) * t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 ≤ Real.exp (-t) - Real.exp (-(2 : ℝ) * t) := sub_nonneg.mpr hexp_le
    rw [sub_zero, sub_zero, abs_of_nonneg hpos]
    have hinit :
        Real.sqrt (|Real.exp (-0) - Real.exp (-(2 : ℝ) * 0)| ^ 2 +
          |-Real.exp (-0) + 2 * Real.exp (-(2 : ℝ) * 0)| ^ 2 +
          |Real.exp (-0) - 4 * Real.exp (-(2 : ℝ) * 0)| ^ 2) = Real.sqrt 10 := by
      norm_num
    rw [hinit, sub_zero]
    have hsqrt10 : (1 : ℝ) ≤ Real.sqrt 10 := Real.one_le_sqrt.mpr (by norm_num)
    have hmul : Real.exp (-t) ≤ 1 * Real.sqrt 10 * Real.exp (-1 * t) := by
      rw [one_mul, ← neg_eq_neg_one_mul]
      exact le_mul_of_one_le_left (Real.exp_pos (-t)).le hsqrt10
    linarith [Real.exp_pos (-(2 : ℝ) * t), hmul]
  · intro ρ η hpos
    have h1 := hpos 1 zero_le_one
    dsimp [x] at h1
    have hrhs :
        ρ * |Real.exp (-0) - Real.exp (-(2 : ℝ) * 0) - 0| * Real.exp (-η * (1 - 0)) = 0 := by
      norm_num
    rw [hrhs, sub_zero] at h1
    have hlt : Real.exp (-(2 : ℝ) * 1) < Real.exp (-(1 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have habs : 0 < |Real.exp (-1) - Real.exp (-(2 : ℝ) * 1)| :=
      abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
    linarith

/-- **Intended-domain witness for Routh–Hurwitz exponential stability**: on $H = \mathbb{R}$ with
closed convex constraint $K = [0, \infty)$, $2$-strongly monotone and $2$-Lipschitz operator
$T(x) = 2x - 1$, Routh–Hurwitz parameters $(\alpha, \beta, \gamma) = (1, 2, 2)$
($\beta\gamma = 4 > 1 = \alpha$), and step $\tau = \lambda = 1/2$ (contraction factor $0$),
the trajectory $x(t) = \frac{1}{2} + e^{-t}$ solves the constrained third-order resolvent ODE on
$[0, \infty)$ and satisfies `HasThirdOrderExpDecay` toward the unique equilibrium $x^* = 1/2$. -/
theorem real_exponential_decay_witness :
    let T : ℝ → ℝ := fun x ↦ 2 * x - 1
    let K : Set ℝ := Ici (0 : ℝ)
    let x : ℝ → ℝ := fun t ↦ 1 / 2 + Real.exp (-t)
    IsStronglyMonotoneOperator 2 T ∧
      LipschitzWith 2 T ∧
      GameTheory.IsVariationalInequalitySol K T (1 / 2) ∧
      IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K) 1 2 2
        (⟨1 / 2, by norm_num⟩ : ℝ≥0) (1 / 2) 0 x ∧
      Real.sqrt (1 - 2 * (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) ^ 2 * ((2 : ℝ≥0) : ℝ) ^ 2) = 0 ∧
      ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ HasThirdOrderExpDecay (1 / 2 : ℝ) ρ η 0 x := by
  intro T K x
  have hK_ne : K.Nonempty := ⟨0, Set.self_mem_Ici⟩
  have hK_cl : IsClosed K := isClosed_Ici
  have hK_conv : Convex ℝ K := convex_Ici 0
  have hμ : IsStronglyMonotoneOperator 2 T := by
    rw [isStronglyMonotoneOperator_iff]
    intro u v
    dsimp [T]
    simp only [starRingEnd_apply, star_trivial, sq_abs]
    nlinarith [sq_nonneg (u - v)]
  have hL : LipschitzWith 2 T := by
    rw [lipschitzWith_iff_forall_norm_sub_le]
    intro u v
    dsimp [T]
    rw [show 2 * u - 1 - (2 * v - 1) = 2 * (u - v) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hvi : GameTheory.IsVariationalInequalitySol K T (1 / 2) := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨by norm_num [K], fun y _ ↦ ?_⟩
    dsimp [T]
    simp
  have hd0 : ∀ t : ℝ, HasDerivAt x (-Real.exp (-t)) t := fun t ↦ by
    simpa [x] using ((hasDerivAt_id' t).neg.exp).const_add (1 / 2 : ℝ)
  have hd1 : deriv x = fun t ↦ -Real.exp (-t) := by
    ext t
    exact (hd0 t).deriv
  have hd1_has : ∀ t : ℝ, HasDerivAt (deriv x) (Real.exp (-t)) t := fun t ↦ by
    rw [hd1]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have hm := h1.const_mul (-1 : ℝ)
    have hfn : (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-s)) = fun s ↦ -Real.exp (-s) :=
      funext fun s ↦ by ring
    have hval : (-1 : ℝ) * -Real.exp (-t) = Real.exp (-t) := by ring
    rwa [hfn, hval] at hm
  have hd2 : deriv (deriv x) = fun t ↦ Real.exp (-t) := by
    ext t
    exact (hd1_has t).deriv
  have hd2_has : ∀ t : ℝ, HasDerivAt (deriv (deriv x)) (-Real.exp (-t)) t := fun t ↦ by
    rw [hd2]
    simpa using (hasDerivAt_id' t).neg.exp
  have hd3 : deriv (deriv (deriv x)) = fun t ↦ -Real.exp (-t) := by
    ext t
    exact (hd2_has t).deriv
  let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hτ_pos : (0 : ℝ≥0) < τ := by
    change (0 : ℝ) < (1 / 2 : ℝ)
    norm_num
  have hode : IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K) 1 2 2
      τ (1 / 2) 0 x := by
    intro t _
    refine ⟨fun _ ↦ (hd0 t).differentiableAt, fun _ ↦ (hd1_has t).differentiableAt,
      fun _ ↦ (hd2_has t).differentiableAt, ?_⟩
    rw [hd3, hd2, hd1, forwardBackwardMap_apply,
      proximalMap_charIndicator_eq_nearestPointProj hK_ne hK_cl hK_conv hτ_pos]
    have harg : x t - (1 / 2 : ℝ) • T (x t) = 1 / 2 := by
      dsimp [x, T]
      ring
    rw [harg]
    have hproj : (1 / 2 : ℝ) = Metric.nearestPointProj K (1 / 2) := by
      rw [eq_nearestPointProj_iff hK_ne hK_cl hK_conv]
      refine ⟨by norm_num [K], fun z _ ↦ ?_⟩
      simp
    rw [← hproj]
    dsimp [x]
    ring
  refine ⟨hμ, hL, hvi, hode, by norm_num, 1, 1, zero_lt_one, zero_lt_one, fun t _ ↦ ?_⟩
  rw [hd2, hd1]
  dsimp [x]
  have hsub : 1 / 2 + Real.exp (-t) - 1 / 2 = Real.exp (-t) := by ring
  rw [hsub]
  simp only [abs_of_pos (Real.exp_pos _)]
  norm_num
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith [Real.exp_pos (-t)]

/-- **Anisotropic intended-domain witness for large-damping stability**: on
$H = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ with nonnegative orthant
$K = \{x \mid 0 \le x_0 \land 0 \le x_1\}$ and anisotropic operator $T(x_0, x_1) = (x_0, 2 x_1)$
(which is $1$-strongly monotone and $2$-Lipschitz, so the contraction factor is strictly positive
for every $\lambda$), every hypothesis of
`thirdOrderODE_global_exponential_stability_set_of_damping` is jointly satisfied at
$\tau = \lambda = 1/4$, $\alpha = \beta = 1$, and $\gamma = \mathrm{dampingThreshold}\;1\;1\;q$,
and moreover admits an explicit non-constant $C^\infty$ trajectory in $K$ decaying exponentially to
the unique equilibrium $0$. -/
theorem anisotropic_damping_stability_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : E → E := fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
    let K : Set E := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let τ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let q : ℝ := Real.sqrt (1 - 2 * (1 / 4 : ℝ) * 1 + (1 / 4 : ℝ) ^ 2 * ((2 : ℝ≥0) : ℝ) ^ 2)
    let γ : ℝ := dampingThreshold 1 1 q
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      IsStronglyMonotoneOperator 1 T ∧
      LipschitzWith 2 T ∧
      (1 / 4 : ℝ) < 2 * 1 / ((2 : ℝ≥0) : ℝ) ^ 2 ∧
      0 < q ∧ q < 1 ∧
      ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧
        (∃! xStar : E,
          GameTheory.IsVariationalInequalitySol K T xStar ∧
          ∀ {t₀ : ℝ} {x : ℝ → E},
            IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K)
              1 1 γ τ (1 / 4) t₀ x →
            HasThirdOrderExpDecay xStar ρ η t₀ x ∧
            Tendsto x atTop (𝓝 xStar) ∧
            ConvergesToSolutionSet T (VariationalAnalysis.charIndicator K) x) ∧
        (∃ x : ℝ → E, x 0 ≠ 0 ∧ (∀ t : ℝ, x t ∈ K) ∧
          IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K)
            1 1 γ τ (1 / 4) 0 x ∧
          HasThirdOrderExpDecay (0 : E) ρ η 0 x) := by
  intro E T K τ q γ
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hK_cl : IsClosed K := by
    have h0 : Continuous (fun x : E ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun x : E ↦ x 1) := PiLp.continuous_apply 2 _ 1
    exact (isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    refine ⟨?_, ?_⟩
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  have hT0 : ∀ w : E, T w 0 = w 0 := fun w ↦ by
    change (WithLp.toLp 2 ![w 0, 2 * w 1]).ofLp 0 = w 0
    simp
  have hT1 : ∀ w : E, T w 1 = 2 * w 1 := fun w ↦ by
    change (WithLp.toLp 2 ![w 0, 2 * w 1]).ofLp 1 = 2 * w 1
    simp
  have hμ : IsStronglyMonotoneOperator 1 T := by
    rw [isStronglyMonotoneOperator_iff]
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
    change 1 * ((u - v) 0 ^ 2 + (u - v) 1 ^ 2) ≤
      (u - v) 0 * (T u - T v) 0 + (u - v) 1 * (T u - T v) 1
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, hT0, hT0, hT1, hT1]
    nlinarith only [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  have hL : LipschitzWith 2 T := by
    rw [lipschitzWith_iff_forall_norm_sub_le]
    intro u v
    have hsq : ‖T u - T v‖ ^ 2 ≤ (((2 : ℝ≥0) : ℝ) * ‖u - v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, NNReal.coe_ofNat]
      change (T u - T v) 0 ^ 2 + (T u - T v) 1 ^ 2 ≤
        2 ^ 2 * ((u - v) 0 ^ 2 + (u - v) 1 ^ 2)
      rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, hT0, hT0, hT1, hT1]
      nlinarith only [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hτ_pos : (0 : ℝ≥0) < τ := by
    change (0 : ℝ) < (1 / 4 : ℝ)
    norm_num
  have hτ_val : (τ : ℝ) = 1 / 4 := rfl
  have hlam_lt : (1 / 4 : ℝ) < 2 * 1 / ((2 : ℝ≥0) : ℝ) ^ 2 := by norm_num
  have hq_pos : 0 < q := by
    dsimp only [q]
    apply Real.sqrt_pos.mpr
    norm_num
  have hq_lt1 : q < 1 :=
    sqrt_one_sub_two_mul_add_sq_lt_one (by norm_num : (0 : ℝ≥0) < 2) (by norm_num) hlam_lt
      (by norm_num)
  obtain ⟨ρ, η, hρ, hη, xStar, ⟨hvi_star, hall⟩, huniq⟩ :=
    thirdOrderODE_global_exponential_stability_set_of_damping hK_ne hK_cl hK_conv
      hμ hL (by norm_num : (0 : ℝ≥0) < 2) hτ_pos hτ_val hlam_lt zero_lt_one zero_lt_one
      (le_rfl : dampingThreshold 1 1 q ≤ γ)
  have hvi0 : GameTheory.IsVariationalInequalitySol K T 0 := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨by simp [K], fun y _ ↦ ?_⟩
    have hT_zero : T 0 = 0 := by
      ext i
      fin_cases i
      · simp [hT0]
      · simp [hT1]
    simp [hT_zero]
  have hxStar_eq : (0 : E) = xStar := by
    have hxStar_mvi : IsMVISolution T (VariationalAnalysis.charIndicator K) xStar :=
      isMVISolution_charIndicator_iff.mpr hvi_star
    have h0_mvi : IsMVISolution T (VariationalAnalysis.charIndicator K) 0 :=
      isMVISolution_charIndicator_iff.mpr hvi0
    have hsub := subsingleton_mviSolutionSet_of_isStrictlyMonotoneOperatorOn_univ
      (IsStronglyMonotoneOperator.isStrictlyMonotoneOperatorOn_univ hμ zero_lt_one)
      (VariationalAnalysis.charIndicator K)
    exact hsub (mem_mviSolutionSet_iff.mpr h0_mvi) (mem_mviSolutionSet_iff.mpr hxStar_mvi)
  have hγ1 : (1 : ℝ) ≤ γ := le_max_left _ _
  let p : ℝ → ℝ := fun r ↦ -r ^ 3 + r ^ 2 - γ * r + 1 / 4
  have hp_cont : ContinuousOn p (Icc 0 1) := by fun_prop
  have hp_mem : (0 : ℝ) ∈ Icc (p 1) (p 0) := by
    dsimp [p]
    exact ⟨by linarith, by norm_num⟩
  obtain ⟨r, -, hr_root⟩ := intermediate_value_Icc' zero_le_one hp_cont hp_mem
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  have he₀_0 : e₀ 0 = 1 := rfl
  have he₀_1 : e₀ 1 = 0 := rfl
  let x : ℝ → E := fun t ↦ Real.exp (-r * t) • e₀
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : E ↦ v 0) h0
    simp [x, he₀_0] at hcoord
  have hx_mem : ∀ t : ℝ, x t ∈ K := fun t ↦ by
    dsimp [x, K]
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he₀_0, he₀_1]
    exact ⟨by positivity, by simp⟩
  have hsc : ∀ k : ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (k * Real.exp (-r * s)) • e₀)
        (((-r * k) * Real.exp (-r * t)) • e₀) t := fun k t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa using (hasDerivAt_id' t).const_mul (-r)
    have hexp : HasDerivAt (fun s : ℝ ↦ k * Real.exp (-r * s))
        ((-r * k) * Real.exp (-r * t)) t := by
      convert (hlin.exp.const_mul k) using 1
      ring
    exact hexp.smul_const e₀
  have hd0 : ∀ t : ℝ, HasDerivAt x (((-r) * Real.exp (-r * t)) • e₀) t := fun t ↦ by
    simpa [x] using hsc 1 t
  have hd1_eq : deriv x = fun t ↦ ((-r) * Real.exp (-r * t)) • e₀ :=
    funext fun t ↦ (hd0 t).deriv
  have hd1 : ∀ t : ℝ, HasDerivAt (deriv x) ((r ^ 2 * Real.exp (-r * t)) • e₀) t := fun t ↦ by
    rw [hd1_eq]
    convert hsc (-r) t using 2
    ring
  have hd2_eq : deriv (deriv x) = fun t ↦ (r ^ 2 * Real.exp (-r * t)) • e₀ :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (deriv x)) (((-r ^ 3) * Real.exp (-r * t)) • e₀) t :=
    fun t ↦ by
      rw [hd2_eq]
      convert hsc (r ^ 2) t using 2
      ring
  have hd3_eq : deriv (deriv (deriv x)) = fun t ↦ ((-r ^ 3) * Real.exp (-r * t)) • e₀ :=
    funext fun t ↦ (hd2 t).deriv
  have hode_x : IsThirdOrderResolventODESolution T (VariationalAnalysis.charIndicator K)
      1 1 γ τ (1 / 4) 0 x := by
    intro t _
    refine ⟨fun _ ↦ (hd0 t).differentiableAt, fun _ ↦ (hd1 t).differentiableAt,
      fun _ ↦ (hd2 t).differentiableAt, ?_⟩
    rw [hd3_eq, hd2_eq, hd1_eq, forwardBackwardMap_apply,
      proximalMap_charIndicator_eq_nearestPointProj hK_ne hK_cl hK_conv hτ_pos]
    have hTx : T (x t) = x t := by
      ext i
      fin_cases i
      · change T (x t) 0 = (x t) 0
        rw [hT0]
      · change T (x t) 1 = (x t) 1
        rw [hT1]
        dsimp [x]
        rw [PiLp.smul_apply, smul_eq_mul, he₀_1]
        ring
    have harg_mem : x t - (1 / 4 : ℝ) • T (x t) ∈ K := by
      rw [hTx, show x t - (1 / 4 : ℝ) • x t = (3 / 4 : ℝ) • x t by module]
      dsimp [x, K]
      rw [smul_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he₀_0, he₀_1]
      exact ⟨by positivity, by simp⟩
    have hproj : Metric.nearestPointProj K (x t - (1 / 4 : ℝ) • T (x t)) =
        x t - (1 / 4 : ℝ) • T (x t) := by
      symm
      rw [eq_nearestPointProj_iff hK_ne hK_cl hK_conv]
      exact ⟨harg_mem, fun z _ ↦ by simp⟩
    rw [hproj, hTx]
    dsimp [x]
    have hcoeff :
        (-r ^ 3) * Real.exp (-r * t) + r ^ 2 * Real.exp (-r * t) +
          γ * (-r * Real.exp (-r * t)) + Real.exp (-r * t) =
        Real.exp (-r * t) - (1 / 4 : ℝ) * Real.exp (-r * t) := by
      have hp0 : -r ^ 3 + r ^ 2 - γ * r + 1 / 4 = 0 := hr_root
      nlinarith [hp0, Real.exp_pos (-r * t)]
    have hlhs :
        (1 : ℝ) • (((-r ^ 3) * Real.exp (-r * t)) • e₀) +
          (1 : ℝ) • ((r ^ 2 * Real.exp (-r * t)) • e₀) +
          γ • (((-r) * Real.exp (-r * t)) • e₀) +
          Real.exp (-r * t) • e₀ =
        ((-r ^ 3) * Real.exp (-r * t) + r ^ 2 * Real.exp (-r * t) +
          γ * (-r * Real.exp (-r * t)) + Real.exp (-r * t)) • e₀ := by
      module
    have hrhs :
        Real.exp (-r * t) • e₀ - (1 / 4 : ℝ) • (Real.exp (-r * t) • e₀) =
        (Real.exp (-r * t) - (1 / 4 : ℝ) * Real.exp (-r * t)) • e₀ := by
      module
    rw [hlhs, hrhs, hcoeff]
  have hdec_x : HasThirdOrderExpDecay (0 : E) ρ η 0 x := by
    rw [hxStar_eq]
    exact (hall hode_x).1
  exact ⟨hK_ne, hK_cl, hK_conv, hμ, hL, hlam_lt, hq_pos, hq_lt1, ρ, η, hρ, hη,
    ⟨xStar, ⟨hvi_star, hall⟩, huniq⟩, ⟨x, hx0_ne, hx_mem, hode_x, hdec_x⟩⟩

end ExponentialStability

end Papers.arxiv_2406_19345
