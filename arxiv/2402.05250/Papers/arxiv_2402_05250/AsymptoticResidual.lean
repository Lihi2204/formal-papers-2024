module

/- Source paper attribution (adapted work):
Title: Time-fractional Allen-Cahn equations versus powers of the mean curvature
Authors: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
Source: arXiv:2402.05250v2 (2024-03-28), https://arxiv.org/abs/2402.05250
Copyright: Copyright (c) 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_05250.FractionalPDE
public import Papers.arxiv_2402_05250.KernelAsymptotics

/-!
# Asymptotic Residual Convergence for the Time-Fractional Allen-Cahn Equation

Formalization of the main asymptotic theorem: the radial standing-wave ansatz
$v_\varepsilon(x, t) = \gamma((\|x\| - \varphi_0(t)) / \varepsilon)$ satisfies the
time-fractional Allen-Cahn equation up to an error that vanishes as $\varepsilon \to 0^+$ away
from the origin for $0 < t < T_*$, by combining the exact residual kernel formula with the
three-regime expansion of the time-fractional kernel integral and the mean-curvature speed
cancellation on the moving front $\|x\| = \varphi_0(t)$.

## Main declarations

- `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_eq_kernel`: exact expression of
  the PDE residual in terms of `timeFracKernelIntegral`.
- `Papers.arxiv_2402_05250.isSuperPolySmall_allenCahnResidual_of_lt`: super-polynomial
  smallness $\mathcal{R}_\varepsilon$ in the sub-interface region $\|x\| < \varphi_0(t)$.
- `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_of_gt_isBigO`,
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_off_front_isBigO`, and
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_off_front_tendsto_zero`:
  $O(\varepsilon^{\alpha - 1 + \mu})$ estimates ($\mu \in (0, 1)$) and convergence to $0$ away
  from the moving interface $\|x\| \neq \varphi_0(t)$.
- `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_on_front_sub_leading_isBigO`,
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_on_front_isBigO`, and
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_on_front_tendsto_zero`:
  leading-order speed cancellation, $O(\varepsilon^\alpha)$ residual estimate, and convergence to
  $0$ on the moving interface $\|x\| = \varphi_0(t)$.
- `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_isBigO` and
  `Papers.arxiv_2402_05250.allenCahnResidual_radialLayerAnsatz_tendsto_zero`: unified
  asymptotic bound and main convergence theorem for $x \neq 0$ and $0 < t < T_*$.
- `Papers.arxiv_2402_05250.allenCahnResidual_dim2_at_zero_front` and
  `Papers.arxiv_2402_05250.exists_nondegenerate_allenCahn_asymptotic_witness`: boundary
  residual computation at $t = 0$ and non-degenerate 2D shrinking-circle witness across all
  regimes at $\alpha = 1 / 2$.

## Source correspondence

* `main.tex` (`arXiv:2402.05250v2`, 2024-03-28):
  - Main asymptotic residual convergence Eq. (1.6) (lines 167-170) and regime synthesis
    (lines 285-292): `allenCahnResidual_radialLayerAnsatz_eq_kernel`,
    `isSuperPolySmall_allenCahnResidual_of_lt`,
    `allenCahnResidual_radialLayerAnsatz_of_gt_isBigO`,
    `allenCahnResidual_radialLayerAnsatz_off_front_isBigO`,
    `allenCahnResidual_radialLayerAnsatz_off_front_tendsto_zero`,
    `allenCahnResidual_radialLayerAnsatz_on_front_sub_leading_isBigO`,
    `allenCahnResidual_radialLayerAnsatz_on_front_isBigO`,
    `allenCahnResidual_radialLayerAnsatz_on_front_tendsto_zero`,
    `allenCahnResidual_radialLayerAnsatz_isBigO`,
    `allenCahnResidual_radialLayerAnsatz_tendsto_zero`.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2402_05250

section ResidualKernelFormula

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun ε : ℝ ↦ ε ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hca : ContinuousAt (fun ε : ℝ ↦ ε ^ p) 0 := continuousAt_id.rpow_const (Or.inr hp.le)
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ε ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) := hca.tendsto
  rw [Real.zero_rpow hp.ne'] at htend
  exact htend.mono_left nhdsWithin_le_nhds

/-- Exact PDE residual expressed via `timeFracKernelIntegral`: for $n \ge 2$, $\alpha \in (0, 1)$,
$\varepsilon > 0$, $x \neq 0$, and $0 \le t < T_*$,
$\mathcal{E}(v_\varepsilon)(x, t) =
-\varepsilon^{\alpha - 1} I_\varepsilon(\|x\|, t) -
\frac{n - 1}{\|x\|} \gamma'((\|x\| - \varphi_0(t)) / \varepsilon)$. -/
lemma allenCahnResidual_radialLayerAnsatz_eq_kernel {n : ℕ} (hn : 2 ≤ n) {α ε t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    allenCahnResidual α ε (radialLayerAnsatz α ε) x t =
      -(ε ^ (α - 1)) * timeFracKernelIntegral n α ‖x‖ t ε -
        ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε) := by
  rw [allenCahnResidual_radialLayerAnsatz_eq_del00a hn hα0 hα1 hε hx ht0 ht,
    ← timeFracKernelIntegral_def]

end ResidualKernelFormula

section OffFrontRegimes

/-- Sub-interface ($0 \neq x$, $\|x\| < \varphi_0(t)$) super-polynomial smallness of the PDE
residual as $\varepsilon \to 0^+$ for $n \ge 2$, $\alpha \in (0, 1)$, and $0 \le t < T_*$. -/
theorem isSuperPolySmall_allenCahnResidual_of_lt {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) (hr : ‖x‖ < sphereRadius n α t) :
    IsSuperPolySmall (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t) := by
  have h1 : IsSuperPolySmall
      (fun ε ↦ -(ε ^ (α - 1) * timeFracKernelIntegral n α ‖x‖ t ε)) :=
    ((isSuperPolySmall_timeFracKernelIntegral_of_lt hn hα0 hα1 ht0 ht hr).rpow_mul (α - 1)).neg
  have h2 : IsSuperPolySmall
      (fun ε ↦ ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε)) :=
    (isSuperPolySmall_standingWave_deriv_scale hr.ne).const_mul (((n : ℝ) - 1) / ‖x‖)
  refine (h1.sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [allenCahnResidual_radialLayerAnsatz_eq_kernel hn hα0 hα1 hε hx ht0 ht]
  ring

/-- Super-interface ($\|x\| > \varphi_0(t)$) $O(\varepsilon^{\alpha - 1 + \mu})$ residual bound
for every $\mu \in (0, 1)$, $n \ge 2$, $\alpha \in (0, 1)$, and $0 \le t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_of_gt_isBigO {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 ≤ t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hr : sphereRadius n α t < ‖x‖) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1 + μ)) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp ((sphereRadius_pos hn hα0 hα1 ht).trans hr).ne'
  have hk := timeFracKernelIntegral_gt_isBigO hn hα0 hα1 ht0 ht hr hμ0 hμ1
  have hpow : (fun ε : ℝ ↦ -(ε ^ (α - 1))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1)) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0))).neg_left
  have hterm1 : (fun ε ↦ -(ε ^ (α - 1)) * timeFracKernelIntegral n α ‖x‖ t ε)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1 + μ)) := by
    refine (hpow.mul hk).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.rpow_add hε]
  have hterm2 :
      (fun ε ↦ ((n : ℝ) - 1) / ‖x‖ * deriv standingWave ((‖x‖ - sphereRadius n α t) / ε))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1 + μ)) :=
    ((isSuperPolySmall_standingWave_deriv_scale hr.ne').const_mul
      (((n : ℝ) - 1) / ‖x‖)).isBigO_rpow (α - 1 + μ)
  refine (hterm1.sub hterm2).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (allenCahnResidual_radialLayerAnsatz_eq_kernel hn hα0 hα1 hε hx ht0 ht).symm

/-- Off-interface ($x \neq 0$, $\|x\| \neq \varphi_0(t)$) $O(\varepsilon^{\alpha - 1 + \mu})$
residual bound for every $\mu \in (0, 1)$, $n \ge 2$, $\alpha \in (0, 1)$, and $0 \le t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_off_front_isBigO {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) (hne : ‖x‖ ≠ sphereRadius n α t) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1 + μ)) := by
  rcases lt_or_gt_of_ne hne with hr_lt | hr_gt
  · exact (isSuperPolySmall_allenCahnResidual_of_lt hn hα0 hα1 hx ht0 ht hr_lt).isBigO_rpow
      (α - 1 + μ)
  · exact allenCahnResidual_radialLayerAnsatz_of_gt_isBigO hn hα0 hα1 ht0 ht hr_gt hμ0 hμ1

/-- Off-interface ($x \neq 0$, $\|x\| \neq \varphi_0(t)$) convergence of the PDE residual to $0$
as $\varepsilon \to 0^+$ for $n \ge 2$, $\alpha \in (0, 1)$, and $0 \le t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_off_front_tendsto_zero {n : ℕ} (hn : 2 ≤ n)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) (hne : ‖x‖ ≠ sphereRadius n α t) :
    Filter.Tendsto (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hμ0 : 0 < 1 - α / 2 := by linarith
  have hμ1 : 1 - α / 2 < 1 := by linarith
  have hexp : 0 < α - 1 + (1 - α / 2) := by linarith
  exact (allenCahnResidual_radialLayerAnsatz_off_front_isBigO hn hα0 hα1 hx ht0 ht hne
    hμ0 hμ1).trans_tendsto (tendsto_rpow_nhdsGT_zero hexp)

end OffFrontRegimes

section OnFrontAndUnifiedConvergence

/-- Matched-interface ($\|x\| = \varphi_0(t)$) asymptotic expansion up to the leading-order
geometric discrepancy:
$\mathcal{E}(v_\varepsilon)(x, t) - \left(c_\alpha |\dot\varphi_0(t)|^\alpha -
\frac{(n - 1)\gamma'(0)}{\|x\|}\right) = O(\varepsilon^\alpha)$ as $\varepsilon \to 0^+$ for
$n \ge 2$, $\alpha \in (0, 1)$, and $0 < t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_on_front_sub_leading_isBigO {n : ℕ} (hn : 2 ≤ n)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hx_front : ‖x‖ = sphereRadius n α t) :
    (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t -
      (structuralConstantC α * |deriv (sphereRadius n α) t| ^ α -
        ((n : ℝ) - 1) * deriv standingWave 0 / ‖x‖))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ α) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hx_front.symm ▸ (sphereRadius_pos hn hα0 hα1 ht).ne')
  have hk := timeFracKernelIntegral_eq_isBigO hn hα0 hα1 ht0 ht
  have hpow : (fun ε : ℝ ↦ -(ε ^ (α - 1))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1)) :=
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0))).neg_left
  have hprod : (fun ε ↦ -(ε ^ (α - 1)) *
      (timeFracKernelIntegral n α (sphereRadius n α t) t ε +
        structuralConstantC α * ε ^ (1 - α) * |deriv (sphereRadius n α) t| ^ α))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ α) := by
    refine (hpow.mul hk).congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    calc ε ^ (α - 1) * ε
      _ = ε ^ (α - 1) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ε ^ (α - 1 + 1) := (Real.rpow_add hε (α - 1) 1).symm
      _ = ε ^ α := by ring_nf
  refine hprod.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [allenCahnResidual_radialLayerAnsatz_eq_kernel hn hα0 hα1 hε hx ht0.le ht, hx_front,
    standingWave_deriv_at_eq]
  have hcancel_pow : ε ^ (α - 1) * ε ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hε, show (α - 1) + (1 - α) = 0 by ring, Real.rpow_zero]
  calc -(ε ^ (α - 1)) *
        (timeFracKernelIntegral n α (sphereRadius n α t) t ε +
          structuralConstantC α * ε ^ (1 - α) * |deriv (sphereRadius n α) t| ^ α)
    _ = -(ε ^ (α - 1)) * timeFracKernelIntegral n α (sphereRadius n α t) t ε -
          structuralConstantC α * (ε ^ (α - 1) * ε ^ (1 - α)) *
            |deriv (sphereRadius n α) t| ^ α := by ring
    _ = -(ε ^ (α - 1)) * timeFracKernelIntegral n α (sphereRadius n α t) t ε -
          ((n : ℝ) - 1) / sphereRadius n α t * deriv standingWave 0 -
          (structuralConstantC α * |deriv (sphereRadius n α) t| ^ α -
            ((n : ℝ) - 1) * deriv standingWave 0 / sphereRadius n α t) := by
        rw [hcancel_pow]
        ring

/-- Matched-interface ($\|x\| = \varphi_0(t)$) $O(\varepsilon^\alpha)$ residual bound via the
speed cancellation identity $c_\alpha |\dot\varphi_0(t)|^\alpha =
\frac{(n - 1)\gamma'(0)}{\varphi_0(t)}$ for $n \ge 2$, $\alpha \in (0, 1)$, and
$0 < t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_on_front_isBigO {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hx_front : ‖x‖ = sphereRadius n α t) :
    (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ α) := by
  have h := allenCahnResidual_radialLayerAnsatz_on_front_sub_leading_isBigO hn hα0 hα1 ht0 ht
    hx_front
  have hcancel :
      structuralConstantC α * |deriv (sphereRadius n α) t| ^ α -
        ((n : ℝ) - 1) * deriv standingWave 0 / ‖x‖ = 0 := by
    rw [hx_front, sphereRadius_speed_cancellation hn hα0 hα1 ht, sub_self]
  simp only [hcancel, sub_zero] at h
  exact h

/-- Matched-interface ($\|x\| = \varphi_0(t)$) convergence of the PDE residual to $0$ as
$\varepsilon \to 0^+$ for $n \ge 2$, $\alpha \in (0, 1)$, and $0 < t < T_*$. -/
theorem allenCahnResidual_radialLayerAnsatz_on_front_tendsto_zero {n : ℕ} (hn : 2 ≤ n)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hx_front : ‖x‖ = sphereRadius n α t) :
    Filter.Tendsto (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (allenCahnResidual_radialLayerAnsatz_on_front_isBigO hn hα0 hα1 ht0 ht hx_front).trans_tendsto
    (tendsto_rpow_nhdsGT_zero hα0)

/-- Unified asymptotic residual bound: for all $n \ge 2$, $\alpha \in (0, 1)$, $0 < t < T_*$,
$x \neq 0$, and $\mu \in (0, 1)$, $\mathcal{E}(v_\varepsilon)(x, t) =
O(\varepsilon^{\alpha - 1 + \mu})$ as $\varepsilon \to 0^+$. -/
theorem allenCahnResidual_radialLayerAnsatz_isBigO {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (α - 1 + μ)) := by
  by_cases hfront : ‖x‖ = sphereRadius n α t
  · have h_on := allenCahnResidual_radialLayerAnsatz_on_front_isBigO hn hα0 hα1 ht0 ht hfront
    refine h_on.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hε0.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith)
  · exact allenCahnResidual_radialLayerAnsatz_off_front_isBigO hn hα0 hα1 hx ht0.le ht hfront
      hμ0 hμ1

/-- Main asymptotic residual convergence theorem: for all $n \ge 2$, $\alpha \in (0, 1)$,
$0 < t < T_*$, and $x \neq 0$, the PDE residual $\mathcal{E}(v_\varepsilon)(x, t) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem allenCahnResidual_radialLayerAnsatz_tendsto_zero {n : ℕ} (hn : 2 ≤ n) {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (ht : t < extinctionTime n α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Filter.Tendsto (fun ε ↦ allenCahnResidual α ε (radialLayerAnsatz α ε) x t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  by_cases hfront : ‖x‖ = sphereRadius n α t
  · exact allenCahnResidual_radialLayerAnsatz_on_front_tendsto_zero hn hα0 hα1 ht0 ht hfront
  · exact allenCahnResidual_radialLayerAnsatz_off_front_tendsto_zero hn hα0 hα1 hx ht0.le ht hfront

end OnFrontAndUnifiedConvergence

section BoundaryAndNondegenerateWitnesses

/-- Boundary sharpness at $t = 0$ on the initial unit circle in $\mathbb{R}^2$: for any
$\alpha \in \mathbb{R}$ and $\varepsilon > 0$, the concrete unit vector
$e_0 = (1, 0) \in \mathbb{R}^2$ has $\|e_0\| = 1$ and constant nonzero residual
$\mathcal{E}(v_\varepsilon)(e_0, 0) = -1 / \sqrt{2}$ independent of $\varepsilon$, showing why
$0 < t$ is required on the moving front. -/
theorem allenCahnResidual_dim2_at_zero_front (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 ∧
      allenCahnResidual α ε (radialLayerAnsatz α ε)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = -(1 / Real.sqrt 2) := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have hx : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  refine ⟨hnorm, ?_⟩
  rw [allenCahnResidual_radialLayerAnsatz_at_zero hε hx, hnorm, sub_self, zero_div,
    deriv_standingWave_zero]
  norm_num

/-- Joint non-degenerate witness on a genuine 2D shrinking-circle evolution at $\alpha = 1 / 2$
and $t = T_* / 2 \in (0, T_*)$, exhibiting concrete nonzero points $x_{\mathrm{on}}$,
$x_{\mathrm{in}}$, $x_{\mathrm{out}} \in \mathbb{R}^2$ realizing the matched-interface,
sub-interface, and super-interface asymptotic regimes and convergence to $0$. -/
theorem exists_nondegenerate_allenCahn_asymptotic_witness :
    ∃ (t : ℝ) (x_on x_in x_out : EuclideanSpace ℝ (Fin 2)),
      t = extinctionTime 2 (1 / 2) / 2 ∧
      t ∈ Set.Ioo 0 (extinctionTime 2 (1 / 2)) ∧
      x_on ≠ 0 ∧ x_in ≠ 0 ∧ x_out ≠ 0 ∧
      ‖x_on‖ = sphereRadius 2 (1 / 2) t ∧
      ‖x_in‖ < sphereRadius 2 (1 / 2) t ∧
      sphereRadius 2 (1 / 2) t < ‖x_out‖ ∧
      IsSuperPolySmall
        (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_in t) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) 1,
        (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_out t)
          =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ ((1 / 2 : ℝ) - 1 + μ))) ∧
      (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_on t)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (1 / 2 : ℝ)) ∧
      Filter.Tendsto
        (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_in t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto
        (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_out t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto
        (fun ε ↦ allenCahnResidual (1 / 2) ε (radialLayerAnsatz (1 / 2) ε) x_on t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hn : 2 ≤ (2 : ℕ) := le_rfl
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hT : 0 < extinctionTime 2 (1 / 2) := extinctionTime_pos hn hα0 hα1
  let t : ℝ := extinctionTime 2 (1 / 2) / 2
  have ht0 : 0 < t := div_pos hT zero_lt_two
  have ht : t < extinctionTime 2 (1 / 2) := by
    dsimp [t]
    linarith
  let r : ℝ := sphereRadius 2 (1 / 2) t
  have hr_pos : 0 < r := sphereRadius_pos hn hα0 hα1 ht
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single, norm_one]
  let x_on : EuclideanSpace ℝ (Fin 2) := r • e₀
  let x_in : EuclideanSpace ℝ (Fin 2) := (r / 2) • e₀
  let x_out : EuclideanSpace ℝ (Fin 2) := (2 * r) • e₀
  have hnorm_on : ‖x_on‖ = r := by
    dsimp [x_on]
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hnorm_in : ‖x_in‖ = r / 2 := by
    dsimp [x_in]
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  have hnorm_out : ‖x_out‖ = 2 * r := by
    dsimp [x_out]
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  have hx_on : x_on ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_on]; exact hr_pos.ne')
  have hx_in : x_in ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_in]; positivity)
  have hx_out : x_out ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_out]; positivity)
  have hlt_in : ‖x_in‖ < r := by
    rw [hnorm_in]
    linarith
  have hgt_out : r < ‖x_out‖ := by
    rw [hnorm_out]
    linarith
  refine ⟨t, x_on, x_in, x_out, rfl, ⟨ht0, ht⟩, hx_on, hx_in, hx_out, hnorm_on, hlt_in,
    hgt_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSuperPolySmall_allenCahnResidual_of_lt hn hα0 hα1 hx_in ht0.le ht hlt_in
  · intro μ hμ
    exact allenCahnResidual_radialLayerAnsatz_of_gt_isBigO hn hα0 hα1 ht0.le ht hgt_out hμ.1 hμ.2
  · exact allenCahnResidual_radialLayerAnsatz_on_front_isBigO hn hα0 hα1 ht0 ht hnorm_on
  · exact allenCahnResidual_radialLayerAnsatz_tendsto_zero hn hα0 hα1 ht0 ht hx_in
  · exact allenCahnResidual_radialLayerAnsatz_tendsto_zero hn hα0 hα1 ht0 ht hx_out
  · exact allenCahnResidual_radialLayerAnsatz_tendsto_zero hn hα0 hα1 ht0 ht hx_on

end BoundaryAndNondegenerateWitnesses

end Papers.arxiv_2402_05250
