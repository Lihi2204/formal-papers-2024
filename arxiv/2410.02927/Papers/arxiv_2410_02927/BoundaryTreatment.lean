module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02927.IMEXScheme

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor

/-!
# Boundary Treatment for High-Order IMEX Runge–Kutta Schemes

Formalizes the general IMEX Runge–Kutta boundary treatment methodology of V. González-Tabernero,
J. G. López-Salas, M. J. Castro-Díaz, and J. A. García-Rodríguez,
*Boundary Treatment for High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for
Multidimensional Nonlinear Parabolic PDEs* (`arXiv:2410.02927`,
`main.tex`), covering:

1. **Time-parameterized Taylor approximation**: `timeParamTaylor`, the first-order increment bound,
   the $\mathcal{O}(\tau^2)$ bivariate chain-rule expansion, and the arbitrary-order
   $\mathcal{O}(\tau^m)$ composition remainder bound.
2. **Stages 1–3 boundary PDE elimination and $\mathcal{O}(\tau^2)$ derivative approximations**:
   exact algebraic PDE elimination formulas (`stage1_pde_elim`, `stage2_pde_elim`,
   `stage3_pde_elim_step`, `stage3_pde_elim`) and $\mathcal{O}(\tau^2)$ stage spatial-derivative
   approximations (`stage1_ux_approx_isBigO`, `stage2_ux_approx_isBigO`,
   `stage3_ux_approx_isBigO`).
3. **General intermediate-stage derivative decomposition and Taylor difference cancellation**:
   exact algebraic decomposition `imex_stage_deriv_decomp` for any node-consistent DIRK–explicit
   IMEX tableau, plus the Taylor difference expansion `timeParamTaylor_stage_diff` and its
   vanishing at $k = 2$ (`timeParamTaylor_stage_diff_two`).
4. **Order-3 quadrature and $\mathcal{O}(\tau^4)$ boundary readout accuracy**:
   `butcher_quadrature_orderThree_isBigO` and `boundary_treatment_readout_isBigO`, together with a
   concrete non-vacuity instantiation on `convHeat1DSol 0.1 (-1)` ($C = 0.1$, $D = 2$) and
   witnesses documenting statement discrepancies in intermediate source equations.

## Main declarations

- `timeParamTaylor`, `timeParamTaylor_zero`, `timeParamTaylor_one`, `timeParamTaylor_two`,
  `timeParamTaylor_sub_isBigO`, `prop_approximation_tnl_isBigO`,
  `prop_approximation_tnl_taylor_isBigO`, `prop_approximation_tnl_taylor_isBigO_of_contDiffOn`,
  `timeParamTaylor_comp_sub_isBigO`.
- `stage1_pde_elim`, `stage1_ux_approx_isBigO`, `stage2_pde_elim`, `stage2_ux_approx_isBigO`,
  `stage3_pde_elim_step`, `stage3_pde_elim`, `stage3_ux_approx_isBigO`.
- `trueIMEXStageDeriv`, `thm35ApproxStageDeriv`, `imex_stage_deriv_decomp`,
  `timeParamTaylor_stage_diff`, `timeParamTaylor_stage_diff_two`, `thm35_stage_deriv_isBigO`,
  `remark36_stage_deriv_isBigO`.
- `butcher_quadrature_orderThree_isBigO`, `boundary_treatment_readout_isBigO`,
  `convHeat1DSol_boundary_treatment_witness`, `convHeat1DSol_ux_approx_witness`,
  `stage3_line488_erratum_witness`, `stage3_lines492_493_erratum_witness`,
  `imex_stage_deriv_decomp_a10_sharpness`.

## Source correspondence

- `main.tex` (`arXiv:2410.02927`):
  - Section 3 (`\label{sec:bt_gt}`):
    - Proposition 3.1 (`\label{approximation_tnl}`, lines 312–323):
      `prop_approximation_tnl_isBigO`, `prop_approximation_tnl_taylor_isBigO`,
      `prop_approximation_tnl_taylor_isBigO_of_contDiffOn`.
    - Remark 3.2 (lines 325–327): `timeParamTaylor`, `timeParamTaylor_comp_sub_isBigO`.
    - Section 3.1 (`\label{subsec:IMEX_gen_stage1}`, lines 329–371): `stage1_pde_elim`,
      `stage1_ux_approx_isBigO`.
    - Section 3.2 (`\label{subsec:IMEX_gen_stage2}`, lines 407–444): `stage2_pde_elim`,
      `stage2_ux_approx_isBigO`.
    - Theorem 3.5 (`\label{theo:aproximacionetapaintermedia}`, lines 445–474):
      `trueIMEXStageDeriv`, `thm35ApproxStageDeriv`, `imex_stage_deriv_decomp`,
      `timeParamTaylor_stage_diff`, `thm35_stage_deriv_isBigO`.
    - Remark 3.6 (lines 476–478): `timeParamTaylor_stage_diff_two`, `remark36_stage_deriv_isBigO`.
    - Section 3.3 (`\label{subsec:IMEX_gen_stage3}`, lines 480–507): `stage3_pde_elim_step`,
      `stage3_pde_elim`, `stage3_ux_approx_isBigO`.

-/

@[expose] public section

open Filter NumericalAnalysis Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_02927

section TaylorApproximation

private lemma tendsto_add_mul_nhds (x c : ℝ) : Tendsto (fun τ : ℝ ↦ x + c * τ) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (fun τ : ℝ ↦ x + c * τ) :=
    continuous_const.add (continuous_const.mul continuous_id)
  simpa using hc.tendsto 0

/-- Order-`n` time-parameterized Taylor polynomial
$\sum_{r=0}^{n-1} \frac{1}{r!} g^{(r)}(t) \tau^r$ at base time `t` with increment `τ`. -/
noncomputable def timeParamTaylor (n : ℕ) (g : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r g t) * τ ^ r

/-- Definitional unfolding of `timeParamTaylor`. -/
lemma timeParamTaylor_def (n : ℕ) (g : ℝ → ℝ) :
    timeParamTaylor n g =
      fun t τ ↦ ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r g t) * τ ^ r := rfl

/-- Evaluation formula for `timeParamTaylor`. -/
@[simp, grind =] lemma timeParamTaylor_apply (n : ℕ) (g : ℝ → ℝ) (t τ : ℝ) :
    timeParamTaylor n g t τ =
      ∑ r ∈ Finset.range n, ((r.factorial : ℝ)⁻¹ * iteratedDeriv r g t) * τ ^ r := rfl

/-- Order-0 time-parameterized Taylor polynomial vanishes identically. -/
theorem timeParamTaylor_zero (g : ℝ → ℝ) (t τ : ℝ) : timeParamTaylor 0 g t τ = 0 := by
  simp

/-- Order-1 time-parameterized Taylor polynomial evaluates to `g t`. -/
theorem timeParamTaylor_one (g : ℝ → ℝ) (t τ : ℝ) : timeParamTaylor 1 g t τ = g t := by
  simp

/-- Order-2 time-parameterized Taylor polynomial evaluates to `g t + deriv g t * τ`. -/
theorem timeParamTaylor_two (g : ℝ → ℝ) (t τ : ℝ) :
    timeParamTaylor 2 g t τ = g t + deriv g t * τ := by
  simp [Finset.sum_range_succ, iteratedDeriv_one]

/-- Taylor remainder bound for `timeParamTaylor m g t τ`: whenever `1 ≤ m` and `g` is $C^m$ at
`t`, `g (t + τ) - timeParamTaylor m g t τ = O(τ^m)` as `τ → 0`. -/
theorem timeParamTaylor_sub_isBigO {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (t : ℝ)
    (hg : ContDiffAt ℝ m g t) :
    (fun τ ↦ g (t + τ) - timeParamTaylor m g t τ) =O[𝓝 0] (fun τ ↦ τ ^ m) := by
  cases m with
  | zero => omega
  | succ N =>
    obtain ⟨u, hu_nhds, hu_cd⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
    let s : Set ℝ := Metric.ball t δ
    have hcd_s : ContDiffOn ℝ (N + 1) g s := hu_cd.mono hball
    have ht_s : t ∈ s := Metric.mem_ball_self hδ
    have hs_open : IsOpen s := Metric.isOpen_ball
    have htay_w := taylor_isLittleO (convex_ball t δ) ht_s hcd_s
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds t hδ)] at htay_w
    have htay : (fun y : ℝ ↦ g y - taylorWithinEval g N s t y) =O[𝓝 t]
        (fun y ↦ (y - t) ^ (N + 1)) := by
      refine (htay_w.isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
        (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) g t))).congr_left fun y ↦ ?_
      rw [taylorWithinEval_succ, iteratedDerivWithin_of_isOpen hs_open ht_s, smul_eq_mul,
        Nat.factorial_succ]
      push_cast; ring
    have hpow : (fun τ : ℝ ↦ (t + τ - t) ^ (N + 1)) =O[𝓝 0] (fun τ ↦ τ ^ (N + 1)) := by
      simpa [add_sub_cancel_left] using
        Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ (N + 1)) (𝓝 0)
    refine ((htay.comp_tendsto (by simpa using tendsto_add_mul_nhds t 1)).trans hpow).congr_left
      fun τ ↦ ?_
    simp only [Function.comp_apply, taylor_within_apply, timeParamTaylor_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [iteratedDerivWithin_of_isOpen hs_open ht_s, add_sub_cancel_left, smul_eq_mul]; ring

private lemma contDiffAt_one_shift_sub_isBigO {g : ℝ → ℝ} (c t : ℝ) (hg : ContDiffAt ℝ 1 g t) :
    (fun τ : ℝ ↦ g (t + c * τ) - g t) =O[𝓝 0] id := by
  have hlin : ContDiffAt ℝ 1 (fun s : ℝ ↦ t + c * s) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hgt : ContDiffAt ℝ 1 g (t + c * 0) := by simpa using hg
  have hcomp : ContDiffAt ℝ 1 (fun s : ℝ ↦ g (t + c * s)) 0 := hgt.comp 0 hlin
  refine (timeParamTaylor_sub_isBigO (m := 1) le_rfl 0 hcomp).congr (fun _ ↦ ?_) (fun _ ↦ ?_)
  · simp
  · simp

/-- First-order increment approximation: for `H : ℝ → ℝ → ℝ` $C^1$ at `(z t, t)` and `z : ℝ → ℝ`
$C^1$ at `t`, `H (z (t + τ)) (t + τ) - H (z t) t = O(τ)` as `τ → 0`. -/
theorem prop_approximation_tnl_isBigO {H : ℝ → ℝ → ℝ} {z : ℝ → ℝ} (t : ℝ)
    (hH : ContDiffAt ℝ 1 (Function.uncurry H) (z t, t)) (hz : ContDiffAt ℝ 1 z t) :
    (fun τ ↦ H (z (t + τ)) (t + τ) - H (z t) t) =O[𝓝 0] id := by
  have hp : ContDiffAt ℝ 1 (fun s : ℝ ↦ (z s, s)) t := hz.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ 1 (fun s ↦ H (z s) s) t :=
    ContDiffAt.comp (g := Function.uncurry H) (f := fun s ↦ (z s, s)) t hH hp
  refine (timeParamTaylor_sub_isBigO (m := 1) le_rfl t hg).congr (fun _ ↦ ?_) (fun _ ↦ ?_)
  · simp
  · simp

/-- Second-order chain-rule Taylor expansion: for `H : ℝ → ℝ → ℝ` $C^2$ at `(z t, t)` and
`z : ℝ → ℝ` $C^2$ at `t`, `H (z (t + τ)) (t + τ)` agrees with its linear chain-rule Taylor
expansion at `t` up to `O(τ^2)` as `τ → 0`. -/
theorem prop_approximation_tnl_taylor_isBigO {H : ℝ → ℝ → ℝ} {z : ℝ → ℝ} (t : ℝ)
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (z t, t)) (hz : ContDiffAt ℝ 2 z t) :
    (fun τ ↦ H (z (t + τ)) (t + τ) - (H (z t) t +
      (deriv (fun s ↦ H (z t) s) t + deriv (fun w ↦ H w t) (z t) * deriv z t) * τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ H (z s) s
  have hp : ContDiffAt ℝ 2 (fun s : ℝ ↦ (z s, s)) t := hz.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ 2 g t :=
    ContDiffAt.comp (g := Function.uncurry H) (f := fun s ↦ (z s, s)) t hH hp
  have hφ : DifferentiableAt ℝ (Function.uncurry H) (z t, t) := hH.differentiableAt (by decide)
  have hzdiff : DifferentiableAt ℝ z t := hz.differentiableAt (by decide)
  have hcomp : HasDerivAt g (fderiv ℝ (Function.uncurry H) (z t, t) (deriv z t, 1)) t :=
    hφ.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (z s, s)) t
      (hzdiff.hasDerivAt.prodMk (hasDerivAt_id' t))
  have ht_deriv : HasDerivAt (fun s ↦ H (z t) s)
      (fderiv ℝ (Function.uncurry H) (z t, t) (0, 1)) t :=
    hφ.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (z t, s)) t
      ((hasDerivAt_const t (z t)).prodMk (hasDerivAt_id' t))
  have hw_deriv : HasDerivAt (fun w ↦ H w t)
      (fderiv ℝ (Function.uncurry H) (z t, t) (1, 0)) (z t) :=
    hφ.hasFDerivAt.comp_hasDerivAt (f := fun w ↦ (w, t)) (z t)
      ((hasDerivAt_id' (z t)).prodMk (hasDerivAt_const (z t) t))
  have hchain : deriv g t =
      deriv (fun s ↦ H (z t) s) t + deriv (fun w ↦ H w t) (z t) * deriv z t := by
    rw [hcomp.deriv, ht_deriv.deriv, hw_deriv.deriv]
    have hsplit : (deriv z t, (1 : ℝ)) = (0, 1) + deriv z t • (1, 0) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]; ring
  refine (timeParamTaylor_sub_isBigO (m := 2) (by decide) t hg).congr_left fun τ ↦ ?_
  dsimp only [g]
  rw [timeParamTaylor_two, hchain]

/-- Bounded-domain specialization of `prop_approximation_tnl_taylor_isBigO` for `H` $C^2$ on
`Ω ×ˢ Set.Icc 0 T` and `z` $C^2$ on `Set.Icc 0 T` at any interior point `t ∈ Set.Ioo 0 T` with
`z t ∈ interior Ω`. -/
theorem prop_approximation_tnl_taylor_isBigO_of_contDiffOn {Ω : Set ℝ} {T : ℝ}
    {H : ℝ → ℝ → ℝ} {z : ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 (Function.uncurry H) (Ω ×ˢ Set.Icc 0 T))
    (hz : ContDiffOn ℝ 2 z (Set.Icc 0 T)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) (hzt : z t ∈ interior Ω) :
    (fun τ ↦ H (z (t + τ)) (t + τ) - (H (z t) t +
      (deriv (fun s ↦ H (z t) s) t + deriv (fun w ↦ H w t) (z t) * deriv z t) * τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 2) := by
  have hnhds_t : Set.Icc 0 T ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Icc_self
  have hnhds_prod : (Ω ×ˢ Set.Icc 0 T) ∈ 𝓝 (z t, t) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hzt) hnhds_t
  exact prop_approximation_tnl_taylor_isBigO t (hH.contDiffAt hnhds_prod) (hz.contDiffAt hnhds_t)

/-- Arbitrary-order Taylor expansion for compositions `s ↦ H (z s) s`: whenever `1 ≤ m` and `H`,
`z` are $C^m$ at `(z t, t)` and `t`, the order-`m` `timeParamTaylor` polynomial approximates
`H (z (t + τ)) (t + τ)` up to `O(τ^m)` as `τ → 0`. -/
theorem timeParamTaylor_comp_sub_isBigO {m : ℕ} (hm : 1 ≤ m) {H : ℝ → ℝ → ℝ} {z : ℝ → ℝ} (t : ℝ)
    (hH : ContDiffAt ℝ m (Function.uncurry H) (z t, t)) (hz : ContDiffAt ℝ m z t) :
    (fun τ ↦ H (z (t + τ)) (t + τ) - timeParamTaylor m (fun s ↦ H (z s) s) t τ)
      =O[𝓝 0] (fun τ ↦ τ ^ m) :=
  timeParamTaylor_sub_isBigO hm t
    (ContDiffAt.comp (g := Function.uncurry H) (f := fun s ↦ (z s, s)) t hH
      (hz.prodMk contDiffAt_id))

end TaylorApproximation

/-! ### 3. Stages 1, 2, and 3 Boundary Treatment Algebra and Derivative Approximations -/

section StagesOneTwoThree

/-- Stage 1 algebraic PDE elimination: solving the Stage 1 equation `(u1 - un) / (γ * τ) = ξ0 + ψ1`
together with `ψ1 = ut1 - ξ1` yields both the Stage 1 boundary update and the explicit flux `ξ1`
for downstream stages. -/
theorem stage1_pde_elim {γ τ un u1 ξ0 ξ1 ψ1 ut1 : ℝ} (hγ : γ ≠ 0) (hτ : τ ≠ 0)
    (hstage1 : (u1 - un) / (γ * τ) = ξ0 + ψ1) (hpde1 : ψ1 = ut1 - ξ1) :
    u1 = un + γ * τ * (ξ0 + ut1 - ξ1) ∧ ξ1 = ξ0 + ut1 - (u1 - un) / (γ * τ) := by
  have hγτ : γ * τ ≠ 0 := mul_ne_zero hγ hτ
  rw [hpde1, div_eq_iff hγτ] at hstage1
  refine ⟨by linarith, ?_⟩
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  field_simp
  linarith

/-- Stage 1 spatial-derivative approximation: freezing `ψx (t + γ * τ)` at `t` in the Stage 1
derivative relation `ux1 τ = ux0 + γ * τ * (ξx0 + ψx (t + γ * τ))` incurs an $\mathcal{O}(\tau^2)$
error for $C^1$ diffusive flux `ψx`. -/
theorem stage1_ux_approx_isBigO {γ ux0 ξx0 t : ℝ} {ux1 ψx : ℝ → ℝ}
    (hux1 : ∀ τ, ux1 τ = ux0 + γ * τ * (ξx0 + ψx (t + γ * τ))) (hψ : ContDiff ℝ 1 ψx) :
    (fun τ ↦ ux1 τ - (ux0 + γ * τ * (ξx0 + ψx t))) =O[𝓝 0] (fun τ ↦ τ ^ 2) := by
  have hlin : (fun τ : ℝ ↦ γ * τ) =O[𝓝 0] id :=
    (Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝 0)).const_mul_left γ
  refine (hlin.mul (contDiffAt_one_shift_sub_isBigO γ t hψ.contDiffAt)).congr ?_ ?_
  · intro τ; simp only [hux1 τ]; ring
  · intro τ; simp [sq]

/-- Stage 2 algebraic PDE elimination: eliminating `ψ1`, `ψ2`, and `ξ1` from Stages 1 and 2 gives
the Stage 2 boundary update equation as well as the solved expression for `ξ2`. -/
theorem stage2_pde_elim {γ α1 τ un u1 u2 ξ0 ξ1 ξ2 ψ1 ψ2 ut1 ut2 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0)
    (hstage1 : (u1 - un) / (γ * τ) = ξ0 + ψ1)
    (hstage2 : (u2 - un) / τ = ((1 + γ) / 2 - α1) * ξ0 + α1 * ξ1 +
      ((1 - γ) / 2) * ψ1 + γ * ψ2)
    (hpde1 : ψ1 = ut1 - ξ1) (hpde2 : ψ2 = ut2 - ξ2) :
    (u2 - un) / τ = α1 * ut1 + γ * ut2 +
      ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) + γ * ξ0 - γ * ξ2 ∧
    ξ2 = (α1 / γ) * ut1 + ut2 +
      ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ)) + ξ0 - (u2 - un) / (γ * τ) := by
  obtain ⟨_, hξ1⟩ := stage1_pde_elim hγ hτ hstage1 hpde1
  have hu2 : (u2 - un) / τ = α1 * ut1 + γ * ut2 +
      ((1 - γ) / 2 - α1) * ((u1 - un) / (γ * τ)) + γ * ξ0 - γ * ξ2 := by
    rw [hstage2, hpde1, hpde2, hξ1]
    ring
  refine ⟨hu2, ?_⟩
  rw [div_eq_iff hτ] at hu2
  field_simp at hu2 ⊢
  linarith

private lemma tau_mul_shift_isBigO {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a c t : ℝ) :
    (fun τ ↦ τ * (a * (g (t + c * τ) - g t))) =O[𝓝 0] (fun τ ↦ τ ^ 2) :=
  ((Asymptotics.isBigO_refl id (𝓝 0)).mul
    ((contDiffAt_one_shift_sub_isBigO c t hg.contDiffAt).const_mul_left a)).congr_right fun τ ↦ by
    simp [sq]

/-- Stage 2 spatial-derivative approximation: the Stage 2 extrapolation
`ux0 + ((1 + γ) / 2) * ((ux1 τ - ux0) / γ)` agrees with the exact Stage 2 spatial derivative
`ux2 τ` up to $\mathcal{O}(\tau^2)$ for $C^1$ stage fluxes `ξx`, `ψx` whenever `γ ≠ 0`. -/
theorem stage2_ux_approx_isBigO {γ α1 ux0 t : ℝ} (hγ : γ ≠ 0) {ux1 ux2 ξx ψx : ℝ → ℝ}
    (hux1 : ∀ τ, ux1 τ = ux0 + γ * τ * (ξx t + ψx (t + γ * τ)))
    (hux2 : ∀ τ, ux2 τ = ux0 + τ * (((1 + γ) / 2 - α1) * ξx t + α1 * ξx (t + γ * τ) +
      ((1 - γ) / 2) * ψx (t + γ * τ) + γ * ψx (t + (1 + γ) / 2 * τ)))
    (hξ : ContDiff ℝ 1 ξx) (hψ : ContDiff ℝ 1 ψx) :
    (fun τ ↦ ux2 τ - (ux0 + ((1 + γ) / 2) * ((ux1 τ - ux0) / γ))) =O[𝓝 0] (fun τ ↦ τ ^ 2) := by
  have h1 := tau_mul_shift_isBigO hξ α1 γ t
  have h2 := tau_mul_shift_isBigO hψ γ ((1 + γ) / 2) t
  have h3 := tau_mul_shift_isBigO hψ γ γ t
  refine ((h1.add h2).sub h3).congr_left fun τ ↦ ?_
  rw [hux2 τ, hux1 τ]
  field_simp
  ring

/-- Intermediate PDE substitution step at Stage 3: replacing `ψ_i = ut_i - ξ_i` for `i = 1, 2, 3`
in the Stage 3 equation yields the linear combination in `ut_1, ut_2, ut_3` and `ξ_1, ξ_2, ξ_3`. -/
theorem stage3_pde_elim_step {γ α2 β1 β2 τ un u3 ξ1 ξ2 ξ3 ψ1 ψ2 ψ3 ut1 ut2 ut3 : ℝ}
    (hstage3 : (u3 - un) / τ = (1 - α2) * ξ1 + α2 * ξ2 + β1 * ψ1 + β2 * ψ2 + γ * ψ3)
    (hpde1 : ψ1 = ut1 - ξ1) (hpde2 : ψ2 = ut2 - ξ2) (hpde3 : ψ3 = ut3 - ξ3) :
    (u3 - un) / τ = β1 * ut1 + β2 * ut2 + γ * ut3 -
      (α2 + β1 - 1) * ξ1 - (β2 - α2) * ξ2 - γ * ξ3 := by
  rw [hstage3, hpde1, hpde2, hpde3]
  ring

/-- Full Stage 3 algebraic PDE elimination: eliminating `ξ1` and `ξ2` via Stages 1 and 2 under
`β1 + β2 + γ = 1` produces the eliminated Stage 3 boundary equation. -/
theorem stage3_pde_elim {γ α1 α2 β1 β2 τ un u1 u2 u3 ξ0 ξ1 ξ2 ξ3 ψ1 ψ2 ψ3 ut1 ut2 ut3 : ℝ}
    (hγ : γ ≠ 0) (hτ : τ ≠ 0) (hβ : β1 + β2 + γ = 1)
    (hstage1 : (u1 - un) / (γ * τ) = ξ0 + ψ1)
    (hstage2 : (u2 - un) / τ = ((1 + γ) / 2 - α1) * ξ0 + α1 * ξ1 +
      ((1 - γ) / 2) * ψ1 + γ * ψ2)
    (hstage3 : (u3 - un) / τ = (1 - α2) * ξ1 + α2 * ξ2 + β1 * ψ1 + β2 * ψ2 + γ * ψ3)
    (hpde1 : ψ1 = ut1 - ξ1) (hpde2 : ψ2 = ut2 - ξ2) (hpde3 : ψ3 = ut3 - ξ3) :
    (u3 - un) / τ = (1 - α2 - (β2 - α2) * (α1 / γ)) * ut1 + α2 * ut2 + γ * ut3 +
      (α2 + β1 - 1) * ((u1 - un) / (γ * τ)) +
      (β2 - α2) * ((u2 - un) / (γ * τ) - ((1 - γ) / 2 - α1) * ((u1 - un) / (γ ^ 2 * τ))) +
      γ * ξ0 - γ * ξ3 := by
  obtain ⟨_, hξ1⟩ := stage1_pde_elim hγ hτ hstage1 hpde1
  obtain ⟨_, hξ2⟩ := stage2_pde_elim hγ hτ hstage1 hstage2 hpde1 hpde2
  have hstep := stage3_pde_elim_step hstage3 hpde1 hpde2 hpde3
  rw [hstep, hξ1, hξ2]
  have hβ1 : β1 = 1 - β2 - γ := by linarith
  rw [hβ1]
  field_simp
  ring

/-- Stage 3 spatial-derivative approximation: under `β1 + β2 + γ = 1` and `γ ≠ 0`, the Stage 3
extrapolation `ux0 + (ux1 τ - ux0) / γ` agrees with `ux3 τ` up to $\mathcal{O}(\tau^2)$ for
$C^1$ stage fluxes `ξx`, `ψx`. -/
theorem stage3_ux_approx_isBigO {γ α2 β1 β2 ux0 t : ℝ} (hγ : γ ≠ 0)
    (hβ : β1 + β2 + γ = 1) {ux1 ux3 ξx ψx : ℝ → ℝ}
    (hux1 : ∀ τ, ux1 τ = ux0 + γ * τ * (ξx t + ψx (t + γ * τ)))
    (hux3 : ∀ τ, ux3 τ = ux0 + τ * ((1 - α2) * ξx (t + γ * τ) +
      α2 * ξx (t + (1 + γ) / 2 * τ) +
      β1 * ψx (t + γ * τ) + β2 * ψx (t + (1 + γ) / 2 * τ) + γ * ψx (t + τ)))
    (hξ : ContDiff ℝ 1 ξx) (hψ : ContDiff ℝ 1 ψx) :
    (fun τ ↦ ux3 τ - (ux0 + (ux1 τ - ux0) / γ)) =O[𝓝 0] (fun τ ↦ τ ^ 2) := by
  have h1 := tau_mul_shift_isBigO hξ (1 - α2) γ t
  have h2 := tau_mul_shift_isBigO hξ α2 ((1 + γ) / 2) t
  have h3 := tau_mul_shift_isBigO hψ (β1 - 1) γ t
  have h4 := tau_mul_shift_isBigO hψ β2 ((1 + γ) / 2) t
  have h5 : (fun τ ↦ τ * (γ * (ψx (t + τ) - ψx t))) =O[𝓝 0] (fun τ ↦ τ ^ 2) :=
    (tau_mul_shift_isBigO hψ γ 1 t).congr_left fun τ ↦ by simp only [one_mul]
  refine ((((h1.add h2).add h3).add h4).add h5).congr_left fun τ ↦ ?_
  rw [hux3 τ, hux1 τ]
  have hβ1 : β1 = 1 - β2 - γ := by linarith
  rw [hβ1]
  field_simp
  ring

end StagesOneTwoThree

/-! ### 4. Intermediate-Stage Derivative Decomposition and Taylor Difference Formula -/

section IntermediateStageDecomp

/-- Exact differentiated IMEX stage value
$u_x^{n,i} = u_x^{n,0} + \tau \sum_{j=0}^{i-1} \tilde{a}_{ij}\xi_x(t^{n,j}) +
\tau \sum_{j=0}^i a_{ij}\psi_x(t^{n,j})$. -/
noncomputable def trueIMEXStageDeriv {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) (t τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  ux0 + τ *
    (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξx (t + T.explicit.nodes j * τ) +
     ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψx (t + T.implicit.nodes j * τ))

lemma trueIMEXStageDeriv_def {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) :
    trueIMEXStageDeriv T ux0 ξx ψx = fun t τ i ↦
      ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
        T.explicit.matrix i j * ξx (t + T.explicit.nodes j * τ) +
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          T.implicit.matrix i j * ψx (t + T.implicit.nodes j * τ)) := rfl

@[simp, grind =] lemma trueIMEXStageDeriv_apply {s : ℕ} (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) (t τ : ℝ) (i : Fin (s + 1)) :
    trueIMEXStageDeriv T ux0 ξx ψx t τ i =
      ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i),
        T.explicit.matrix i j * ξx (t + T.explicit.nodes j * τ) +
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          T.implicit.matrix i j * ψx (t + T.implicit.nodes j * τ)) := rfl

/-- Order-`k` intermediate-stage derivative formula from Theorem 3.5, approximating
`trueIMEXStageDeriv` via `(u_x^{n,1} - u_x^{n,0}) / (c_1 τ)` and `(k - 1)`-st order Taylor
expansions at `t`. -/
noncomputable def thm35ApproxStageDeriv {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) (t τ : ℝ) (i : Fin (s + 1)) : ℝ :=
  let ux1 := trueIMEXStageDeriv T ux0 ξx ψx t τ 1
  ux0 + τ * (T.implicit.nodes i * ((ux1 - ux0) / (T.implicit.nodes 1 * τ)) +
    ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
      (timeParamTaylor (k - 1) ξx t (T.explicit.nodes j * τ) - ξx t) +
    ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
      ∑ r ∈ Finset.range (k - 1),
        (τ ^ r / (r.factorial : ℝ)) *
          (T.implicit.nodes j ^ r - T.implicit.nodes 1 ^ r) * iteratedDeriv r ψx t)

lemma thm35ApproxStageDeriv_def {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) :
    thm35ApproxStageDeriv k T ux0 ξx ψx = fun t τ i ↦
      let ux1 := trueIMEXStageDeriv T ux0 ξx ψx t τ 1
      ux0 + τ * (T.implicit.nodes i * ((ux1 - ux0) / (T.implicit.nodes 1 * τ)) +
        ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
          (timeParamTaylor (k - 1) ξx t (T.explicit.nodes j * τ) - ξx t) +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
          ∑ r ∈ Finset.range (k - 1),
            (τ ^ r / (r.factorial : ℝ)) *
              (T.implicit.nodes j ^ r - T.implicit.nodes 1 ^ r) * iteratedDeriv r ψx t) := rfl

@[simp, grind =] lemma thm35ApproxStageDeriv_apply {s : ℕ} (k : ℕ) (T : IMEXButcherTableau (s + 1))
    (ux0 : ℝ) (ξx ψx : ℝ → ℝ) (t τ : ℝ) (i : Fin (s + 1)) :
    thm35ApproxStageDeriv k T ux0 ξx ψx t τ i =
      let ux1 := trueIMEXStageDeriv T ux0 ξx ψx t τ 1
      ux0 + τ * (T.implicit.nodes i * ((ux1 - ux0) / (T.implicit.nodes 1 * τ)) +
        ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j *
          (timeParamTaylor (k - 1) ξx t (T.explicit.nodes j * τ) - ξx t) +
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
          ∑ r ∈ Finset.range (k - 1),
            (τ ^ r / (r.factorial : ℝ)) *
              (T.implicit.nodes j ^ r - T.implicit.nodes 1 ^ r) * iteratedDeriv r ψx t) := rfl

/-- Algebraic decomposition of the `i`-th stage spatial derivative for any node-consistent
DIRK–explicit IMEX Butcher tableau `T : IMEXButcherTableau (s + 1)` satisfying
`T.implicit.nodes 1 ≠ 0` and `T.implicit.matrix 1 0 = 0 ∨ ψBar 1 = ψBar 0` (in particular every
intermediate stage `1 ≤ i.1`). Expresses `uxi` in terms of `(ux1 - ux0) / (c₁ * τ)` and Taylor
differences of the stage fluxes relative to `ξx0` and `ψBar 1`. -/
theorem imex_stage_deriv_decomp {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hNC : T.IsNodeConsistent) (hDIRK : T.IsDIRKExplicit) (hS : 1 ≤ s)
    (hc1 : T.implicit.nodes 1 ≠ 0) {ξBar ψBar : Fin (s + 1) → ℝ}
    (ha10 : T.implicit.matrix 1 0 = 0 ∨ ψBar 1 = ψBar 0)
    {τ ux0 ux1 uxi ξx0 : ℝ} (hτ : τ ≠ 0) (i : Fin (s + 1))
    (hux1 : ux1 = ux0 + τ * (T.explicit.matrix 1 0 * ξx0 +
      T.implicit.matrix 1 0 * ψBar 0 + T.implicit.matrix 1 1 * ψBar 1))
    (huxi : uxi = ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξBar j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψBar j)) :
    uxi = ux0 + τ * (T.implicit.nodes i * ((ux1 - ux0) / (T.implicit.nodes 1 * τ)) +
      ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * (ξBar j - ξx0) +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (ψBar j - ψBar 1)) := by
  have h1val : (1 : Fin (s + 1)).1 = 1 := by
    change 1 % (s + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hexpl1 : T.explicit.matrix 1 0 = T.implicit.nodes 1 := by
    rw [hNC.2.2.apply 1, hNC.2.1 1]
    refine (Finset.sum_eq_single (0 : Fin (s + 1)) (fun j _ hj ↦ ?_) (by simp)).symm
    have h1j : (1 : Fin (s + 1)) ≤ j := Fin.le_def.mpr <| by
      rw [h1val]; exact Nat.pos_of_ne_zero fun hz ↦ hj (Fin.ext hz)
    exact hDIRK.2 1 j h1j
  have himpl1 : T.implicit.matrix 1 0 + T.implicit.matrix 1 1 = T.implicit.nodes 1 := by
    rw [hNC.1 1]
    have hsub : (∑ j : Fin (s + 1), T.implicit.matrix 1 j) =
        ∑ j ∈ ({0, 1} : Finset (Fin (s + 1))), T.implicit.matrix 1 j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1lt : (1 : Fin (s + 1)) < j := Fin.lt_def.mpr <| by
        rw [h1val]
        have hj0 : j.1 ≠ 0 := fun hz ↦ hj.1 (Fin.ext hz)
        have hj1 : j.1 ≠ 1 := fun hz ↦ hj.2 (Fin.ext (hz.trans h1val.symm))
        omega
      exact hDIRK.1 1 j h1lt
    have h01 : (0 : Fin (s + 1)) ≠ 1 := fun h ↦ by
      have := congrArg Fin.val h; rw [Fin.val_zero, h1val] at this; exact Nat.zero_ne_one this
    rw [hsub, Finset.sum_pair h01]
  have hux1_simp : (ux1 - ux0) / (T.implicit.nodes 1 * τ) = ξx0 + ψBar 1 := by
    have himp_val : T.implicit.matrix 1 0 * ψBar 0 + T.implicit.matrix 1 1 * ψBar 1 =
        T.implicit.nodes 1 * ψBar 1 := by
      rcases ha10 with h0 | hψ
      · rw [h0, zero_mul, zero_add, ← himpl1, h0, zero_add]
      · rw [hψ, ← add_mul, himpl1]
    rw [hux1, add_sub_cancel_left, hexpl1, add_assoc, himp_val, ← mul_add, ← mul_assoc,
      mul_comm τ (T.implicit.nodes 1), mul_div_cancel_left₀ _ (mul_ne_zero hc1 hτ)]
  have hexpl_row : ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j =
      T.implicit.nodes i := by
    rw [hNC.2.2.apply i, hNC.2.1 i]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hij : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact hDIRK.2 i j hij
  have himpl_row : ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j =
      T.implicit.nodes i := by
    rw [hNC.1 i]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hij : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    exact hDIRK.1 i j hij
  rw [huxi, hux1_simp]
  have hsum_expl : (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * (ξBar j - ξx0)) =
      (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξBar j) -
        T.implicit.nodes i * ξx0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hexpl_row]
  have hsum_impl : (∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * (ψBar j - ψBar 1)) =
      (∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψBar j) -
        T.implicit.nodes i * ψBar 1 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, himpl_row]
  rw [hsum_expl, hsum_impl]
  ring

/-- Expansion of the difference of `(k - 1)`-st order `timeParamTaylor` approximations at stage
nodes `c j * τ` and `c 1 * τ` for `2 ≤ k`. -/
theorem timeParamTaylor_stage_diff {s k : ℕ} (hk : 2 ≤ k) (ψx : ℝ → ℝ) (t τ : ℝ)
    (c : Fin (s + 1) → ℝ) (j : Fin (s + 1)) :
    timeParamTaylor (k - 1) ψx t (c j * τ) - timeParamTaylor (k - 1) ψx t (c 1 * τ) =
      ∑ r ∈ Finset.range (k - 1),
        (τ ^ r / (r.factorial : ℝ)) * (c j ^ r - c 1 ^ r) * iteratedDeriv r ψx t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [timeParamTaylor_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, mul_pow, div_eq_mul_inv]
  ring

/-- For order `k = 2` (corresponding to second- and third-order IMEX schemes), the stage-1 Taylor
difference vanishes identically. -/
theorem timeParamTaylor_stage_diff_two {s : ℕ} (ψx : ℝ → ℝ) (t τ : ℝ)
    (c : Fin (s + 1) → ℝ) (j : Fin (s + 1)) :
    timeParamTaylor 1 ψx t (c j * τ) - timeParamTaylor 1 ψx t (c 1 * τ) = 0 := by
  simp

private lemma tau_mul_timeParamTaylor_shift_isBigO {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℝ} (t c : ℝ)
    (hg : ContDiffAt ℝ (k - 1) g t) :
    (fun τ : ℝ ↦ τ * (g (t + c * τ) - timeParamTaylor (k - 1) g t (c * τ)))
      =O[𝓝 0] (fun τ ↦ τ ^ k) := by
  have hm : 1 ≤ k - 1 := by omega
  have htay := timeParamTaylor_sub_isBigO hm t hg
  have hsc : Tendsto (fun τ : ℝ ↦ c * τ) (𝓝 0) (𝓝 0) := by
    simpa [mul_zero] using (by fun_prop : Continuous fun τ : ℝ ↦ c * τ).tendsto 0
  have hpow : (fun τ : ℝ ↦ (c * τ) ^ (k - 1)) =O[𝓝 0] (fun τ ↦ τ ^ (k - 1)) := by
    simpa [mul_pow] using
      (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ (k - 1)) (𝓝 0)).const_mul_left (c ^ (k - 1))
  have hcomp : (fun τ : ℝ ↦ g (t + c * τ) - timeParamTaylor (k - 1) g t (c * τ))
      =O[𝓝 0] (fun τ ↦ τ ^ (k - 1)) := (htay.comp_tendsto hsc).trans hpow
  refine ((Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝 0)).mul hcomp).congr_right fun τ ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [id_eq, show m + 2 - 1 = m + 1 by omega, pow_succ']

/-- **Theorem 3.5 (`\label{theo:aproximacionetapaintermedia}`)**: for any node-consistent
DIRK–explicit IMEX Butcher tableau `T : IMEXButcherTableau (s + 1)` (`1 ≤ s`, `c₁ ≠ 0`),
`2 ≤ k`, fluxes `ξx, ψx` of class $C^{k-1}$ at `t`, and `T.implicit.matrix 1 0 = 0 ∨ k = 2`, the
Theorem 3.5 Taylor-approximated formula `thm35ApproxStageDeriv` agrees with the exact
differentiated IMEX stage `trueIMEXStageDeriv` up to $\mathcal{O}(\tau^k)$ as $\tau \to 0$. -/
theorem thm35_stage_deriv_isBigO {s k : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hNC : T.IsNodeConsistent) (hDIRK : T.IsDIRKExplicit) (hS : 1 ≤ s)
    (hc1 : T.implicit.nodes 1 ≠ 0) (hk : 2 ≤ k)
    (ha10 : T.implicit.matrix 1 0 = 0 ∨ k = 2)
    (ux0 : ℝ) {ξx ψx : ℝ → ℝ} (t : ℝ)
    (hξ : ContDiffAt ℝ (k - 1) ξx t) (hψ : ContDiffAt ℝ (k - 1) ψx t)
    (i : Fin (s + 1)) :
    (fun τ ↦ trueIMEXStageDeriv T ux0 ξx ψx t τ i - thm35ApproxStageDeriv k T ux0 ξx ψx t τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ k) := by
  let ξBar : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
    timeParamTaylor (k - 1) ξx t (T.explicit.nodes j * τ)
  let ψBar : ℝ → Fin (s + 1) → ℝ := fun τ j ↦
    timeParamTaylor (k - 1) ψx t (T.implicit.nodes j * τ)
  let approxMid : ℝ → ℝ := fun τ ↦
    ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j * ξBar τ j +
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j * ψBar τ j)
  let ux1Mid : ℝ → ℝ := fun τ ↦
    ux0 + τ * (T.explicit.matrix 1 0 * ξx t +
      T.implicit.matrix 1 0 * ψBar τ 0 + T.implicit.matrix 1 1 * ψBar τ 1)
  have h1val : (1 : Fin (s + 1)).1 = 1 := by
    change 1 % (s + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h0lt1 : (0 : Fin (s + 1)) < 1 :=
    Fin.lt_def.mpr (by rw [Fin.val_zero, h1val]; exact Nat.zero_lt_one)
  have hc0E : T.explicit.nodes 0 = 0 := by
    rw [hNC.2.1 0]
    refine Finset.sum_eq_zero fun j _ ↦ hDIRK.2 0 j (Fin.zero_le j)
  have hξ0 : ∀ τ, ξBar τ 0 = ξx t := fun τ ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [ξBar, hc0E, Finset.sum_range_succ']
  have h_err : ∀ i' : Fin (s + 1),
      (fun τ ↦ trueIMEXStageDeriv T ux0 ξx ψx t τ i' -
        (ux0 + τ * (∑ j ∈ Finset.univ.filter (· < i'), T.explicit.matrix i' j * ξBar τ j +
          ∑ j ∈ Finset.univ.filter (· ≤ i'), T.implicit.matrix i' j * ψBar τ j)))
        =O[𝓝 0] (fun τ ↦ τ ^ k) := fun i' ↦ by
    have hE := Asymptotics.IsBigO.sum fun j (_ : j ∈ Finset.univ.filter (· < i')) ↦
      ((tau_mul_timeParamTaylor_shift_isBigO hk t (T.explicit.nodes j) hξ).const_mul_left
        (T.explicit.matrix i' j))
    have hI := Asymptotics.IsBigO.sum fun j (_ : j ∈ Finset.univ.filter (· ≤ i')) ↦
      ((tau_mul_timeParamTaylor_shift_isBigO hk t (T.implicit.nodes j) hψ).const_mul_left
        (T.implicit.matrix i' j))
    refine (hE.add hI).congr_left fun τ ↦ ?_
    simp only [trueIMEXStageDeriv_apply, ξBar, ψBar, Finset.sum_apply, mul_add, Finset.mul_sum]
    set A := ∑ j with j < i', τ * (T.explicit.matrix i' j * ξx (t + T.explicit.nodes j * τ))
    set B := ∑ j with j ≤ i', τ * (T.implicit.matrix i' j * ψx (t + T.implicit.nodes j * τ))
    set C := ∑ j with j < i',
      τ * (T.explicit.matrix i' j * timeParamTaylor (k - 1) ξx t (T.explicit.nodes j * τ))
    set D := ∑ j with j ≤ i',
      τ * (T.implicit.matrix i' j * timeParamTaylor (k - 1) ψx t (T.implicit.nodes j * τ))
    have h_alg : ux0 + (A + B) - (ux0 + (C + D)) = A - C + (B - D) := by ring
    rw [h_alg]
    dsimp only [A, B, C, D]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hux1_err : (fun τ ↦ trueIMEXStageDeriv T ux0 ξx ψx t τ 1 - ux1Mid τ)
      =O[𝓝 0] (fun τ ↦ τ ^ k) := by
    refine (h_err 1).congr_left fun τ ↦ ?_
    have hlt1 : Finset.univ.filter (· < (1 : Fin (s + 1))) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.lt_def, Fin.ext_iff, Fin.val_zero, h1val]; omega
    have hle1 : Finset.univ.filter (· ≤ (1 : Fin (s + 1))) = {0, 1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_zero, h1val]; omega
    have h01 : (0 : Fin (s + 1)) ≠ 1 := ne_of_lt h0lt1
    dsimp only [ux1Mid]
    rw [hlt1, hle1, Finset.sum_singleton, Finset.sum_pair h01, hξ0 τ]
    ring
  have hmid_eq : ∀ τ ≠ 0, approxMid τ - thm35ApproxStageDeriv k T ux0 ξx ψx t τ i =
      (T.implicit.nodes i / T.implicit.nodes 1) *
        (ux1Mid τ - trueIMEXStageDeriv T ux0 ξx ψx t τ 1) := fun τ hτ ↦ by
    have ha10' : T.implicit.matrix 1 0 = 0 ∨ ψBar τ 1 = ψBar τ 0 := by
      rcases ha10 with h0 | rfl
      · exact Or.inl h0
      · exact Or.inr (by simp [ψBar])
    have hdecomp := imex_stage_deriv_decomp hNC hDIRK hS hc1 ha10' hτ i (rfl : ux1Mid τ = _)
      (rfl : approxMid τ = _)
    rw [hdecomp, thm35ApproxStageDeriv_apply]
    have hdiff_sum : (∑ j ∈ Finset.univ.filter (· ≤ i),
        T.implicit.matrix i j * (ψBar τ j - ψBar τ 1)) =
        ∑ j ∈ Finset.univ.filter (· ≤ i), T.implicit.matrix i j *
          ∑ r ∈ Finset.range (k - 1),
            (τ ^ r / (r.factorial : ℝ)) *
              (T.implicit.nodes j ^ r - T.implicit.nodes 1 ^ r) * iteratedDeriv r ψx t := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [timeParamTaylor_stage_diff hk ψx t τ T.implicit.nodes j]
    rw [hdiff_sum]
    dsimp only [ξBar]
    field_simp [hc1, hτ]
    ring
  have hpiece1 : (fun τ ↦ trueIMEXStageDeriv T ux0 ξx ψx t τ i - approxMid τ)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ k) := (h_err i).mono nhdsWithin_le_nhds
  have hpiece2 : (fun τ ↦ approxMid τ - thm35ApproxStageDeriv k T ux0 ξx ψx t τ i)
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ k) := by
    refine ((hux1_err.neg_left.const_mul_left (T.implicit.nodes i / T.implicit.nodes 1)).mono
      nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    rw [hmid_eq τ hτ, neg_sub]
  refine (hpiece1.add hpiece2).congr_left fun τ ↦ by ring

/-- **Remark 3.6 (`main.tex:476–478`)**: at `k = 2` (third-order IMEX schemes), all stage Taylor
differences vanish (`timeParamTaylor_stage_diff_two`), so for any node-consistent DIRK–explicit
IMEX tableau `T : IMEXButcherTableau (s + 1)` (`1 ≤ s`, `c₁ ≠ 0`, even when `a₁₀ ≠ 0`) and
$C^1$ fluxes `ξx, ψx`, `ux0 + c_i ((ux1 - ux0) / c₁)` approximates `trueIMEXStageDeriv` up to
$\mathcal{O}(\tau^2)$. -/
theorem remark36_stage_deriv_isBigO {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hNC : T.IsNodeConsistent) (hDIRK : T.IsDIRKExplicit) (hS : 1 ≤ s)
    (hc1 : T.implicit.nodes 1 ≠ 0) (ux0 : ℝ) {ξx ψx : ℝ → ℝ} (t : ℝ)
    (hξ : ContDiffAt ℝ 1 ξx t) (hψ : ContDiffAt ℝ 1 ψx t) (i : Fin (s + 1)) :
    (fun τ ↦ trueIMEXStageDeriv T ux0 ξx ψx t τ i -
      (ux0 + T.implicit.nodes i *
        ((trueIMEXStageDeriv T ux0 ξx ψx t τ 1 - ux0) / T.implicit.nodes 1)))
      =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2) := by
  refine (thm35_stage_deriv_isBigO hNC hDIRK hS hc1 le_rfl (Or.inr rfl) ux0 t hξ hψ i).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
  simp only [thm35ApproxStageDeriv_apply, show 2 - 1 = 1 by decide, timeParamTaylor_one,
    sub_self, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_range_one, pow_zero,
    zero_mul]
  field_simp [hc1, hτ]

end IntermediateStageDecomp

/-! ### 5. Order-3 Quadrature and O(τ⁴) Boundary Readout Cancellation -/

section OrderThreeReadout

/-- For any `(s + 1)`-stage Butcher tableau `T` satisfying the classical order-3 conditions and any
$C^4$ function `ω : ℝ → ℝ`, the quadrature readout
`ω t + τ * ∑ i, T.weights i * deriv ω (t + T.nodes i * τ)` agrees with `ω (t + τ)` up to
$\mathcal{O}(\tau^4)$ as `τ → 0`. -/
theorem butcher_quadrature_orderThree_isBigO {s : ℕ} {T : ButcherTableau (s + 1)}
    (hord : T.IsOrderThree) {ω : ℝ → ℝ} (hω : ContDiff ℝ 4 ω) (t : ℝ) :
    (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.weights i * deriv ω (t + T.nodes i * τ) -
      ω (t + τ)) =O[𝓝 0] (fun τ ↦ τ ^ 4) := by
  have hω_exp := timeParamTaylor_sub_isBigO (m := 4) (by decide) t hω.contDiffAt
  have hdω : ContDiff ℝ 3 (deriv ω) := hω.deriv' (n := 3)
  have hstage : ∀ i : Fin (s + 1),
      (fun τ : ℝ ↦ τ * (T.weights i * deriv ω (t + T.nodes i * τ)) -
        (T.weights i * deriv ω t * τ +
          T.weights i * T.nodes i * iteratedDeriv 2 ω t * τ ^ 2 +
          (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2 * iteratedDeriv 3 ω t * τ ^ 3))
        =O[𝓝 0] (fun τ ↦ τ ^ 4) := fun i ↦ by
    have htay_d : (fun σ : ℝ ↦ deriv ω (t + σ) - timeParamTaylor 3 (deriv ω) t σ)
        =O[𝓝 0] (fun σ ↦ σ ^ 3) :=
      timeParamTaylor_sub_isBigO (m := 3) (by decide) t hdω.contDiffAt
    have hcomp : (fun τ : ℝ ↦ deriv ω (t + T.nodes i * τ) -
        timeParamTaylor 3 (deriv ω) t (T.nodes i * τ)) =O[𝓝 0] (fun τ ↦ τ ^ 3) := by
      have hsc : Tendsto (fun τ : ℝ ↦ T.nodes i * τ) (𝓝 0) (𝓝 0) := by
        simpa [mul_zero] using
          (by fun_prop : Continuous fun τ : ℝ ↦ T.nodes i * τ).tendsto 0
      have hpow : (fun τ : ℝ ↦ (T.nodes i * τ) ^ 3) =O[𝓝 0] (fun τ ↦ τ ^ 3) := by
        simpa [mul_pow] using
          (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ 3) (𝓝 0)).const_mul_left (T.nodes i ^ 3)
      exact (htay_d.comp_tendsto hsc).trans hpow
    have hmul :=
      ((Asymptotics.isBigO_refl (id : ℝ → ℝ) (𝓝 0)).const_mul_left (T.weights i)).mul hcomp
    refine hmul.congr ?_ ?_
    · intro τ
      simp only [id_eq, timeParamTaylor_apply, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        mul_one, Nat.factorial_one, one_mul, iteratedDeriv_one,
        show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, ← iteratedDeriv_succ']
      norm_num; ring
    · intro τ; simp only [id_eq]; ring
  have hsum := Asymptotics.IsBigO.sum fun i (_ : i ∈ Finset.univ) ↦ hstage i
  have hcomb := hsum.sub hω_exp
  have hord1 : (∑ i : Fin (s + 1), T.weights i) = 1 := hord.1.1
  have hord2 : (∑ i : Fin (s + 1), T.weights i * T.nodes i) = 1 / 2 := hord.1.2
  have hord3 : (∑ i : Fin (s + 1), T.weights i * T.nodes i ^ 2) = 1 / 3 := hord.2.1
  refine hcomb.congr_left fun τ ↦ ?_
  have htay4 : timeParamTaylor 4 ω t τ =
      ω t + deriv ω t * τ + (1 / 2 : ℝ) * iteratedDeriv 2 ω t * τ ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 ω t * τ ^ 3 := by
    simp only [timeParamTaylor_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      Nat.factorial_one, one_mul, iteratedDeriv_one]
    norm_num [Nat.factorial]
  have hs0 : (∑ i : Fin (s + 1), τ * (T.weights i * deriv ω (t + T.nodes i * τ))) =
      τ * ∑ i : Fin (s + 1), T.weights i * deriv ω (t + T.nodes i * τ) := by
    rw [Finset.mul_sum]
  have hs1 : (∑ i : Fin (s + 1), T.weights i * deriv ω t * τ) = deriv ω t * τ := by
    simp_rw [← Finset.sum_mul, hord1, one_mul]
  have hs2 : (∑ i : Fin (s + 1), T.weights i * T.nodes i * iteratedDeriv 2 ω t * τ ^ 2) =
      (1 / 2 : ℝ) * iteratedDeriv 2 ω t * τ ^ 2 := by
    simp_rw [← Finset.sum_mul, hord2]
  have hs3 : (∑ i : Fin (s + 1),
      (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2 * iteratedDeriv 3 ω t * τ ^ 3) =
      (1 / 6 : ℝ) * iteratedDeriv 3 ω t * τ ^ 3 := by
    have hmul3 : (∑ i : Fin (s + 1), (1 / 2 : ℝ) * T.weights i * T.nodes i ^ 2) = 1 / 6 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hord3]; norm_num
    simp_rw [← Finset.sum_mul, hmul3]
  rw [htay4, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hs0, hs1, hs2, hs3]
  ring

/-- Local $\mathcal{O}(\tau^4)$ boundary readout accuracy for IMEX Runge–Kutta schemes: if
`T.implicit` is order-3, the explicit and implicit weights match
(`T.explicit.weights = T.implicit.weights`), and each active boundary stage satisfies the PDE
compatibility `ψ τ i = ω'(t + c_i τ) - ξ τ i`, then the IMEX readout agrees with `ω (t + τ)` up
to $\mathcal{O}(\tau^4)$ as `τ → 0`. -/
theorem boundary_treatment_readout_isBigO {s : ℕ} {T : IMEXButcherTableau (s + 1)}
    (hord : T.implicit.IsOrderThree) (hb : T.explicit.weights = T.implicit.weights)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ 4 ω) (t : ℝ) {ξ ψ : ℝ → Fin (s + 1) → ℝ}
    (hstage : ∀ τ (i : Fin (s + 1)),
      T.implicit.weights i = 0 ∨ ψ τ i = deriv ω (t + T.implicit.nodes i * τ) - ξ τ i) :
    (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
      τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 4) := by
  have heq : (fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
      τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ)) =
      fun τ ↦ ω t + τ * ∑ i : Fin (s + 1), T.implicit.weights i *
        deriv ω (t + T.implicit.nodes i * τ) - ω (t + τ) := by
    ext τ
    have hsum : (∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i) +
        (∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i) =
        ∑ i : Fin (s + 1), T.implicit.weights i * deriv ω (t + T.implicit.nodes i * τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb]
      rcases hstage τ i with h0 | hψ
      · simp [h0]
      · rw [hψ]; ring
    rw [show ω t + τ * ∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i +
        τ * ∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i - ω (t + τ) =
        ω t + τ * ((∑ i : Fin (s + 1), T.explicit.weights i * ξ τ i) +
          (∑ i : Fin (s + 1), T.implicit.weights i * ψ τ i)) - ω (t + τ) from by ring, hsum]
  rw [heq]
  exact butcher_quadrature_orderThree_isBigO hord hω t

end OrderThreeReadout

/-! ### 6. Non-Vacuity Witness on `convHeat1DSol` and Source Discrepancy Witnesses -/

section NonVacuityAndErrata


/-- Non-vacuity witness instantiating Stages 1–3 PDE elimination and the $\mathcal{O}(\tau^4)$
boundary readout theorem on the 1D convective heat solution `convHeat1DSol 0.1 (-1)` ($C = 0.1$,
$D = 2$) with `calvo3Tableau`, `dirk3Nu`, `dirk3Beta1`, `dirk3Beta2`, `calvo3Alpha1`, and
`calvo3Alpha2`. -/
theorem convHeat1DSol_boundary_treatment_witness (t : ℝ) :
    let ω : ℝ → ℝ := fun s ↦ convHeat1DSol 0.1 (-1) s
    let ξExact : ℝ → ℝ := fun s ↦
      -(deriv (fun y ↦ -0.1 * convHeat1DSol 0.1 y s) (-1)) + (2 - 1) * convHeat1DSol 0.1 (-1) s
    let ψExact : ℝ → ℝ := fun s ↦
      deriv (fun y ↦ 2 * deriv (fun z ↦ convHeat1DSol 0.1 z s) y) (-1)
    let ξStage : ℝ → Fin 4 → ℝ := fun τ i ↦ ξExact (t + calvo3Tableau.implicit.nodes i * τ)
    let ψStage : ℝ → Fin 4 → ℝ := fun τ i ↦ ψExact (t + calvo3Tableau.implicit.nodes i * τ)
    let u1 : ℝ → ℝ := fun τ ↦ ω t + dirk3Nu * τ * (ξStage τ 0 + ψStage τ 1)
    let u2 : ℝ → ℝ := fun τ ↦ ω t + τ * (
      ((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξStage τ 0 + calvo3Alpha1 * ξStage τ 1 +
      ((1 - dirk3Nu) / 2) * ψStage τ 1 + dirk3Nu * ψStage τ 2)
    let u3 : ℝ → ℝ := fun τ ↦ ω t + τ * (
      (1 - calvo3Alpha2) * ξStage τ 1 + calvo3Alpha2 * ξStage τ 2 +
      dirk3Beta1 * ψStage τ 1 + dirk3Beta2 * ψStage τ 2 + dirk3Nu * ψStage τ 3)
    (∀ τ ≠ 0,
      u1 τ = ω t + dirk3Nu * τ * (ξStage τ 0 + deriv ω (t + dirk3Nu * τ) - ξStage τ 1) ∧
      (u2 τ - ω t) / τ = calvo3Alpha1 * deriv ω (t + dirk3Nu * τ) +
        dirk3Nu * deriv ω (t + (1 + dirk3Nu) / 2 * τ) +
        ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 τ - ω t) / (dirk3Nu * τ)) +
        dirk3Nu * ξStage τ 0 - dirk3Nu * ξStage τ 2 ∧
      (u3 τ - ω t) / τ =
        (1 - calvo3Alpha2 - (dirk3Beta2 - calvo3Alpha2) * (calvo3Alpha1 / dirk3Nu)) *
          deriv ω (t + dirk3Nu * τ) +
        calvo3Alpha2 * deriv ω (t + (1 + dirk3Nu) / 2 * τ) + dirk3Nu * deriv ω (t + τ) +
        (calvo3Alpha2 + dirk3Beta1 - 1) * ((u1 τ - ω t) / (dirk3Nu * τ)) +
        (dirk3Beta2 - calvo3Alpha2) * ((u2 τ - ω t) / (dirk3Nu * τ) -
          ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 τ - ω t) / (dirk3Nu ^ 2 * τ))) +
        dirk3Nu * ξStage τ 0 - dirk3Nu * ξStage τ 3) ∧
    (fun τ ↦ ω t + τ * ∑ i : Fin 4, calvo3Tableau.explicit.weights i * ξStage τ i +
      τ * ∑ i : Fin 4, calvo3Tableau.implicit.weights i * ψStage τ i - ω (t + τ))
      =O[𝓝 0] (fun τ ↦ τ ^ 4) := by
  intro ω ξExact ψExact ξStage ψStage u1 u2 u3
  have hpde : ∀ s : ℝ, ψExact s = deriv ω s - ξExact s := fun s ↦ by
    have hsol := (convHeat1DSol_solves_pde 0.1 2 (-1) s).deriv
    dsimp only [ω, ξExact, ψExact]; linarith
  have hω_smooth : ContDiff ℝ 4 ω := by
    have h : ω = (fun p : ℝ × ℝ ↦ convHeat1DSol 0.1 p.1 p.2) ∘ (fun s : ℝ ↦ ((-1 : ℝ), s)) := rfl
    rw [h]
    exact ((contDiff_convHeat1DSol 0.1).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have h1 : (u1 τ - ω t) / (dirk3Nu * τ) = ξStage τ 0 + ψStage τ 1 := by
      dsimp only [u1]; field_simp [dirk3Nu_ne_zero, hτ]; ring
    have h2 : (u2 τ - ω t) / τ = ((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξStage τ 0 +
        calvo3Alpha1 * ξStage τ 1 + ((1 - dirk3Nu) / 2) * ψStage τ 1 + dirk3Nu * ψStage τ 2 := by
      dsimp only [u2]; field_simp [hτ]; ring
    have h3 : (u3 τ - ω t) / τ = (1 - calvo3Alpha2) * ξStage τ 1 + calvo3Alpha2 * ξStage τ 2 +
        dirk3Beta1 * ψStage τ 1 + dirk3Beta2 * ψStage τ 2 + dirk3Nu * ψStage τ 3 := by
      dsimp only [u3]; field_simp [hτ]; ring
    have hpde1 : ψStage τ 1 = deriv ω (t + dirk3Nu * τ) - ξStage τ 1 := by
      simpa [ψStage, ξStage] using hpde (t + dirk3Nu * τ)
    have hpde2 : ψStage τ 2 = deriv ω (t + (1 + dirk3Nu) / 2 * τ) - ξStage τ 2 := by
      simpa [ψStage, ξStage] using hpde (t + (1 + dirk3Nu) / 2 * τ)
    have hpde3 : ψStage τ 3 = deriv ω (t + τ) - ξStage τ 3 := by
      simpa [ψStage, ξStage] using hpde (t + τ)
    exact ⟨(stage1_pde_elim dirk3Nu_ne_zero hτ h1 hpde1).1,
      (stage2_pde_elim dirk3Nu_ne_zero hτ h1 h2 hpde1 hpde2).1,
      stage3_pde_elim dirk3Nu_ne_zero hτ dirk3Beta1_add_beta2_add_nu h1 h2 h3 hpde1 hpde2 hpde3⟩
  · exact boundary_treatment_readout_isBigO calvo3Tableau_isIMEXOrderThree.2.1
      calvo3Tableau_explicit_weights_eq_implicit hω_smooth t fun τ i ↦
      Or.inr (hpde (t + calvo3Tableau.implicit.nodes i * τ))

/-- Non-vacuity witness instantiating the Stage 1–3 $\mathcal{O}(\tau^2)$ spatial-derivative
approximations, `imex_stage_deriv_decomp`, Theorem 3.5 (`thm35_stage_deriv_isBigO`), and
Remark 3.6 (`remark36_stage_deriv_isBigO`) on the spatial derivatives of `convHeat1DSol 0.1 (-1)`
($C = 0.1$, $D = 2$). -/
theorem convHeat1DSol_ux_approx_witness (t : ℝ) :
    let ux0 : ℝ := Real.exp (-t) * Real.cos (-1 + 0.1 * t)
    let ξx : ℝ → ℝ := fun s ↦
      0.1 * (-convHeat1DSol 0.1 (-1) s) + (2 - 1) * (Real.exp (-s) * Real.cos (-1 + 0.1 * s))
    let ψx : ℝ → ℝ := fun s ↦ -(2 * (Real.exp (-s) * Real.cos (-1 + 0.1 * s)))
    let ux1 : ℝ → ℝ := fun τ ↦ ux0 + dirk3Nu * τ * (ξx t + ψx (t + dirk3Nu * τ))
    let ux2 : ℝ → ℝ := fun τ ↦ ux0 + τ * (
      ((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξx t + calvo3Alpha1 * ξx (t + dirk3Nu * τ) +
      ((1 - dirk3Nu) / 2) * ψx (t + dirk3Nu * τ) + dirk3Nu * ψx (t + (1 + dirk3Nu) / 2 * τ))
    let ux3 : ℝ → ℝ := fun τ ↦ ux0 + τ * (
      (1 - calvo3Alpha2) * ξx (t + dirk3Nu * τ) +
      calvo3Alpha2 * ξx (t + (1 + dirk3Nu) / 2 * τ) +
      dirk3Beta1 * ψx (t + dirk3Nu * τ) + dirk3Beta2 * ψx (t + (1 + dirk3Nu) / 2 * τ) +
      dirk3Nu * ψx (t + τ))
    (fun τ ↦ ux1 τ - (ux0 + dirk3Nu * τ * (ξx t + ψx t))) =O[𝓝 0] (fun τ ↦ τ ^ 2) ∧
    (fun τ ↦ ux2 τ - (ux0 + ((1 + dirk3Nu) / 2) * ((ux1 τ - ux0) / dirk3Nu)))
      =O[𝓝 0] (fun τ ↦ τ ^ 2) ∧
    (fun τ ↦ ux3 τ - (ux0 + (ux1 τ - ux0) / dirk3Nu)) =O[𝓝 0] (fun τ ↦ τ ^ 2) ∧
    (∀ i : Fin 4,
      (fun τ ↦ trueIMEXStageDeriv calvo3Tableau ux0 ξx ψx t τ i -
        thm35ApproxStageDeriv 3 calvo3Tableau ux0 ξx ψx t τ i) =O[𝓝[≠] 0] (fun τ ↦ τ ^ 3)) ∧
    (∀ i : Fin 4,
      (fun τ ↦ trueIMEXStageDeriv calvo3Tableau ux0 ξx ψx t τ i -
        (ux0 + calvo3Tableau.implicit.nodes i *
          ((trueIMEXStageDeriv calvo3Tableau ux0 ξx ψx t τ 1 - ux0) / dirk3Nu)))
        =O[𝓝[≠] 0] (fun τ ↦ τ ^ 2)) ∧
    (∀ τ ≠ 0,
      ux2 τ = ux0 + τ * (calvo3Tableau.implicit.nodes 2 * ((ux1 τ - ux0) / (dirk3Nu * τ)) +
        ∑ j ∈ Finset.univ.filter (· < (2 : Fin 4)), calvo3Tableau.explicit.matrix 2 j *
          (ξx (t + calvo3Tableau.implicit.nodes j * τ) - ξx t) +
        ∑ j ∈ Finset.univ.filter (· ≤ (2 : Fin 4)), calvo3Tableau.implicit.matrix 2 j *
          (ψx (t + calvo3Tableau.implicit.nodes j * τ) - ψx (t + dirk3Nu * τ)))) := by
  intro ux0 ξx ψx ux1 ux2 ux3
  have hξ2 : ContDiff ℝ 2 ξx := by dsimp only [ξx]; simp only [convHeat1DSol_apply]; fun_prop
  have hψ2 : ContDiff ℝ 2 ψx := by dsimp only [ψx]; fun_prop
  have hξ : ContDiff ℝ 1 ξx := hξ2.of_le (by norm_num)
  have hψ : ContDiff ℝ 1 ψx := hψ2.of_le (by norm_num)
  refine ⟨stage1_ux_approx_isBigO (fun _ ↦ rfl) hψ,
    stage2_ux_approx_isBigO dirk3Nu_ne_zero (fun _ ↦ rfl) (fun _ ↦ rfl) hξ hψ,
    stage3_ux_approx_isBigO dirk3Nu_ne_zero dirk3Beta1_add_beta2_add_nu
      (fun _ ↦ rfl) (fun _ ↦ rfl) hξ hψ,
    fun i ↦ thm35_stage_deriv_isBigO (k := 3) calvo3Tableau_isNodeConsistent
      calvo3Tableau_isDIRKExplicit (by decide) dirk3Nu_ne_zero (by decide) (Or.inl rfl) ux0 t
      hξ2.contDiffAt hψ2.contDiffAt i,
    fun i ↦ remark36_stage_deriv_isBigO calvo3Tableau_isNodeConsistent calvo3Tableau_isDIRKExplicit
      (by decide) dirk3Nu_ne_zero ux0 t hξ.contDiffAt hψ.contDiffAt i,
    fun τ hτ ↦ ?_⟩
  exact imex_stage_deriv_decomp calvo3Tableau_isNodeConsistent calvo3Tableau_isDIRKExplicit
    (by decide) dirk3Nu_ne_zero (Or.inl rfl) hτ 2
    (by dsimp only [ux1]; simp only [calvo3Tableau_explicit_matrix_apply,
      calvo3Tableau_implicit_matrix_apply, calvo3Tableau_implicit_nodes_apply,
      Fin.val_zero, Fin.val_one]; ring)
    (by dsimp only [ux2]; congr 2
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [calvo3Tableau_explicit_matrix_apply, calvo3Tableau_implicit_matrix_apply,
          calvo3Tableau_implicit_nodes_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 4) : ℕ) = 3 from rfl]
        norm_num; ring)

private lemma convHeat1DSol_origin_xi_ne_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -(deriv (fun y ↦ -0.1 * convHeat1DSol 0.1 y c) 0) +
      (2 - 1) * convHeat1DSol 0.1 0 c ≠ 0 := by
  have hderiv : deriv (fun y ↦ -0.1 * convHeat1DSol 0.1 y c) 0 =
      -0.1 * (Real.exp (-c) * Real.cos (0.1 * c)) := by
    rw [((hasDerivAt_x_convHeat1DSol 0.1 0 c).const_mul (-0.1)).deriv]
    simp
  rw [hderiv, convHeat1DSol_apply]
  simp only [zero_add]
  have hsin_nonneg : 0 ≤ Real.sin (0.1 * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
  have hcos_pos : 0 < Real.cos (0.1 * c) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hsum_ne : 0.1 * Real.cos (0.1 * c) + Real.sin (0.1 * c) ≠ 0 := by linarith
  have hfactor :
      -(-0.1 * (Real.exp (-c) * Real.cos (0.1 * c))) +
        (2 - 1) * (Real.exp (-c) * Real.sin (0.1 * c)) =
      Real.exp (-c) * (0.1 * Real.cos (0.1 * c) + Real.sin (0.1 * c)) := by ring
  rw [hfactor]
  exact mul_ne_zero (Real.exp_ne_zero _) hsum_ne

/-- Counterexample on `convHeat1DSol 0.1` ($C = 0.1, D = 2$, satisfying `IsParabolicIBVP1D` on
`(-1, 1) × (0, 5]`) and `calvo3Tableau` at `(x = 0, t = 0, τ = 1)` witnessing the discrepancy in
the literal intermediate Stage 3 equation (line 488 of Section 3.3): replacing `α₂ + β₁ - 1` by
`α₂ + β₂ - 1` on `ξ^{n,1}` yields a strictly distinct value because `dirk3Beta2 ≠ dirk3Beta1` and
`ξ^{n,1} ≠ 0`. -/
theorem stage3_line488_erratum_witness :
    let u := convHeat1DSol 0.1
    let ω : ℝ → ℝ := fun s ↦ u 0 s
    let ξ : ℝ → ℝ := fun s ↦
      -(deriv (fun y ↦ -0.1 * u y s) 0) + (2 - 1) * u 0 s
    let ψ : ℝ → ℝ := fun s ↦ deriv (fun y ↦ 2 * deriv (fun z ↦ u z s) y) 0
    let t1 := calvo3Tableau.implicit.nodes 1
    let t2 := calvo3Tableau.implicit.nodes 2
    let t3 := calvo3Tableau.implicit.nodes 3
    let u3 := ω 0 +
      (1 - calvo3Alpha2) * ξ t1 + calvo3Alpha2 * ξ t2 +
      dirk3Beta1 * ψ t1 + dirk3Beta2 * ψ t2 + dirk3Nu * ψ t3
    (u3 - ω 0) / 1 =
      dirk3Beta1 * deriv ω t1 + dirk3Beta2 * deriv ω t2 + dirk3Nu * deriv ω t3 -
        (calvo3Alpha2 + dirk3Beta1 - 1) * ξ t1 - (dirk3Beta2 - calvo3Alpha2) * ξ t2 -
        dirk3Nu * ξ t3 ∧
    (u3 - ω 0) / 1 ≠
      dirk3Beta1 * deriv ω t1 + dirk3Beta2 * deriv ω t2 + dirk3Nu * deriv ω t3 -
        (calvo3Alpha2 + dirk3Beta2 - 1) * ξ t1 - (dirk3Beta2 - calvo3Alpha2) * ξ t2 -
        dirk3Nu * ξ t3 := by
  intro u ω ξ ψ t1 t2 t3 u3
  have hpde : ∀ s : ℝ, ψ s = deriv ω s - ξ s := fun s ↦ by
    have hsol := (convHeat1DSol_solves_pde 0.1 2 0 s).deriv
    dsimp only [ω, ξ, ψ, u]; linarith
  have hrep : (u3 - ω 0) / 1 =
      dirk3Beta1 * deriv ω t1 + dirk3Beta2 * deriv ω t2 + dirk3Nu * deriv ω t3 -
        (calvo3Alpha2 + dirk3Beta1 - 1) * ξ t1 - (dirk3Beta2 - calvo3Alpha2) * ξ t2 -
        dirk3Nu * ξ t3 := by
    dsimp only [u3]
    rw [hpde t1, hpde t2, hpde t3]
    ring
  refine ⟨hrep, fun hbad ↦ ?_⟩
  rw [hrep] at hbad
  have hprod : (dirk3Beta2 - dirk3Beta1) * ξ t1 = 0 := by linarith
  have hβne : dirk3Beta2 - dirk3Beta1 ≠ 0 := by
    rw [dirk3Beta1_def, dirk3Beta2_def]
    have h1 : (0.43586652150845 : ℝ) < dirk3Nu := dirk3Nu_gt
    have h2 : dirk3Nu < (0.43586652150846 : ℝ) := dirk3Nu_lt
    nlinarith
  have hξne : ξ t1 ≠ 0 := by
    have ht1 : t1 = dirk3Nu := rfl
    rw [ht1]
    exact convHeat1DSol_origin_xi_ne_zero dirk3Nu_pos.le (by linarith [dirk3Nu_mem_Icc.2])
  exact mul_ne_zero hβne hξne hprod

/-- Counterexample on `convHeat1DSol 0.1` ($C = 0.1, D = 2$) and `calvo3Tableau` at
`(x = 0, t = 0, τ = 1)` witnessing that the intermediate Stage 1 and Stage 2 flux formulas on
lines 492–493 of Section 3.3 are the negatives of the actual Stage 1 and Stage 2 fluxes `ξ^{n,1}`
and `ξ^{n,2}` (which are strictly nonzero). -/
theorem stage3_lines492_493_erratum_witness :
    let u := convHeat1DSol 0.1
    let ω : ℝ → ℝ := fun s ↦ u 0 s
    let ξ : ℝ → ℝ := fun s ↦
      -(deriv (fun y ↦ -0.1 * u y s) 0) + (2 - 1) * u 0 s
    let ψ : ℝ → ℝ := fun s ↦ deriv (fun y ↦ 2 * deriv (fun z ↦ u z s) y) 0
    let t1 := calvo3Tableau.implicit.nodes 1
    let t2 := calvo3Tableau.implicit.nodes 2
    let u1 := ω 0 + dirk3Nu * (ξ 0 + ψ t1)
    let u2 := ω 0 + ((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξ 0 + calvo3Alpha1 * ξ t1 +
      ((1 - dirk3Nu) / 2) * ψ t1 + dirk3Nu * ψ t2
    ξ t1 = ξ 0 + deriv ω t1 - (u1 - ω 0) / (dirk3Nu * 1) ∧
    (u1 - ω 0) / (dirk3Nu * 1) - ξ 0 - deriv ω t1 ≠ ξ t1 ∧
    ξ t2 = (calvo3Alpha1 / dirk3Nu) * deriv ω t1 + deriv ω t2 +
      ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 - ω 0) / (dirk3Nu ^ 2 * 1)) + ξ 0 -
      (u2 - ω 0) / (dirk3Nu * 1) ∧
    (u2 - ω 0) / (dirk3Nu * 1) - (calvo3Alpha1 / dirk3Nu) * deriv ω t1 - deriv ω t2 -
      ((1 - dirk3Nu) / 2 - calvo3Alpha1) * ((u1 - ω 0) / (dirk3Nu ^ 2 * 1)) - ξ 0 ≠ ξ t2 := by
  intro u ω ξ ψ t1 t2 u1 u2
  have hpde : ∀ s : ℝ, ψ s = deriv ω s - ξ s := fun s ↦ by
    have hsol := (convHeat1DSol_solves_pde 0.1 2 0 s).deriv
    dsimp only [ω, ξ, ψ, u]; linarith
  have h1 : (u1 - ω 0) / (dirk3Nu * 1) = ξ 0 + ψ t1 := by
    dsimp only [u1]; field_simp [dirk3Nu_ne_zero]; ring
  have h2 : (u2 - ω 0) / 1 = ((1 + dirk3Nu) / 2 - calvo3Alpha1) * ξ 0 +
      calvo3Alpha1 * ξ t1 + ((1 - dirk3Nu) / 2) * ψ t1 + dirk3Nu * ψ t2 := by
    dsimp only [u2]; ring
  obtain ⟨_, hξ1⟩ := stage1_pde_elim dirk3Nu_ne_zero one_ne_zero h1 (hpde t1)
  obtain ⟨_, hξ2⟩ := stage2_pde_elim dirk3Nu_ne_zero one_ne_zero h1 h2 (hpde t1) (hpde t2)
  have hξ1_ne : ξ t1 ≠ 0 := by
    have ht1 : t1 = dirk3Nu := rfl
    rw [ht1]
    exact convHeat1DSol_origin_xi_ne_zero dirk3Nu_pos.le (by linarith [dirk3Nu_mem_Icc.2])
  have hξ2_ne : ξ t2 ≠ 0 := by
    have ht2 : t2 = (1 + dirk3Nu) / 2 := rfl
    rw [ht2]
    exact convHeat1DSol_origin_xi_ne_zero (by linarith [dirk3Nu_pos])
      (by linarith [dirk3Nu_mem_Icc.2])
  refine ⟨hξ1, fun hbad1 ↦ hξ1_ne (by linarith), hξ2, fun hbad2 ↦ hξ2_ne (by linarith)⟩

/-- Sharpness witness for the `a₁₀ = 0 ∨ ψ̄₁ = ψ̄₀` hypothesis in `imex_stage_deriv_decomp`:
for the 2-stage Crank–Nicolson / explicit-Euler IMEX tableau (`a₁₀ = a₁₁ = 1 / 2`, `c₁ = 1`) with
`ψ̄₀ = 0` and `ψ̄₁ = 1`, the literal intermediate-stage formula without `ha10` evaluates to `0`
rather than `ux1 = 1 / 2`. -/
theorem imex_stage_deriv_decomp_a10_sharpness :
    let T : IMEXButcherTableau 2 :=
      ⟨⟨Matrix.of fun i _ ↦ if i.1 = 1 then 1 / 2 else 0, fun _ ↦ 1 / 2,
          fun i ↦ if i.1 = 0 then 0 else 1⟩,
        ⟨Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 0 then 1 else 0, fun i ↦ if i.1 = 0 then 1 else 0,
          fun i ↦ if i.1 = 0 then 0 else 1⟩⟩
    let ψBar : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 0 else 1
    let ξBar : Fin 2 → ℝ := fun _ ↦ 0
    let ux1 : ℝ := 0 + 1 * (T.explicit.matrix 1 0 * 0 +
      T.implicit.matrix 1 0 * ψBar 0 + T.implicit.matrix 1 1 * ψBar 1)
    T.IsNodeConsistent ∧ T.IsDIRKExplicit ∧ T.implicit.nodes 1 ≠ 0 ∧
      T.implicit.matrix 1 0 ≠ 0 ∧ ψBar 1 ≠ ψBar 0 ∧
      ux1 ≠ 0 + 1 * (T.implicit.nodes 1 * ((ux1 - 0) / (T.implicit.nodes 1 * 1)) +
        ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), T.explicit.matrix 1 j * (ξBar j - 0) +
        ∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), T.implicit.matrix 1 j * (ψBar j - ψBar 1)) := by
  intro T ψBar ξBar ux1
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, funext fun i ↦ ?_⟩,
    ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [T, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [T, Fin.sum_univ_two]
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp_all [T]
  · fin_cases i <;> fin_cases j <;> simp_all [T]
  · norm_num [T]
  · norm_num [T]
  · norm_num [ψBar]
  · simp [T, ψBar, ξBar, ux1, Fin.sum_univ_two, Finset.sum_filter]

end NonVacuityAndErrata

end Papers.arxiv_2410_02927
