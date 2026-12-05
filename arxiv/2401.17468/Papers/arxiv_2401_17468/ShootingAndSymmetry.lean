module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17468.Defs
public import Papers.arxiv_2401_17468.WaveDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Equilibrium Analysis, Necessary Condition $h < 1$, and Directional Symmetry

This module formalizes the dynamical-systems analysis in the second half of Section 3 of
*Studying wildfire fronts using advection-diffusion-reaction models* (`arXiv:2401.17468`),
including:

1. Exact characterization of the line of equilibrium points
   $\{(0, v^*, \frac{1}{\gamma h}(1 - v^*)) : v^* \in \mathbb{R}\}$ of the three-component
   semi-autonomous system (Equation (15)), verifying that both asymptotic boundary states
   $(0, 1, 0)$ and $(0, r, \frac{1}{\gamma h}(1 - r))$ in Equation (16) are equilibria.
2. Split-domain invariants of `IsSplitTWODESolution` for System (15): constancy of $V(\xi) = 1$
   ahead of the front ($\xi \ge 0$), non-differentiability of $V$ at the ignition interface
   $\xi = 0$, conservation of $V(\xi) \exp(\gamma z(\xi))$ behind the front ($\xi \le 0$),
   yielding $r \in (0, 1)$, $z(0) > 0$, the transcendental residual-fuel identity
   $r \exp(\frac{1 - r}{h}) = \exp(\gamma z(0))$, wave-speed positivity $c > 0$, and the
   necessary condition $h < 1$ (with non-existence for $h \ge 1$).
3. Spatial reflection symmetry $(x, w, c) \mapsto (-x, -w, -c)$ of the 1D dimensionless ADR-PF
   model (Equation (7)), symmetric counter-propagating waves for $w = 0$, and unconditional
   disproofs of the literal ODE sign phrasing `LiteralClaim1ODE` of Claim 1 (`draft.tex:333–334`).
-/

public section

namespace Papers.arxiv_2401_17468

open Filter Set Topology

/-! ### Equilibrium points of the 3-component dynamical system (Equation (15)) -/

/-- Complete characterization of the equilibrium manifold of System (15) (`draft.tex:322–329`):
for $c \ne 0$, $h \ne 0$, and $\gamma \ne 0$, a state $(u^*, v^*, z^*)$ is an equilibrium point
if and only if $u^* = 0$ and $z^* = \frac{1}{\gamma h}(1 - v^*)$. -/
theorem isODEEquilibrium_iff {w c h γ : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) (hγ : γ ≠ 0)
    (u_eq v_eq z_eq : ℝ) :
    IsODEEquilibrium w c h γ u_eq v_eq z_eq ↔
      u_eq = 0 ∧ z_eq = 1 / (γ * h) * (1 - v_eq) := by
  rw [isODEEquilibrium_iff_def]
  constructor
  · rintro ⟨h1, _, h3⟩
    have hu : u_eq = 0 := neg_eq_zero.mp h3
    refine ⟨hu, ?_⟩
    rw [hu] at h1
    have hrel : c * h * z_eq = c / γ * (1 - v_eq) := by linarith
    calc z_eq = (c * h * z_eq) / (c * h) := by field_simp [hc, hh]
      _ = (c / γ * (1 - v_eq)) / (c * h) := by rw [hrel]
      _ = 1 / (γ * h) * (1 - v_eq) := by field_simp [hc, hh, hγ]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, by ring, by ring⟩
    field_simp [hh, hγ]
    ring

/-- The upstream asymptotic state $(0, 1, 0)$ as $\xi \to +\infty$ in Equation (16) is an
equilibrium point of System (15) (`draft.tex:324, 329`). -/
theorem isODEEquilibrium_ahead (w c h γ : ℝ) :
    IsODEEquilibrium w c h γ 0 1 0 := by
  rw [isODEEquilibrium_iff_def]
  refine ⟨by ring, by ring, by ring⟩

/-- The downstream asymptotic state $\left(0, r, \frac{1}{\gamma h}(1 - r)\right)$ as
$\xi \to -\infty$ in Equation (16) is an equilibrium point of System (15) for every
$r \in \mathbb{R}$ (`draft.tex:325, 329`). -/
theorem isODEEquilibrium_behind (w c h γ r : ℝ) (hh : h ≠ 0) (hγ : γ ≠ 0) :
    IsODEEquilibrium w c h γ 0 r (1 / (γ * h) * (1 - r)) := by
  rw [isODEEquilibrium_iff_def]
  refine ⟨?_, by ring, by ring⟩
  field_simp [hh, hγ]
  ring

/-- A constant profile $(U, V, z) \equiv (u^*, v^*, z^*)$ satisfies the 3-component ODE system
(Equation (15)) at all $\xi \in \mathbb{R}$ if and only if $(u^*, v^*, z^*)$ is an equilibrium
point. -/
theorem const_travellingWaveODESystem_iff (w c h γ : ℝ) (K : ℝ → ℝ) (u_eq v_eq z_eq : ℝ) :
    (∀ ξ, TravellingWaveODESystem w c h γ K
      (fun _ ↦ u_eq) (fun _ ↦ v_eq) (fun _ ↦ z_eq) ξ) ↔
      IsODEEquilibrium w c h γ u_eq v_eq z_eq := by
  rw [isODEEquilibrium_iff_def]
  simp only [travellingWaveODESystem_iff, deriv_const, mul_zero]
  constructor
  · intro hsys
    rcases hsys 0 with ⟨h1, h2, h3⟩
    rw [waveBurningIndicator_of_nonpos le_rfl, mul_one] at h2
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩ ξ
    refine ⟨h1.symm, ?_, h3.symm⟩
    rw [h2, zero_mul]

/-! ### Split-domain conservation law and proof of the necessary condition $h < 1$ -/

/-- Behind the fire front ($\xi \le 0$), the combined fuel-thermal quantity
$V(\xi) \exp(\gamma z(\xi))$ has zero derivative wherever $V$ and $z$ are differentiable and
System (15) holds (`draft.tex:333, 336`). -/
theorem hasDerivAt_fuelExpThermal_zero {w c h γ : ℝ} (hc : c ≠ 0) {K U V z : ℝ → ℝ} {ξ : ℝ}
    (hξ : ξ ≤ 0)
    (hV : DifferentiableAt ℝ V ξ)
    (hz : DifferentiableAt ℝ z ξ)
    (hsys : TravellingWaveODESystem w c h γ K U V z ξ) :
    HasDerivAt (fun η ↦ V η * Real.exp (γ * z η)) 0 ξ := by
  rw [travellingWaveODESystem_iff] at hsys
  rcases hsys with ⟨_, hv, hz_rel⟩
  rw [waveBurningIndicator_of_nonpos hξ, mul_one] at hv
  have h1 := hV.hasDerivAt
  have h2 := (hz.hasDerivAt.const_mul γ).exp
  have hprod := h1.mul h2
  convert hprod using 1
  have hV_deriv : deriv V ξ = γ * U ξ * V ξ / c := by
    calc deriv V ξ = (c * deriv V ξ) / c := by field_simp [hc]
      _ = γ * U ξ * V ξ / c := by rw [hv]
  have hz_deriv : deriv z ξ = -U ξ / c := by
    calc deriv z ξ = (c * deriv z ξ) / c := by field_simp [hc]
      _ = -U ξ / c := by rw [hz_rel]
  rw [hV_deriv, hz_deriv]
  ring

/-- Constancy of $V(\xi) \exp(\gamma z(\xi))$ on the burning half-line $(-\infty, 0]$ across the
switching interface $\xi = 0$: for any split-domain solution $(U, V, z)$ of System (15) with
$c \ne 0$, $V(\xi) \exp(\gamma z(\xi)) = V(0) \exp(\gamma z(0))$ for all $\xi \le 0$. -/
theorem fuelExpThermal_eq_on_Iic {w c h γ : ℝ} (hc : c ≠ 0) {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    {ξ : ℝ} (hξ : ξ ≤ 0) :
    V ξ * Real.exp (γ * z ξ) = V 0 * Real.exp (γ * z 0) := by
  rw [isSplitTWODESolution_iff] at hsys
  rcases hsys with ⟨_, hV_cont, hz_cont, _, hz_diff, hV_diff, hu_eq, hv_eq, hz_eq⟩
  let F := fun η ↦ V η * Real.exp (γ * z η)
  have hF_cont : ContinuousOn F (Icc ξ 0) :=
    (hV_cont.mul (Real.continuous_exp.comp (continuous_const.mul hz_cont))).continuousOn
  have hF_right : ∀ η ∈ Ico ξ 0, HasDerivWithinAt F 0 (Ici η) η := by
    intro η hη
    have hη_neg : η < 0 := hη.2
    have hode : TravellingWaveODESystem w c h γ K U V z η := by
      rw [travellingWaveODESystem_iff]
      exact ⟨hu_eq η, hv_eq η hη_neg.ne, hz_eq η⟩
    exact (hasDerivAt_fuelExpThermal_zero hc hη_neg.le
      (hV_diff η hη_neg.ne) (hz_diff η) hode).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hF_cont hF_right
  exact (hconst 0 (right_mem_Icc.mpr hξ)).symm

private theorem V_zero_eq_one_of_ahead {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_pos : ∀ ξ > 0, V ξ = 1) : V 0 = 1 := by
  have htend1 : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) :=
    hV_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (hV_pos ξ hξ).symm)
  exact tendsto_nhds_unique htend1 htend2

/-- Transcendental relation between the downstream residual fuel fraction $r = V(-\infty)$,
the dimensionless convection coefficient $h$, and the front thermal energy $z(0)$ for any
split-domain solution of System (15)–(16) (`draft.tex:333, 336`):
$$r \exp\left(\frac{1 - r}{h}\right) = \exp(\gamma z(0)).$$ -/
theorem fuel_heat_transcendental_identity {w c h γ r : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hV_pos : ∀ ξ > 0, V ξ = 1)
    (hV_bot : Tendsto V atBot (𝓝 r))
    (hz_bot : Tendsto z atBot (𝓝 (1 / (γ * h) * (1 - r)))) :
    r * Real.exp ((1 - r) / h) = Real.exp (γ * z 0) := by
  have hV_cont : Continuous V := (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.2.1
  have hV0 : V 0 = 1 := V_zero_eq_one_of_ahead hV_cont hV_pos
  have htend : Tendsto (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) atBot
      (𝓝 (r * Real.exp (γ * (1 / (γ * h) * (1 - r))))) :=
    hV_bot.mul ((Real.continuous_exp.tendsto _).comp (hz_bot.const_mul γ))
  have hev : (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) =ᶠ[atBot]
      fun _ ↦ V 0 * Real.exp (γ * z 0) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
    exact fuelExpThermal_eq_on_Iic hc hsys hξ
  have hconst_tend : Tendsto (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) atBot
      (𝓝 (V 0 * Real.exp (γ * z 0))) :=
    tendsto_const_nhds.congr' hev.symm
  have heq := tendsto_nhds_unique htend hconst_tend
  rw [hV0, one_mul] at heq
  have hexp_arg : γ * (1 / (γ * h) * (1 - r)) = (1 - r) / h := by
    field_simp [hγ]
  rwa [hexp_arg] at heq

private theorem z_pos_of_nonneg_ahead {w c h γ : ℝ} (hc : 0 < c) {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hU_nonneg : ∀ ξ, 0 ≤ U ξ) (hU0 : U 0 = 1)
    (hz_top : Tendsto z atTop (𝓝 0)) : 0 < z 0 := by
  have hU_cont : Continuous U := (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.1
  have hz_diff : Differentiable ℝ z :=
    (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.2.2.2.2.1
  have hz_eq : ∀ ξ, c * deriv z ξ = -U ξ :=
    (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.2.2.2.2.2.2.2.2
  have hz_anti : Antitone z := by
    apply antitone_of_deriv_nonpos hz_diff
    intro ξ
    have hderiv : deriv z ξ = (-U ξ) / c := by
      calc deriv z ξ = (c * deriv z ξ) / c := by field_simp [hc.ne']
        _ = (-U ξ) / c := by rw [hz_eq ξ]
    rw [hderiv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hU_nonneg ξ)) hc.le
  obtain ⟨δ, hδ_pos, hU_pos⟩ : ∃ δ > 0, ∀ ξ ∈ Icc (0 : ℝ) δ, (1 / 2 : ℝ) < U ξ := by
    have hmem : {ξ : ℝ | (1 / 2 : ℝ) < U ξ} ∈ 𝓝 (0 : ℝ) :=
      hU_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith [hU0]))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε_pos, hsub⟩
    refine ⟨ε / 2, half_pos hε_pos, fun ξ hξ ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
    linarith [hξ.2]
  have hz_strict : StrictAntiOn z (Icc (0 : ℝ) δ) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) δ)
      hz_diff.continuous.continuousOn
      (fun ξ _ ↦ (hz_diff ξ).hasDerivAt.hasDerivWithinAt)
    intro ξ hξ
    rw [interior_Icc] at hξ
    have hderiv : deriv z ξ = (-U ξ) / c := by
      calc deriv z ξ = (c * deriv z ξ) / c := by field_simp [hc.ne']
        _ = (-U ξ) / c := by rw [hz_eq ξ]
    rw [hderiv]
    have hUξ : (1 / 2 : ℝ) < U ξ := hU_pos ξ ⟨hξ.1.le, hξ.2.le⟩
    exact div_neg_of_neg_of_pos (by linarith) hc
  have hz_δ_nonneg : 0 ≤ z δ :=
    le_of_tendsto hz_top ((eventually_ge_atTop δ).mono fun η hη ↦ hz_anti hη)
  have hz_lt : z δ < z 0 :=
    hz_strict (left_mem_Icc.mpr hδ_pos.le) (right_mem_Icc.mpr hδ_pos.le) hδ_pos
  linarith

/-- For any split-domain travelling wave solution with $c > 0$, $\gamma > 0$, $U \ge 0$,
$U(0) = 1$, $V(\xi) = 1$ on $\xi > 0$, $V(-\infty) = r$, $z(+\infty) = 0$, and $z(-\infty) =
z_{-\infty}$,
the residual fuel fraction satisfies $r \in (0, 1)$ and the front thermal energy satisfies
$z(0) > 0$. -/
theorem residualFuel_mem_Ioo_of_isSplitTWODESolution {w c h γ r z_bot : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hU_nonneg : ∀ ξ, 0 ≤ U ξ) (hU0 : U 0 = 1)
    (hV_pos : ∀ ξ > 0, V ξ = 1)
    (hV_bot : Tendsto V atBot (𝓝 r))
    (hz_top : Tendsto z atTop (𝓝 0))
    (hz_bot : Tendsto z atBot (𝓝 z_bot)) :
    r ∈ Ioo (0 : ℝ) 1 ∧ 0 < z 0 := by
  have hz0_pos : 0 < z 0 := z_pos_of_nonneg_ahead hc hsys hU_nonneg hU0 hz_top
  rcases (isSplitTWODESolution_iff w c h γ K U V z).mp hsys with
    ⟨hU_cont, hV_cont, _, _, _, hV_diff, _, hv_eq, _⟩
  have hV0 : V 0 = 1 := V_zero_eq_one_of_ahead hV_cont hV_pos
  have hid : ∀ ξ ≤ 0, V ξ * Real.exp (γ * z ξ) = Real.exp (γ * z 0) := by
    intro ξ hξ
    have h := fuelExpThermal_eq_on_Iic hc.ne' hsys hξ
    rwa [hV0, one_mul] at h
  have hV_nonneg : ∀ ξ ≤ 0, 0 ≤ V ξ := by
    intro ξ hξ
    have hmul : V ξ = Real.exp (γ * z 0) * Real.exp (-(γ * z ξ)) := by
      calc V ξ = (V ξ * Real.exp (γ * z ξ)) * Real.exp (-(γ * z ξ)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (γ * z 0) * Real.exp (-(γ * z ξ)) := by rw [hid ξ hξ]
    rw [hmul]
    positivity
  have hr_eq : r = Real.exp (γ * (z 0 - z_bot)) := by
    have htend : Tendsto (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) atBot
        (𝓝 (r * Real.exp (γ * z_bot))) :=
      hV_bot.mul ((Real.continuous_exp.tendsto _).comp (hz_bot.const_mul γ))
    have hev : (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) =ᶠ[atBot]
        fun _ ↦ Real.exp (γ * z 0) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      exact hid ξ hξ
    have hconst_tend : Tendsto (fun ξ ↦ V ξ * Real.exp (γ * z ξ)) atBot
        (𝓝 (Real.exp (γ * z 0))) :=
      tendsto_const_nhds.congr' hev.symm
    have heq := tendsto_nhds_unique htend hconst_tend
    calc r = (r * Real.exp (γ * z_bot)) * Real.exp (-(γ * z_bot)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (γ * z 0) * Real.exp (-(γ * z_bot)) := by rw [heq]
      _ = Real.exp (γ * (z 0 - z_bot)) := by
          rw [← Real.exp_add]
          ring_nf
  have hr_pos : 0 < r := by
    rw [hr_eq]
    exact Real.exp_pos _
  have hV_mono_Iic : MonotoneOn V (Iic (0 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic (0 : ℝ)) hV_cont.continuousOn
      (fun ξ hξ ↦ (hV_diff ξ (by rw [interior_Iic] at hξ; exact hξ.ne)).hasDerivAt.hasDerivWithinAt)
    intro ξ hξ
    rw [interior_Iic] at hξ
    have hderiv : deriv V ξ = γ * U ξ * V ξ / c := by
      calc deriv V ξ = (c * deriv V ξ) / c := by field_simp [hc.ne']
        _ = γ * U ξ * V ξ / c := by
            rw [hv_eq ξ hξ.ne, waveBurningIndicator_of_nonpos hξ.le, mul_one]
    rw [hderiv]
    have hVξ := hV_nonneg ξ hξ.le
    have hUξ := hU_nonneg ξ
    positivity
  obtain ⟨δ, hδ_neg, hU_neg_pos⟩ : ∃ δ < (0 : ℝ), ∀ ξ ∈ Icc δ 0, (1 / 2 : ℝ) < U ξ := by
    have hmem : {ξ : ℝ | (1 / 2 : ℝ) < U ξ} ∈ 𝓝 (0 : ℝ) :=
      hU_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith [hU0]))
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε_pos, hsub⟩
    refine ⟨-(ε / 2), neg_lt_zero.mpr (half_pos hε_pos), fun ξ hξ ↦ hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hξ.2]
    linarith [hξ.1]
  have hV_strict_Icc : StrictMonoOn V (Icc δ 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc δ 0) hV_cont.continuousOn
      (fun ξ hξ ↦ (hV_diff ξ
        (by rw [interior_Icc] at hξ; exact hξ.2.ne)).hasDerivAt.hasDerivWithinAt)
    intro ξ hξ
    rw [interior_Icc] at hξ
    have hderiv : deriv V ξ = γ * U ξ * V ξ / c := by
      calc deriv V ξ = (c * deriv V ξ) / c := by field_simp [hc.ne']
        _ = γ * U ξ * V ξ / c := by
            rw [hv_eq ξ hξ.2.ne, waveBurningIndicator_of_nonpos hξ.2.le, mul_one]
    rw [hderiv]
    have hVξ : 0 < V ξ := by
      have hmul : V ξ = Real.exp (γ * z 0) * Real.exp (-(γ * z ξ)) := by
        calc V ξ = (V ξ * Real.exp (γ * z ξ)) * Real.exp (-(γ * z ξ)) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = Real.exp (γ * z 0) * Real.exp (-(γ * z ξ)) := by rw [hid ξ hξ.2.le]
      rw [hmul]
      positivity
    have hUξ : (1 / 2 : ℝ) < U ξ := hU_neg_pos ξ ⟨hξ.1.le, hξ.2.le⟩
    positivity
  have hr_le_Vδ : r ≤ V δ :=
    le_of_tendsto hV_bot ((eventually_le_atBot δ).mono fun η hη ↦
      hV_mono_Iic (hη.trans hδ_neg.le) hδ_neg.le hη)
  have hVδ_lt : V δ < V 0 :=
    hV_strict_Icc (left_mem_Icc.mpr hδ_neg.le) (right_mem_Icc.mpr hδ_neg.le) hδ_neg
  exact ⟨⟨hr_pos, by linarith⟩, hz0_pos⟩

/-- Elementary exponential inequality underlying the necessary condition $h < 1$:
for any residual fuel fraction $r \in (0, 1)$ and any $h \ge 1$,
$$r \exp\left(\frac{1 - r}{h}\right) < 1.$$ -/
theorem fuel_heat_lhs_lt_one_of_one_le_h {r h : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hh : 1 ≤ h) :
    r * Real.exp ((1 - r) / h) < 1 := by
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hdiv_le : (1 - r) / h ≤ 1 - r := div_le_self hsub_pos.le hh
  have hexp_le : Real.exp ((1 - r) / h) ≤ Real.exp (1 - r) :=
    Real.exp_le_exp.mpr hdiv_le
  have hr_lt_exp : r < Real.exp (r - 1) := by
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    have h1 := Real.add_one_lt_exp hne
    linarith
  calc r * Real.exp ((1 - r) / h)
      ≤ r * Real.exp (1 - r) := mul_le_mul_of_nonneg_left hexp_le hr0.le
    _ < Real.exp (r - 1) * Real.exp (1 - r) :=
        mul_lt_mul_of_pos_right hr_lt_exp (Real.exp_pos _)
    _ = Real.exp ((r - 1) + (1 - r)) := (Real.exp_add (r - 1) (1 - r)).symm
    _ = 1 := by simp

/-- Necessary condition $h < 1$ for the existence of travelling wave solutions of the ADR-PF
system (Claim 1 and Section 3, `draft.tex:333, 336`):
If $(U, V, z)$ is a split-domain solution of System (15)–(16) with $c \ne 0$, $\gamma > 0$,
and non-negative front thermal energy $z(0) \ge 0$, then necessarily $h < 1$. -/
theorem h_lt_one_of_travellingWaveODE {w c h γ r : ℝ}
    (hc : c ≠ 0) (hγ : 0 < γ)
    {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hbc : TravellingWaveODEBoundary h γ r U V z)
    (hz0 : 0 ≤ z 0) :
    h < 1 := by
  rw [travellingWaveODEBoundary_iff] at hbc
  rcases hbc with ⟨⟨hr0, hr1⟩, _, _, _, _, hV_bot, hz_bot, _, _, _, hahead⟩
  have hid := fuel_heat_transcendental_identity hc hγ.ne' hsys
    (fun ξ hξ ↦ (hahead ξ hξ).2) hV_bot hz_bot
  have hrhs : 1 ≤ Real.exp (γ * z 0) :=
    Real.one_le_exp (mul_nonneg hγ.le hz0)
  by_contra hge
  push Not at hge
  have hlt := fuel_heat_lhs_lt_one_of_one_le_h hr0 hr1 hge
  linarith

/-- Non-existence of travelling waves for high convective heat loss $h \ge 1$
(Section 3, `draft.tex:336`, and Figure 2(g)–(h), `draft.tex:452–453, 475`):
for $h \ge 1$ and $\gamma > 0$, there is no split-domain trajectory $(U, V, z)$ of System
(15)–(16) with $c \ne 0$ and $z(0) \ge 0$. -/
theorem no_travellingWaveODE_of_one_le_h {w c h γ r : ℝ}
    (hc : c ≠ 0) (hh : 1 ≤ h) (hγ : 0 < γ)
    {K U V z : ℝ → ℝ}
    (hz0 : 0 ≤ z 0) :
    ¬ (IsSplitTWODESolution w c h γ K U V z ∧
      TravellingWaveODEBoundary h γ r U V z) := by
  rintro ⟨hsys, hbc⟩
  have hlt := h_lt_one_of_travellingWaveODE hc hγ hsys hbc hz0
  linarith

/-- Positivity of the wave speed $c > 0$ in the orientation of System (15)–(16):
if $(U, V, z)$ is a split-domain solution of System (15)–(16) with $c \ne 0$, $h > 0$,
$\gamma > 0$, and non-negative temperature $U(\xi) \ge 0$ for all $\xi \in \mathbb{R}$, then
$c > 0$. -/
theorem wave_speed_pos_of_travellingWaveODE {w c h γ r : ℝ}
    (hc : c ≠ 0) (hh : 0 < h) (hγ : 0 < γ)
    {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hbc : TravellingWaveODEBoundary h γ r U V z)
    (hU_nonneg : ∀ ξ, 0 ≤ U ξ) :
    0 < c := by
  rw [travellingWaveODEBoundary_iff] at hbc
  rcases hbc with ⟨⟨_, hr1⟩, _, _, hz_top, _, _, hz_bot, _, _, _, _⟩
  have hz_diff : Differentiable ℝ z :=
    (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.2.2.2.2.1
  have hz_eq : ∀ ξ, c * deriv z ξ = -U ξ :=
    (isSplitTWODESolution_iff w c h γ K U V z).mp hsys |>.2.2.2.2.2.2.2.2
  by_contra hle
  push Not at hle
  have hc_neg : c < 0 := lt_of_le_of_ne hle hc
  have hz_mono : Monotone z := by
    apply monotone_of_deriv_nonneg hz_diff
    intro ξ
    have hderiv : deriv z ξ = (-U ξ) / c := by
      calc deriv z ξ = (c * deriv z ξ) / c := by field_simp [hc]
        _ = (-U ξ) / c := by rw [hz_eq ξ]
    rw [hderiv]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (hU_nonneg ξ)) hc_neg.le
  have hz_bot_pos : 0 < 1 / (γ * h) * (1 - r) := by
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hle_zero : ∀ ξ, z ξ ≤ 0 :=
    fun ξ ↦ ge_of_tendsto hz_top ((eventually_ge_atTop ξ).mono fun η hη ↦ hz_mono hη)
  have hbot_le_zero : 1 / (γ * h) * (1 - r) ≤ 0 :=
    le_of_tendsto hz_bot (Eventually.of_forall hle_zero)
  linarith

/-- Necessary condition $h < 1$ from non-negativity of temperature alone (`draft.tex:333, 336`):
for any split-domain solution of System (15)–(16) with $c \ne 0$, $h > 0$, $\gamma > 0$, and
$U(\xi) \ge 0$ for all $\xi \in \mathbb{R}$, we have $c > 0$, $z(0) > 0$, and $h < 1$. -/
theorem h_lt_one_of_nonneg_travellingWaveODE {w c h γ r : ℝ}
    (hc : c ≠ 0) (hh : 0 < h) (hγ : 0 < γ)
    {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hbc : TravellingWaveODEBoundary h γ r U V z)
    (hU_nonneg : ∀ ξ, 0 ≤ U ξ) :
    h < 1 := by
  have hc_pos : 0 < c := wave_speed_pos_of_travellingWaveODE hc hh hγ hsys hbc hU_nonneg
  have hbc' := (travellingWaveODEBoundary_iff h γ r U V z).mp hbc
  have hz0_pos : 0 < z 0 :=
    z_pos_of_nonneg_ahead hc_pos hsys hU_nonneg hbc'.2.2.2.2.2.2.2.2.2.1 hbc'.2.2.2.1
  exact h_lt_one_of_travellingWaveODE hc hγ hsys hbc hz0_pos.le

/-- Non-existence of non-negative travelling waves for high convective heat loss $h \ge 1$
(`draft.tex:336, 452–453, 475`): for $c \ne 0$, $h \ge 1$, and $\gamma > 0$, no split-domain
solution of System (15)–(16) can have non-negative temperature $U \ge 0$. -/
theorem no_nonneg_existsForwardTW_of_one_le_h {w c h γ : ℝ}
    (hc : c ≠ 0) (hh : 1 ≤ h) (hγ : 0 < γ) (K : ℝ → ℝ) :
    ¬ ∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
      IsSplitTWODESolution w c h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z := by
  rintro ⟨r, U, V, z, hU_nonneg, hsys, hbc⟩
  have hlt :=
    h_lt_one_of_nonneg_travellingWaveODE hc (lt_of_lt_of_le zero_lt_one hh) hγ hsys hbc hU_nonneg
  linarith

/-- Non-differentiability of the fuel profile $V$ at the ignition interface $\xi = 0$:
for any split-domain solution of System (15) with $c \ne 0$, $\gamma \ne 0$, $U(0) = 1$, and
$V(\xi) = 1$ on $\xi > 0$, the right derivative at $0$ is $0$ whereas the left-hand derivative
tends to $\gamma / c \ne 0$, so $V$ is not differentiable at $\xi = 0$. -/
theorem not_differentiableAt_V_zero_of_isSplitTWODESolution {w c h γ : ℝ}
    (hc : c ≠ 0) (hγ : γ ≠ 0) {K U V z : ℝ → ℝ}
    (hsys : IsSplitTWODESolution w c h γ K U V z)
    (hU0 : U 0 = 1) (hV_pos : ∀ ξ > 0, V ξ = 1) :
    ¬ DifferentiableAt ℝ V 0 := by
  rcases (isSplitTWODESolution_iff w c h γ K U V z).mp hsys with
    ⟨hU_cont, hV_cont, _, _, _, hV_diff, _, hv_eq, _⟩
  have hV0 : V 0 = 1 := V_zero_eq_one_of_ahead hV_cont hV_pos
  intro hV0_diff
  have hL0 : deriv V 0 = 0 := by
    have h1 : HasDerivWithinAt V (deriv V 0) (Ioi (0 : ℝ)) 0 :=
      hV0_diff.hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt V 0 (Ioi (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (1 : ℝ)).congr
        (fun ξ hξ ↦ hV_pos ξ hξ) hV0
    exact (h1.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  have hV0_has : HasDerivAt V 0 0 := by
    simpa [hL0] using hV0_diff.hasDerivAt
  let d : ℝ := γ / c
  have hd_ne : d ≠ 0 := div_ne_zero hγ hc
  have hhalf_pos : 0 < |d| / 2 := half_pos (abs_pos.mpr hd_ne)
  let f : ℝ → ℝ := fun ξ ↦ γ * U ξ * V ξ / c
  have hf_cont : ContinuousAt f 0 :=
    (((continuous_const.mul hU_cont).mul hV_cont).div_const c).continuousAt
  have hf0 : f 0 = d := by
    dsimp [f, d]
    rw [hU0, hV0, mul_one, mul_one]
  have hf_mem : f ⁻¹' Metric.ball d (|d| / 2) ∈ 𝓝 (0 : ℝ) := by
    have hball : Metric.ball d (|d| / 2) ∈ 𝓝 (f 0) := by
      rw [hf0]
      exact Metric.ball_mem_nhds d hhalf_pos
    exact hf_cont.preimage_mem_nhds hball
  rcases Metric.mem_nhds_iff.mp hf_mem with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  have hslope_tend : Tendsto (slope V 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hasDerivAt_iff_tendsto_slope.mp hV0_has
  have hslope_ev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |slope V 0 x| < |d| / 2 := by
    have hball : Metric.ball (0 : ℝ) (|d| / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 hhalf_pos
    simpa [Metric.mem_ball, Real.dist_eq] using hslope_tend.eventually hball
  rcases Metric.mem_nhdsWithin_iff.mp hslope_ev with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
  let x : ℝ := -(min δ₁ δ₂ / 2)
  have hx_neg : x < 0 := neg_lt_zero.mpr (half_pos (lt_min hδ₁_pos hδ₂_pos))
  have hx_ne : x ≠ 0 := hx_neg.ne
  have hx_abs1 : |x| < δ₁ := by
    dsimp [x]
    rw [abs_neg, abs_of_pos (half_pos (lt_min hδ₁_pos hδ₂_pos))]
    linarith [min_le_left δ₁ δ₂]
  have hx_abs2 : |x| < δ₂ := by
    dsimp [x]
    rw [abs_neg, abs_of_pos (half_pos (lt_min hδ₁_pos hδ₂_pos))]
    linarith [min_le_right δ₁ δ₂]
  have hx_slope : |slope V 0 x| < |d| / 2 := by
    refine hδ₂_sub ⟨?_, hx_ne⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hx_abs2
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope V hx_neg hV_cont.continuousOn
    (fun η hη ↦ (hV_diff η hη.2.ne).differentiableWithinAt)
  have hη_neg : η < 0 := hη_mem.2
  have hη_deriv : deriv V η = f η := by
    dsimp [f]
    calc deriv V η = (c * deriv V η) / c := by field_simp [hc]
      _ = γ * U η * V η / c := by
          rw [hv_eq η hη_neg.ne, waveBurningIndicator_of_nonpos hη_neg.le, mul_one]
  have hη_abs : |η| < δ₁ := by
    rw [abs_of_neg hη_neg]
    have hx_abs : -x = |x| := (abs_of_neg hx_neg).symm
    linarith [hη_mem.1]
  have hη_close : |f η - d| < |d| / 2 := by
    have hmem : f η ∈ Metric.ball d (|d| / 2) :=
      hδ₁_sub (by simpa [Metric.mem_ball, Real.dist_eq] using hη_abs)
    simpa [Metric.mem_ball, Real.dist_eq] using hmem
  have hslope_eq : slope V 0 x = f η := by
    rw [slope_def_field, ← hη_deriv, hη_eq]
    have hx0 : 0 - x = -(x - 0) := by ring
    have hVx : V 0 - V x = -(V x - V 0) := by ring
    rw [hx0, hVx, neg_div_neg_eq]
  have htri : |d| ≤ |d - slope V 0 x| + |slope V 0 x| := by
    simpa [sub_add_cancel] using abs_add_le (d - slope V 0 x) (slope V 0 x)
  rw [abs_sub_comm, hslope_eq] at htri
  rw [hslope_eq] at hx_slope
  linarith

/-! ### Directional symmetry and Claim 1 (Existence of travelling waves) -/

@[simp]
theorem spatialReflect_spatialReflect (u : ℝ → ℝ → ℝ) :
    spatialReflect (spatialReflect u) = u := by
  ext x t
  rw [spatialReflect_def, spatialReflect_def, neg_neg]

/-- Under spatial reflection, the cumulative dimensionless ignition indicator at $(x, t)$ is
evaluated at $(-x, t)$. -/
theorem dimensionlessIgnitedSet_indicator_spatialReflect (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (dimensionlessIgnitedSet (spatialReflect u) t).indicator (fun _ ↦ (1 : ℝ)) x =
      (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) (-x) := by
  have hmem : x ∈ dimensionlessIgnitedSet (spatialReflect u) t ↔
      -x ∈ dimensionlessIgnitedSet u t := by
    simp only [mem_dimensionlessIgnitedSet_iff, spatialReflect_def]
  by_cases hx : x ∈ dimensionlessIgnitedSet (spatialReflect u) t
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
  · have hx' : -x ∉ dimensionlessIgnitedSet u t := fun h ↦ hx (hmem.mpr h)
    simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

/-- Directional reflection symmetry of the 1D dimensionless ADR-PF PDE (Equation (7),
`draft.tex:336, 511`):
If $(u, v)$ satisfies the 1D dimensionless ADR-PF system (7) with wind speed $w$ at $(-x, t)$,
then the spatially reflected fields $\tilde{u}(x,t) = u(-x,t)$ and $\tilde{v}(x,t) = v(-x,t)$
satisfy the 1D dimensionless ADR-PF system (7) with reflected wind speed $w' = -w$ at $(x, t)$. -/
theorem dimensionlessADRPFPDE_spatialReflect (w h γ : ℝ) (K : ℝ → ℝ)
    (u v : ℝ → ℝ → ℝ) (x t : ℝ)
    (hu_x : ∀ y, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hflux : DifferentiableAt ℝ (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) (-x))
    (hpde : DimensionlessADRPFPDE w h γ K u v (-x) t) :
    DimensionlessADRPFPDE (-w) h γ K (spatialReflect u) (spatialReflect v) x t := by
  have hux : ∀ y, deriv (fun z ↦ spatialReflect u z t) y = -deriv (fun z ↦ u z t) (-y) := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have hfun : (fun z ↦ spatialReflect u z t) = (fun z ↦ u z t) ∘ fun z ↦ -z :=
      funext fun z ↦ spatialReflect_def u z t
    have h2 : HasDerivAt (fun z ↦ spatialReflect u z t)
        (deriv (fun z ↦ u z t) (-y) * (-1)) y := by
      rw [hfun]
      exact (hu_x (-y)).hasDerivAt.comp y h1
    rw [h2.deriv]
    ring
  have hDiff : deriv (fun y ↦ K (spatialReflect u y t) *
      deriv (fun z ↦ spatialReflect u z t) y) x =
      deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) (-x) := by
    have hfun : (fun y ↦ K (spatialReflect u y t) * deriv (fun z ↦ spatialReflect u z t) y) =
        fun y ↦ (-1 : ℝ) * (K (u (-y) t) * deriv (fun z ↦ u z t) (-y)) := by
      ext y
      rw [hux y, spatialReflect_def]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y ↦ K (u (-y) t) * deriv (fun z ↦ u z t) (-y))
        (deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) (-x) * (-1)) x := by
      simpa [Function.comp_def] using hflux.hasDerivAt.comp x h1
    have h3 := h2.const_mul (-1 : ℝ)
    rw [h3.deriv]
    ring
  rw [dimensionlessADRPFPDE_iff] at hpde ⊢
  rcases hpde with ⟨hpde1, hpde2⟩
  rw [hux x, hDiff, dimensionlessIgnitedSet_indicator_spatialReflect]
  simp only [spatialReflect_def]
  constructor
  · linarith
  · exact hpde2

/-- For zero wind speed ($w = 0$), a forward travelling wave with speed $c > 0$ exists if and
only if a symmetric backward travelling wave with speed $-c < 0$ exists (`draft.tex:336, 452`). -/
theorem existsBackwardTW_zero_wind_iff (c h γ : ℝ) (K : ℝ → ℝ) :
    ExistsBackwardTW 0 (-c) h γ K ↔ ExistsForwardTW 0 c h γ K := by
  rw [existsBackwardTW_def, existsForwardTW_def, existsForwardTW_def]
  simp

/-- Unconditional refutation of the literal negative-speed ODE interpretation (`draft.tex:333`):
in the fixed orientation $\xi = x - ct$ of System (15)–(16), no split-domain travelling wave
with non-negative temperature $U \ge 0$ can have speed $c < 0$ when $h > 0$ and $\gamma > 0$. -/
theorem no_nonneg_splitTWODE_of_c_neg {w c h γ : ℝ} (hc : c < 0) (hh : 0 < h) (hγ : 0 < γ)
    (K : ℝ → ℝ) :
    ¬ ∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
      IsSplitTWODESolution w c h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z := by
  rintro ⟨r, U, V, z, hU_nonneg, hsys, hbc⟩
  have hc_pos := wave_speed_pos_of_travellingWaveODE hc.ne hh hγ hsys hbc hU_nonneg
  linarith

/-- Unconditional disproof of `LiteralClaim1ODE` (`draft.tex:333–334`) for all $h > 0$,
$\gamma > 0$, and $K$: the literal reading requiring both $c_+ > 0$ and $c_- < 0$ to solve
System (15)–(16) directly in the unreflected coordinate $\xi = x - ct$ with $U \ge 0$ is
impossible, because $U \ge 0$ forces $c > 0$. -/
theorem not_literalClaim1ODE_of_nonneg {h γ : ℝ} (hh : 0 < h) (hγ : 0 < γ) (K : ℝ → ℝ) :
    ¬ LiteralClaim1ODE h γ K := by
  rw [literalClaim1ODE_iff]
  rintro ⟨_, wbar, hwbar, hmild, _⟩
  rcases hmild 0 ⟨le_rfl, hwbar⟩ with ⟨_, c_neg, _, hc_neg, _, _, r, U, V, z, hU, hsys, hbc⟩
  exact no_nonneg_splitTWODE_of_c_neg hc_neg hh hγ K ⟨r, U, V, z, hU, hsys, hbc⟩

/-- Zero-wind directional symmetry (`draft.tex:336, 452`): if a forward travelling wave with
speed $c > 0$ exists at $w = 0$, then a reflected backward travelling wave with speed $-c < 0$
exists at $w = 0$, and their signed speeds sum to $0$. -/
theorem symmetric_speeds_sum_zero {c h γ : ℝ} {K : ℝ → ℝ}
    (hfwd : ExistsForwardTW 0 c h γ K) :
    ExistsBackwardTW 0 (-c) h γ K ∧ c + (-c) = 0 :=
  ⟨(existsBackwardTW_zero_wind_iff c h γ K).mpr hfwd, add_neg_cancel c⟩

end Papers.arxiv_2401_17468
