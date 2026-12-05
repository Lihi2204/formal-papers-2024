module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.IntegralToHeat
public import Papers.arxiv_2402_15311.MicroscopicToIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scaling Limit of the Kuramoto Model on Random Geometric Graphs

Formalizes the main theorems of Cirelli, Groisman, Huang, and Vivas (`arXiv:2402.15311`):

1. **`kuramoto_scaling_limit_ae` (`\label{thm.main}`, `main_black.tex`, lines 469--478)**:
   For fixed $T > 0$, $d \ge 1$, a radially symmetric compactly supported interaction kernel $K$
   bounded by $M \ge 1$, pseudo-periodic initial lift
   $\tilde u_0 \in C^{2,\alpha}_{\mathrm{loc}}(\mathbb{R}^d)$ ($\alpha \in (0, 1)$), scaling radii
   $\varepsilon_n \to 0$ with
   $\liminf_{n\to\infty} \varepsilon_n^{d+2} n / \log n = \infty$ (`IsScalingRegime d ε`), and
   initial conditions $u^n_0$ satisfying
   $\sum_{n=0}^\infty \mathbb{P}(\|u^n_0 - \tilde u_0\|_{L^\infty(V_n)} > \delta) < \infty$
   for every $\delta > 0$, the homogeneous Kuramoto solution $u^n$ on the torus random geometric
   graph converges almost surely uniformly on $[0, T] \times V_n$ to the pseudo-periodic solution
   $u$ of the heat equation $\partial_t u = \frac{\kappa_2}{2d} \Delta u$.
2. **`kuramoto_scaling_limit_quantitative` (`main_black.tex`, lines 481--487)**:
   Non-asymptotic finite-$n$ probability bound combining the deterministic $O(\varepsilon^\alpha)$
   nonlocal-to-heat error (`integralSol_sub_heatSol_le`) with the exponential
   microscopic-to-integral concentration bound (`kuramoto_sub_integralSol_nonasymp_bound`).
3. **`kuramoto_twisted_state_persistence_lift_ae` &
   `kuramoto_twisted_state_persistence_circle_ae` (`\label{cor}`, lines 492--503)**:
   For any $k \in \mathbb{Z}$, $1 \le \ell \le d$, and initial datum $u_0$ in the $L^\infty$
   domain of attraction $\mathcal{A}_{k,\ell}$ of the continuous twisted state $u_{k,\ell}$
   (either on the lift $\mathbb{R}^d$ or on the circle $\mathbb{T}$), for every $\eta > 0$ there
   exists $T_0 < \infty$ such that for all $T \ge T_0$, almost surely
   $\limsup_{n\to\infty} \sup_{x_i \in V_n} d(u^n(T, x_i), u_{k,\ell}(x_i)) < \eta$.

## Main declarations

- `kuramoto_scaling_limit_ae`: almost-sure uniform scaling limit.
- `kuramoto_scaling_limit_quantitative`: finite-$n$ quantitative concentration bound.
- `kuramoto_twisted_state_persistence_lift_ae`: long-time persistence near continuous twisted
  states on the pseudo-periodic lift.
- `kuramoto_twisted_state_persistence_circle_ae`: long-time persistence near continuous twisted
  states in circle geodesic distance on $\mathbb{T}$.

## Source correspondence (`main_black.tex`)

- Lines 469--478: `kuramoto_scaling_limit_ae`.
- Lines 481--487 (Remark): `kuramoto_scaling_limit_quantitative`.
- Lines 492--503: `kuramoto_twisted_state_persistence_lift_ae`,
  `kuramoto_twisted_state_persistence_circle_ae`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_15311

/-! ### Main Theorem: Almost-sure scaling limit to the heat equation -/

/-- Main scaling-limit theorem (`\label{thm.main}`, `main_black.tex`, lines 469--478):
under `IsScalingRegime d ε`, pseudo-periodic initial condition
$u_0 \in C^{2,\alpha}_{\mathrm{loc}}(\mathbb{R}^d)$ with $\alpha \in (0, 1)$, and summable
initial-data $L^\infty(V_n)$ deviation probabilities, the solution $u^n$ of the Kuramoto ODE on
the torus random geometric graph converges almost surely uniformly on $[0, T] \times V_n$ to the
pseudo-periodic solution $u$ of $\partial_t u = \frac{\kappa_2}{2d} \Delta u$. -/
theorem kuramoto_scaling_limit_ae {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_reg : IsC2HolderLoc α u₀)
    {T : ℝ} (hT : 0 < T)
    {ε : ℕ → ℝ} (hε_reg : IsScalingRegime d ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : ∀ n, iIndepFun (X n) P)
    (h_law : ∀ n (i : Fin n), Measure.map (X n i) P = uniformTorusBoxMeasure d)
    {u0n : (n : ℕ) → Ω → Fin n → ℝ}
    (hu₀_init : ∀ δ > 0, Summable fun n : ℕ ↦
      P.real {ω | ∃ i : Fin n, δ < |u0n n ω i - u₀ (X n i ω)|}) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : Fin n) (t : Set.Icc 0 T),
      |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
        heatSol (kernelMoment K 2) u₀ t.1 (X n i ω)| ≤ δ := by
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀_reg.contDiff.of_le one_le_two
  rcases integralSol_sub_heatSol_le hd hK hα0 hα1 hu₀_per hu₀_reg hT with
    ⟨C_conv, hC_conv_pos, ε₀, hε₀_mem, hconv⟩
  filter_upwards [kuramoto_tendsto_integralSol_ae hd hK hM hMK hu₀_per hu₀_c1 hT
    hε_reg h_indep h_law hu₀_init] with ω hmicro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rcases hmicro (δ / 2) hδ2 with ⟨N₁, hN₁⟩
  have h_rpow_tendsto : Tendsto (fun n : ℕ ↦ C_conv * (ε n) ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (ε n) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hα0.le)).tendsto.comp hε_reg.tendsto_zero
    rw [Real.zero_rpow hα0.ne'] at h0
    simpa only [mul_zero] using h0.const_mul C_conv
  have hev_eps : ∀ᶠ n : ℕ in atTop, ε n < ε₀ :=
    hε_reg.tendsto_zero.eventually (gt_mem_nhds hε₀_mem.1)
  have hev_err : ∀ᶠ n : ℕ in atTop, C_conv * (ε n) ^ α < δ / 2 :=
    h_rpow_tendsto.eventually (gt_mem_nhds hδ2)
  rcases Filter.eventually_atTop.mp (hev_eps.and hev_err) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn i t ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn) i t
  rcases hN₂ n ((le_max_right N₁ N₂).trans hn) with ⟨hε_lt, herr_lt⟩
  have h2 := hconv (ε n) ⟨hε_reg.pos n, hε_lt⟩ t.1 t.2 (X n i ω)
  have htri :
      |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
          heatSol (kernelMoment K 2) u₀ t.1 (X n i ω)| ≤
        |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
            integralSol d K (ε n) u₀ t.1 (X n i ω)| +
          |integralSol d K (ε n) u₀ t.1 (X n i ω) -
            heatSol (kernelMoment K 2) u₀ t.1 (X n i ω)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le
        (kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
          integralSol d K (ε n) u₀ t.1 (X n i ω))
        (integralSol d K (ε n) u₀ t.1 (X n i ω) -
          heatSol (kernelMoment K 2) u₀ t.1 (X n i ω))
  linarith

/-! ### Quantitative finite-$n$ concentration bound (Remark, lines 481--487) -/

/-- Non-asymptotic finite-$n$ probability bound (`main_black.tex`, lines 481--487) combining the
deterministic $O(\varepsilon^\alpha)$ integral-to-heat convergence estimate with the exponential
microscopic-to-integral concentration bound. -/
theorem kuramoto_scaling_limit_quantitative {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_reg : IsC2HolderLoc α u₀)
    {T : ℝ} (hT : 0 < T) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ →
      ∀ {n : ℕ},
      ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
        iIndepFun X P →
        (∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) →
        ∀ u0n : Ω → Fin n → ℝ,
          P.real {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
            δ + C₂ * ε ^ α <
              |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
                heatSol (kernelMoment K 2) u₀ t.1 (X i ω)|} ≤
          C₁ * (n : ℝ) ^ 3 * Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
          2 * P.real {ω | ∃ i : Fin n, δ / 4 < |u0n ω i - u₀ (X i ω)|} := by
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀_reg.contDiff.of_le one_le_two
  rcases integralSol_sub_heatSol_le hd hK hα0 hα1 hu₀_per hu₀_reg hT with
    ⟨C₂, hC₂_pos, ε₁, hε₁_mem, hconv⟩
  rcases kuramoto_sub_integralSol_nonasymp_bound hd hK hM hMK hu₀_per hu₀_c1 hT with
    ⟨ε₂, hε₂_mem, C₁', C₃, hC₁'_pos, hC₃_pos, hmicro⟩
  let C₁ : ℝ := max (2 * C₁') C₃⁻¹
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC₁_ge : 2 * C₁' ≤ C₁ := le_max_left _ _
  have hC₁_inv : C₁⁻¹ ≤ C₃ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hC₃_pos) (le_max_right (2 * C₁') C₃⁻¹)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, min ε₁ ε₂,
    ⟨lt_min hε₁_mem.1 hε₂_mem.1, (min_le_left _ _).trans_lt hε₁_mem.2⟩, ?_⟩
  intro ε hε n δ hδ Ω _ P X h_indep h_law u0n
  cases n with
  | zero =>
    have hempty :
        {ω | ∃ (i : Fin 0) (t : Set.Icc 0 T),
          δ + C₂ * ε ^ α <
            |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
              heatSol (kernelMoment K 2) u₀ t.1 (X i ω)|} = ∅ := by
      ext ω
      simp
    rw [hempty, measureReal_empty]
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  | succ n =>
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
    have hsub :
        {ω | ∃ (i : Fin (n + 1)) (t : Set.Icc 0 T),
          δ + C₂ * ε ^ α <
            |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
              heatSol (kernelMoment K 2) u₀ t.1 (X i ω)|} ⊆
        {ω | ∃ (i : Fin (n + 1)) (t : Set.Icc 0 T),
          δ < |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
            integralSol d K ε u₀ t.1 (X i ω)|} := by
      rintro ω ⟨i, t, hgt⟩
      refine ⟨i, t, ?_⟩
      have h2 := hconv ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ t.1 t.2 (X i ω)
      have htri :
          |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
              heatSol (kernelMoment K 2) u₀ t.1 (X i ω)| ≤
            |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
                integralSol d K ε u₀ t.1 (X i ω)| +
              |integralSol d K ε u₀ t.1 (X i ω) -
                heatSol (kernelMoment K 2) u₀ t.1 (X i ω)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le
            (kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
              integralSol d K ε u₀ t.1 (X i ω))
            (integralSol d K ε u₀ t.1 (X i ω) -
              heatSol (kernelMoment K 2) u₀ t.1 (X i ω))
      linarith
    have hm := hmicro hδ ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ h_indep h_law u0n
    have hε_pos : 0 < ε := hε.1
    have hδ_pos : 0 < δ := hδ.1
    have hε_lt_one : ε < 1 := hε.2.trans ((min_le_left _ _).trans_lt hε₁_mem.2)
    have hpow :
        ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2 ≤ ε ^ d * ((n + 1 : ℕ) : ℝ) := by
      have hε2_le : ε ^ 2 ≤ 1 := by nlinarith [hε_pos, hε_lt_one]
      have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ.2]
      have hprod_le : ε ^ 2 * δ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε, sq_nonneg δ]
      have hfac_nonneg : 0 ≤ ε ^ d * ((n + 1 : ℕ) : ℝ) := by positivity
      calc
        ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2
            = (ε ^ d * ((n + 1 : ℕ) : ℝ)) * (ε ^ 2 * δ ^ 2) := by rw [pow_add]; ring
        _ ≤ (ε ^ d * ((n + 1 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod_le hfac_nonneg
        _ = ε ^ d * ((n + 1 : ℕ) : ℝ) := mul_one _
    have hexp1 :
        Real.exp (-C₃ * ε ^ d * ((n + 1 : ℕ) : ℝ)) ≤
          Real.exp (-C₃ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hpow hC₃_pos.le
      linarith
    have hexp2 :
        Real.exp (-C₃ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) ≤
          Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2 := by positivity
      have h := mul_le_mul_of_nonneg_right hC₁_inv hnonneg
      linarith
    have hterm :
        C₁' * ((n + 1 : ℕ) : ℝ) ^ 3 *
            (Real.exp (-C₃ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) +
              Real.exp (-C₃ * ε ^ d * ((n + 1 : ℕ) : ℝ))) ≤
          C₁ * ((n + 1 : ℕ) : ℝ) ^ 3 *
            Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
      have hsum :
          Real.exp (-C₃ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) +
              Real.exp (-C₃ * ε ^ d * ((n + 1 : ℕ) : ℝ)) ≤
            2 * Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
        linarith
      have hcoeff_nonneg : 0 ≤ C₁' * ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
      have hrhs_nonneg :
          0 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 *
            Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by positivity
      calc
        C₁' * ((n + 1 : ℕ) : ℝ) ^ 3 *
            (Real.exp (-C₃ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) +
              Real.exp (-C₃ * ε ^ d * ((n + 1 : ℕ) : ℝ)))
            ≤ C₁' * ((n + 1 : ℕ) : ℝ) ^ 3 *
              (2 * Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum hcoeff_nonneg
        _ = (2 * C₁') * (((n + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2)) := by ring
        _ ≤ C₁ * (((n + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_right hC₁_ge hrhs_nonneg
        _ = C₁ * ((n + 1 : ℕ) : ℝ) ^ 3 *
              Real.exp (-(C₁⁻¹) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by ring
    exact (measureReal_mono hsub).trans (hm.trans (add_le_add hterm le_rfl))

/-! ### Corollary: Persistence near continuous twisted states -/

/-- Long-time persistence near continuous twisted states on the pseudo-periodic lift
(`\label{cor}`, `main_black.tex`, lines 492--503): if $u_0 \in \mathcal{A}_{k,\ell}$ lies in the
$L^\infty$ domain of attraction of the lifted twisted state $x \mapsto k x_\ell$ for the heat
equation, then for every $\eta > 0$ there exists $T_0 > 0$ such that for all $T \ge T_0$, the
Kuramoto solution initialized at $u_0(X_i)$ remains within $\eta$ of $k X_i \cdot \vec e_\ell$ at
time $T$ for all sufficiently large $n$ almost surely. -/
theorem kuramoto_twisted_state_persistence_lift_ae {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : ℤ} {ℓ : Fin d} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasin : InTwistedBasinLift (kernelMoment K 2) k ℓ u₀)
    {ε : ℕ → ℝ} (hε_reg : IsScalingRegime d ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : ∀ n, iIndepFun (X n) P)
    (h_law : ∀ n (i : Fin n), Measure.map (X n i) P = uniformTorusBoxMeasure d) :
    ∀ η > 0, ∃ T₀ > 0, ∀ T ≥ T₀,
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin n,
        |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i -
          twistedStateLift k ℓ (X n i ω)| < η := by
  rcases (inTwistedBasinLift_def (kernelMoment K 2) k ℓ u₀).mp hbasin with
    ⟨⟨w, hu₀_per⟩, ⟨α, hα_mem, hu₀_reg⟩, hconv_heat⟩
  rw [Metric.tendstoUniformly_iff] at hconv_heat
  intro η hη
  rcases Filter.eventually_atTop.mp (hconv_heat (η / 3) (by linarith)) with ⟨T₁, hT₁⟩
  refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1)) hT
  have hu₀_init : ∀ δ > 0, Summable fun n : ℕ ↦
      P.real {ω | ∃ i : Fin n, δ < |u₀ (X n i ω) - u₀ (X n i ω)|} := by
    intro δ hδ
    have hempty : ∀ n : ℕ, {ω | ∃ i : Fin n, δ < |u₀ (X n i ω) - u₀ (X n i ω)|} = ∅ := by
      intro n; ext ω; simp [hδ.not_gt]
    simp only [hempty, measureReal_empty]
    exact summable_zero
  filter_upwards [kuramoto_scaling_limit_ae hd hK hM hMK hα_mem.1 hα_mem.2 hu₀_per hu₀_reg
    hT_pos hε_reg h_indep h_law hu₀_init] with ω hlim
  rcases hlim (η / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun n hn i ↦ ?_⟩
  have h1 := hN n hn i ⟨T, hT_pos.le, le_rfl⟩
  have h2 : dist (twistedStateLift k ℓ (X n i ω))
      (heatSol (kernelMoment K 2) u₀ T (X n i ω)) < η / 3 :=
    hT₁ T ((le_max_left T₁ 1).trans hT) (X n i ω)
  rw [Real.dist_eq, abs_sub_comm] at h2
  have htri :
      |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i -
          twistedStateLift k ℓ (X n i ω)| ≤
        |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i -
            heatSol (kernelMoment K 2) u₀ T (X n i ω)| +
          |heatSol (kernelMoment K 2) u₀ T (X n i ω) -
            twistedStateLift k ℓ (X n i ω)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le
        (kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i -
          heatSol (kernelMoment K 2) u₀ T (X n i ω))
        (heatSol (kernelMoment K 2) u₀ T (X n i ω) -
          twistedStateLift k ℓ (X n i ω))
  linarith

/-- Long-time persistence near continuous twisted states in circle geodesic distance on
$\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$ (`\label{cor}`, `main_black.tex`, lines 492--503):
if $u_0 \in \mathcal{A}_{k,\ell}$ lies in the $L^\infty(\mathbb{T}^d, \mathbb{T})$ domain of
attraction of the continuous twisted state $u_{k,\ell}$ for the heat equation, then for every
$\eta > 0$ there exists $T_0 > 0$ such that for all $T \ge T_0$, the circle-projected Kuramoto
solution at time $T$ stays within geodesic distance $\eta$ of $u_{k,\ell}(q(X_i))$ for all
sufficiently large $n$ almost surely. -/
theorem kuramoto_twisted_state_persistence_circle_ae {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {k : ℤ} {ℓ : Fin d} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbasin : InTwistedBasinCircle (kernelMoment K 2) k ℓ u₀)
    {ε : ℕ → ℝ} (hε_reg : IsScalingRegime d ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : ∀ n, iIndepFun (X n) P)
    (h_law : ∀ n (i : Fin n), Measure.map (X n i) P = uniformTorusBoxMeasure d) :
    ∀ η > 0, ∃ T₀ > 0, ∀ T ≥ T₀,
      ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin n,
        dist ((kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω))
            (fun j ↦ u₀ (X n j ω)) T i : AddCircle (2 * Real.pi)))
          (twistedState k ℓ (torusQuot d (X n i ω))) < η := by
  rcases (inTwistedBasinCircle_def (kernelMoment K 2) k ℓ u₀).mp hbasin with
    ⟨⟨w, hu₀_per⟩, ⟨α, hα_mem, hu₀_reg⟩, hconv_heat⟩
  rw [Metric.tendstoUniformly_iff] at hconv_heat
  intro η hη
  rcases Filter.eventually_atTop.mp (hconv_heat (η / 3) (by linarith)) with ⟨T₁, hT₁⟩
  refine ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right T₁ 1)) hT
  have hu₀_init : ∀ δ > 0, Summable fun n : ℕ ↦
      P.real {ω | ∃ i : Fin n, δ < |u₀ (X n i ω) - u₀ (X n i ω)|} := by
    intro δ hδ
    have hempty : ∀ n : ℕ, {ω | ∃ i : Fin n, δ < |u₀ (X n i ω) - u₀ (X n i ω)|} = ∅ := by
      intro n; ext ω; simp [hδ.not_gt]
    simp only [hempty, measureReal_empty]
    exact summable_zero
  filter_upwards [kuramoto_scaling_limit_ae hd hK hM hMK hα_mem.1 hα_mem.2 hu₀_per hu₀_reg
    hT_pos hε_reg h_indep h_law hu₀_init] with ω hlim
  rcases hlim (η / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun n hn i ↦ ?_⟩
  have h1 := hN n hn i ⟨T, hT_pos.le, le_rfl⟩
  have h2 : dist (twistedState k ℓ (torusQuot d (X n i ω)))
      ((heatSol (kernelMoment K 2) u₀ T (X n i ω) : AddCircle (2 * Real.pi))) < η / 3 :=
    hT₁ T ((le_max_left T₁ 1).trans hT) (X n i ω)
  have hproj :
      dist ((kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω))
          (fun j ↦ u₀ (X n j ω)) T i : AddCircle (2 * Real.pi)))
        ((heatSol (kernelMoment K 2) u₀ T (X n i ω) : AddCircle (2 * Real.pi))) ≤
      |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i -
        heatSol (kernelMoment K 2) u₀ T (X n i ω)| := by
    let a : ℝ := kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (fun j ↦ u₀ (X n j ω)) T i
    let b : ℝ := heatSol (kernelMoment K 2) u₀ T (X n i ω)
    let va : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ a
    let vb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ b
    have h1d := dist_torusQuot_le_norm_sub 1 va vb
    have hdist1 : dist (torusQuot 1 va) (torusQuot 1 vb) =
        dist ((a : AddCircle (2 * Real.pi))) ((b : AddCircle (2 * Real.pi))) := by
      rw [flatTorus_dist_eq]
      simp [va, vb, torusQuot_def, Real.sqrt_sq dist_nonneg]
    have hnorm1 : ‖va - vb‖ = |a - b| := by
      rw [EuclideanSpace.norm_eq]
      simp [va, vb, Real.sqrt_sq_eq_abs]
    linarith [h1d, hdist1, hnorm1]
  calc
    dist ((kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω))
        (fun j ↦ u₀ (X n j ω)) T i : AddCircle (2 * Real.pi)))
      (twistedState k ℓ (torusQuot d (X n i ω)))
      ≤ dist ((kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω))
          (fun j ↦ u₀ (X n j ω)) T i : AddCircle (2 * Real.pi)))
        ((heatSol (kernelMoment K 2) u₀ T (X n i ω) : AddCircle (2 * Real.pi))) +
        dist ((heatSol (kernelMoment K 2) u₀ T (X n i ω) : AddCircle (2 * Real.pi)))
          (twistedState k ℓ (torusQuot d (X n i ω))) := dist_triangle _ _ _
    _ ≤ η / 3 + η / 3 := add_le_add (hproj.trans h1) (by rw [dist_comm]; exact h2.le)
    _ < η := by linarith

end Papers.arxiv_2402_15311
