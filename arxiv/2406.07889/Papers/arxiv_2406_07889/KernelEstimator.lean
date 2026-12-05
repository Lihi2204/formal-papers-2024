module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import Papers.arxiv_2406_07889.DeviationBounds
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness

/-!
# Kernel Product Estimator: Uniform Consistency and Optimal $L^2$ Convergence Rates

Uniform mean-squared error bounds, uniform $L^2$ consistency, and polynomial convergence rates
for the kernel product estimator `kernelEstimatorProd` of the multiplier flux
`multiplierFlux x₀ θ t = θ(t) x_t` over Lipschitz multiplier classes `IsInThetaClass`.

## Main declarations

* `Papers.«arxiv-2406.07889».kernelEstimator_uniform_mse_bound_of_isCompactKernel`: uniform MSE
  bound `O(ε^2 + φ^2 + ε^2 φ^{2 H K - 2})` over `IsInThetaClass 0 L L₁` for any compact kernel.
* `Papers.«arxiv-2406.07889».kernelEstimator_uniform_consistent`: uniform $L^2(P)$ consistency
  over `IsInThetaClass 0 L L₁` and `[a, b] ⊂ (0, T)` as `ε → 0⁺`.
* `Papers.«arxiv-2406.07889».kernelEstimator_uniform_mse_bound_of_isOrderKernel`: uniform MSE
  bound `O(ε^2 + φ^{2(k + 1)} + ε^2 φ^{2 H K - 2})` over `IsInThetaClass (k + 1) L L₁` for any
  `k`-th order compact kernel.
* `Papers.«arxiv-2406.07889».kernelEstimator_convergence_rate` and
  `Papers.«arxiv-2406.07889».limsup_kernelEstimator_convergence_rate_lt_top`: polynomial $L^2$
  convergence rate `O(ε^{min(2, 2(k + 1)/(k + 2 - H K))})` under bandwidth
  `φ_ε = ε^{1 / (k + 2 - H * K)}`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 4 & Section 5,
  Theorems 4.1 and 4.2:
  * Theorem 4.1 (display (4.2), Section 5 equations (5.1)–(5.4)):
    `kernelEstimator_uniform_mse_bound_of_isCompactKernel`, `kernelEstimator_uniform_consistent`.
  * Theorem 4.2 (display (4.3), Section 5 equation (5.5)):
    `kernelEstimator_uniform_mse_bound_of_isOrderKernel`, `kernelEstimator_convergence_rate`,
    `limsup_kernelEstimator_convergence_rate_lt_top`.

## Formalization notes

* For Theorem 4.1 (`Θ₀(L)` vs `IsInThetaClass 0 L L₁`), the bias bound on `I₂` in Section 5
  requires uniform Lipschitz regularity of `θ` (the `k = 0` case of the `Θ_k` definition in
  Section 4) as well as uniform Lipschitz regularity of `x_t` on `[0, T]`, rather than boundedness
  `L` alone; `kernelEstimator_uniform_consistent` formalizes the repaired statement over
  `IsInThetaClass 0 L L₁`.
* In Section 5, the `I₁` estimate is justified via the $L^2$ maximal inequality for
  `sup_{0 ≤ t ≤ T} |X_t - x_t|` (`exists_integral_sSup_sub_limitingODE_sq_le`, which requires
  `1 / 2 < H * K` and boundedness of `θ`), and the `I₃` estimate repairs the reversed kernel
  shift `t - φ u`, the sign on `β_{H,K}`, and the singular-vs-regular exponent separation on
  `[a, b] ⊂ (0, T)`.
* For Theorem 4.2, the bias bound on `I₂` expands `J(t) = θ(t) x_t` up to order `k` with uniform
  bounds on `J^{(k+1)}` over `IsInThetaClass (k + 1) L L₁`
  (`exists_taylor_bound_multiplierFlux`), replacing the informal `L²` factor and `x_t` center typo
  in Section 5; the convergence rate also writes `\hat θ_t X_t` in place of the display typo
  `θ(t) X_t`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Common estimator decomposition, nonemptiness, and `term₁`/`term₃` bounds -/

private lemma zero_isInThetaClass (k : ℕ) {L L₁ : ℝ} (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) :
    IsInThetaClass k L L₁ (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hzero (m : ℕ) (x : ℝ) : iteratedDeriv m (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      simp [funext ih]
  rw [isInThetaClass_iff]
  refine ⟨fun _ ↦ by simpa only [abs_zero] using hL, fun j _ ↦ ?_, fun x y ↦ ?_⟩
  · simp [funext (hzero j), differentiable_const]
  · rw [hzero, hzero, sub_self, abs_zero]
    exact mul_nonneg hL₁ (abs_nonneg _)

private lemma double_sSup_mse_bounds {Ω : Type*} [MeasurableSpace Ω]
    {H K T L L₁ a b ε φ R : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (x₀ : ℝ) (k : ℕ) (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (hT : 0 ≤ T) (hab : a ≤ b)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hle : ∀ {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
      IsInThetaClass k L L₁ θ → IsLinearBifbmSDESolution x₀ ε T θ W P X →
      ∀ t ∈ Icc a b,
        ∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤ R) :
    let S : ℝ :=
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε φ t ω -
            multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
        {p | IsInThetaClass k L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2})
    0 ≤ S ∧ S ≤ R := by
  intro S
  let f : (ℝ → ℝ) × (ℝ → Ω → ℝ) → ℝ := fun p ↦
    sSup ((fun t : ℝ ↦
      ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε φ t ω -
        multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)
  let Pset : Set ((ℝ → ℝ) × (ℝ → Ω → ℝ)) :=
    {p | IsInThetaClass k L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}
  have hf_bounds : ∀ p ∈ Pset, 0 ≤ f p ∧ f p ≤ R := fun p hp ↦ by
    have hne_t : ((fun t : ℝ ↦
        ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε φ t ω -
          multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b).Nonempty :=
      ⟨_, ⟨a, left_mem_Icc.mpr hab, rfl⟩⟩
    have hbdd_t : BddAbove ((fun t : ℝ ↦
        ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε φ t ω -
          multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b) :=
      ⟨R, by rintro _ ⟨t, ht, rfl⟩; exact hle hp.1 hp.2 t ht⟩
    refine ⟨?_, ?_⟩
    · refine le_csSup_of_le hbdd_t ⟨a, left_mem_Icc.mpr hab, rfl⟩ ?_
      exact integral_nonneg fun _ ↦ sq_nonneg _
    · refine csSup_le hne_t ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hle hp.1 hp.2 t ht
  have hp0 : ((fun _ : ℝ ↦ (0 : ℝ)), linearBifbmSDESolution x₀ ε (fun _ ↦ 0) W) ∈ Pset := by
    refine ⟨zero_isInThetaClass k hL hL₁, ?_⟩
    exact isLinearBifbmSDESolution_linearBifbmSDESolution hT aestronglyMeasurable_const
      (fun _ _ ↦ by simpa only [abs_zero] using hL) hW
  have hne_p : (f '' Pset).Nonempty := ⟨f _, ⟨_, hp0, rfl⟩⟩
  have hbdd_p : BddAbove (f '' Pset) := ⟨R, by rintro _ ⟨p, hp, rfl⟩; exact (hf_bounds p hp).2⟩
  refine ⟨le_csSup_of_le hbdd_p (Set.mem_image_of_mem f hp0) (hf_bounds _ hp0).1, ?_⟩
  refine csSup_le hne_p fun y hy ↦ ?_
  rcases hy with ⟨p, hp, rfl⟩
  exact (hf_bounds p hp).2

private lemma exists_kernelEstimator_term1_term3_bounds {Ω : Type*} [MeasurableSpace Ω]
    {H K A B T L a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (x₀ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsCompactKernel A B G) :
    ∃ C₁ > 0, ∃ C₃ > 0, ∀ {ε φ B₂ : ℝ} {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
      0 < φ → a / 2 ≤ a + φ * A → b + φ * B ≤ T → 0 ≤ B₂ →
      Continuous θ → (∀ s : ℝ, |θ s| ≤ L) →
      IsLinearBifbmSDESolution x₀ ε T θ W P X →
      ∀ t ∈ Icc a b,
        |(φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ) -
          multiplierFlux x₀ θ t| ≤ B₂ →
        MemLp (fun ω ↦ kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) 2 P ∧
        ∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤
          3 * (C₁ * ε ^ 2 + B₂ ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))) := by
  have := hW.isProbabilityMeasure
  have hT : 0 ≤ T := ha.le.trans (hab.trans hbT.le)
  obtain ⟨Cmax, hCmax_pos, hCmax⟩ :=
    exists_integral_sSup_sub_limitingODE_sq_le hH0 hK0 hK1 hHK hW
  obtain ⟨Cvar, hCvar_pos, hCvar⟩ :=
    variance_wienerIntegralL2_kernel_le (T := T) hH0 hH1 hK0 hK1 hHK (half_pos ha) hG
  let G₁ : ℝ := ∫ u : ℝ, |G u|
  have hG₁ : 0 ≤ G₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let C₁ : ℝ := (L * G₁) ^ 2 * Cmax * Real.exp (2 * L * T) * T ^ (2 * H * K) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, Cvar, hCvar_pos,
    fun {ε φ B₂} {θ X} hφ hlo hhi hB₂ hθ_cont hθ_bdd hX t ht hterm2_le ↦ ?_⟩
  have hlo_t : a / 2 ≤ t + φ * A := hlo.trans (by linarith [ht.1])
  have hhi_t : t + φ * B ≤ T := (by linarith [ht.2] : t + φ * B ≤ b + φ * B).trans hhi
  have hlo_0 : 0 ≤ t + φ * A := (half_pos ha).le.trans hlo_t
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ_cont.aestronglyMeasurable fun s _ ↦ hθ_bdd s
  obtain ⟨MG, hMG⟩ := hG.exists_bound
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG 0)
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ) * θ τ)
      (volume.restrict (Icc 0 T)) :=
    ((hG.measurable.comp ((measurable_id.sub_const t).div_const φ)).mul
      hθ_cont.measurable).aestronglyMeasurable
  have hf_bdd : ∀ τ ∈ Icc 0 T, |G ((τ - t) / φ) * θ τ| ≤ MG * L := fun τ _ ↦ by
    rw [abs_mul]
    exact mul_le_mul (hMG _) (hθ_bdd τ) (abs_nonneg _) hMG0
  have hf_int : IntervalIntegrable (fun τ : ℝ ↦ G ((τ - t) / φ) * θ τ) volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas hf_bdd
  let term₁ : Ω → ℝ := fun ω ↦
    φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE x₀ θ τ))
  let term₂ : ℝ :=
    (φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ) - multiplierFlux x₀ θ t
  let Z : Lp ℝ 2 P :=
    hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ)))
  let term₃ : Ω → ℝ := fun ω ↦ φ⁻¹ * ε * Z ω
  have h_ae_decomp :
      (fun ω ↦ kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) =ᵐ[P]
        fun ω ↦ term₁ ω + term₂ + term₃ ω := by
    filter_upwards [hX.ae_continuousOn] with ω hX_cont
    have hX_int := hf_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact hX_cont)
    have hODE_int := hf_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact hODE_cont)
    have hsplit_int :
        (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * X τ ω)) =
          (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE x₀ θ τ))) +
            ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ := by
      have hsub := intervalIntegral.integral_sub hX_int hODE_int
      have hcongr1 :
          (∫ τ in (0 : ℝ)..T, (G ((τ - t) / φ) * θ τ) * X τ ω -
              (G ((τ - t) / φ) * θ τ) * limitingODE x₀ θ τ) =
            ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X τ ω - limitingODE x₀ θ τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ by ring
      have hcongr2 :
          (∫ τ in (0 : ℝ)..T, (G ((τ - t) / φ) * θ τ) * X τ ω) =
            ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * X τ ω) :=
        intervalIntegral.integral_congr fun τ _ ↦ by ring
      have hcongr3 :
          (∫ τ in (0 : ℝ)..T, (G ((τ - t) / φ) * θ τ) * limitingODE x₀ θ τ) =
            ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ :=
        intervalIntegral.integral_congr fun τ _ ↦ by rw [multiplierFlux_apply]; ring
      linarith [hsub, hcongr1, hcongr2, hcongr3]
    rw [kernelEstimatorProd_apply, linearSDEStochIntegral_apply, hsplit_int]
    dsimp only [term₁, term₂, term₃, Z]
    ring
  have hterm1_meas : AEStronglyMeasurable term₁ P := by
    have hY_meas : ∀ τ ∈ Icc 0 T, AEStronglyMeasurable (fun ω ↦ X τ ω - limitingODE x₀ θ τ) P :=
      fun τ hτ ↦ ((hX.aemeasurable τ hτ).sub_const _).aestronglyMeasurable
    have hbase : AEStronglyMeasurable
        (fun ω ↦ ∫ τ in (0 : ℝ)..T,
          (G ((τ - t) / φ) * θ τ) * (X τ ω - limitingODE x₀ θ τ)) P :=
      aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas hf_bdd
        (fun τ hτ ↦ (hY_meas τ hτ).aemeasurable)
        (hX.ae_continuousOn.mono fun ω hω ↦ hω.sub hODE_cont)
    have hcongr : term₁ = fun ω ↦
        φ⁻¹ * ∫ τ in (0 : ℝ)..T, (G ((τ - t) / φ) * θ τ) * (X τ ω - limitingODE x₀ θ τ) := by
      ext ω
      dsimp only [term₁]
      congr 1
      refine intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcongr]
    exact hbase.const_mul φ⁻¹
  let S : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ ↦ |X s ω - limitingODE x₀ θ s|) '' Icc 0 T)
  have hS := hCmax hT hL hθ_cont.aestronglyMeasurable (fun s _ ↦ hθ_bdd s) hX
  have hterm1_abs_ae : ∀ᵐ ω ∂P, |term₁ ω| ≤ (L * G₁) * S ω := by
    filter_upwards [hX.ae_continuousOn] with ω hX_cont
    have hbdd_S : BddAbove ((fun s : ℝ ↦ |X s ω - limitingODE x₀ θ s|) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn (hX_cont.sub hODE_cont).abs).bddAbove
    have hS_nn : 0 ≤ S ω :=
      (abs_nonneg _).trans (le_csSup hbdd_S ⟨0, left_mem_Icc.mpr hT, rfl⟩)
    dsimp only [term₁]
    rw [intervalIntegral_kernel_mul_eq hG hφ hlo_0 hhi_t]
    let g : ℝ → ℝ := (Icc A B).indicator
      (fun u ↦ θ (t + φ * u) * (X (t + φ * u) ω - limitingODE x₀ θ (t + φ * u)))
    have hmaps : MapsTo (fun u : ℝ ↦ t + φ * u) (Icc A B) (Icc 0 T) := fun u hu ↦
      ⟨hlo_0.trans (by nlinarith [hu.1]),
       (by nlinarith [hu.2] : t + φ * u ≤ t + φ * B).trans hhi_t⟩
    have hg_cont : ContinuousOn
        (fun u : ℝ ↦ θ (t + φ * u) * (X (t + φ * u) ω - limitingODE x₀ θ (t + φ * u)))
        (Icc A B) := by
      have haff : Continuous (fun u : ℝ ↦ t + φ * u) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact (hθ_cont.comp haff).continuousOn.mul
        ((hX_cont.sub hODE_cont).comp haff.continuousOn hmaps)
    have hg_meas : AEStronglyMeasurable g volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg_cont.aestronglyMeasurable measurableSet_Icc)
    have hg_bdd : ∀ u ∈ Icc A B, |g u| ≤ L * S ω := fun u hu ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem hu, abs_mul]
      exact mul_le_mul (hθ_bdd (t + φ * u)) (le_csSup hbdd_S ⟨t + φ * u, hmaps hu, rfl⟩)
        (abs_nonneg _) hL
    have hGg_int : Integrable (fun u : ℝ ↦ G u * g u) volume :=
      hG.integrable_mul_of_bdd hg_meas hg_bdd
    have hcongr_g :
        (fun u : ℝ ↦ G u * (θ (t + φ * u) * (X (t + φ * u) ω - limitingODE x₀ θ (t + φ * u)))) =
          fun u : ℝ ↦ G u * g u := by
      ext u
      by_cases hu : u ∈ Icc A B
      · simp [g, hu]
      · simp [g, hu, hG.eq_zero_of_notMem_Icc hu]
    rw [hcongr_g]
    have hpt : ∀ u : ℝ, ‖G u * g u‖ ≤ (L * S ω) * |G u| := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hu : u ∈ Icc A B
      · calc |G u| * |g u| ≤ |G u| * (L * S ω) :=
            mul_le_mul_of_nonneg_left (hg_bdd u hu) (abs_nonneg _)
          _ = (L * S ω) * |G u| := by ring
      · rw [hG.eq_zero_of_notMem_Icc hu, abs_zero, zero_mul, mul_zero]
    calc |∫ u : ℝ, G u * g u| = ‖∫ u : ℝ, G u * g u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖G u * g u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, (L * S ω) * |G u| :=
          integral_mono hGg_int.norm (hG.integrable.abs.const_mul _) hpt
      _ = (L * G₁) * S ω := by rw [integral_const_mul]; dsimp only [G₁]; ring
  have hterm1_sq_ae : ∀ᵐ ω ∂P, (term₁ ω) ^ 2 ≤ (L * G₁) ^ 2 * (S ω) ^ 2 := by
    filter_upwards [hterm1_abs_ae] with ω hω
    calc (term₁ ω) ^ 2 = |term₁ ω| ^ 2 := (sq_abs _).symm
      _ ≤ (L * G₁ * S ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
      _ = (L * G₁) ^ 2 * (S ω) ^ 2 := by ring
  have hterm1_sq_int : Integrable (fun ω ↦ (term₁ ω) ^ 2) P := by
    refine (hS.2.1.const_mul ((L * G₁) ^ 2)).mono' (hterm1_meas.pow 2) ?_
    filter_upwards [hterm1_sq_ae] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hterm1_memLp : MemLp term₁ 2 P :=
    (memLp_two_iff_integrable_sq hterm1_meas).mpr hterm1_sq_int
  have hterm1_int_le : ∫ ω, (term₁ ω) ^ 2 ∂P ≤ C₁ * ε ^ 2 := by
    calc ∫ ω, (term₁ ω) ^ 2 ∂P
        ≤ ∫ ω, (L * G₁) ^ 2 * (S ω) ^ 2 ∂P :=
          integral_mono_ae hterm1_sq_int (hS.2.1.const_mul _) hterm1_sq_ae
      _ = (L * G₁) ^ 2 * ∫ ω, (S ω) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (L * G₁) ^ 2 * (Cmax * Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K)) :=
          mul_le_mul_of_nonneg_left hS.2.2 (sq_nonneg _)
      _ = ((L * G₁) ^ 2 * Cmax * Real.exp (2 * L * T) * T ^ (2 * H * K)) * ε ^ 2 := by ring
      _ ≤ C₁ * ε ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) (sq_nonneg ε)
  have hterm2_memLp : MemLp (fun _ : Ω ↦ term₂) 2 P := memLp_const term₂
  have hterm2_int_le : ∫ _ : Ω, term₂ ^ 2 ∂P ≤ B₂ ^ 2 := by
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      ← sq_abs term₂]
    exact pow_le_pow_left₀ (abs_nonneg _) hterm2_le 2
  have hterm3_memLp : MemLp term₃ 2 P := (Lp.memLp Z).const_mul (φ⁻¹ * ε)
  have hZ_var : ∫ ω, (Z ω) ^ 2 ∂P = Var[Z; P] := by
    have hvar := variance_eq_sub (Lp.memLp Z)
    have hmean : ∫ ω, Z ω ∂P = 0 :=
      hW.integral_wienerIntegralL2_eq_zero hH0 hK0 hK1 hHK T.toNNReal _
    rw [hmean, zero_pow two_ne_zero, sub_zero] at hvar
    simpa only [Pi.pow_apply] using hvar.symm
  have hZ_var_le : Var[Z; P] ≤ Cvar * (φ ^ 2 + φ ^ (2 * H * K)) :=
    hCvar hW hφ hlo_t hhi_t
  have hterm3_int_le : ∫ ω, (term₃ ω) ^ 2 ∂P ≤ Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
    have hsq_eq : (fun ω ↦ (term₃ ω) ^ 2) = fun ω ↦ (φ⁻¹ * ε) ^ 2 * (Z ω) ^ 2 :=
      funext fun ω ↦ by dsimp only [term₃]; ring
    rw [hsq_eq, integral_const_mul, hZ_var]
    calc (φ⁻¹ * ε) ^ 2 * Var[Z; P]
        ≤ (φ⁻¹ * ε) ^ 2 * (Cvar * (φ ^ 2 + φ ^ (2 * H * K))) :=
          mul_le_mul_of_nonneg_left hZ_var_le (sq_nonneg _)
      _ = Cvar * (ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ 2) + ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ (2 * H * K))) := by ring
      _ = Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
          have h1 : φ⁻¹ ^ 2 * φ ^ 2 = 1 := by field_simp [hφ.ne']
          have h2 : φ⁻¹ ^ 2 * φ ^ (2 * H * K) = φ ^ (2 * H * K - 2) := by
            rw [inv_pow, ← Real.rpow_natCast φ 2, ← Real.rpow_neg hφ.le, ← Real.rpow_add hφ]
            congr 1; ring
          rw [h1, h2, mul_one]
  have hsum_memLp : MemLp (fun ω ↦ term₁ ω + term₂ + term₃ ω) 2 P :=
    (hterm1_memLp.add hterm2_memLp).add hterm3_memLp
  refine ⟨hsum_memLp.ae_eq h_ae_decomp.symm, ?_⟩
  have h_sq_ae :
      (fun ω ↦ (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2) =ᵐ[P]
        fun ω ↦ (term₁ ω + term₂ + term₃ ω) ^ 2 :=
    h_ae_decomp.mono fun ω hω ↦ congrArg (· ^ 2) hω
  have h_le_3 : ∀ ω : Ω,
      (term₁ ω + term₂ + term₃ ω) ^ 2 ≤ 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2) :=
    fun ω ↦ by nlinarith [sq_nonneg (term₁ ω - term₂), sq_nonneg (term₂ - term₃ ω),
      sq_nonneg (term₃ ω - term₁ ω)]
  have h12_int : Integrable (fun ω ↦ (term₁ ω) ^ 2 + term₂ ^ 2) P :=
    hterm1_memLp.integrable_sq.add hterm2_memLp.integrable_sq
  have hint_sum3 : Integrable (fun ω ↦ 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2)) P :=
    (h12_int.add hterm3_memLp.integrable_sq).const_mul 3
  calc ∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P
      = ∫ ω, (term₁ ω + term₂ + term₃ ω) ^ 2 ∂P := integral_congr_ae h_sq_ae
    _ ≤ ∫ ω, 3 * ((term₁ ω) ^ 2 + term₂ ^ 2 + (term₃ ω) ^ 2) ∂P :=
        integral_mono hsum_memLp.integrable_sq hint_sum3 h_le_3
    _ = 3 * ((∫ ω, (term₁ ω) ^ 2 ∂P) + (∫ _ : Ω, term₂ ^ 2 ∂P) + ∫ ω, (term₃ ω) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add h12_int hterm3_memLp.integrable_sq,
          integral_add hterm1_memLp.integrable_sq hterm2_memLp.integrable_sq]
    _ ≤ 3 * (C₁ * ε ^ 2 + B₂ ^ 2 + Cvar * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))) := by
        gcongr

/-! ### Uniform MSE bound and uniform consistency for compact kernels -/

/-- Uniform mean-squared error bound for `kernelEstimatorProd` over the Lipschitz multiplier class
`IsInThetaClass 0 L L₁` and any compactly supported smoothing kernel `G` with integral `1`:
there exists `C > 0` independent of `ε, φ, θ, X, t` such that
`∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤`
`C * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))` uniformly on `[a, b] ⊂ (0, T)`. -/
theorem kernelEstimator_uniform_mse_bound_of_isCompactKernel {Ω : Type*} [MeasurableSpace Ω]
    {H K A B T L L₁ a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (x₀ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsCompactKernel A B G) :
    ∃ C > 0, ∀ {ε φ : ℝ}, 0 < φ → a / 2 ≤ a + φ * A → b + φ * B ≤ T →
      ∀ {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
        IsInThetaClass 0 L L₁ θ → IsLinearBifbmSDESolution x₀ ε T θ W P X →
        ∀ t ∈ Icc a b,
          MemLp (fun ω ↦ kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) 2 P ∧
          ∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤
            C * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
  have hT : 0 ≤ T := ha.le.trans (hab.trans hbT.le)
  obtain ⟨C₁, hC₁_pos, C₃, hC₃_pos, hcomb⟩ :=
    exists_kernelEstimator_term1_term3_bounds x₀ hH0 hH1 hK0 hK1 hHK hL ha hab hbT hW hG
  let C₂₀ : ℝ := L₁ * |x₀| * Real.exp (L * T) + L * |x₀| * L * Real.exp (L * T)
  let M₂ : ℝ := C₂₀ * ∫ u : ℝ, |u| * |G u|
  have hC₂₀ : 0 ≤ C₂₀ := by positivity
  have hM₂ : 0 ≤ M₂ := mul_nonneg hC₂₀ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _)
    (abs_nonneg _))
  let C : ℝ := 3 * max (C₁ + C₃) (max (M₂ ^ 2) C₃)
  have hC_pos : 0 < C := by
    have : 0 < C₁ + C₃ := add_pos hC₁_pos hC₃_pos
    exact mul_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨C, hC_pos, fun {ε φ} hφ hlo hhi {θ X} hθ hX t ht ↦ ?_⟩
  have hlo_0 : 0 ≤ t + φ * A := (half_pos ha).le.trans (hlo.trans (by linarith [ht.1]))
  have hhi_t : t + φ * B ≤ T := (by linarith [ht.2] : t + φ * B ≤ b + φ * B).trans hhi
  have htT : t ∈ Icc 0 T := ⟨ha.le.trans ht.1, ht.2.trans hbT.le⟩
  have hmaps : MapsTo (fun u : ℝ ↦ t + φ * u) (Icc A B) (Icc 0 T) := fun u hu ↦
    ⟨hlo_0.trans (by nlinarith [hu.1]), (by nlinarith [hu.2] : t + φ * u ≤ t + φ * B).trans hhi_t⟩
  have hB₂_le :
      |(φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ) -
          multiplierFlux x₀ θ t| ≤
        M₂ * φ := by
    rw [intervalIntegral_kernel_mul_eq hG hφ hlo_0 hhi_t]
    have h1 : multiplierFlux x₀ θ t = ∫ u : ℝ, G u * multiplierFlux x₀ θ t := by
      rw [integral_mul_const, hG.integral_eq_one, one_mul]
    have hJ_cont : Continuous (fun u : ℝ ↦ multiplierFlux x₀ θ (t + φ * u)) :=
      (multiplierFlux_contDiff hθ).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))
    obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont.continuousOn
    have hG_J_int : Integrable (fun u : ℝ ↦ G u * multiplierFlux x₀ θ (t + φ * u)) volume :=
      hG.integrable_mul_of_bdd hJ_cont.aestronglyMeasurable fun u hu ↦ by
        simpa only [Real.norm_eq_abs] using hMJ u hu
    rw [h1, ← integral_sub hG_J_int (hG.integrable.mul_const _)]
    have hsub_eq :
        (fun u : ℝ ↦ G u * multiplierFlux x₀ θ (t + φ * u) - G u * multiplierFlux x₀ θ t) =
          fun u : ℝ ↦ G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t) :=
      funext fun u ↦ by ring
    rw [hsub_eq]
    have huG_int : Integrable (fun u : ℝ ↦ |u| * |G u|) volume := by
      simpa only [Real.rpow_one] using hG.integrable_mul_rpow_abs zero_le_one
    have hpt : ∀ u : ℝ,
        ‖G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t)‖ ≤
          (C₂₀ * φ) * (|u| * |G u|) := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hu : u ∈ Icc A B
      · have htuT : t + φ * u ∈ Icc 0 T := hmaps hu
        have hθ_diff : |θ (t + φ * u) - θ t| ≤ L₁ * φ * |u| := by
          have hlip := hθ.lipschitz_iteratedDeriv (t + φ * u) t
          rw [iteratedDeriv_zero, add_sub_cancel_left, abs_mul, abs_of_pos hφ] at hlip
          linarith
        have hx_bdd : |limitingODE x₀ θ (t + φ * u)| ≤ |x₀| * Real.exp (L * T) :=
          (limitingODE_bound htuT fun s _ ↦ hθ.abs_le s).trans
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htuT.2 hL)) (abs_nonneg x₀))
        have hx_diff : |limitingODE x₀ θ (t + φ * u) - limitingODE x₀ θ t| ≤
            |x₀| * L * Real.exp (L * T) * φ * |u| := by
          have hode := abs_limitingODE_sub_le (x₀ := x₀) hT hθ.aestronglyMeasurable
            (fun s _ ↦ hθ.abs_le s) htuT htT
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hφ] at hode
          linarith
        have hJ_diff : |multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t| ≤
            C₂₀ * φ * |u| := by
          have hsplit : multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t =
              (θ (t + φ * u) - θ t) * limitingODE x₀ θ (t + φ * u) +
                θ t * (limitingODE x₀ θ (t + φ * u) - limitingODE x₀ θ t) := by
            rw [multiplierFlux_apply, multiplierFlux_apply]; ring
          rw [hsplit]
          calc |(θ (t + φ * u) - θ t) * limitingODE x₀ θ (t + φ * u) +
                  θ t * (limitingODE x₀ θ (t + φ * u) - limitingODE x₀ θ t)|
              ≤ |θ (t + φ * u) - θ t| * |limitingODE x₀ θ (t + φ * u)| +
                  |θ t| * |limitingODE x₀ θ (t + φ * u) - limitingODE x₀ θ t| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ (L₁ * φ * |u|) * (|x₀| * Real.exp (L * T)) +
                  L * (|x₀| * L * Real.exp (L * T) * φ * |u|) :=
                add_le_add
                  (mul_le_mul hθ_diff hx_bdd (abs_nonneg _) (by positivity))
                  (mul_le_mul (hθ.abs_le t) hx_diff (abs_nonneg _) hL)
            _ = C₂₀ * φ * |u| := by dsimp only [C₂₀]; ring
        calc |G u| * |multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t|
            ≤ |G u| * (C₂₀ * φ * |u|) :=
              mul_le_mul_of_nonneg_left hJ_diff (abs_nonneg _)
          _ = (C₂₀ * φ) * (|u| * |G u|) := by ring
      · rw [hG.eq_zero_of_notMem_Icc hu, abs_zero, zero_mul]
        positivity
    have hsub_int :
        Integrable (fun u : ℝ ↦ G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t))
          volume :=
      (hG_J_int.sub (hG.integrable.mul_const (multiplierFlux x₀ θ t))).congr
        (ae_of_all _ fun u ↦ by simp only [Pi.sub_apply]; ring)
    calc |∫ u : ℝ, G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t)|
        = ‖∫ u : ℝ, G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖G u * (multiplierFlux x₀ θ (t + φ * u) - multiplierFlux x₀ θ t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, (C₂₀ * φ) * (|u| * |G u|) :=
          integral_mono hsub_int.norm (huG_int.const_mul _) hpt
      _ = M₂ * φ := by rw [integral_const_mul]; dsimp only [M₂]; ring
  have hres := hcomb hφ hlo hhi (mul_nonneg hM₂ hφ.le) hθ.continuous hθ.abs_le hX t ht hB₂_le
  refine ⟨hres.1, hres.2.trans ?_⟩
  have h1 : C₁ + C₃ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) := le_max_left _ _
  have h2 : M₂ ^ 2 ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C₃ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hquad :
      C₁ * ε ^ 2 + (M₂ * φ) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) ≤
        max (C₁ + C₃) (max (M₂ ^ 2) C₃) * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
    calc C₁ * ε ^ 2 + (M₂ * φ) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))
        = (C₁ + C₃) * ε ^ 2 + M₂ ^ 2 * φ ^ 2 + C₃ * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by ring
      _ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) * ε ^ 2 +
            max (C₁ + C₃) (max (M₂ ^ 2) C₃) * φ ^ 2 +
            max (C₁ + C₃) (max (M₂ ^ 2) C₃) * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by gcongr
      _ = max (C₁ + C₃) (max (M₂ ^ 2) C₃) * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
          ring
  calc 3 * (C₁ * ε ^ 2 + (M₂ * φ) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)))
      ≤ 3 * (max (C₁ + C₃) (max (M₂ ^ 2) C₃) *
          (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))) :=
        mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = C * (ε ^ 2 + φ ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by dsimp only [C]; ring

/-- Uniform $L^2(P)$ consistency of `kernelEstimatorProd` over `IsInThetaClass 0 L L₁` and
`[a, b] ⊂ (0, T)` as `ε → 0⁺`, whenever `φ ε → 0` and `ε ^ 2 * φ ε ^ (2 * H * K - 2) → 0`. -/
theorem kernelEstimator_uniform_consistent {Ω : Type*} [MeasurableSpace Ω]
    {H K A B T L L₁ a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} {φ : ℝ → ℝ} (x₀ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsCompactKernel A B G)
    (hφ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < φ ε) (hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hφ_rate : Tendsto (fun ε ↦ ε ^ 2 * φ ε ^ (2 * H * K - 2)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (φ ε) t ω -
            multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
        {p | IsInThetaClass 0 L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}))
      (𝓝[>] 0) (𝓝 0) := by
  have hT : 0 ≤ T := ha.le.trans (hab.trans hbT.le)
  obtain ⟨C, hC_pos, hC⟩ :=
    kernelEstimator_uniform_mse_bound_of_isCompactKernel x₀ hH0 hH1 hK0 hK1 hHK hL hL₁ ha hab hbT
      hW hG
  have hev_lo : ∀ᶠ ε in 𝓝[>] 0, a / 2 ≤ a + φ ε * A := by
    have htend : Tendsto (fun ε ↦ a + φ ε * A) (𝓝[>] 0) (𝓝 a) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hφ_tend.mul_const A)
    exact htend.eventually (le_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ ε in 𝓝[>] 0, b + φ ε * B ≤ T := by
    have htend : Tendsto (fun ε ↦ b + φ ε * B) (𝓝[>] 0) (𝓝 b) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hφ_tend.mul_const B)
    exact htend.eventually (ge_mem_nhds hbT)
  have hev_bounds :
      ∀ᶠ ε in 𝓝[>] 0,
        0 ≤ sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (φ ε) t ω -
              multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
          {p | IsInThetaClass 0 L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) ∧
        sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (φ ε) t ω -
              multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
          {p | IsInThetaClass 0 L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) ≤
          C * (ε ^ 2 + φ ε ^ 2 + ε ^ 2 * φ ε ^ (2 * H * K - 2)) := by
    filter_upwards [hφ_pos, hev_lo, hev_hi] with ε hφ hlo hhi
    exact double_sSup_mse_bounds x₀ 0 hL hL₁ hT hab hW fun {θ X} hθ hX t ht ↦
      (hC hφ hlo hhi hθ hX t ht).2
  have hR_tend :
      Tendsto (fun ε ↦ C * (ε ^ 2 + φ ε ^ 2 + ε ^ 2 * φ ε ^ (2 * H * K - 2))) (𝓝[>] 0) (𝓝 0) := by
    have hε2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_pow two_ne_zero] using hid.pow 2
    have hφ2 : Tendsto (fun ε : ℝ ↦ φ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hφ_tend.pow 2
    simpa only [add_zero, mul_zero] using ((hε2.add hφ2).add hφ_rate).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_tend
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

/-! ### Higher-order MSE bound and optimal convergence rate -/

/-- Uniform mean-squared error bound for `kernelEstimatorProd` over `IsInThetaClass (k + 1) L L₁`
using a `k`-th order compactly supported kernel `G`: there exists `C > 0` independent of
`ε, φ, θ, X, t` such that
`∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤`
`C * (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2))` uniformly on `[a, b] ⊂ (0, T)`. -/
theorem kernelEstimator_uniform_mse_bound_of_isOrderKernel {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {H K A B T L a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (x₀ L₁ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    ∃ C > 0, ∀ {ε φ : ℝ}, 0 < φ → a / 2 ≤ a + φ * A → b + φ * B ≤ T →
      ∀ {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
        IsInThetaClass (k + 1) L L₁ θ → IsLinearBifbmSDESolution x₀ ε T θ W P X →
        ∀ t ∈ Icc a b,
          MemLp (fun ω ↦ kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) 2 P ∧
          ∫ ω, (kernelEstimatorProd hW T θ X G ε φ t ω - multiplierFlux x₀ θ t) ^ 2 ∂P ≤
            C * (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
  have hGc := hG.isCompactKernel
  obtain ⟨C₁, hC₁_pos, C₃, hC₃_pos, hcomb⟩ :=
    exists_kernelEstimator_term1_term3_bounds x₀ hH0 hH1 hK0 hK1 hHK hL ha hab hbT hW hGc
  obtain ⟨M, hM_pos, hM⟩ := exists_taylor_bound_multiplierFlux k x₀ T L L₁
  let M₂ : ℝ := (M / (Nat.factorial (k + 1) : ℝ)) * ∫ u : ℝ, |u| ^ (k + 1) * |G u|
  have hM₂ : 0 ≤ M₂ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (abs_nonneg _))
  let C : ℝ := 3 * max (C₁ + C₃) (max (M₂ ^ 2) C₃)
  have hC_pos : 0 < C := by
    have : 0 < C₁ + C₃ := add_pos hC₁_pos hC₃_pos
    exact mul_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨C, hC_pos, fun {ε φ} hφ hlo hhi {θ X} hθ hX t ht ↦ ?_⟩
  have hlo_0 : 0 ≤ t + φ * A := (half_pos ha).le.trans (hlo.trans (by linarith [ht.1]))
  have hhi_t : t + φ * B ≤ T := (by linarith [ht.2] : t + φ * B ≤ b + φ * B).trans hhi
  have htT : t ∈ Icc 0 T := ⟨ha.le.trans ht.1, ht.2.trans hbT.le⟩
  have hmaps : MapsTo (fun u : ℝ ↦ t + φ * u) (Icc A B) (Icc 0 T) := fun u hu ↦
    ⟨hlo_0.trans (by nlinarith [hu.1]), (by nlinarith [hu.2] : t + φ * u ≤ t + φ * B).trans hhi_t⟩
  have hB₂_le :
      |(φ⁻¹ * ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ) -
          multiplierFlux x₀ θ t| ≤
        M₂ * φ ^ (k + 1) := by
    rw [intervalIntegral_kernel_mul_eq hGc hφ hlo_0 hhi_t]
    let J := multiplierFlux x₀ θ
    let P_u : ℝ → ℝ := fun u ↦
      ∑ j ∈ Finset.range (k + 1), iteratedDeriv j J t * (φ * u) ^ j / (Nat.factorial j : ℝ)
    have hP_split (u : ℝ) :
        G u * P_u u =
          G u * J t +
            ∑ j ∈ Finset.range k,
              (iteratedDeriv (j + 1) J t * φ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
                (u ^ (j + 1) * G u) := by
      dsimp only [P_u]
      rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
        iteratedDeriv_zero, mul_add, add_comm (G u * J t), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    have hP_int_terms : ∀ j ∈ Finset.range k,
        Integrable (fun u : ℝ ↦
          (iteratedDeriv (j + 1) J t * φ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
            (u ^ (j + 1) * G u)) volume := fun j _ ↦
      (hGc.integrable_mul_pow (j + 1)).const_mul _
    have hGP_int : Integrable (fun u : ℝ ↦ G u * P_u u) volume := by
      have hcongr : (fun u : ℝ ↦ G u * P_u u) = fun u : ℝ ↦
          G u * J t + ∑ j ∈ Finset.range k,
            (iteratedDeriv (j + 1) J t * φ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
              (u ^ (j + 1) * G u) := funext hP_split
      rw [hcongr]
      exact (hGc.integrable.mul_const (J t)).add (integrable_finsetSum _ hP_int_terms)
    have hGP_eval : ∫ u : ℝ, G u * P_u u = J t := by
      have hcongr : (fun u : ℝ ↦ G u * P_u u) = fun u : ℝ ↦
          G u * J t + ∑ j ∈ Finset.range k,
            (iteratedDeriv (j + 1) J t * φ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
              (u ^ (j + 1) * G u) := funext hP_split
      rw [hcongr, integral_add (hGc.integrable.mul_const _)
          (integrable_finsetSum _ hP_int_terms),
        integral_mul_const, hGc.integral_eq_one, one_mul,
        MeasureTheory.integral_finsetSum _ hP_int_terms]
      have hsum0 :
          ∑ j ∈ Finset.range k,
            ∫ u : ℝ,
              (iteratedDeriv (j + 1) J t * φ ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
                (u ^ (j + 1) * G u) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [integral_const_mul,
          hG.integral_pow_mul_eq_zero (Nat.succ_pos j)
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj)),
          mul_zero]
      rw [hsum0, add_zero]
    have hJ_cont : Continuous (fun u : ℝ ↦ J (t + φ * u)) :=
      (multiplierFlux_contDiff hθ).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))
    obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_cont.continuousOn
    have hG_J_int : Integrable (fun u : ℝ ↦ G u * J (t + φ * u)) volume :=
      hGc.integrable_mul_of_bdd hJ_cont.aestronglyMeasurable fun u hu ↦ by
        simpa only [Real.norm_eq_abs] using hMJ u hu
    rw [show multiplierFlux x₀ θ t = ∫ u : ℝ, G u * P_u u from hGP_eval.symm,
      ← integral_sub hG_J_int hGP_int]
    have hsub_eq :
        (fun u : ℝ ↦ G u * J (t + φ * u) - G u * P_u u) =
          fun u : ℝ ↦ G u * (J (t + φ * u) - P_u u) :=
      funext fun u ↦ by ring
    rw [hsub_eq]
    have huG_int : Integrable (fun u : ℝ ↦ |u| ^ (k + 1) * |G u|) volume := by
      have hint := hGc.integrable_mul_rpow_abs (p := ((k + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      simpa only [Real.rpow_natCast] using hint
    have hpt : ∀ u : ℝ,
        ‖G u * (J (t + φ * u) - P_u u)‖ ≤
          ((M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 1)) * (|u| ^ (k + 1) * |G u|) :=
      fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hu : u ∈ Icc A B
        · have htuT : t + φ * u ∈ Icc 0 T := hmaps hu
          have htay := ((hM θ hθ).2 t htT (t + φ * u) htuT).1
          have hP_eq :
              ∑ j ∈ Finset.range (k + 1),
                  iteratedDeriv j J t * (t + φ * u - t) ^ j / (Nat.factorial j : ℝ) =
                P_u u := by
            dsimp only [P_u]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [add_sub_cancel_left]
          rw [hP_eq, add_sub_cancel_left, abs_mul, abs_of_pos hφ, mul_pow] at htay
          calc |G u| * |J (t + φ * u) - P_u u|
              ≤ |G u| * ((M / (Nat.factorial (k + 1) : ℝ)) * (φ ^ (k + 1) * |u| ^ (k + 1))) :=
                mul_le_mul_of_nonneg_left htay (abs_nonneg _)
            _ = ((M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 1)) * (|u| ^ (k + 1) * |G u|) := by
                ring
        · rw [hGc.eq_zero_of_notMem_Icc hu, abs_zero, zero_mul]
          positivity
    have hsub_int : Integrable (fun u : ℝ ↦ G u * (J (t + φ * u) - P_u u)) volume :=
      (hG_J_int.sub hGP_int).congr (ae_of_all _ fun u ↦ by simp only [Pi.sub_apply]; ring)
    calc |∫ u : ℝ, G u * (J (t + φ * u) - P_u u)|
        = ‖∫ u : ℝ, G u * (J (t + φ * u) - P_u u)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : ℝ, ‖G u * (J (t + φ * u) - P_u u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ,
            ((M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 1)) * (|u| ^ (k + 1) * |G u|) :=
          integral_mono hsub_int.norm (huG_int.const_mul _) hpt
      _ = M₂ * φ ^ (k + 1) := by rw [integral_const_mul]; dsimp only [M₂]; ring
  have hres :=
    hcomb hφ hlo hhi (mul_nonneg hM₂ (pow_nonneg hφ.le _)) hθ.continuous hθ.abs_le hX t ht hB₂_le
  refine ⟨hres.1, hres.2.trans ?_⟩
  have h1 : C₁ + C₃ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) := le_max_left _ _
  have h2 : M₂ ^ 2 ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C₃ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hpow2 : (M₂ * φ ^ (k + 1)) ^ 2 = M₂ ^ 2 * φ ^ (2 * (k + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]
  have hquad :
      C₁ * ε ^ 2 + (M₂ * φ ^ (k + 1)) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) ≤
        max (C₁ + C₃) (max (M₂ ^ 2) C₃) *
          (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
    calc C₁ * ε ^ 2 + (M₂ * φ ^ (k + 1)) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2))
        = (C₁ + C₃) * ε ^ 2 + M₂ ^ 2 * φ ^ (2 * (k + 1)) +
            C₃ * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by rw [hpow2]; ring
      _ ≤ max (C₁ + C₃) (max (M₂ ^ 2) C₃) * ε ^ 2 +
            max (C₁ + C₃) (max (M₂ ^ 2) C₃) * φ ^ (2 * (k + 1)) +
            max (C₁ + C₃) (max (M₂ ^ 2) C₃) * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by gcongr
      _ = max (C₁ + C₃) (max (M₂ ^ 2) C₃) *
            (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2)) := by ring
  calc 3 * (C₁ * ε ^ 2 + (M₂ * φ ^ (k + 1)) ^ 2 + C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)))
      ≤ 3 * (max (C₁ + C₃) (max (M₂ ^ 2) C₃) *
          (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2))) :=
        mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = C * (ε ^ 2 + φ ^ (2 * (k + 1)) + ε ^ 2 * φ ^ (2 * H * K - 2)) := by dsimp only [C]; ring

/-- Non-asymptotic small-noise $L^2$ convergence rate of `kernelEstimatorProd` over
`IsInThetaClass (k + 1) L L₁` and `[a, b] ⊂ (0, T)` with bandwidth `ε ^ (1 / (k + 2 - H * K))`. -/
theorem kernelEstimator_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {H K A B T L L₁ a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (x₀ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (ε ^ (1 / ((k : ℝ) + 2 - H * K))) t ω -
            multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
        {p | IsInThetaClass (k + 1) L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) ≤
        C * ε ^ min 2 (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)) := by
  have hT : 0 ≤ T := ha.le.trans (hab.trans hbT.le)
  have hHK1 : H * K < 1 := by nlinarith
  have hd_pos : 0 < (k : ℝ) + 2 - H * K := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hα_pos : 0 < 1 / ((k : ℝ) + 2 - H * K) := one_div_pos.mpr hd_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    kernelEstimator_uniform_mse_bound_of_isOrderKernel x₀ L₁ hH0 hH1 hK0 hK1 hHK hL ha hab hbT
      hW hG
  let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + 2 - H * K))
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto φ (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / ((k : ℝ) + 2 - H * K)))) :=
      (Real.continuous_rpow_const hα_pos.le).tendsto 0
    rw [Real.zero_rpow hα_pos.ne'] at hpow
    exact hpow.mono_left nhdsWithin_le_nhds
  have hev_lo : ∀ᶠ ε in 𝓝[>] 0, a / 2 ≤ a + φ ε * A := by
    have htend : Tendsto (fun ε ↦ a + φ ε * A) (𝓝[>] 0) (𝓝 a) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hφ_tend.mul_const A)
    exact htend.eventually (le_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ ε in 𝓝[>] 0, b + φ ε * B ≤ T := by
    have htend : Tendsto (fun ε ↦ b + φ ε * B) (𝓝[>] 0) (𝓝 b) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hφ_tend.mul_const B)
    exact htend.eventually (ge_mem_nhds hbT)
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] 0, a / 2 ≤ a + φ ε * A ∧ b + φ ε * B ≤ T := hev_lo.and hev_hi
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_Ioo
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_Ioo
  let ε₀ : ℝ := min δ 1
  have hε₀_pos : 0 < ε₀ := lt_min hδ_pos zero_lt_one
  refine ⟨3 * C₀, mul_pos (by norm_num) hC₀_pos, ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_right δ 1)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε.2.trans_le (min_le_left δ 1)
  obtain ⟨hlo, hhi⟩ := hδ hε_dist (Set.mem_Ioi.mpr hε_pos)
  have hφ_pos : 0 < φ ε := Real.rpow_pos_of_pos hε_pos _
  let r : ℝ := min 2 (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K))
  have htermA : ε ^ 2 ≤ ε ^ r := by
    rw [← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (min_le_left _ _)
  have hexp_eq :
      2 + (2 * H * K - 2) / ((k : ℝ) + 2 - H * K) =
        2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K) := by
    field_simp [hd_pos.ne']
    ring
  have htermB : φ ε ^ (2 * (k + 1)) ≤ ε ^ r := by
    have hpow : φ ε ^ (2 * (k + 1)) = ε ^ (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)) := by
      dsimp only [φ]
      rw [← Real.rpow_natCast (ε ^ (1 / ((k : ℝ) + 2 - H * K))) (2 * (k + 1)),
        ← Real.rpow_mul hε_pos.le]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (min_le_right _ _)
  have htermC : ε ^ 2 * φ ε ^ (2 * H * K - 2) ≤ ε ^ r := by
    have hpow :
        ε ^ 2 * φ ε ^ (2 * H * K - 2) = ε ^ (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)) := by
      dsimp only [φ]
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos,
        show ((2 : ℕ) : ℝ) + 1 / ((k : ℝ) + 2 - H * K) * (2 * H * K - 2) =
          2 + (2 * H * K - 2) / ((k : ℝ) + 2 - H * K) by norm_num; ring,
        hexp_eq]
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 (min_le_right _ _)
  refine (double_sSup_mse_bounds x₀ (k + 1) hL hL₁ hT hab hW fun {θ X} hθ hX t ht ↦ ?_).2
  have hpt := (hC₀ hφ_pos hlo hhi hθ hX t ht).2
  have hsum_le : ε ^ 2 + φ ε ^ (2 * (k + 1)) + ε ^ 2 * φ ε ^ (2 * H * K - 2) ≤ 3 * ε ^ r := by
    linarith
  calc ∫ ω, (kernelEstimatorProd hW T θ X G ε (φ ε) t ω - multiplierFlux x₀ θ t) ^ 2 ∂P
      ≤ C₀ * (ε ^ 2 + φ ε ^ (2 * (k + 1)) + ε ^ 2 * φ ε ^ (2 * H * K - 2)) := hpt
    _ ≤ C₀ * (3 * ε ^ r) := mul_le_mul_of_nonneg_left hsum_le hC₀_pos.le
    _ = 3 * C₀ * ε ^ r := by ring

/-- Asymptotic $L^2$ convergence-rate limsup bound for `kernelEstimatorProd` over
`IsInThetaClass (k + 1) L L₁` and `[a, b] ⊂ (0, T)` as `ε → 0⁺`. -/
theorem limsup_kernelEstimator_convergence_rate_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {H K A B T L L₁ a b : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} (x₀ : ℝ)
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hL : 0 ≤ L) (hL₁ : 0 ≤ L₁) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    Filter.limsup (fun ε : ℝ ↦
      ((sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
        sSup ((fun t : ℝ ↦
          ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (ε ^ (1 / ((k : ℝ) + 2 - H * K))) t ω -
            multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
        {p | IsInThetaClass (k + 1) L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
        ε ^ (-min 2 (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K))) : ℝ) : EReal))
      (𝓝[>] 0) < ⊤ := by
  obtain ⟨C, _, ε₀, hε₀_pos, hrate⟩ :=
    kernelEstimator_convergence_rate x₀ hH0 hH1 hK0 hK1 hHK hL hL₁ ha hab hbT hW hG
  let r : ℝ := min 2 (2 * ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K))
  have hev :
      ∀ᶠ ε in 𝓝[>] 0,
        ((sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (ε ^ (1 / ((k : ℝ) + 2 - H * K))) t ω -
              multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
          {p | IsInThetaClass (k + 1) L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
          ε ^ (-r) : ℝ) : EReal) ≤ (C : EReal) := by
    have hIoo : Ioo 0 ε₀ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hε₀_pos
    filter_upwards [hIoo] with ε hε
    have hle : _ ≤ C * ε ^ r := hrate ε hε
    have hrpow_nn : 0 ≤ ε ^ (-r) := Real.rpow_nonneg hε.1.le _
    have hcancel : ε ^ r * ε ^ (-r) = 1 := by
      rw [← Real.rpow_add hε.1, add_neg_cancel, Real.rpow_zero]
    have hmul :
        sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (kernelEstimatorProd hW T p.1 p.2 G ε (ε ^ (1 / ((k : ℝ) + 2 - H * K))) t ω -
              multiplierFlux x₀ p.1 t) ^ 2 ∂P) '' Icc a b)) ''
          {p | IsInThetaClass (k + 1) L L₁ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
            ε ^ (-r) ≤ C := by
      calc _ ≤ (C * ε ^ r) * ε ^ (-r) := mul_le_mul_of_nonneg_right hle hrpow_nn
        _ = C * (ε ^ r * ε ^ (-r)) := by ring
        _ = C := by rw [hcancel, mul_one]
    exact EReal.coe_le_coe_iff.mpr hmul
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top C)

end Papers.arxiv_2406_07889
