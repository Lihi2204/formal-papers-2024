module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.ChambolleDossal
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2406_02413.SublinearRate

/-!
# Almost-Sure Convergence Analysis for `(VFKM)`

This module proves the almost-sure convergence rates and almost-sure iterate convergence of the
variance-reduced fast Krasnoselskii–Mann method `(VFKM)` from Quoc Tran-Dinh, *Variance-Reduced
Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems* (`arXiv:2406.02413v4`),
using the Robbins–Siegmund almost-supermartingale convergence theorem on the shifted filtration
`n ↦ ℱ (n + 1)` and the Chambolle–Dossal / proper-space zero-set convergence framework. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ae_ecLyap_tendsto_and_summable`: almost-sure convergence of $\mathcal{E}_k$, summability of
  $(2k + r + 3) \|x^{k+1} - x^k\|^2$, and summability and vanishing of $(k + r)^2 U_k$.
- `ae_weighted_delta_summable_and_tendsto_zero`: almost-sure summability and vanishing of
  $(k + r)^2 \Delta_k$.
- `ae_wkLyap_and_op_summable`: almost-sure convergence of $W_k$, $o(1/k^2)$ decay of $\|v^k\|^2$,
  and summability of $(2k + r + 3) \|G x^k\|^2$.
- `ae_sublinear_rates`: Hilbert-space almost-sure $o(1/k^2)$ convergence rates
  $k^2 \|x^{k+1} - x^k\|^2 \to 0$ and $k^2 \|G x^k\|^2 \to 0$.
- `ae_norm_sub_zeroSet_sq_tendsto`: Hilbert-space almost-sure convergence of
  $\|x^k - x^\star\|^2$ for any $x^\star \in \mathrm{zer}(G)$.
- `th_AVFR4NE_as_convergence`: main almost-sure convergence theorem for `(VFKM)`, combining the
  almost-sure $o(1/k^2)$ rates with almost-sure convergence of $\{x^k\}$ to a measurable
  $\mathrm{zer}(G)$-valued random variable in proper spaces.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `subsec:almost_sure_convergence`:
  `th:AVFR4NE_as_convergence`, `eq:AVFR4NE_as_limits`, `eq:AVFR4NE_as_proof1`,
  `eq:AVFR4NE_as_proof2`, `eq:AVFR4NE_as_proof2b`, `eq:AVFR4NE_as_proof2c`, and
  `eq:AVFR4NE_Lfunc_as`.
-/

namespace Papers.arxiv_2406_02413

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

public section

/-! ### Shifted Filtration and Elementary Convergence Helpers -/

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq n := ℱ (n + 1)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_right hij 1)
  le' n := ℱ.le (n + 1)

private theorem stronglyMeasurable_stepDiff_sq {E Ω : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] (ℱ : Filtration ℕ mΩ) {x : ℕ → Ω → E}
    (hx : ∀ m, StronglyMeasurable[ℱ m] (x m)) (n : ℕ) :
    StronglyMeasurable[(shiftFiltration ℱ) n] (fun ω ↦ ‖x (n + 1) ω - x n ω‖ ^ 2) := by
  have hx1 : StronglyMeasurable[ℱ (n + 1)] (x (n + 1)) := hx (n + 1)
  have hx0 : StronglyMeasurable[ℱ (n + 1)] (x n) := (hx n).mono (ℱ.mono n.le_succ)
  exact (hx1.sub hx0).norm.pow 2

private theorem tendsto_linear_mul_and_zero_of_tendsto_nat_sq_mul_sq {a : ℕ → ℝ} (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * a k ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto (fun k : ℕ ↦ ((k : ℝ) + c) * a k) atTop (𝓝 0) := by
  have hka_eq : (fun k : ℕ ↦ (k : ℝ) * a k) =
      fun k : ℕ ↦ Real.sqrt ((k : ℝ) ^ 2 * a k ^ 2) := by
    ext k
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (ha k))]
  have hka : Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 0) := by
    rw [hka_eq]
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp htend
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall ha) ?_ hka
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (ha k)
  refine ⟨ha0, ?_⟩
  have hadd := hka.add (ha0.const_mul c)
  simp only [add_zero, mul_zero] at hadd
  exact hadd.congr fun k ↦ by ring

/-! ### Step-by-Step Robbins–Siegmund Almost-Sure Analysis -/

section AlmostSureSteps

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Almost-sure convergence of `ecLyap`, summability of `(2 * k + r + 3) * ‖x (k + 1) - x k‖ ^ 2`,
and summability and vanishing of `((k : ℝ) + r) ^ 2 * stepDiffAvgSq G x k`. -/
theorem ae_ecLyap_tendsto_and_summable
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, ∃ l ≥ 0,
      Tendsto (fun k ↦ ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k ω)
        atTop (𝓝 l)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k)
          atTop (𝓝 0)) := by
  have hr0 : 0 < r := by linarith
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  have hlam_pos : 0 < lambdaSublinear r rho theta thetaHat L beta :=
    lambdaSublinear_pos hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg hG.pos hβ_pos hβ_lt
  let V : ℕ → Ω → ℝ := ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar
  let D : ℕ → Ω → ℝ := fun k ω ↦
    lambdaSublinear r rho theta thetaHat L beta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 *
        stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) +
      (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2
  have hV_adp : StronglyAdapted (shiftFiltration ℱ) V :=
    fun k ↦ stronglyMeasurable_ecLyap hG beta r 1 (sublinearT r) hVR xStar k
  have hD_adp : StronglyAdapted (shiftFiltration ℱ) D := fun k ↦ by
    have hU : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        lambdaSublinear r rho theta thetaHat L beta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 *
          stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x (k + 1)).const_mul _
    have hdx : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2) :=
      (stronglyMeasurable_stepDiff_sq ℱ hVR.adapted_x k).const_mul _
    exact hU.add hdx
  have hD_nonneg : ∀ k, 0 ≤ᵐ[μ] D k := fun k ↦ Eventually.of_forall fun ω ↦ by
    have hU := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) (k + 1)
    dsimp only [D]
    positivity
  have hV_nonneg : ∀ k, 0 ≤ᵐ[μ] V k := fun k ↦
    ecLyap_ae_nonneg hn hG hxStar hr0.le zero_le_one hβ_pos.le hβ_inv
      (fun m ↦ by rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]) hVR k
  have hcond : ∀ k, μ[V (k + 1) | (shiftFiltration ℱ) k] ≤ᵐ[μ]
      fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * V k ω - D k ω + (0 : ℕ → Ω → ℝ) k ω := fun k ↦ by
    filter_upwards [ecLyap_ae_descent hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR (Nat.succ_pos k)]
      with ω hω
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) + r + 1 = 2 * (k : ℝ) + r + 3 := by push_cast; ring
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hω
    change μ[V (k + 1) | ℱ (k + 1)] ω ≤ (1 + 0) * V k ω - D k ω + 0
    rw [h2] at hω
    linarith [hω]
  have hRS : IsAlmostSupermartingale V 0 D 0 (shiftFiltration ℱ) μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, stronglyAdapted_zero ℝ _, hD_adp, stronglyAdapted_zero ℝ _,
        fun k ↦ integrable_ecLyap hG beta r 1 (sublinearT r) hVR xStar k,
        hV_nonneg, fun _ ↦ EventuallyLE.rfl, hD_nonneg, fun _ ↦ EventuallyLE.rfl, hcond⟩
  obtain ⟨hD_sum, hV_tend⟩ := hRS.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero) (Eventually.of_forall fun _ ↦ summable_zero)
  have hdx_sum : ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2) := by
    refine hD_sum.mono fun ω hω ↦ ?_
    refine hω.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (sq_nonneg _)) fun k ↦ ?_
    have h1 : 0 ≤ lambdaSublinear r rho theta thetaHat L beta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 *
        stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) :=
      mul_nonneg (mul_nonneg hlam_pos.le (sq_nonneg _)) (stepDiffAvgSq_nonneg _ _ _)
    exact le_add_of_nonneg_left h1
  have hU_sum : ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k) := by
    refine hD_sum.mono fun ω hω ↦ ?_
    have hlam_sum : Summable (fun k : ℕ ↦ lambdaSublinear r rho theta thetaHat L beta *
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) := by
      refine hω.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg hlam_pos.le (sq_nonneg _))
        (stepDiffAvgSq_nonneg _ _ _)) fun k ↦ ?_
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
    have hshift : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) := by
      have hmul := hlam_sum.mul_left (lambdaSublinear r rho theta thetaHat L beta)⁻¹
      refine hmul.congr fun k ↦ ?_
      simp only [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    exact (summable_nat_add_iff 1).mp hshift
  have hU_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k)
        atTop (𝓝 0) :=
    hU_sum.mono fun _ hω ↦ hω.tendsto_atTop_zero
  exact ⟨hV_tend, hdx_sum, hU_sum, hU_tend⟩

/-- Almost-sure summability and vanishing of `((k : ℝ) + r) ^ 2 * delta k`. -/
theorem ae_weighted_delta_summable_and_tendsto_zero
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hne : (MonotoneEquation.zeroSet (finiteSumOp G)).Nonempty)
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * delta k ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * delta k ω) atTop (𝓝 0)) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hr0 : 0 < r := by linarith
  have hU_sum := (ae_ecLyap_tendsto_and_summable hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR).2.2.1
  let V : ℕ → Ω → ℝ := fun k ω ↦ ((k : ℝ) + r) ^ 2 * delta k ω
  let D : ℕ → Ω → ℝ := fun k ω ↦ rho * ((k : ℝ) + r) ^ 2 * delta k ω
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    theta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1) +
      thetaHat * ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k
  have hV_adp : StronglyAdapted (shiftFiltration ℱ) V :=
    fun k ↦ (hVR.adapted_delta k).const_mul (((k : ℝ) + r) ^ 2)
  have hD_adp : StronglyAdapted (shiftFiltration ℱ) D :=
    fun k ↦ (hVR.adapted_delta k).const_mul (rho * ((k : ℝ) + r) ^ 2)
  have hξ_adp : StronglyAdapted (shiftFiltration ℱ) ξ := fun k ↦ by
    have h1 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        theta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x (k + 1)).const_mul _
    have h0 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        thetaHat * ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k) :=
      ((stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x k).mono (ℱ.mono k.le_succ)).const_mul _
    exact h1.add h0
  have hV_int : ∀ k, Integrable (V k) μ :=
    fun k ↦ (hVR.integrable_delta k).const_mul (((k : ℝ) + r) ^ 2)
  have hV_nonneg : ∀ k, 0 ≤ᵐ[μ] V k := fun k ↦ by
    filter_upwards [hVR.nonneg_delta k] with ω hω
    exact mul_nonneg (sq_nonneg _) hω
  have hD_nonneg : ∀ k, 0 ≤ᵐ[μ] D k := fun k ↦ by
    filter_upwards [hVR.nonneg_delta k] with ω hω
    exact mul_nonneg (mul_nonneg hVR.rho_pos.le (sq_nonneg _)) hω
  have hξ_nonneg : ∀ k, 0 ≤ᵐ[μ] ξ k := fun k ↦ Eventually.of_forall fun ω ↦ by
    have ht := hVR.theta_pos.le
    have htH := hVR.thetaHat_nonneg
    have hU1 := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) (k + 1)
    have hU0 := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) k
    dsimp only [ξ]
    positivity
  have hcond : ∀ k, μ[V (k + 1) | (shiftFiltration ℱ) k] ≤ᵐ[μ]
      fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * V k ω - D k ω + ξ k ω := fun k ↦ by
    have ht : ∀ m, r + 1 ≤ sublinearT r m := fun m ↦ by
      rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hwd := weighted_delta_condExp_le hr0 ht (sublinearGamma_eq_param r) hVR (Nat.succ_pos k)
    have hsm : μ[V (k + 1) | ℱ (k + 1)] =ᵐ[μ]
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 • μ[delta (k + 1) | ℱ (k + 1)] := by
      have hV_eq : V (k + 1) = (((k + 1 : ℕ) : ℝ) + r) ^ 2 • delta (k + 1) := by
        ext ω; rfl
      rw [hV_eq]
      exact condExp_smul (μ := μ) _ _ _
    filter_upwards [hsm, hwd] with ω hsmω hwdω
    have ht1 : sublinearT r (k + 1) - 1 = ((k + 1 : ℕ) : ℝ) + r := by rw [sublinearT_apply]; ring
    have ht0 : sublinearT r k - 1 = (k : ℝ) + r := by rw [sublinearT_apply]; ring
    simp only [Pi.smul_apply, smul_eq_mul] at hsmω
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, ht1, ht0] at hwdω
    change μ[V (k + 1) | ℱ (k + 1)] ω ≤ (1 + 0) * V k ω - D k ω + ξ k ω
    rw [hsmω]
    refine hwdω.trans_eq ?_
    dsimp only [V, D, ξ]
    ring
  have hRS : IsAlmostSupermartingale V 0 D ξ (shiftFiltration ℱ) μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, stronglyAdapted_zero ℝ _, hD_adp, hξ_adp, hV_int, hV_nonneg,
        fun _ ↦ EventuallyLE.rfl, hD_nonneg, hξ_nonneg, hcond⟩
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) := by
    refine hU_sum.mono fun ω hω ↦ ?_
    have hshift : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) := by
      simpa only [Nat.add_comm 1] using (summable_nat_add_iff 1).mpr hω
    have h1 : Summable (fun k : ℕ ↦
        theta * (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (hshift.mul_left theta).congr fun k ↦ by ring
    have h0 : Summable (fun k : ℕ ↦
        thetaHat * ((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k) :=
      (hω.mul_left thetaHat).congr fun k ↦ by ring
    exact h1.add h0
  obtain ⟨hD_sum, _⟩ := hRS.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero) hξ_sum
  have hΔ_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + r) ^ 2 * delta k ω) := by
    refine hD_sum.mono fun ω hω ↦ ?_
    have hmul : Summable (fun k : ℕ ↦ rho⁻¹ * D k ω) := hω.mul_left rho⁻¹
    refine hmul.congr fun k ↦ ?_
    dsimp only [D]
    field_simp [hVR.rho_pos.ne']
  exact ⟨hΔ_sum, hΔ_sum.mono fun _ hω ↦ hω.tendsto_atTop_zero⟩

/-- Almost-sure convergence of `wkLyap`, $o(1/k^2)$ vanishing of the intermediate velocity
`v k ω = x (k + 1) ω - x k ω + η_k G(x k ω)`, and summability of
`(2 * k + r + 3) * ‖G(x k)‖ ^ 2`. -/
theorem ae_wkLyap_and_op_summable
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hne : (MonotoneEquation.zeroSet (finiteSumOp G)).Nonempty)
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, ∃ l ≥ 0, Tendsto (fun k ↦ wkLyap G beta r rho thetaHat delta x k ω) atTop (𝓝 l)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + r + 2) *
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2)
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2)) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  obtain ⟨_, hdx_sum, hU_sum, hU_tend⟩ :=
    ae_ecLyap_tendsto_and_summable hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR
  have hΔ_tend :=
    (ae_weighted_delta_summable_and_tendsto_zero hn hG ⟨xStar, hxStar⟩ hr hβ_pos hβ_lt hVFKM hVR).2
  let V : ℕ → Ω → ℝ := wkLyap G beta r rho thetaHat delta x
  let D : ℕ → Ω → ℝ := fun k ω ↦ (r - 2) * ((k : ℝ) + r + 2) *
    ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    2 * (2 * (k : ℝ) + r + 3) / r * ‖x (k + 1) ω - x k ω‖ ^ 2 +
      4 * beta ^ 2 * (theta + thetaHat) * (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho *
        stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)
  have hV_adp : StronglyAdapted (shiftFiltration ℱ) V :=
    fun k ↦ stronglyMeasurable_wkLyap hG beta r rho thetaHat hVR k
  have hD_adp : StronglyAdapted (shiftFiltration ℱ) D := fun k ↦ by
    have hx1 : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := hVR.adapted_x (k + 1)
    have hx0 : StronglyMeasurable[ℱ (k + 1)] (x k) :=
      (hVR.adapted_x k).mono (ℱ.mono k.le_succ)
    have hGx0 := hG.stronglyMeasurable_finiteSumOp hx0
    have hv := (hx1.sub hx0).add (hGx0.const_smul (sublinearEta r beta k))
    exact (hv.norm.pow 2).const_mul ((r - 2) * ((k : ℝ) + r + 2))
  have hξ_adp : StronglyAdapted (shiftFiltration ℱ) ξ := fun k ↦ by
    have hdx : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ 2 * (2 * (k : ℝ) + r + 3) / r * ‖x (k + 1) ω - x k ω‖ ^ 2) :=
      (stronglyMeasurable_stepDiff_sq ℱ hVR.adapted_x k).const_mul _
    have hU : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        4 * beta ^ 2 * (theta + thetaHat) * (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x (k + 1)).const_mul _
    exact hdx.add hU
  have hD_nonneg : ∀ k, 0 ≤ᵐ[μ] D k := fun k ↦ Eventually.of_forall fun ω ↦ by
    dsimp only [D]; positivity
  have hξ_nonneg : ∀ k, 0 ≤ᵐ[μ] ξ k := fun k ↦ Eventually.of_forall fun ω ↦ by
    have ht := hVR.theta_pos.le
    have htH := hVR.thetaHat_nonneg
    have hrho := hVR.rho_pos
    have hU := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) (k + 1)
    dsimp only [ξ]; positivity
  have hcond : ∀ k, μ[V (k + 1) | (shiftFiltration ℱ) k] ≤ᵐ[μ]
      fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * V k ω - D k ω + ξ k ω := fun k ↦ by
    filter_upwards [wkLyap_ae_descent hG hr hβ_pos hVFKM hVR (Nat.succ_pos k)] with ω hω
    have h1 : ((k + 1 : ℕ) : ℝ) + r + 1 = (k : ℝ) + r + 2 := by push_cast; ring
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) + r + 1 = 2 * (k : ℝ) + r + 3 := by push_cast; ring
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hω
    change μ[V (k + 1) | ℱ (k + 1)] ω ≤ (1 + 0) * V k ω - D k ω + ξ k ω
    rw [h1, h2] at hω
    linarith [hω]
  have hRS : IsAlmostSupermartingale V 0 D ξ (shiftFiltration ℱ) μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, stronglyAdapted_zero ℝ _, hD_adp, hξ_adp,
        fun k ↦ integrable_wkLyap hG beta r rho thetaHat hVR k,
        fun k ↦ wkLyap_ae_nonneg (by linarith) hVR k,
        fun _ ↦ EventuallyLE.rfl, hD_nonneg, hξ_nonneg, hcond⟩
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) := by
    filter_upwards [hdx_sum, hU_sum] with ω hdxω hUω
    have h1 : Summable (fun k : ℕ ↦ 2 * (2 * (k : ℝ) + r + 3) / r * ‖x (k + 1) ω - x k ω‖ ^ 2) :=
      (hdxω.mul_left (2 / r)).congr fun k ↦ by ring
    have hU_shift : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) := by
      simpa only [Nat.add_comm 1] using (summable_nat_add_iff 1).mpr hUω
    have h2 : Summable (fun k : ℕ ↦
        4 * beta ^ 2 * (theta + thetaHat) * (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (hU_shift.mul_left (4 * beta ^ 2 * (theta + thetaHat) / rho)).congr fun k ↦ by ring
    exact h1.add h2
  obtain ⟨hD_sum, hW_tend⟩ := hRS.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero) hξ_sum
  have hv_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ((k : ℝ) + r + 2) *
      ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) := by
    refine hD_sum.mono fun ω hω ↦ ?_
    refine (hω.mul_left (r - 2)⁻¹).congr fun k ↦ ?_
    dsimp only [D]
    rw [mul_assoc (r - 2), ← mul_assoc (r - 2)⁻¹, inv_mul_cancel₀ hr2.ne', one_mul]
  have hv_tend : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 *
      ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2)
      atTop (𝓝 0) := by
    filter_upwards [hW_tend, hv_sum, hΔ_tend, hU_tend] with ω ⟨lW, _, hWω⟩ hvω hΔω hUω
    have hq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + (r - 1)) * ((k : ℝ) + (r + 2)) *
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2)
        atTop (𝓝 lW) := by
      have hsub := (hWω.sub (hΔω.const_mul (4 * beta ^ 2 * (1 - rho) / rho))).sub
        (hUω.const_mul (4 * beta ^ 2 * thetaHat / rho))
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      dsimp only [V]
      rw [wkLyap_apply]; ring
    have hv_sum' : Summable (fun k : ℕ ↦ (1 * (k : ℝ) + (r + 2)) *
        ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) := by
      simpa only [one_mul, add_assoc] using hvω
    exact (MonotoneEquation.tendsto_quadratic_mul_zero_of_summable_linear_mul zero_lt_one
      (fun _ ↦ sq_nonneg _) hv_sum' ⟨lW, hq⟩).2
  have hG_sum : ∀ᵐ ω ∂μ,
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2) := by
    let cG : ℝ := 2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2
    have hcG_pos : 0 < cG := by dsimp only [cG]; positivity
    filter_upwards [hv_sum, hdx_sum] with ω hvω hdxω
    have hdom : Summable (fun k : ℕ ↦
        2 * (((k : ℝ) + r + 2) *
          ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) +
        (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2) :=
      (hvω.mul_left 2).add hdxω
    have hpt : ∀ k : ℕ, cG * ((2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2) ≤
        2 * (((k : ℝ) + r + 2) *
          ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) +
        (2 * (k : ℝ) + r + 3) * ‖x (k + 1) ω - x k ω‖ ^ 2 := fun k ↦ by
      have hnorm := norm_op_sq_le_v_add_step hr0 hβ_pos k (x (k + 1) ω - x k ω)
        (finiteSumOp G (x k ω))
      have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * (k : ℝ) + r + 3)
      have hcoeff : 2 * (k : ℝ) + r + 3 ≤ 2 * ((k : ℝ) + r + 2) := by linarith
      have hv_le := mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖)
      dsimp only [cG] at *
      linarith [hmul, hv_le, show (2 * (k : ℝ) + r + 3) *
          (2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2) =
        2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 *
          ((2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2) by ring,
        show 2 * ((k : ℝ) + r + 2) *
            ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 =
          2 * (((k : ℝ) + r + 2) *
            ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2) by ring]
    have hcG_sum : Summable (fun k : ℕ ↦
        cG * ((2 * (k : ℝ) + r + 3) * ‖finiteSumOp G (x k ω)‖ ^ 2)) :=
      hdom.of_nonneg_of_le (fun _ ↦ by positivity) hpt
    simpa [inv_mul_cancel_left₀ hcG_pos.ne'] using hcG_sum.mul_left cG⁻¹
  exact ⟨hW_tend, hv_sum, hv_tend, hG_sum⟩

/-- Hilbert-space almost-sure $o(1/k^2)$ convergence rates for `(VFKM)`:
`k ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 → 0` and `k ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2 → 0` almost
surely, without finite-dimensionality or properness assumptions on `E`. -/
theorem ae_sublinear_rates
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hne : (MonotoneEquation.zeroSet (finiteSumOp G)).Nonempty)
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2) atTop (𝓝 0)) := by
  obtain ⟨xStar, hxStar⟩ := hne
  have hr0 : 0 < r := by linarith
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  obtain ⟨_, hdx_sum, hU_sum, hU_tend⟩ :=
    ae_ecLyap_tendsto_and_summable hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR
  have hΔ_tend :=
    (ae_weighted_delta_summable_and_tendsto_zero hn hG ⟨xStar, hxStar⟩ hr hβ_pos hβ_lt hVFKM hVR).2
  obtain ⟨_, _, hv_tend, hG_sum⟩ :=
    ae_wkLyap_and_op_summable hn hG ⟨xStar, hxStar⟩ hr hβ_pos hβ_lt hVFKM hVR
  let V : ℕ → Ω → ℝ := zkLyap G beta r rho thetaHat delta x
  let ξ : ℕ → Ω → ℝ := fun k ω ↦
    4 * r * beta ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + r + 3) * ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2 +
      4 * beta ^ 2 * (theta + thetaHat) * (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho *
        stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)
  have hV_adp : StronglyAdapted (shiftFiltration ℱ) V :=
    fun k ↦ stronglyMeasurable_zkLyap hG beta r rho thetaHat hVR k
  have hξ_adp : StronglyAdapted (shiftFiltration ℱ) ξ := fun k ↦ by
    have hGx := (hG.stronglyMeasurable_finiteSumOp (hVR.adapted_x (k + 1))).norm.pow 2
    have h1 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        4 * r * beta ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + r + 3) *
          ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2) :=
      hGx.const_mul _
    have h2 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        4 * beta ^ 2 * (theta + thetaHat) * (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho *
          stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (stronglyMeasurable_stepDiffAvgSq hG hVR.adapted_x (k + 1)).const_mul _
    exact h1.add h2
  have hξ_nonneg : ∀ k, 0 ≤ᵐ[μ] ξ k := fun k ↦ Eventually.of_forall fun ω ↦ by
    have ht := hVR.theta_pos.le
    have htH := hVR.thetaHat_nonneg
    have hrho := hVR.rho_pos
    have hU := stepDiffAvgSq_nonneg G (fun m ↦ x m ω) (k + 1)
    dsimp only [ξ]; positivity
  have hcond : ∀ k, μ[V (k + 1) | (shiftFiltration ℱ) k] ≤ᵐ[μ]
      fun ω ↦ (1 + (0 : ℕ → Ω → ℝ) k ω) * V k ω - (0 : ℕ → Ω → ℝ) k ω + ξ k ω := fun k ↦ by
    filter_upwards [le_AVFR4NE_auxiliary_lemma2 hn hG hr0 hβ_pos hβ_inv hVFKM hVR
      (Nat.succ_pos k)] with ω hω
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hω
    change μ[V (k + 1) | ℱ (k + 1)] ω ≤ (1 + 0) * V k ω - 0 + ξ k ω
    dsimp only [V, ξ]
    linarith [hω]
  have hRS : IsAlmostSupermartingale V 0 0 ξ (shiftFiltration ℱ) μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_adp, stronglyAdapted_zero ℝ _, stronglyAdapted_zero ℝ _, hξ_adp,
        fun k ↦ integrable_zkLyap hG beta r rho thetaHat hVR k,
        fun k ↦ zkLyap_ae_nonneg hVR k,
        fun _ ↦ EventuallyLE.rfl, fun _ ↦ EventuallyLE.rfl, hξ_nonneg, hcond⟩
  have hξ_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) := by
    filter_upwards [hG_sum, hU_sum] with ω hGω hUω
    have hG_shift : Summable (fun k : ℕ ↦
        (2 * ((k + 1 : ℕ) : ℝ) + r + 3) * ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2) := by
      simpa only [Nat.add_comm 1] using (summable_nat_add_iff 1).mpr hGω
    have hU_shift : Summable (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) := by
      simpa only [Nat.add_comm 1] using (summable_nat_add_iff 1).mpr hUω
    have h1 : Summable (fun k : ℕ ↦ 4 * r * beta ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + r + 3) *
        ‖finiteSumOp G (x (k + 1) ω)‖ ^ 2) :=
      (hG_shift.mul_left (4 * r * beta ^ 2)).congr fun k ↦ by ring
    have h2 : Summable (fun k : ℕ ↦ 4 * beta ^ 2 * (theta + thetaHat) *
        (((k + 1 : ℕ) : ℝ) + r) ^ 2 / rho * stepDiffAvgSq G (fun m ↦ x m ω) (k + 1)) :=
      (hU_shift.mul_left (4 * beta ^ 2 * (theta + thetaHat) / rho)).congr fun k ↦ by ring
    exact h1.add h2
  obtain ⟨_, hZ_tend⟩ := hRS.ae_summable_and_exists_tendsto
    (Eventually.of_forall fun _ ↦ summable_zero) hξ_sum
  have hdx_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hZ_tend, hdx_sum, hΔ_tend, hU_tend] with ω ⟨lZ, _, hZω⟩ hdxω hΔω hUω
    have hq : Tendsto (fun k : ℕ ↦
        ((k : ℝ) + (r + 2)) * ((k : ℝ) + (r + 2)) * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 lZ) := by
      have hsub := (hZω.sub (hΔω.const_mul (4 * beta ^ 2 * (1 - rho) / rho))).sub
        (hUω.const_mul (4 * beta ^ 2 * thetaHat / rho))
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      dsimp only [V]
      rw [zkLyap_apply]; ring
    have hdx_sum' : Summable (fun k : ℕ ↦
        (2 * (k : ℝ) + (r + 3)) * ‖x (k + 1) ω - x k ω‖ ^ 2) := by
      simpa only [add_assoc] using hdxω
    exact (MonotoneEquation.tendsto_quadratic_mul_zero_of_summable_linear_mul zero_lt_two
      (fun _ ↦ sq_nonneg _) hdx_sum' ⟨lZ, hq⟩).2
  have hG_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hv_tend, hdx_tend] with ω hvω hdxω
    refine squeeze_zero (g := fun k : ℕ ↦ ((r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2)) *
        ((k : ℝ) ^ 2 *
            ‖x (k + 1) ω - x k ω + sublinearEta r beta k • finiteSumOp G (x k ω)‖ ^ 2 +
          (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2))
      (fun _ ↦ by positivity) (fun k ↦ ?_) ?_
    · have hnorm := norm_op_sq_le_v_add_step hr0 hβ_pos k (x (k + 1) ω - x k ω)
        (finiteSumOp G (x k ω))
      have hmul := mul_le_mul_of_nonneg_left hnorm
        (by positivity : 0 ≤ (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2))
      have hcancel : (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (2 * beta ^ 2 * r ^ 2 / (r + 2) ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2) =
          ‖finiteSumOp G (x k ω)‖ ^ 2 := by
        field_simp [hr0.ne', hβ_pos.ne', show r + 2 ≠ 0 by linarith]
      rw [hcancel] at hmul
      exact (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)).trans_eq (by ring)
    · have h := (hvω.add hdxω).const_mul ((r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2))
      simpa only [add_zero, mul_zero] using h
  exact ⟨hdx_tend, hG_tend⟩

/-- Hilbert-space almost-sure convergence of squared anchor distances `‖x k ω - xStar‖ ^ 2` for
any root `xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G)`. -/
theorem ae_norm_sub_zeroSet_sq_tendsto
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) {xStar : E}
    (hxStar : xStar ∈ MonotoneEquation.zeroSet (finiteSumOp G))
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    ∀ᵐ ω ∂μ, ∃ l ≥ 0, Tendsto (fun k : ℕ ↦ ‖x k ω - xStar‖ ^ 2) atTop (𝓝 l) := by
  have hr0 : 0 < r := by linarith
  have hβ_inv : beta ≤ L⁻¹ :=
    (hβ_lt.trans (betaBarSublinear_lt_inv_L hr0 hVR.rho_pos hVR.theta_pos hVR.thetaHat_nonneg
      hG.pos)).le
  obtain ⟨hEc_tend, _, _, hU_tend⟩ :=
    ae_ecLyap_tendsto_and_summable hn hG hxStar hr hβ_pos hβ_lt hVFKM hVR
  have hΔ_tend :=
    (ae_weighted_delta_summable_and_tendsto_zero hn hG ⟨xStar, hxStar⟩ hr hβ_pos hβ_lt hVFKM hVR).2
  obtain ⟨hdx_tend, hG_tend⟩ :=
    ae_sublinear_rates hn hG ⟨xStar, hxStar⟩ hr hβ_pos hβ_lt hVFKM hVR
  have hEc_lb : ∀ᵐ ω ∂μ, ∀ k : ℕ, 1 * r * ‖x k ω - xStar‖ ^ 2 ≤
      ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k ω :=
    ae_all_iff.mpr fun k ↦ ecLyap_ae_ge_mul_norm_sq hn hG hxStar (beta := beta) (r := r) (mu := 1)
      hr0.le hβ_pos.le hβ_inv
      (fun m ↦ by rw [sublinearT_apply]; linarith [Nat.cast_nonneg (α := ℝ) m]) hVR k
  filter_upwards [hEc_tend, hU_tend, hΔ_tend, hdx_tend, hG_tend, hEc_lb] with
    ω ⟨l, hl0, hEcω⟩ hUω hΔω hdxω hGω hlbω
  obtain ⟨M, hM⟩ := hEcω.bddAbove_range
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ 1 * r * ‖x 0 ω - xStar‖ ^ 2 := by positivity
    exact h0.trans ((hlbω 0).trans (hM (Set.mem_range_self 0)))
  let M₀ : ℝ := Real.sqrt (M / r)
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hbdd : ∀ k : ℕ, ‖x k ω - xStar‖ ≤ M₀ := fun k ↦ by
    have h1 : ‖x k ω - xStar‖ ^ 2 ≤ M / r :=
      (le_div_iff₀' hr0).mpr (by linarith [hlbω k, hM (Set.mem_range_self k)])
    simpa only [M₀, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1
  obtain ⟨hG0, hG_lin⟩ := tendsto_linear_mul_and_zero_of_tendsto_nat_sq_mul_sq r
    (fun _ ↦ norm_nonneg _) hGω
  obtain ⟨_, hdx_lin⟩ := tendsto_linear_mul_and_zero_of_tendsto_nat_sq_mul_sq (r + 2)
    (fun _ ↦ norm_nonneg _) hdxω
  have hG_sq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r) * ‖finiteSumOp G (x k ω)‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hG_lin.mul hG0
    simp only [mul_zero] at hmul
    exact hmul.congr fun k ↦ by ring
  have hdx_sq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2)
      atTop (𝓝 0) := by
    have hsq := hdx_lin.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    exact hsq.congr fun k ↦ by ring
  have hinner_G : Tendsto (fun k : ℕ ↦
      ((k : ℝ) + r) * ⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [mul_zero] using hG_lin.const_mul M₀)
    have hk_nn : 0 ≤ (k : ℝ) + r := by positivity
    calc ‖((k : ℝ) + r) * ⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ‖
        = ((k : ℝ) + r) * |⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
      _ ≤ ((k : ℝ) + r) * (‖finiteSumOp G (x k ω)‖ * ‖x k ω - xStar‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hk_nn
      _ ≤ ((k : ℝ) + r) * (‖finiteSumOp G (x k ω)‖ * M₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbdd k) (norm_nonneg _)) hk_nn
      _ = M₀ * (((k : ℝ) + r) * ‖finiteSumOp G (x k ω)‖) := by ring
  have hinner_dx : Tendsto (fun k : ℕ ↦
      ((k : ℝ) + r + 2) * ⟪x k ω - xStar, x (k + 1) ω - x k ω⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [mul_zero] using hdx_lin.const_mul M₀)
    have hk_nn : 0 ≤ (k : ℝ) + r + 2 := by positivity
    calc ‖((k : ℝ) + r + 2) * ⟪x k ω - xStar, x (k + 1) ω - x k ω⟫_ℝ‖
        = ((k : ℝ) + r + 2) * |⟪x k ω - xStar, x (k + 1) ω - x k ω⟫_ℝ| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
      _ ≤ ((k : ℝ) + r + 2) * (‖x k ω - xStar‖ * ‖x (k + 1) ω - x k ω‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hk_nn
      _ ≤ ((k : ℝ) + r + 2) * (M₀ * ‖x (k + 1) ω - x k ω‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbdd k) (norm_nonneg _)) hk_nn
      _ = M₀ * (((k : ℝ) + (r + 2)) * ‖x (k + 1) ω - x k ω‖) := by ring
  let rem : ℕ → ℝ := fun k ↦
    4 * r * beta * (((k : ℝ) + r) * ⟪finiteSumOp G (x k ω), x k ω - xStar⟫_ℝ) -
      4 * r * beta ^ 2 * (((k : ℝ) + r) * ‖finiteSumOp G (x k ω)‖ ^ 2) +
      2 * r * (((k : ℝ) + r + 2) * ⟪x k ω - xStar, x (k + 1) ω - x k ω⟫_ℝ) +
      ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 +
      4 * beta ^ 2 * thetaHat / rho *
        (((k : ℝ) + r) ^ 2 * stepDiffAvgSq G (fun m ↦ x m ω) k) +
      4 * beta ^ 2 * (1 - rho) / rho * (((k : ℝ) + r) ^ 2 * delta k ω)
  have hrem_tend : Tendsto rem atTop (𝓝 0) := by
    have h1 := hinner_G.const_mul (4 * r * beta)
    have h2 := hG_sq.const_mul (4 * r * beta ^ 2)
    have h3 := hinner_dx.const_mul (2 * r)
    have h4 := hdx_sq
    have h5 := hUω.const_mul (4 * beta ^ 2 * thetaHat / rho)
    have h6 := hΔω.const_mul (4 * beta ^ 2 * (1 - rho) / rho)
    have hsum := ((((h1.sub h2).add h3).add h4).add h5).add h6
    simpa only [mul_zero, sub_zero, add_zero] using hsum
  have hr2_pos : 0 < r ^ 2 + r := by positivity
  have hnorm_eq : (fun k : ℕ ↦ ‖x k ω - xStar‖ ^ 2) =
      fun k : ℕ ↦ (r ^ 2 + r)⁻¹ *
        (ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k ω - rem k) := by
    ext k
    have hqk : qkLyap r 1 (sublinearT r) x xStar k ω =
        (r ^ 2 + r) * ‖x k ω - xStar‖ ^ 2 +
          2 * r * (((k : ℝ) + r + 2) * ⟪x k ω - xStar, x (k + 1) ω - x k ω⟫_ℝ) +
          ((k : ℝ) + r + 2) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2 := by
      rw [qkLyap_apply, sublinearT_apply, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      push_cast
      ring
    have hec : ecLyap G beta r 1 (sublinearT r) rho thetaHat delta x xStar k ω =
        (r ^ 2 + r) * ‖x k ω - xStar‖ ^ 2 + rem k := by
      rw [ecLyap_apply, lkLyap_apply, hqk, sublinearT_apply]
      dsimp only [rem]
      ring
    rw [hec, add_sub_cancel_right, inv_mul_cancel_left₀ hr2_pos.ne']
  have hlim_sq : Tendsto (fun k : ℕ ↦ ‖x k ω - xStar‖ ^ 2) atTop (𝓝 ((r ^ 2 + r)⁻¹ * l)) := by
    rw [hnorm_eq]
    simpa only [sub_zero] using (hEcω.sub hrem_tend).const_mul (r ^ 2 + r)⁻¹
  exact ⟨(r ^ 2 + r)⁻¹ * l, mul_nonneg (inv_nonneg.mpr hr2_pos.le) hl0, hlim_sq⟩

end AlmostSureSteps

/-! ### Main Almost-Sure Convergence Theorem -/

section AlmostSureMainTheorem

/-- Main almost-sure convergence theorem for `(VFKM)`: under averaged $L^{-1}$-cocoercivity,
nonempty zero set, $r > 2$, and $0 < \beta < \bar{\beta}$ on a proper Borel Hilbert space and a
probability space, the sequences $k^2 \|x^{k+1} - x^k\|^2$ and $k^2 \|G x^k\|^2$ converge to $0$
almost surely, and $\{x^k\}$ converges almost surely to a measurable $\mathrm{zer}(G)$-valued
random variable. -/
theorem th_AVFR4NE_as_convergence
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n : ℕ} (hn : 0 < n) {L beta r rho theta thetaHat : ℝ} {G : Fin n → E → E}
    (hG : IsAveragedCocoercive L G) (hne : (MonotoneEquation.zeroSet (finiteSumOp G)).Nonempty)
    (hr : 2 < r) (hβ_pos : 0 < beta) (hβ_lt : beta < betaBarSublinear r rho theta thetaHat L)
    {x sTilde : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hVFKM : IsVFKM (finiteSumOp G) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTilde)
    (hVR : IsVarianceReducedEstimator G (sublinearGamma r) ℱ μ x sTilde rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖finiteSumOp G (x k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∃ xLim : Ω → E, Measurable xLim ∧
        (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (finiteSumOp G)) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) := by
  obtain ⟨hdx_tend, hG_tend⟩ := ae_sublinear_rates hn hG hne hr hβ_pos hβ_lt hVFKM hVR
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦ ((hVFKM.adapted_x k).mono (ℱ.le k)).measurable
  have hdist_sq : ∀ z ∈ MonotoneEquation.zeroSet (finiteSumOp G),
      ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 l) := fun z hz ↦ by
    refine (ae_norm_sub_zeroSet_sq_tendsto hn hG hz hr hβ_pos hβ_lt hVFKM hVR).mono ?_
    rintro ω ⟨l, _, hl⟩
    exact ⟨l, hl⟩
  have hGx : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖finiteSumOp G (x k ω)‖) atTop (𝓝 0) :=
    hG_tend.mono fun ω hω ↦
      (tendsto_linear_mul_and_zero_of_tendsto_nat_sq_mul_sq r (fun _ ↦ norm_nonneg _) hω).1
  exact ⟨hdx_tend, hG_tend, MonotoneEquation.ae_tendsto_zeroSet_of_ae_tendsto_dist_sq
    (hG.continuous_finiteSumOp hn) hne hx_meas hdist_sq hGx⟩

end AlmostSureMainTheorem

end

end Papers.arxiv_2406_02413
