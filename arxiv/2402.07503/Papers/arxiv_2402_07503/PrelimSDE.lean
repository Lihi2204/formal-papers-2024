module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07503.PrelimSDECore

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Preliminary Characterization of Generating Affine Short-Rate SDEs

This module formalizes Section 2.2 (Proposition 2.1(A)–(B) and Remark 2.2), Section 2.2.2 (1D
generating equations), Example 2.3, and the boundary-drift counterexample for
Proposition 2.1(A)(d) of Barski–Łochowski (`arXiv:2402.07503v1`), building on `PrelimSDECore`:

- `isConservativeCBIFamily_toCBIParams_of_martingale_bonds`,
  `generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients`,
  `generatesAffineShortRateSDE_iff_generator`: Proposition 2.1(A)–(B).
- `isGeneratingPair_iff_laplace_decomp`: Remark 2.2 Laplace-exponent decomposition equivalence.
- `oneDimCIR_*`, `oneDimStableCIR_*`, `oneDimVasicek_*`, `ex2_3_*`,
  `prop2_1_A_d_counterexample`: Section 2.2.2 1D models, Example 2.3 non-uniqueness, and the
  boundary-drift counterexample.

## Source correspondence

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503v1`, lines `357–523`). See `README.md#formalization-notes` and
`prop2_1_A_d_counterexample` regarding the sharp boundary drift condition
$b \ge \int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v)$ in Proposition 2.1(A)(d).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open ProbabilityTheory (CBIParams IsConservativeCBIFamily IsFellerNonnegMarkov IsLevyMeasure
  IsMartingaleProblemSolution IsNonnegCadlagMarkovFamily IsStochasticallyContinuousNonnegMarkov
  IsSubordinatorLevyMeasure alphaStableLevyDensity alphaStableLevyDensity_def
  alphaStableLevyDensity_of_nonpos alphaStableLevyDensity_of_pos alphaStableLevyMeasure
  alphaStableLevyMeasure_def atsCompactC2 atsTestDomain cbiGenerator cbiGenerator_def
  contDiff_two_of_mem_atsTestDomain discountedBondProcess dynkinProcess dynkinProcess_apply
  exists_conservativeCBIFamily_of_cbiParams exists_martingale_discountedBondProcess_of_cbiParams
  filipovic_affine_bond_market_iff_cbi isContDiffTwoBounded_of_mem_atsCompactC2 isLevyMeasure_dirac
  isLevyMeasure_iff isLevyMeasure_zero isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure
  isSpectrallyPositiveLevyMeasure_iff_Ioi isSubordinatorLevyMeasure_iff_Ioi
  measurable_alphaStableLevyDensity measure_eq_of_Iic_zero_of_weighted_laplace_eq)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_07503

/-! ### 3. Proposition 2.1(A)–(B): Characterization of Generating Equations -/

private lemma hasDerivAt_posPow {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ if r ≤ 0 then (0 : ℝ) else r ^ n)
      (if u ≤ 0 then 0 else (n : ℝ) * u ^ (n - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simpa [hu.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hu) fun v (hv : v < 0) ↦ by simp [hv.le])
  · simp only [le_refl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
      (by simpa [zero_pow (by omega : n - 1 ≠ 0)] using ((by fun_prop :
        Continuous (fun t : ℝ ↦ |t| ^ (n - 1))).tendsto 0).mono_left nhdsWithin_le_nhds)
    simp only [zero_add, le_refl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_inv]
    split_ifs with ht0
    · simp [pow_nonneg (abs_nonneg t) (n - 1)]
    · have ht_pos : 0 < t := not_le.mp ht0
      rw [abs_of_pos ht_pos, abs_of_pos (pow_pos ht_pos n), inv_mul_eq_div, div_le_iff₀ ht_pos,
        ← pow_succ, Nat.sub_add_cancel (by omega)]
  · simpa [not_le.mpr hu] using (hasDerivAt_pow n u).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hu) fun v (hv : 0 < v) ↦ by simp [not_le.mpr hv])

private lemma contDiff_two_posCube :
    ContDiff ℝ 2 (fun u : ℝ ↦ if u ≤ 0 then (0 : ℝ) else u ^ 3) := by
  let p₃ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else u ^ 3
  let p₂ : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else 3 * u ^ 2
  let p₁ : ℝ → ℝ := fun u ↦ 6 * max u 0
  have hd3 : ∀ u, HasDerivAt p₃ (p₂ u) u := fun u ↦ by
    simpa [p₃, p₂] using hasDerivAt_posPow (n := 3) (by norm_num) u
  have hd2 : ∀ u, HasDerivAt p₂ (p₁ u) u := fun u ↦
    ((hasDerivAt_posPow (n := 2) le_rfl u).const_mul 3).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp [p₂]; split_ifs <;> ring) |>.congr_deriv (by
        dsimp [p₁]; split_ifs with h
        · rw [max_eq_right h, mul_zero, mul_zero]
        · rw [max_eq_left (not_le.mp h).le]; norm_num; ring)
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun u ↦ (hd3 u).differentiableAt, by simp, ?_⟩
  rw [show deriv p₃ = p₂ from funext fun u ↦ (hd3 u).deriv]
  refine (contDiff_succ_iff_deriv (n := 0)).mpr ⟨fun u ↦ (hd2 u).differentiableAt, by simp, ?_⟩
  simpa [show deriv p₂ = p₁ from funext fun u ↦ (hd2 u).deriv] using
    (show Continuous p₁ by dsimp [p₁]; fun_prop)

private lemma zero_derivs_of_contDiff_Iic {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hz : ∀ u ≤ 0, g u = 0) : g 0 = 0 ∧ deriv g 0 = 0 ∧ deriv (deriv g) 0 = 0 := by
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  have hd2 := ((contDiff_succ_iff_deriv (n := 0)).mp hd1).2.2.continuous
  have hlt : ∀ u < 0, deriv g u = 0 ∧ deriv (deriv g) u = 0 := fun u hu ↦
    (eq_zero_deriv_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hu) fun v hv ↦
      hz v hv.le)).2
  have _ : (𝓝[<] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; simp)
  have lim0 : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ u < 0, φ u = 0) → φ 0 = 0 := fun hφ h0 ↦
    tendsto_nhds_unique (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_of_mem (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)
        fun u hu ↦ (h0 u hu).symm))
  exact ⟨hz 0 le_rfl, lim0 hd1.continuous fun u hu ↦ (hlt u hu).1,
    lim0 hd2 fun u hu ↦ (hlt u hu).2⟩

private lemma contDiff_bump_mul_sub_derivs {x : ℝ} (χ : ContDiffBump x) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    (fun z ↦ χ z * g (z - x)) ∈ atsCompactC2 ∧ (fun z ↦ χ z * g (z - x)) x = g 0 ∧
    deriv (fun z ↦ χ z * g (z - x)) x = deriv g 0 ∧
    deriv (deriv (fun z ↦ χ z * g (z - x))) x = deriv (deriv g) 0 := by
  have hev : (fun z ↦ χ z * g (z - x)) =ᶠ[𝓝 x] fun z ↦ g (z - x) :=
    eventually_of_mem (Metric.ball_mem_nhds x χ.rIn_pos) fun z hz ↦ by
      dsimp only
      rw [χ.one_of_mem_closedBall (Metric.mem_closedBall.mp (Metric.ball_subset_closedBall hz)),
        one_mul]
  have hdf := (hg.of_le one_le_two).differentiable one_ne_zero
  have hddf := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable one_ne_zero
  have hd1 : deriv (fun z ↦ g (z - x)) = fun z ↦ deriv g (z - x) := funext fun z ↦ by
    simpa [Function.comp_def, mul_one] using
      ((hdf (z - x)).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const x)).deriv
  have hd2 : deriv (fun z ↦ deriv g (z - x)) x = deriv (deriv g) 0 := by
    have h0 := HasDerivAt.comp x (h := fun z ↦ z - x) (hddf (x - x)).hasDerivAt
      ((hasDerivAt_id' x).sub_const x)
    simpa only [sub_self, mul_one, Function.comp_def] using h0.deriv
  refine ⟨⟨(χ.contDiff : ContDiff ℝ 2 (χ : ℝ → ℝ)).mul (hg.comp (contDiff_id.sub contDiff_const)),
      χ.hasCompactSupport.mul_right⟩,
    by dsimp only; rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),
      one_mul, sub_self],
    by rw [hev.deriv_eq, hd1]; dsimp only; rw [sub_self],
    (by rw [← hd1]; exact hev.deriv : deriv (fun z ↦ χ z * g (z - x)) =ᶠ[𝓝 x] _).deriv_eq.trans
      hd2⟩

private lemma sdeGenerator_le_cbiGenerator_of_nonneg {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hsol : IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R)
    {params : CBIParams} (hCBI : IsConservativeCBIFamily params ℱ P R) :
    ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → (∀ u, 0 ≤ f u) →
      ∀ ⦃x : ℝ⦄, 0 ≤ x → sdeGenerator Q ν F G f x ≤ cbiGenerator params f x := by
  intro f hf hf_nn x hx; have _ := hsol.markov.isProbabilityMeasure hx
  have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hf; obtain ⟨C₀, hC₀⟩ := hcb.2.1
  obtain ⟨Cs, _, hCs⟩ := sdeGenerator_bddBelow_of_nonneg Q hν hmom hF_cont hG_cont hf hf_nn
  obtain ⟨Mc, hMc_nn, hMc⟩ := cbiGenerator_bdd_on_Ici params hf
  let Cf : ℝ := max Cs Mc; let tn : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  let hint_f := integrable_comp_of_bounded hsol.markov hx hcb.continuous hC₀
  have hmp := hsol.martingaleProblem_compactC2 hx
  let gn : ℕ → Ω → ℝ := fun n ω ↦
    ((n : ℝ) + 1) * (∫ s in (0 : ℝ)..(tn n : ℝ), sdeGenerator Q ν F G f (R s.toNNReal ω)) + Cf
  have hgn_int : ∀ n : ℕ, Integrable (gn n) (P x) := fun n ↦
    ((hmp.integrable_intervalIntegral hf (hint_f (tn n)) (hint_f 0)).const_mul _).add
      (integrable_const Cf)
  have hgn_nn : ∀ n : ℕ, ∀ᵐ ω ∂(P x), 0 ≤ gn n ω := fun n ↦ by
    filter_upwards [hsol.markov.ae_nonneg hx, hmp.intervalIntegrable hf (tn n)] with ω hω hi
    have hbd := intervalIntegral.integral_mono_on (tn n).coe_nonneg
      (show IntervalIntegrable (fun _ ↦ -Cf) volume 0 (tn n : ℝ) from intervalIntegrable_const) hi
      fun s _ ↦ by linarith [hCs (hω s.toNNReal), le_max_left Cs Mc]
    have hmul : ((n : ℝ) + 1) * (tn n : ℝ) = 1 := by
      dsimp [tn]; push_cast; exact mul_one_div_cancel (by positivity)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbd
    have hmul' := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hcf : ((n : ℝ) + 1) * ((tn n : ℝ) * -Cf) = -Cf := by rw [← mul_assoc, hmul, one_mul]
    dsimp [gn]; linarith
  have hgn_lim : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ ENNReal.ofReal (gn n ω)) atTop
      (𝓝 (ENNReal.ofReal (sdeGenerator Q ν F G f x + Cf))) := by
    filter_upwards [hsol.markov.ae_nonneg hx, hsol.markov.ae_init hx,
      hmp.intervalIntegrable hf 1] with ω hω_nn hω_init hω_int
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_timeAverage_nhdsGT_zero
      (((continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom hF_cont hG_cont
        hf).continuousOn x hx).tendsto.comp
        (tendsto_process_nhdsGT_init hsol.markov hω_nn hω_init)) hω_int).add_const Cf)
  have hfatou : ENNReal.ofReal (sdeGenerator Q ν F G f x + Cf) ≤
      liminf (fun n ↦ ENNReal.ofReal (∫ ω, gn n ω ∂(P x))) atTop := calc
    ENNReal.ofReal (sdeGenerator Q ν F G f x + Cf)
        = ∫⁻ _ : Ω, ENNReal.ofReal (sdeGenerator Q ν F G f x + Cf) ∂(P x) := by simp
    _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (gn n ω)) atTop ∂(P x) :=
        lintegral_congr_ae (hgn_lim.mono fun ω hω ↦ hω.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (gn n ω) ∂(P x)) atTop :=
        MeasureTheory.lintegral_liminf_le' fun n ↦
          (hgn_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ = liminf (fun n ↦ ENNReal.ofReal (∫ ω, gn n ω ∂(P x))) atTop := by
        congr 1; ext n
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hgn_int n) (hgn_nn n)).symm
  have hrhs : Tendsto (fun n : ℕ ↦ ∫ ω, gn n ω ∂(P x)) atTop
      (𝓝 (cbiGenerator params f x + Cf)) := by
    refine ((tendsto_martingale_timeAverage hCBI.markov (cbiGenerator params) (Or.inr hf)
      (continuous_cbiGenerator_of_mem_atsCompactC2 params hf).continuousOn ⟨Mc, hMc_nn, hMc⟩ hx
      (hCBI.martingaleProblem hx) hint_f).add_const Cf).congr fun n ↦ ?_
    dsimp [gn]; rw [integral_add ((hmp.integrable_intervalIntegral hf (hint_f (tn n))
        (hint_f 0)).const_mul _) (integrable_const Cf), integral_const_mul,
      ← hmp.integral_comp_sub_eq hf (hint_f (tn n)) (hint_f 0),
      integral_const, probReal_univ, one_smul]
  have hlim_eq := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs).liminf_eq
  dsimp [Function.comp_def] at hlim_eq; rw [hlim_eq] at hfatou
  linarith [(ENNReal.ofReal_le_ofReal_iff (by
    linarith [(abs_le.mp (hMc hx)).1, le_max_right Cs Mc])).mp hfatou]

theorem no_neg_jumps_of_sdeGenerator_le_cbiGenerator {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure ν) (params : CBIParams)
    (hle : ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → (∀ u, 0 ≤ f u) →
      ∀ ⦃x : ℝ⦄, 0 ≤ x → sdeGenerator Q ν F G f x ≤ cbiGenerator params f x) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0 := by
  intro x hx; by_contra hpos
  have hpos' : ν {y : EuclideanSpace ℝ (Fin d) | x + ⟪G x, y⟫ < x} ≠ 0 := by
    rw [show {y : EuclideanSpace ℝ (Fin d) | x + ⟪G x, y⟫ < x} =
      {y : EuclideanSpace ℝ (Fin d) | ⟪G x, y⟫ < 0} by ext y; simp,
      ← projectedJumpMeasure_Iio_zero_eq]; exact hpos
  obtain ⟨n, φ, hφ_deriv, hφ_pos⟩ := exists_bump_of_measure_lt_pos hν le_rfl (G x) hpos'
  have h0 := hφ_deriv x le_rfl
  have hsde_val := sdeGenerator_eq_integral_of_deriv_zero Q ν F G hx h0.1 h0.2.1 h0.2.2
  have hcbi_val := cbiGenerator_eq_zero_of_ge params h0.1 h0.2.1 h0.2.2 fun y hy ↦
    (hφ_deriv (x + y) (by linarith)).1
  linarith [hle ⟨(φ.contDiff : ContDiff ℝ 2 (φ : ℝ → ℝ)), φ.hasCompactSupport⟩
    (fun _ ↦ φ.nonneg) hx]

private lemma sdeGenerator_eq_cbiGenerator_of_no_neg_jumps {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hsol : IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R)
    {params : CBIParams} (hCBI : IsConservativeCBIFamily params ℱ P R) :
    ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → ∀ ⦃x : ℝ⦄, 0 ≤ x →
      sdeGenerator Q ν F G f x = cbiGenerator params f x := by
  intro f hf x hx; have _ := hsol.markov.isProbabilityMeasure hx
  have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hf; obtain ⟨C₀, hC₀⟩ := hcb.2.1
  let hint_f := integrable_comp_of_bounded hsol.markov hx hcb.continuous hC₀
  exact tendsto_nhds_unique
    (tendsto_martingale_timeAverage hsol.markov (sdeGenerator Q ν F G) hf
      (continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom hF_cont hG_cont hf).continuousOn
      (sdeGenerator_bdd_on_Ici_of_no_neg_jumps Q hν hmom hF_cont hG_cont hno hf) hx
      (hsol.martingaleProblem_compactC2 hx) hint_f)
    (tendsto_martingale_timeAverage hCBI.markov (cbiGenerator params) (Or.inr hf)
      (continuous_cbiGenerator_of_mem_atsCompactC2 params hf).continuousOn
      (cbiGenerator_bdd_on_Ici params hf) hx (hCBI.martingaleProblem hx) hint_f)

theorem hasCBILevySDECoefficients_of_sdeGenerator_eq_cbiGenerator {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (params : CBIParams) (heq : ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → ∀ ⦃x : ℝ⦄, 0 ≤ x →
      sdeGenerator Q ν F G f x = cbiGenerator params f x) :
    HasCBILevySDECoefficients Q ν F G ∧
      params.immMeasure = (projectedJumpMeasure ν (G 0)).restrict (Ioi 0) ∧
      IsPosMartingaleJumpMeasure params.branchMeasure ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → params.diffCoeff * x =
        (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
        params.immMeasure + ENNReal.ofReal x • params.branchMeasure) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x →
        (params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) * x +
          (params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) = F x) := by
  have hbr_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
      params.immMeasure + ENNReal.ofReal x • params.branchMeasure := by
    intro x hx; let w : ℝ → ℝ := fun v ↦ v ^ 3 * Real.exp (-v)
    have hw_pos : ∀ v > (0 : ℝ), 0 < w v := fun v hv ↦ mul_pos (pow_pos hv 3) (Real.exp_pos _)
    have hw_le : ∀ v > (0 : ℝ), w v ≤ 6 * min 1 (v ^ 2) := fun v hv ↦ by
      rcases le_or_gt v 1 with hv1 | hv1
      · rw [min_eq_right (by nlinarith)]
        have h1 := mul_le_mul (by nlinarith : v ^ 3 ≤ v ^ 2)
          (Real.exp_le_one_iff.mpr (by linarith : -v ≤ 0)) (Real.exp_nonneg (-v)) (sq_nonneg v)
        dsimp [w]; nlinarith [sq_nonneg v]
      · rw [min_eq_left (by nlinarith : 1 ≤ v ^ 2), mul_one]
        have h3 := Real.pow_div_factorial_le_exp v hv.le 3; norm_num [Nat.factorial] at h3
        exact (mul_le_mul_of_nonneg_right (show v ^ 3 ≤ 6 * Real.exp v by linarith)
          (Real.exp_nonneg _)).trans_eq (by
            rw [mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos v).ne', mul_one])
    let ρ₁ := (projectedJumpMeasure ν (G x)).restrict (Ioi 0)
    let ρ₂ := params.immMeasure + ENNReal.ofReal x • params.branchMeasure
    have mk_fin : ∀ {ρ : Measure ℝ}, IntegrableOn (fun v : ℝ ↦ min 1 (v ^ 2)) (Ioi 0) ρ →
        IntegrableOn w (Ioi 0) ρ := fun hmin ↦ (hmin.const_mul 6).mono' (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
        rw [Real.norm_of_nonneg (hw_pos v hv).le]; exact hw_le v hv)
    have hfin₁ : IntegrableOn w (Ioi 0) ρ₁ := mk_fin <| by
      rw [IntegrableOn, restrict_Ioi_idem]
      exact (isLevyMeasure_projectedJumpMeasure hν (G x)).integrable_min_one_norm_sq.integrableOn
        |>.congr_fun (fun v _ ↦ by simp [Real.norm_eq_abs, sq_abs]) measurableSet_Ioi
    have hfin₂ : IntegrableOn w (Ioi 0) ρ₂ := mk_fin <| by
      have hm : IntegrableOn (fun v : ℝ ↦ min 1 (v ^ 2)) (Ioi 0) params.immMeasure :=
        ⟨by fun_prop, (setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ Real.eNorm_eq_ofReal
          (le_min zero_le_one (sq_nonneg v))).trans_lt
          (isSpectrallyPositiveLevyMeasure_iff_Ioi.mp params.isSubordinator_imm.1).2⟩
      rw [IntegrableOn, Measure.restrict_add, Measure.restrict_smul]
      exact Integrable.add_measure hm
        (params.integrableOn_branch_min.smul_measure ENNReal.ofReal_ne_top)
    refine measure_eq_of_Iic_zero_of_weighted_laplace_eq
      (by rw [Measure.restrict_apply measurableSet_Iic,
        show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext _; simp, measure_empty])
      (by simp [params.immMeasure_Iic, params.branchMeasure_Iic])
      (by fun_prop) hw_pos hfin₁ hfin₂ fun n ↦ ?_
    let g : ℝ → ℝ := fun u ↦ (if u ≤ 0 then (0 : ℝ) else u ^ 3) * Real.exp (-((n : ℝ) + 1) * u)
    have hg_c2 : ContDiff ℝ 2 g := contDiff_two_posCube.mul (by fun_prop)
    obtain ⟨hg0, hgd1_0, hgd2_0⟩ := zero_derivs_of_contDiff_Iic hg_c2 fun u hu ↦ by simp [g, hu]
    let χ (k : ℕ) : ContDiffBump x := ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
    let fk (k : ℕ) (z : ℝ) : ℝ := χ k z * g (z - x)
    have hfk_eq : ∀ k : ℕ, ∫ v in Ioi 0, fk k (x + v) ∂ρ₁ = ∫ v in Ioi 0, fk k (x + v) ∂ρ₂ :=
      fun k ↦ by
        obtain ⟨hfk_mem, hfx, hfdx, hfd2x⟩ := contDiff_bump_mul_sub_derivs (χ k) hg_c2
        rw [hg0] at hfx; rw [hgd1_0] at hfdx; rw [hgd2_0] at hfd2x
        change fk k x = 0 at hfx; change deriv (fk k) x = 0 at hfdx
        change deriv (deriv (fk k)) x = 0 at hfd2x
        have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hfk_mem
        have hint_ψ : Integrable (fun y ↦ fk k (x + ⟪G x, y⟫)) ν :=
          (integrable_sdeGenerator_kernel hν hmom hcb x (G x)).congr (ae_of_all _ fun y ↦ by
            change fk k (x + ⟪G x, y⟫) - fk k x - deriv (fk k) x * ⟪G x, y⟫ = _
            rw [hfx, hfdx, sub_zero, zero_mul, sub_zero])
        have hlhs : sdeGenerator Q ν F G (fk k) x = ∫ v in Ioi 0, fk k (x + v) ∂ρ₁ := by
          rw [sdeGenerator_eq_integral_of_deriv_zero Q ν F G hx hfx hfdx hfd2x,
            integral_comp_inner_eq_projectedJumpMeasure (φ := fun v ↦ fk k (x + v))
              (hcb.continuous.comp (continuous_const.add continuous_id)).measurable
              (by dsimp [fk]; rw [add_zero]; exact hfx) hint_ψ,
            show ρ₁ = (projectedJumpMeasure ν (G x)).restrict (Ioi 0) from rfl,
            restrict_Ioi_idem, restrict_Ioi_projectedJumpMeasure_eq_self (hno hx)]
        have hrhs : cbiGenerator params (fk k) x = ∫ v in Ioi 0, fk k (x + v) ∂ρ₂ := by
          have hm := (params.integrableOn_imm_diff_of_c2b hcb x).congr_fun (fun v _ ↦ by
            change fk k (x + v) - fk k x = _; rw [hfx, sub_zero]) measurableSet_Ioi
          have hμ := (params.integrableOn_branch_diff_of_c2b hcb x).congr_fun (fun v _ ↦ by
            change fk k (x + v) - fk k x - deriv (fk k) x * min 1 v = _
            rw [hfx, hfdx, sub_zero, zero_mul, sub_zero]) measurableSet_Ioi
          have hm_eq : ∫ v in Ioi 0, (fk k (x + v) - fk k x) ∂params.immMeasure =
              ∫ v in Ioi 0, fk k (x + v) ∂params.immMeasure :=
            setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [hfx, sub_zero]
          have hμ_eq : ∫ v in Ioi 0, (fk k (x + v) - fk k x - deriv (fk k) x * min 1 v)
              ∂params.branchMeasure = ∫ v in Ioi 0, fk k (x + v) ∂params.branchMeasure :=
            setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
              rw [hfx, hfdx, sub_zero, zero_mul, sub_zero]
          rw [cbiGenerator_def, hm_eq, hμ_eq, hfdx, hfd2x, mul_zero, mul_zero, zero_add, zero_add,
            show ρ₂ = params.immMeasure + ENNReal.ofReal x • params.branchMeasure from rfl,
            Measure.restrict_add, Measure.restrict_smul, integral_add_measure hm
              (hμ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
            ENNReal.toReal_ofReal hx, smul_eq_mul]
        rw [← hlhs, ← hrhs, heq hfk_mem hx]
    have hdct : ∀ {ρ : Measure ℝ}, IntegrableOn w (Ioi 0) ρ →
        Tendsto (fun k : ℕ ↦ ∫ v in Ioi 0, fk k (x + v) ∂ρ) atTop
          (𝓝 (∫ v in Ioi 0, Real.exp (-(n : ℝ) * v) * w v ∂ρ)) := fun {ρ} hw_int ↦ by
      refine tendsto_integral_of_dominated_convergence w (fun k ↦ ((χ k).continuous.mul
        ((hg_c2.of_le one_le_two).continuous.comp (continuous_id.sub continuous_const))).comp
        (continuous_const.add continuous_id) |>.aestronglyMeasurable) hw_int (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        have hg_nn : 0 ≤ g v := by dsimp [g]; simp only [not_le.mpr hv, ↓reduceIte]; positivity
        dsimp only [fk]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (χ k).nonneg,
          add_sub_cancel_left, abs_of_nonneg hg_nn]
        refine (mul_le_of_le_one_left hg_nn (χ k).le_one).trans ?_
        dsimp [g, w]; simp only [not_le.mpr hv, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [n.cast_nonneg (α := ℝ)])) (pow_nonneg hv.le 3)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        rw [show Real.exp (-(n : ℝ) * v) * w v = g v from by
          dsimp [w, g]; simp only [not_le.mpr hv, ↓reduceIte]
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring]
        refine tendsto_const_nhds.congr' ?_; obtain ⟨k₀, hk₀⟩ := exists_nat_ge v
        filter_upwards [eventually_ge_atTop k₀] with k hk; dsimp [fk]
        rw [(χ k).one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hv]
          exact hk₀.trans (le_trans (by exact_mod_cast hk : (k₀ : ℝ) ≤ (k : ℝ))
            (by dsimp [χ]; linarith))),
          one_mul, add_sub_cancel_left]
    exact tendsto_nhds_unique ((hdct hfin₁).congr hfk_eq) (hdct hfin₂)
  have himm_eq : params.immMeasure = (projectedJumpMeasure ν (G 0)).restrict (Ioi 0) := by
    simpa using (hbr_eq le_rfl).symm
  have hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union ?_ (integrableOn_Ioi_one_projectedJumpMeasure hν hmom (G 0))
    have h_imm : IntegrableOn (fun v : ℝ ↦ min 1 v) (Ioi 0)
        ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) := himm_eq ▸ params.integrableOn_imm_min
    rw [IntegrableOn, restrict_Ioi_idem] at h_imm
    exact (IntegrableOn.mono_set h_imm Ioc_subset_Ioi_self).congr_fun
      (fun v hv ↦ min_eq_right hv.2) measurableSet_Ioc
  have hμ_pm : IsPosMartingaleJumpMeasure params.branchMeasure := by
    refine isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mpr
      ⟨params.isSpectrallyPositive_branch, ?_⟩
    have h1' : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1)
        ((projectedJumpMeasure ν (G 1)).restrict (Ioi 0)) := by
      have h1 := integrableOn_Ioi_one_projectedJumpMeasure hν hmom (G 1)
      rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    rw [show (projectedJumpMeasure ν (G 1)).restrict (Ioi 0) =
        params.immMeasure + params.branchMeasure from by simpa using hbr_eq zero_le_one,
      IntegrableOn, Measure.restrict_add] at h1'
    exact (integrable_add_measure.mp h1').2
  have hmom_μ :=
    (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp hμ_pm).2
  have hpoly : ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → ∀ ⦃x : ℝ⦄, 0 ≤ x →
      (F x - ((params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) * x +
        (params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))))) * deriv f x +
      ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ -
        params.diffCoeff * x) * deriv (deriv f) x = 0 := fun f hf x hx ↦ by
    have hcb := isContDiffTwoBounded_of_mem_atsCompactC2 hf
    have hsub := sdeGenerator_sub_cbiGenerator_of_add (Q := Q) (F := F) hno hbnd params himm_eq
      hmom_μ hbr_eq hcb.continuous hx (integrable_sdeGenerator_kernel hν hmom hcb x (G x))
      (params.integrableOn_imm_diff_of_c2b hcb x) (params.integrableOn_branch_diff_of_c2b hcb x)
    rw [heq hf hx, sub_self] at hsub; exact hsub.symm
  have hc_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → params.diffCoeff * x =
      (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ := fun x hx ↦ by
    have hsq : ContDiff ℝ 2 (fun u : ℝ ↦ u ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
    obtain ⟨hf2, _, hf2_d1, hf2_d2⟩ := contDiff_bump_mul_sub_derivs
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump x) hsq
    have hd1 : deriv (fun u : ℝ ↦ u ^ 2 / 2) = fun u ↦ u := funext fun u ↦ by
      simp [((hasDerivAt_pow 2 u).div_const 2).deriv]
    have hp := hpoly hf2 hx
    rw [hf2_d1, hf2_d2, hd1, deriv_id'', mul_zero, zero_add, mul_one] at hp; linarith
  have hdrift_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      (params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure) * x +
        (params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) = F x := fun x hx ↦ by
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ u) := contDiff_id
    obtain ⟨hf1, _, hf1_d1, hf1_d2⟩ := contDiff_bump_mul_sub_derivs
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump x) hlin
    have hd1 : deriv (fun u : ℝ ↦ u) = fun _ ↦ 1 := funext fun _ ↦ by simp
    have hp := hpoly hf1 hx
    rw [hf1_d1, hf1_d2, hd1, deriv_const, mul_one, mul_zero, add_zero] at hp; linarith
  exact ⟨⟨⟨hQ, hν, hmom, hG_cont, hno, hbnd, params.diffCoeff, params.branchMeasure,
    params.diffCoeff_nonneg, hμ_pm, fun x hx ↦ (hc_eq hx).symm,
    fun x hx ↦ (hbr_eq hx).trans (by rw [himm_eq])⟩, hF_cont,
    ⟨params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure,
      params.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0)),
      fun x hx ↦ (hdrift_eq hx).symm, by linarith [params.immDrift_nonneg]⟩⟩,
    himm_eq, hμ_pm, hc_eq, hbr_eq, hdrift_eq⟩

private lemma isMartingaleProblemSolution_congr_op_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R) {L₁ L₂ : (ℝ → ℝ) → ℝ → ℝ} {𝒟₁ 𝒟₂ : Set (ℝ → ℝ)}
    (h𝒟 : 𝒟₂ ⊆ 𝒟₁) (hL_eq : ∀ f ∈ 𝒟₂, ∀ x ≥ 0, L₁ f x = L₂ f x)
    (hL₂_sm : ∀ f ∈ 𝒟₂, StronglyMeasurable (L₂ f)) (hf_cont : ∀ f ∈ 𝒟₂, Continuous f)
    {x : ℝ} (hx : 0 ≤ x) (hmp : IsMartingaleProblemSolution L₁ 𝒟₁ ℱ R (P x)) :
    IsMartingaleProblemSolution L₂ 𝒟₂ ℱ R (P x) := by
  intro f hf
  have hprog_L₂ : MeasureTheory.IsStronglyProgressive ℱ (fun t ω ↦ L₂ f (R t ω)) := fun T ↦
    (hL₂_sm f hf).comp_measurable ((hM.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hM.isCadlag ω).isRightContinuous) T).measurable
  have hadp_dyn : StronglyAdapted ℱ (dynkinProcess L₂ R f) := fun t ↦
    ((((hf_cont f hf).comp_stronglyMeasurable (hM.stronglyAdapted t)).sub
      (((hf_cont f hf).comp_stronglyMeasurable (hM.stronglyAdapted 0)).mono
        (ℱ.mono bot_le))).sub (hprog_L₂.stronglyAdapted_timeIntegral t))
  refine ⟨fun t ↦ ?_, (hmp.martingale_dynkinProcess (h𝒟 hf)).congr hadp_dyn fun t ↦ ?_⟩
  · filter_upwards [hM.ae_nonneg hx, hmp.intervalIntegrable (h𝒟 hf) t] with ω hω hi
    exact hi.congr fun s _ ↦ hL_eq f hf (R s.toNNReal ω) (hω s.toNNReal)
  · filter_upwards [hM.ae_nonneg hx] with ω hω; simp only [dynkinProcess_apply]
    rw [intervalIntegral.integral_congr fun s _ ↦ hL_eq f hf (R s.toNNReal ω) (hω s.toNNReal)]

/-- Canonical conservative CBI identification for any affine-bond-generating weak solution of
`HasCBILevySDECoefficients`: the unique `CBIParams` attached to the solution is
`hcoeff.toCBIParams`. -/
theorem isConservativeCBIFamily_toCBIParams_of_martingale_bonds {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hcoeff : HasCBILevySDECoefficients Q ν F G)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω}
    {R : ℝ≥0 → Ω → ℝ} {A B : ℝ → ℝ}
    (hsol : IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R)
    (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    IsConservativeCBIFamily hcoeff.toCBIParams ℱ P R := by
  obtain ⟨params, hCBI, -⟩ := (filipovic_affine_bond_market_iff_cbi
    hsol.markov hsol.stochCont hsol.feller).mp ⟨A, B, hA_c1, hB_c1, hA0, hB0, hmart⟩
  have hgp := hcoeff.generatingPair
  obtain ⟨_, himm, hμ, hdiff, hbr, hdrift⟩ :=
    hasCBILevySDECoefficients_of_sdeGenerator_eq_cbiGenerator hgp.posSemidef_Q
      hgp.isLevyMeasure_ν hgp.integrableOn_largeJumps hcoeff.continuousOn_F hgp.continuousOn_G
      hgp.no_neg_jumps params (sdeGenerator_eq_cbiGenerator_of_no_neg_jumps hgp.isLevyMeasure_ν
        hgp.integrableOn_largeJumps hcoeff.continuousOn_F hgp.continuousOn_G hgp.no_neg_jumps
        hsol hCBI)
  rwa [hcoeff.toCBIParams_eq_of_cbiGenerator_eq params fun f hf x hx ↦
    cbiGenerator_eq_sdeGenerator_of_witness hgp.isLevyMeasure_ν hgp.integrableOn_largeJumps
      hgp.no_neg_jumps hgp.integrableOn_boundary_jumps params himm hμ hdiff hbr hdrift hf hx]

/-- **Proposition 2.1(A):**
Under `Q.PosSemidef`, Lévy measure `ν` with finite large-jump first moment, and `ContinuousOn`
coefficients `F, G` on `[0, ∞)`, the SDE generates an affine short-rate model if and only if
`HasCBILevySDECoefficients Q ν F G` holds (including the sharp boundary drift condition
$b \ge \int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v)$). -/
theorem generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u} {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0)) :
    GeneratesAffineShortRateSDE.{u} Q ν F G ↔ HasCBILevySDECoefficients Q ν F G := by
  rw [generatesAffineShortRateSDE_def]; constructor
  · rintro ⟨Ω, mΩ, ℱ, P, R, A, B, hsol, hA, hB, hA0, hB0, hmart⟩
    obtain ⟨params, hCBI, -⟩ := (filipovic_affine_bond_market_iff_cbi
      hsol.markov hsol.stochCont hsol.feller).mp ⟨A, B, hA, hB, hA0, hB0, hmart⟩
    have hno := no_neg_jumps_of_sdeGenerator_le_cbiGenerator hν params
      (sdeGenerator_le_cbiGenerator_of_nonneg hν hmom hF_cont hG_cont hsol hCBI)
    exact (hasCBILevySDECoefficients_of_sdeGenerator_eq_cbiGenerator hQ hν hmom hF_cont hG_cont hno
      params (sdeGenerator_eq_cbiGenerator_of_no_neg_jumps hν hmom hF_cont hG_cont hno hsol
        hCBI)).1
  · intro hcoeff
    obtain ⟨Ω, mΩ, ℱ, P, R, A, B, hCBI, hstoch, hfeller, hA, hB, hA0, hB0, hmart⟩ :=
      exists_martingale_discountedBondProcess_of_cbiParams.{u} hcoeff.isConservative_toCBIParams
    exact ⟨Ω, mΩ, ℱ, P, R, A, B, ⟨hCBI.markov, hstoch, hfeller, fun x hx ↦
      isMartingaleProblemSolution_congr_op_nonneg hCBI.markov (fun _ hf ↦ Or.inr hf)
        (fun f hf z hz ↦ hcoeff.cbiGenerator_toCBIParams_eq_sdeGenerator (Or.inr hf) hz)
        (fun f hf ↦ (continuous_sdeGenerator_of_mem_atsCompactC2 Q hν hmom hF_cont hG_cont
          hf).stronglyMeasurable)
        (fun f hf ↦ (isContDiffTwoBounded_of_mem_atsCompactC2 hf).continuous)
        hx (hCBI.martingaleProblem hx)⟩, hA, hB, hA0, hB0, hmart⟩

/-- **Proposition 2.1(B):**
The SDE generates an affine short-rate model if and only if there exist `(a, b, c, μ)` with
`0 ≤ c`, `IsPosMartingaleJumpMeasure μ`, `IntegrableOn id (Ioi 0) (projectedJumpMeasure ν (G 0))`,
`∫_{(0, ∞)} v ν_{G(0)}(dv) ≤ b`, and a stochastically continuous Feller nonnegative càdlàg Markov
family solving the martingale problem on `atsTestDomain` for formula (2.19) agreeing with
`sdeGenerator Q ν F G` on `atsTestDomain × [0, ∞)`. -/
theorem generatesAffineShortRateSDE_iff_generator.{u} {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0)) :
    GeneratesAffineShortRateSDE.{u} Q ν F G ↔
      ∃ (a b c : ℝ) (μ : Measure ℝ),
        0 ≤ c ∧ IsPosMartingaleJumpMeasure μ ∧
        IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)) ∧
        (∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) ≤ b ∧
        (∀ f ∈ atsTestDomain, ∀ x ≥ 0,
          affineSDEFormulaGenerator a b c
            ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) μ f x =
            sdeGenerator Q ν F G f x) ∧
        ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
            (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ),
          IsNonnegCadlagMarkovFamily ℱ P R ∧ IsStochasticallyContinuousNonnegMarkov P R ∧
          IsFellerNonnegMarkov P R ∧
          ∀ ⦃x : ℝ⦄, 0 ≤ x →
            IsMartingaleProblemSolution
              (affineSDEFormulaGenerator a b c
                ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) μ)
              atsTestDomain ℱ R (P x) := by
  constructor
  · intro hgen
    have hcoeff := (generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u}
      hQ hν hmom hF_cont hG_cont).mp hgen
    let p := hcoeff.toCBIParams
    have hbnd := hcoeff.generatingPair.integrableOn_boundary_jumps
    have hμ_pm := hcoeff.toCBIParams_isPosMartingaleJumpMeasure_branchMeasure
    have hmom_μ := (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp
      hμ_pm).2
    have hbnd_p : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) p.immMeasure := by
      rw [hcoeff.toCBIParams_immMeasure, IntegrableOn, restrict_Ioi_idem]; exact hbnd
    let a := p.linDrift + ∫ v in Ioi 1, (v - 1) ∂p.branchMeasure
    let b := p.immDrift + ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))
    have hb_eq : b = p.immDrift + ∫ v in Ioi 0, v ∂p.immMeasure := by
      rw [hcoeff.toCBIParams_immMeasure, restrict_Ioi_idem]
    obtain ⟨Ω, mΩ, ℱ, P, R, hCBI, hstoch, hfeller⟩ :=
      exists_conservativeCBIFamily_of_cbiParams.{u} hcoeff.isConservative_toCBIParams
    refine ⟨a, b, p.diffCoeff, p.branchMeasure, p.diffCoeff_nonneg, hμ_pm, hbnd,
      by linarith [p.immDrift_nonneg], fun f hf x hx ↦ ?_, Ω, mΩ, ℱ, P, R, hCBI.markov, hstoch,
      hfeller, fun x hx ↦ ?_⟩
    · rw [hb_eq, ← hcoeff.toCBIParams_immMeasure,
        affineSDEFormulaGenerator_eq_cbiGenerator p hbnd_p hmom_μ hf hx,
        hcoeff.cbiGenerator_toCBIParams_eq_sdeGenerator hf hx]
    · exact isMartingaleProblemSolution_congr_op_nonneg hCBI.markov (fun _ hf ↦ hf)
        (fun f hf z hz ↦ by
          rw [hb_eq, ← hcoeff.toCBIParams_immMeasure]
          exact (affineSDEFormulaGenerator_eq_cbiGenerator p hbnd_p hmom_μ hf hz).symm)
        (fun f hf ↦ by
          rw [← hcoeff.toCBIParams_immMeasure]
          exact stronglyMeasurable_affineSDEFormulaGenerator p a b hbnd_p hmom_μ hf)
        (fun f hf ↦ (contDiff_two_of_mem_atsTestDomain hf).of_le one_le_two |>.continuous)
        hx (hCBI.martingaleProblem hx)
  · rintro ⟨a, b, c, μ, hc, hμ, hbnd, hb, hgen_eq, _, _, _, _, _, _, _, _, _⟩
    have hm_sub : IsSubordinatorLevyMeasure ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) :=
      isSubordinatorLevyMeasure_iff_Ioi.mpr ⟨by
        rw [Measure.restrict_apply measurableSet_Iic,
          show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext _; simp, measure_empty],
        by rw [restrict_Ioi_idem]; exact (lintegral_mono_ae ((ae_restrict_mem
          measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ by
            rw [Real.eNorm_eq_ofReal hv.le]; exact ENNReal.ofReal_le_ofReal
              (min_le_right 1 v))).trans_lt hbnd.hasFiniteIntegral⟩
    have hμ_pm := isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp hμ
    let params : CBIParams :=
      { diffCoeff := c, diffCoeff_nonneg := hc, linDrift := a - ∫ v in Ioi 1, (v - 1) ∂μ
        immDrift := b - ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))
        immDrift_nonneg := sub_nonneg.mpr hb
        immMeasure := (projectedJumpMeasure ν (G 0)).restrict (Ioi 0), branchMeasure := μ
        isSubordinator_imm := hm_sub, isSpectrallyPositive_branch := hμ_pm.1 }
    have hbnd_p : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) params.immMeasure := by
      change IntegrableOn (fun v : ℝ ↦ v) (Ioi 0)
        ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0))
      rwa [IntegrableOn, restrict_Ioi_idem]
    have hgen_cbi : ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsCompactC2 → ∀ ⦃x : ℝ⦄, 0 ≤ x →
        sdeGenerator Q ν F G f x = cbiGenerator params f x := fun f hf x hx ↦ by
      rw [← hgen_eq f (Or.inr hf) x hx]
      have heq_f := affineSDEFormulaGenerator_eq_cbiGenerator params hbnd_p hμ_pm.2 (Or.inr hf) hx
      have ha_eq : params.linDrift + ∫ v in Ioi 1, (v - 1) ∂params.branchMeasure = a := by
        dsimp [params]; ring
      have hb_eq : params.immDrift + ∫ v in Ioi 0, v ∂params.immMeasure = b := by
        change (b - ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) +
          ∫ v in Ioi 0, v ∂((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) = b
        rw [restrict_Ioi_idem]; ring
      rwa [ha_eq, hb_eq] at heq_f
    exact (generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u}
      hQ hν hmom hF_cont hG_cont).mpr
      (hasCBILevySDECoefficients_of_sdeGenerator_eq_cbiGenerator hQ hν hmom hF_cont hG_cont
        (no_neg_jumps_of_sdeGenerator_le_cbiGenerator hν params fun f hf _ x hx ↦
          (hgen_cbi hf hx).le) params hgen_cbi).1

/-! ### 4. Remark 2.2: Laplace-Exponent Decomposition Equivalence -/

theorem isPosMartingaleJumpMeasure_restrict_Ioi {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) : IsPosMartingaleJumpMeasure (ρ.restrict (Ioi 0)) :=
  isPosMartingaleJumpMeasure_iff.mpr ⟨by
    rw [Measure.restrict_apply measurableSet_Iic,
      show Iic (0 : ℝ) ∩ Ioi 0 = ∅ by ext _; simp, measure_empty],
    by rw [restrict_Ioi_idem]; exact hρ.2⟩

theorem isPosMartingaleJumpMeasure_smul_ofReal {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) (x : ℝ) :
    IsPosMartingaleJumpMeasure (ENNReal.ofReal x • ρ) :=
  isPosMartingaleJumpMeasure_iff.mpr ⟨by simp [hρ.1], by
    rw [Measure.restrict_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ.2⟩

theorem jumpLaplaceExponent_restrict_Ioi (ρ : Measure ℝ) (b : ℝ) :
    jumpLaplaceExponent (ρ.restrict (Ioi 0)) b = jumpLaplaceExponent ρ b := by
  rw [jumpLaplaceExponent_def, jumpLaplaceExponent_def, restrict_Ioi_idem]

theorem jumpLaplaceExponent_smul_ofReal (ρ : Measure ℝ) {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    jumpLaplaceExponent (ENNReal.ofReal x • ρ) b = x * jumpLaplaceExponent ρ b := by
  rw [jumpLaplaceExponent_def, jumpLaplaceExponent_def, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- **Remark 2.2:**
Under `Q.PosSemidef`, Lévy measure `ν` with finite large-jump first moment, `ContinuousOn G`,
nonnegative projected jumps `(2.13)`, and finite-variation boundary jumps `(2.14)`, `(G, (Q, ν))`
is a generating pair if and only if there exist `c ≥ 0` and `IsPosMartingaleJumpMeasure μ` such
that `multivariateLevyLaplace Q ν (b • G x) = c * b ^ 2 * x + J_{ν_{G(0)}}(b) + x * J_μ(b)` for
all `b, x ≥ 0`. -/
theorem isGeneratingPair_iff_laplace_decomp {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hG_cont : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0))) :
    IsGeneratingPair Q ν G ↔
      ∃ (c : ℝ) (μ : Measure ℝ), 0 ≤ c ∧ IsPosMartingaleJumpMeasure μ ∧
        ∀ ⦃b : ℝ⦄, 0 ≤ b → ∀ ⦃x : ℝ⦄, 0 ≤ x →
          multivariateLevyLaplace Q ν (b • G x) =
            c * b ^ 2 * x +
              jumpLaplaceExponent ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) b +
              x * jumpLaplaceExponent μ b := by
  let m := (projectedJumpMeasure ν (G 0)).restrict (Ioi 0)
  have hm_pm := isPosMartingaleJumpMeasure_restrict_Ioi
    (isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom (hno le_rfl))
  constructor
  · rintro ⟨-, -, -, -, -, -, c, μ, hc, hμ, hdiff, hbr⟩
    refine ⟨c, μ, hc, hμ, fun b hb x hx ↦ ?_⟩
    rw [multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hν hmom (hno hx) hb,
      show (1 / 2 : ℝ) * b ^ 2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ =
        b ^ 2 * ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫) by
        ring, hdiff hx, ← jumpLaplaceExponent_restrict_Ioi (projectedJumpMeasure ν (G x)) b,
      hbr hx, jumpLaplaceExponent_add hm_pm (isPosMartingaleJumpMeasure_smul_ofReal hμ x) hb,
      jumpLaplaceExponent_smul_ofReal μ hx b]; ring
  · rintro ⟨c, μ, hc, hμ, hlap⟩
    have hdiff_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x →
        (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ = c * x := by
      intro x hx; let qx := ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫
      have hlhs := (tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale
        (isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom (hno hx))).const_add
        ((1 / 2 : ℝ) * qx)
      rw [add_zero] at hlhs
      have hrhs := ((tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale hm_pm).add
        ((tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale hμ).const_mul x)).const_add
        (c * x)
      simp only [mul_zero, add_zero] at hrhs
      refine tendsto_nhds_unique (hlhs.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦ ?_))
        hrhs
      have h0 := hlap hb.le hx
      rw [multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hν hmom (hno hx) hb.le] at h0
      have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos hb).ne'
      field_simp; linarith
    refine ⟨hQ, hν, hmom, hG_cont, hno, hbnd, c, μ, hc, hμ, hdiff_eq, fun x hx ↦ ?_⟩
    refine eq_of_jumpLaplaceExponent_eq (isPosMartingaleJumpMeasure_restrict_Ioi
        (isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom (hno hx)))
      (hm_pm.add (isPosMartingaleJumpMeasure_smul_ofReal hμ x)) fun b hb ↦ ?_
    have hL := multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hν hmom (hno hx) hb.le
    have hR := hlap hb.le hx; have hd := hdiff_eq hx
    rw [jumpLaplaceExponent_restrict_Ioi,
      jumpLaplaceExponent_add hm_pm (isPosMartingaleJumpMeasure_smul_ofReal hμ x) hb.le,
      jumpLaplaceExponent_smul_ofReal μ hx b]
    have hq : (1 / 2 : ℝ) * b ^ 2 *
        ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ = c * b ^ 2 * x := by
      linear_combination b ^ 2 * hd
    linarith

/-! ### 5. Section 2.2.2 (1D Models), Example 2.3, and Boundary-Drift Counterexample -/

theorem gen_of_coeff.{u} {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : HasCBILevySDECoefficients Q ν F G) : GeneratesAffineShortRateSDE.{u} Q ν F G :=
  (generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u} hc.generatingPair.posSemidef_Q
    hc.generatingPair.isLevyMeasure_ν hc.generatingPair.integrableOn_largeJumps
    hc.continuousOn_F hc.generatingPair.continuousOn_G).mpr hc

theorem measurable_single {d : ℕ} (i : Fin d) :
    Measurable (EuclideanSpace.single i : ℝ → EuclideanSpace ℝ (Fin d)) := by
  rw [show (EuclideanSpace.single i : ℝ → EuclideanSpace ℝ (Fin d)) =
    fun v ↦ v • EuclideanSpace.single i (1 : ℝ) from funext fun v ↦ by
      ext j; simp [PiLp.single_apply]]; fun_prop

theorem isLevyMeasure_map_single {d : ℕ} (i : Fin d) {μ : Measure ℝ}
    (hμ : IsLevyMeasure μ) : IsLevyMeasure (μ.map (EuclideanSpace.single i)) :=
  isLevyMeasure_iff.mpr ⟨by
    rw [Measure.map_apply (measurable_single i) (MeasurableSet.singleton 0),
      show (EuclideanSpace.single i : ℝ → EuclideanSpace ℝ (Fin d)) ⁻¹' {0} = {0} by
        ext v; simp [PiLp.single_eq_zero_iff]]
    exact hμ.measure_singleton_zero, by
    rw [lintegral_map (by fun_prop) (measurable_single i)]
    refine (lintegral_congr fun v ↦ ?_).trans_lt hμ.integrable_min_one_norm_sq.hasFiniteIntegral
    dsimp only; rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, min_comm,
      Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg v))]⟩

theorem integrableOn_largeJumps_map_single {d : ℕ} (i : Fin d) {μ : Measure ℝ}
    (hμ : IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} μ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖}
      (μ.map (EuclideanSpace.single i)) := by
  have hm : MeasurableSet {v : ℝ | 1 < ‖v‖} := measurableSet_lt measurable_const measurable_norm
  have hm' : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  rwa [← integrable_indicator_iff hm', integrable_map_measure
      (measurable_norm.indicator hm').aestronglyMeasurable (measurable_single i).aemeasurable,
    show ({y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖}.indicator norm) ∘
      (EuclideanSpace.single i : ℝ → EuclideanSpace ℝ (Fin d)) =
      {v : ℝ | 1 < ‖v‖}.indicator norm from by ext v; simp [Set.indicator, PiLp.norm_single],
    integrable_indicator_iff hm]

theorem projectedJumpMeasure_map_single_eq {d : ℕ} (i : Fin d) (μ : Measure ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure (μ.map (EuclideanSpace.single i)) g =
      (μ.map (fun v : ℝ ↦ g i * v)).restrict ({0}ᶜ) := by
  rw [projectedJumpMeasure_def, Measure.map_map (by fun_prop) (measurable_single i)]
  congr 1; congr 1; ext v; simp [EuclideanSpace.inner_single_right, mul_comm]

theorem projectedJumpMeasure_add {d : ℕ} (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure (ν₁ + ν₂) g = projectedJumpMeasure ν₁ g + projectedJumpMeasure ν₂ g := by
  rw [projectedJumpMeasure_def, projectedJumpMeasure_def, projectedJumpMeasure_def,
    Measure.map_add _ _ (by fun_prop), Measure.restrict_add]

theorem integrableOn_largeJumps_of_Iic_zero {μ : Measure ℝ} (h0 : μ (Iic 0) = 0)
    (hmom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) μ) :
    IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} μ :=
  ((by simp [IntegrableOn, Measure.restrict_eq_zero.mpr h0] :
      IntegrableOn (fun v : ℝ ↦ ‖v‖) (Iic 0) μ).union (hmom.congr_fun (fun v (hv : 1 < v) ↦ by
        rw [Real.norm_of_nonneg (zero_le_one.trans hv.le)]) measurableSet_Ioi)).mono_set
    fun v (hv : 1 < ‖v‖) ↦ (le_or_gt v 0).elim Or.inl fun h ↦
      Or.inr (by rwa [Real.norm_eq_abs, abs_of_pos h] at hv)

theorem integrableOn_largeJumps_alphaStable {α σ : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hσ : 0 < σ) : IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} (alphaStableLevyMeasure α σ) :=
  have hpm := (isNontrivialPosJumpMeasure_alphaStableLevyMeasure hα1 hα2
    hσ).isPosMartingaleJumpMeasure
  integrableOn_largeJumps_of_Iic_zero hpm.1
    (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp hpm).2

theorem map_mul_left_alphaStable {α σ c : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hσ : 0 < σ) (hc : 0 < c) :
    (alphaStableLevyMeasure α σ).map (fun v ↦ c * v) = alphaStableLevyMeasure α (c ^ α * σ) := by
  ext s hs
  have hcs := measurable_const_mul c hs
  have hm_d := (measurable_alphaStableLevyDensity α (c ^ α * σ)).ennreal_ofReal.indicator hs
  rw [Measure.map_apply (measurable_const_mul c) hs, alphaStableLevyMeasure_def,
    alphaStableLevyMeasure_def, withDensity_apply _ hs, withDensity_apply _ hcs,
    ← lintegral_indicator hs, ← lintegral_indicator hcs]
  conv_rhs => rw [← Real.smul_map_volume_mul_left hc.ne', abs_of_pos hc, lintegral_smul_measure,
    lintegral_map hm_d (measurable_const_mul c), smul_eq_mul,
    ← lintegral_const_mul (ENNReal.ofReal c) (f := fun v ↦
      (s.indicator fun x ↦ ENNReal.ofReal (alphaStableLevyDensity α (c ^ α * σ) x)) (c * v))
      (hm_d.comp (measurable_const_mul c))]
  refine lintegral_congr fun v ↦ ?_; by_cases hv : c * v ∈ s
  · rw [indicator_of_mem hv, indicator_of_mem (show v ∈ (fun v ↦ c * v) ⁻¹' s from hv),
      ← ENNReal.ofReal_mul hc.le]; congr 1
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [alphaStableLevyDensity_of_nonpos hv0,
        alphaStableLevyDensity_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hv0), mul_zero]
    · rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hv0, alphaStableLevyDensity_of_pos hα0 hα2
          (mul_pos (Real.rpow_pos_of_pos hc α) hσ) (mul_pos hc hv0),
        Real.mul_rpow hc.le hv0.le, Real.rpow_add_one hc.ne']
      field_simp [hc.ne', (Real.rpow_pos_of_pos hc α).ne', (Real.rpow_pos_of_pos hv0 _).ne']
  · simp [hv]

theorem alphaStable_smul_eq {α σ₁ σ₂ : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ENNReal.ofReal σ₁ • alphaStableLevyMeasure α σ₂ = alphaStableLevyMeasure α (σ₁ * σ₂) := by
  rw [alphaStableLevyMeasure_def, alphaStableLevyMeasure_def,
    ← withDensity_smul _ (measurable_alphaStableLevyDensity α σ₂).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hσ₁.le]
  rcases le_or_gt v 0 with hv0 | hv0
  · simp [alphaStableLevyDensity_of_nonpos hv0]
  · rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ₂ hv0,
      alphaStableLevyDensity_of_pos hα0 hα2 (mul_pos hσ₁ hσ₂) hv0]; congr 1; ring

theorem map_alphaStable_rpow_compl_zero {α c x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hc : 0 < c) (hx : 0 ≤ x) :
    ((alphaStableLevyMeasure α 1).map (fun v : ℝ ↦ (c * x ^ α⁻¹) * v)).restrict ({0}ᶜ) =
      ENNReal.ofReal x • alphaStableLevyMeasure α (c ^ α) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · ext s hs; simp [Real.zero_rpow (inv_pos.mpr hα0).ne', Measure.restrict_apply hs]
  · have h0 : alphaStableLevyMeasure α (x * c ^ α) {0} = 0 := by
      rw [alphaStableLevyMeasure_def, withDensity_apply _ (MeasurableSet.singleton 0)]; simp
    rw [map_mul_left_alphaStable hα0 hα2 zero_lt_one (mul_pos hc (Real.rpow_pos_of_pos hx_pos _)),
      mul_one, show (c * x ^ α⁻¹) ^ α = x * c ^ α by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
          inv_mul_cancel₀ hα0.ne', Real.rpow_one, mul_comm],
      show (alphaStableLevyMeasure α (x * c ^ α)).restrict ({0}ᶜ) =
          alphaStableLevyMeasure α (x * c ^ α) from by
        ext s hs; rw [Measure.restrict_apply hs, show s ∩ {0}ᶜ = s \ {0} from rfl,
          measure_sdiff_null h0],
      (alphaStable_smul_eq hα0 hα2 hx_pos (Real.rpow_pos_of_pos hc α)).symm]

theorem alphaStable_Ioc_pos {α σ a b : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ)
    (ha : 0 < a) (hab : a < b) : 0 < alphaStableLevyMeasure α σ (Ioc a b) := by
  rw [alphaStableLevyMeasure_def, withDensity_apply _ measurableSet_Ioc]
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (σ / b ^ (α + 1)) * volume (Ioc a b) := by
        rw [Real.volume_Ioc]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
          (div_pos hσ (Real.rpow_pos_of_pos (ha.trans hab) _))).ne'
          (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    _ = ∫⁻ _ in Ioc a b, ENNReal.ofReal (σ / b ^ (α + 1)) ∂volume := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun v hv ↦ by
        have hv0 : 0 < v := ha.trans hv.1; rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hv0]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hσ.le
          (Real.rpow_pos_of_pos hv0 _) (Real.rpow_le_rpow hv0.le hv.2 (by linarith))))

/-- Classical 1D CIR equation (Eq. (2.22)): `dR(t) = (a R(t) + b) dt + C sqrt(R(t)) dW(t)` with
`b ≥ 0` satisfies `HasCBILevySDECoefficients` with `c = C^2 / 2`, `μ = 0`, and `ν_{G(0)} = 0`. -/
theorem oneDimCIR_hasCBILevySDECoefficients (a b C : ℝ) (hb : 0 ≤ b) :
    HasCBILevySDECoefficients (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun x ↦ a * x + b)
      (fun x ↦ (C * Real.sqrt x) • EuclideanSpace.single 0 1) := by
  refine ⟨⟨Matrix.PosSemidef.one, isLevyMeasure_zero, by simp [IntegrableOn],
    Continuous.continuousOn ((continuous_const.mul Real.continuous_sqrt).smul continuous_const),
    fun _ _ ↦ by simp [projectedJumpMeasure_def], by simp [IntegrableOn], C ^ 2 / 2, 0,
    by positivity, isPosMartingaleJumpMeasure_zero, fun x hx ↦ ?_,
    fun x _ ↦ by simp [projectedJumpMeasure_def]⟩,
    by fun_prop, a, b, fun _ _ ↦ rfl, by simp [projectedJumpMeasure_def, hb]⟩
  rw [Matrix.one_mulVec, show (EuclideanSpace.equiv (Fin 1) ℝ).symm
      ((C * Real.sqrt x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp =
    (C * Real.sqrt x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from rfl,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.single_eq_same, starRingEnd_apply, star_one, mul_one,
    show (1 / 2 : ℝ) * (C * Real.sqrt x * (C * Real.sqrt x * 1)) =
      C ^ 2 / 2 * (Real.sqrt x * Real.sqrt x) by ring, Real.mul_self_sqrt hx]

theorem oneDimCIR_generatesAffineShortRateSDE.{u} (a b C : ℝ) (hb : 0 ≤ b) :
    GeneratesAffineShortRateSDE.{u} (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun x ↦ a * x + b)
      (fun x ↦ (C * Real.sqrt x) • EuclideanSpace.single 0 1) :=
  gen_of_coeff.{u} (oneDimCIR_hasCBILevySDECoefficients a b C hb)

/-- Direct existential witness for `IsAutonomousLevyMartingaleSDESolution`: every 1D CIR SDE
`dR(t) = (a R(t) + b) dt + C √R(t) dW(t)` with `b ≥ 0` admits a nonnegative càdlàg Feller Markov
weak solution family. -/
theorem oneDimCIR_exists_isAutonomousLevyMartingaleSDESolution.{u} (a b C : ℝ) (hb : 0 ≤ b) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ),
      IsAutonomousLevyMartingaleSDESolution (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun x ↦ a * x + b)
        (fun x ↦ (C * Real.sqrt x) • EuclideanSpace.single 0 1) ℱ P R := by
  have h := oneDimCIR_generatesAffineShortRateSDE.{u} a b C hb
  rw [generatesAffineShortRateSDE_def] at h
  obtain ⟨Ω, mΩ, ℱ, P, R, _, _, hsol, _⟩ := h
  exact ⟨Ω, mΩ, ℱ, P, R, hsol⟩

/-- Stable 1D CIR equation (Eq. (2.23)): `dR(t) = (a R(t) + b) dt + C R(t-)^{1/α} dZ^α(t)` with
`α ∈ (1, 2)`, `b ≥ 0`, `C > 0` satisfies `HasCBILevySDECoefficients` with `c = 0`,
`μ = alphaStableLevyMeasure α (C^α)`, and `ν_{G(0)} = 0`. -/
theorem oneDimStableCIR_hasCBILevySDECoefficients {α a b C : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hb : 0 ≤ b) (hC : 0 < C) :
    HasCBILevySDECoefficients (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((alphaStableLevyMeasure α 1).map (EuclideanSpace.single 0))
      (fun x ↦ a * x + b) (fun x ↦ (C * x ^ α⁻¹) • EuclideanSpace.single 0 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hproj : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure
      ((alphaStableLevyMeasure α 1).map (EuclideanSpace.single (0 : Fin 1)))
      ((C * x ^ α⁻¹) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      ENNReal.ofReal x • alphaStableLevyMeasure α (C ^ α) := fun x hx ↦ by
    rw [projectedJumpMeasure_map_single_eq, show (fun v : ℝ ↦ ((C * x ^ α⁻¹) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 * v) = fun v ↦ (C * x ^ α⁻¹) * v from by
      ext v; simp [PiLp.smul_apply]]; exact map_alphaStable_rpow_compl_zero hα0 hα2 hC hx
  have hμ_pm := (isNontrivialPosJumpMeasure_alphaStableLevyMeasure hα1 hα2
    (Real.rpow_pos_of_pos hC α)).isPosMartingaleJumpMeasure
  have h0 : projectedJumpMeasure ((alphaStableLevyMeasure α 1).map
      (EuclideanSpace.single (0 : Fin 1)))
      ((C * (0 : ℝ) ^ α⁻¹) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    simpa using hproj le_rfl
  refine ⟨⟨Matrix.PosSemidef.zero, isLevyMeasure_map_single 0
      (isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 hα2 zero_lt_one).1,
    integrableOn_largeJumps_map_single 0
      (integrableOn_largeJumps_alphaStable hα1 hα2 zero_lt_one),
    (Continuous.continuousOn (continuous_const.mul (Continuous.rpow_const continuous_id
      fun _ ↦ Or.inr (inv_pos.mpr hα0).le))).smul continuousOn_const, fun x hx ↦ by
      rw [hproj hx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        le_antisymm ((measure_mono Iio_subset_Iic_self).trans_eq hμ_pm.1) bot_le, mul_zero],
    by rw [h0]; simp [IntegrableOn], 0, alphaStableLevyMeasure α (C ^ α), le_rfl, hμ_pm,
    fun _ _ ↦ by simp, fun x hx ↦ by
      rw [h0, hproj hx, Measure.restrict_zero, zero_add, Measure.restrict_smul,
        restrict_Ioi_eq_self_of_Iic_zero hμ_pm.1]⟩, by fun_prop, a, b, fun _ _ ↦ rfl,
    by rw [h0]; simpa⟩

theorem oneDimStableCIR_generatesAffineShortRateSDE.{u} {α a b C : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hb : 0 ≤ b) (hC : 0 < C) :
    GeneratesAffineShortRateSDE.{u} (0 : Matrix (Fin 1) (Fin 1) ℝ)
      ((alphaStableLevyMeasure α 1).map (EuclideanSpace.single 0))
      (fun x ↦ a * x + b) (fun x ↦ (C * x ^ α⁻¹) • EuclideanSpace.single 0 1) :=
  gen_of_coeff.{u} (oneDimStableCIR_hasCBILevySDECoefficients hα1 hα2 hb hC)

/-- Generalized 1D Vasicek equation (Eq. (2.24)): `dR(t) = (a R(t) + b) dt + C dZ(t)` for a
positive-jump finite-variation Lévy measure `μ₀` (`C ≥ 0`, `C * ∫_{(0, ∞)} v μ₀(dv) ≤ b`). -/
theorem oneDimVasicek_hasCBILevySDECoefficients {a b C : ℝ} {μ₀ : Measure ℝ}
    (hμ₀ : IsLevyMeasure μ₀) (hμ₀_pos : μ₀ (Iio 0) = 0)
    (hμ₀_mom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) μ₀) (hC : 0 ≤ C)
    (hb : C * ∫ v in Ioi 0, v ∂μ₀ ≤ b) :
    HasCBILevySDECoefficients (0 : Matrix (Fin 1) (Fin 1) ℝ) (μ₀.map (EuclideanSpace.single 0))
      (fun x ↦ a * x + b) (fun _ ↦ C • EuclideanSpace.single 0 1) := by
  have hproj : projectedJumpMeasure (μ₀.map (EuclideanSpace.single (0 : Fin 1)))
      (C • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      (μ₀.map (fun v : ℝ ↦ C * v)).restrict ({0}ᶜ) := by
    rw [projectedJumpMeasure_map_single_eq]; congr 1; congr 1; ext v; simp [PiLp.smul_apply]
  have hno : projectedJumpMeasure (μ₀.map (EuclideanSpace.single (0 : Fin 1)))
      (C • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Iio 0) = 0 := by
    rw [hproj, Measure.restrict_apply measurableSet_Iio]
    refine le_antisymm ((measure_mono inter_subset_left).trans_eq (le_antisymm ?_ bot_le)) bot_le
    rw [Measure.map_apply (measurable_const_mul C) measurableSet_Iio]
    exact (measure_mono (show (fun v : ℝ ↦ C * v) ⁻¹' Iio 0 ⊆ Iio 0 from fun v (hv : C * v < 0) ↦
      by by_contra h0; exact (mul_nonneg hC (not_lt.mp h0)).not_gt hv)).trans_eq hμ₀_pos
  have hind : ∀ v : ℝ, (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ w) (C * v) =
      C * (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ w) v := fun v ↦ by
    rcases hC.eq_or_lt with rfl | hC_pos
    · simp
    · by_cases hv : 0 < v
      · simp [hv, mul_pos hC_pos hv]
      · simp [hv, (mul_nonpos_of_nonneg_of_nonpos hC_pos.le (not_lt.mp hv)).not_gt]
  have hm : Measurable ((Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ v)) :=
    measurable_id.indicator measurableSet_Ioi
  have hres : ((μ₀.map (fun v : ℝ ↦ C * v)).restrict ({0}ᶜ)).restrict (Ioi 0) =
      (μ₀.map (fun v : ℝ ↦ C * v)).restrict (Ioi 0) := by
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (s := Ioi (0 : ℝ)) (t := ({0}ᶜ : Set ℝ)) fun v hv ↦ hv.ne']
  have hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0)
      (projectedJumpMeasure (μ₀.map (EuclideanSpace.single (0 : Fin 1)))
        (C • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) ∧
      ∫ v in Ioi 0, v ∂(projectedJumpMeasure (μ₀.map (EuclideanSpace.single (0 : Fin 1)))
        (C • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = C * ∫ v in Ioi 0, v ∂μ₀ := by
    rw [hproj]; refine ⟨?_, ?_⟩
    · rw [IntegrableOn, hres]
      change IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (μ₀.map fun v : ℝ ↦ C * v)
      rw [← integrable_indicator_iff measurableSet_Ioi, integrable_map_measure
        hm.aestronglyMeasurable (measurable_const_mul C).aemeasurable]
      simp_rw [Function.comp_def, hind]
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr hμ₀_mom).const_mul C
    · rw [show ∫ v in Ioi 0, v ∂((μ₀.map (fun v : ℝ ↦ C * v)).restrict ({0}ᶜ)) =
          ∫ v in Ioi 0, v ∂(μ₀.map fun v : ℝ ↦ C * v) from by simp only [hres],
        ← integral_indicator measurableSet_Ioi,
        integral_map (measurable_const_mul C).aemeasurable hm.aestronglyMeasurable]
      simp_rw [hind]; rw [integral_const_mul, integral_indicator measurableSet_Ioi]
  have hμ₀_ic : μ₀ (Iic 0) = 0 := by
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} from Iio_union_right.symm, measure_union
      (disjoint_singleton_right.mpr (lt_irrefl 0)) (MeasurableSet.singleton 0), hμ₀_pos,
      hμ₀.measure_singleton_zero, add_zero]
  exact ⟨⟨Matrix.PosSemidef.zero, isLevyMeasure_map_single 0 hμ₀,
    integrableOn_largeJumps_map_single 0 (integrableOn_largeJumps_of_Iic_zero hμ₀_ic
      (hμ₀_mom.mono_set (Ioi_subset_Ioi zero_le_one))),
    continuousOn_const, fun _ _ ↦ hno, hbnd.1, 0, 0, le_rfl, isPosMartingaleJumpMeasure_zero,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, by fun_prop, a, b, fun _ _ ↦ rfl, by rwa [hbnd.2]⟩

theorem oneDimVasicek_generatesAffineShortRateSDE.{u} {a b C : ℝ} {μ₀ : Measure ℝ}
    (hμ₀ : IsLevyMeasure μ₀) (hμ₀_pos : μ₀ (Iio 0) = 0)
    (hμ₀_mom : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) μ₀) (hC : 0 ≤ C)
    (hb : C * ∫ v in Ioi 0, v ∂μ₀ ≤ b) :
    GeneratesAffineShortRateSDE.{u} (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (μ₀.map (EuclideanSpace.single 0)) (fun x ↦ a * x + b)
      (fun _ ↦ C • EuclideanSpace.single 0 1) :=
  gen_of_coeff.{u} (oneDimVasicek_hasCBILevySDECoefficients hμ₀ hμ₀_pos hμ₀_mom hC hb)

/-- 2D Lévy measure of the first equation in Example 2.3 (Eq. (2.25)): two
independent canonical $\alpha$-stable martingales. -/
def ex2_3_nu (α : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (alphaStableLevyMeasure α 1).map (EuclideanSpace.single 0) +
    (alphaStableLevyMeasure α 1).map (EuclideanSpace.single 1)

theorem ex2_3_nu_def (α : ℝ) :
    ex2_3_nu α = (alphaStableLevyMeasure α 1).map (EuclideanSpace.single 0) +
      (alphaStableLevyMeasure α 1).map (EuclideanSpace.single 1) := by rfl

/-- 2D Lévy measure of the second equation in Example 2.3 (Eq. (2.26)): two
independent non-stable martingales whose jump measures partition `alphaStableLevyMeasure α 1`
across `(0, 1]` and `(1, ∞)`. -/
def ex2_3_barNu (α : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((alphaStableLevyMeasure α 1).restrict (Ioc 0 1)).map (EuclideanSpace.single 0) +
    ((alphaStableLevyMeasure α 1).restrict (Ioi 1)).map (EuclideanSpace.single 1)

theorem ex2_3_barNu_def (α : ℝ) :
    ex2_3_barNu α =
      ((alphaStableLevyMeasure α 1).restrict (Ioc 0 1)).map (EuclideanSpace.single 0) +
        ((alphaStableLevyMeasure α 1).restrict (Ioi 1)).map (EuclideanSpace.single 1) := by rfl

/-- Diffusion coefficient `G(x) = 2^{-1/α} (x^{1/α}, x^{1/α})` of Example 2.3. -/
def ex2_3_G (α x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) ^ (-α⁻¹) • (x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1)

theorem ex2_3_G_def (α x : ℝ) :
    ex2_3_G α x = (2 : ℝ) ^ (-α⁻¹) •
      (x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1) := by rfl

@[simp, grind =]
theorem ex2_3_G_apply (α x : ℝ) :
    ex2_3_G α x = (2 : ℝ) ^ (-α⁻¹) •
      (x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1) := by rfl

/-- Diffusion coefficient `\bar{G}(x) = (x^{1/α}, x^{1/α})` of Example 2.3. -/
def ex2_3_barG (α x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1

theorem ex2_3_barG_def (α x : ℝ) :
    ex2_3_barG α x =
      x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1 := by rfl

@[simp, grind =]
theorem ex2_3_barG_apply (α x : ℝ) :
    ex2_3_barG α x =
      x ^ α⁻¹ • EuclideanSpace.single 0 1 + x ^ α⁻¹ • EuclideanSpace.single 1 1 := by rfl

private lemma restrict_ne_alphaStable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {s : Set ℝ}
    (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂)
    (hsub : Ioc a₁ b₁ ⊆ s) (hdisj : Ioc a₂ b₂ ∩ s = ∅) (α' σ' : ℝ) :
    (alphaStableLevyMeasure α 1).restrict s ≠ alphaStableLevyMeasure α' σ' := by
  intro h; by_cases hp : 0 < α' ∧ α' < 2 ∧ 0 < σ'
  · have hz : ((alphaStableLevyMeasure α 1).restrict s) (Ioc a₂ b₂) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc, hdisj, measure_empty]
    rw [h] at hz; exact (alphaStable_Ioc_pos hp.1 hp.2.1 hp.2.2 ha₂ hab₂).ne' hz
  · have h0 : alphaStableLevyMeasure α' σ' = 0 := by
      ext t ht; rw [alphaStableLevyMeasure_def, withDensity_apply _ ht]
      simp [show alphaStableLevyDensity α' σ' = 0 from funext fun v ↦ by
        rw [alphaStableLevyDensity_def,
          ite_eq_right_iff.mpr fun h' ↦ False.elim (hp ⟨h'.1, h'.2.1, h'.2.2.1⟩)]; rfl]
    have hval : ((alphaStableLevyMeasure α 1).restrict s) (Ioc a₁ b₁) =
        alphaStableLevyMeasure α 1 (Ioc a₁ b₁) := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub]
    rw [h, h0] at hval; exact (alphaStable_Ioc_pos (zero_lt_one.trans hα1) hα2
      zero_lt_one ha₁ hab₁).ne' hval.symm

/-- First coordinate jump measure in Example 2.3 is not an `α'`-stable Lévy measure for any
parameters `(α', σ')`. -/
theorem ex2_3_barNu_fst_ne_alphaStable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (α' σ' : ℝ) :
    (alphaStableLevyMeasure α 1).restrict (Ioc 0 1) ≠ alphaStableLevyMeasure α' σ' :=
  restrict_ne_alphaStable hα1 hα2 (1 / 2) 1 1 2 (by norm_num) (by norm_num) one_pos one_lt_two
    (Ioc_subset_Ioc (by norm_num) le_rfl) (by
      ext v; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h1 h2; linarith) α' σ'

/-- Second coordinate jump measure in Example 2.3 is not an `α'`-stable Lévy measure for any
parameters `(α', σ')`. -/
theorem ex2_3_barNu_snd_ne_alphaStable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (α' σ' : ℝ) :
    (alphaStableLevyMeasure α 1).restrict (Ioi 1) ≠ alphaStableLevyMeasure α' σ' :=
  restrict_ne_alphaStable hα1 hα2 1 2 (1 / 2) 1 one_pos one_lt_two (by norm_num) (by norm_num)
    Ioc_subset_Ioi_self (by
      ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false, not_and,
        not_lt]; intro h1; exact h1.2) α' σ'

private noncomputable def ex2_3_cbiParams {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) : CBIParams where
  diffCoeff := 0; diffCoeff_nonneg := le_rfl
  linDrift := -∫ v in Ioi 1, (v - 1) ∂(alphaStableLevyMeasure α 1)
  immDrift := 0; immDrift_nonneg := le_rfl; immMeasure := 0
  branchMeasure := alphaStableLevyMeasure α 1; isSubordinator_imm := by simp
  isSpectrallyPositive_branch :=
    isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure (zero_lt_one.trans hα1) hα2 zero_lt_one

private lemma ex2_3_summary {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (isBar : Bool) :
    ∃ hc : HasCBILevySDECoefficients 0 (cond isBar (ex2_3_barNu α) (ex2_3_nu α))
      (fun _ ↦ 0) (cond isBar (ex2_3_barG α) (ex2_3_G α)),
      hc.toCBIParams = ex2_3_cbiParams hα1 hα2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα_sp := isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 hα2 zero_lt_one
  have hα_mom := integrableOn_largeJumps_alphaStable hα1 hα2 zero_lt_one
  have hμ_pm := (isNontrivialPosJumpMeasure_alphaStableLevyMeasure hα1 hα2
    zero_lt_one).isPosMartingaleJumpMeasure
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ α⁻¹) (Ici 0) := Continuous.continuousOn
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (inv_pos.mpr hα0).le)
  have hbarG_c : ContinuousOn (ex2_3_barG α) (Ici 0) := by
    rw [show ex2_3_barG α = fun x : ℝ ↦ x ^ α⁻¹ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x ^ α⁻¹ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext (ex2_3_barG_def α)]
    exact (hrpow.smul continuousOn_const).add (hrpow.smul continuousOn_const)
  have mk : ∀ (ν' : Measure (EuclideanSpace ℝ (Fin 2))) (G' : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsLevyMeasure ν' → IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) {y | 1 < ‖y‖} ν' →
      ContinuousOn G' (Ici 0) →
      (∀ ⦃x : ℝ⦄, 0 ≤ x →
        projectedJumpMeasure ν' (G' x) = ENNReal.ofReal x • alphaStableLevyMeasure α 1) →
      ∃ hc : HasCBILevySDECoefficients 0 ν' (fun _ ↦ 0) G',
        hc.toCBIParams = ex2_3_cbiParams hα1 hα2 := fun ν' G' hν' hm' hG' hp' ↦ by
    have h0 : projectedJumpMeasure ν' (G' 0) = 0 := by simpa using hp' le_rfl
    have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν' (G' x) (Iio 0) = 0 := fun x hx ↦ by
      rw [hp' hx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        le_antisymm ((measure_mono Iio_subset_Iic_self).trans_eq hμ_pm.1) bot_le, mul_zero]
    have hc : HasCBILevySDECoefficients 0 ν' (fun _ ↦ 0) G' :=
      ⟨⟨Matrix.PosSemidef.zero, hν', hm', hG', hno, by rw [h0]; simp [IntegrableOn],
        0, alphaStableLevyMeasure α 1, le_rfl, hμ_pm, fun _ _ ↦ by simp, fun x hx ↦ by
          rw [h0, hp' hx, Measure.restrict_zero, zero_add, Measure.restrict_smul,
            restrict_Ioi_eq_self_of_Iic_zero hμ_pm.1]⟩,
        continuousOn_const, 0, 0, fun _ _ ↦ by ring, by rw [h0]; simp⟩
    let pEx := ex2_3_cbiParams hα1 hα2
    refine ⟨hc, hc.toCBIParams_eq_of_cbiGenerator_eq pEx fun f hf z hz ↦
      cbiGenerator_eq_sdeGenerator_of_witness hν' hm' hno
        hc.generatingPair.integrableOn_boundary_jumps pEx (by simp [pEx, ex2_3_cbiParams, h0])
        hμ_pm (fun _ _ ↦ by simp [pEx, ex2_3_cbiParams])
        (fun y hy ↦ by
          rw [show (pEx.immMeasure : Measure ℝ) = 0 from rfl, hp' hy, Measure.restrict_smul,
            restrict_Ioi_eq_self_of_Iic_zero hμ_pm.1]; simp [pEx, ex2_3_cbiParams])
        (fun _ _ ↦ by simp [pEx, ex2_3_cbiParams, h0]) hf hz⟩
  cases isBar
  · simp only [Bool.cond_false]
    refine mk _ _ ((isLevyMeasure_map_single 0 hα_sp.1).add (isLevyMeasure_map_single 1 hα_sp.1))
      ((integrableOn_largeJumps_map_single 0 hα_mom).add_measure
        (integrableOn_largeJumps_map_single 1 hα_mom))
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ) ^ (-α⁻¹)) (Ici 0)).smul hbarG_c)
      fun x hx ↦ ?_
    have hpow : ((2 : ℝ) ^ (-α⁻¹)) ^ α = 1 / 2 := by
      rw [← Real.rpow_mul two_pos.le, neg_mul, inv_mul_cancel₀ hα0.ne',
        Real.rpow_neg_one, one_div]
    rw [ex2_3_nu_def, projectedJumpMeasure_add, projectedJumpMeasure_map_single_eq,
      projectedJumpMeasure_map_single_eq,
      show (ex2_3_G α x) 0 = (2 : ℝ) ^ (-α⁻¹) * x ^ α⁻¹ by simp [PiLp.smul_apply],
      show (ex2_3_G α x) 1 = (2 : ℝ) ^ (-α⁻¹) * x ^ α⁻¹ by simp [PiLp.smul_apply],
      map_alphaStable_rpow_compl_zero hα0 hα2 (Real.rpow_pos_of_pos two_pos _) hx, hpow,
      ← mul_one (1 / 2 : ℝ), ← alphaStable_smul_eq hα0 hα2 (by norm_num) zero_lt_one,
      ← smul_add, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [Bool.cond_true]
    refine mk _ _ ((isLevyMeasure_map_single 0 (hα_sp.1.restrict _)).add
        (isLevyMeasure_map_single 1 (hα_sp.1.restrict _)))
      ((integrableOn_largeJumps_map_single 0
          (hα_mom.mono_measure Measure.restrict_le_self)).add_measure
        (integrableOn_largeJumps_map_single 1 (hα_mom.mono_measure Measure.restrict_le_self)))
      hbarG_c fun x hx ↦ ?_
    have hadd_m : (alphaStableLevyMeasure α 1).restrict (Ioc 0 1) +
        (alphaStableLevyMeasure α 1).restrict (Ioi 1) = alphaStableLevyMeasure α 1 := by
      rw [← Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Ioc_union_Ioi_eq_Ioi zero_le_one]; exact restrict_Ioi_eq_self_of_Iic_zero hα_sp.2
    rw [ex2_3_barNu_def, projectedJumpMeasure_add, projectedJumpMeasure_map_single_eq,
      projectedJumpMeasure_map_single_eq,
      show (ex2_3_barG α x) 0 = 1 * x ^ α⁻¹ by simp [PiLp.smul_apply],
      show (ex2_3_barG α x) 1 = 1 * x ^ α⁻¹ by simp [PiLp.smul_apply],
      ← Measure.restrict_add, ← Measure.map_add _ _ (by fun_prop), hadd_m,
      map_alphaStable_rpow_compl_zero hα0 hα2 one_pos hx, Real.one_rpow]

/-- Both equations (2.25) and (2.26) of Example 2.3 satisfy `HasCBILevySDECoefficients` with
zero Gaussian diffusion, zero drift, zero boundary jump measure, and canonical branching measure
`alphaStableLevyMeasure α 1`. -/
theorem ex2_3_hasCBILevySDECoefficients {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    HasCBILevySDECoefficients 0 (ex2_3_nu α) (fun _ ↦ 0) (ex2_3_G α) ∧
      HasCBILevySDECoefficients 0 (ex2_3_barNu α) (fun _ ↦ 0) (ex2_3_barG α) :=
  ⟨(ex2_3_summary hα1 hα2 false).1, (ex2_3_summary hα1 hα2 true).1⟩

theorem ex2_3_generatesAffineShortRateSDE.{u} {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    GeneratesAffineShortRateSDE.{u} 0 (ex2_3_nu α) (fun _ ↦ 0) (ex2_3_G α) ∧
      GeneratesAffineShortRateSDE.{u} 0 (ex2_3_barNu α) (fun _ ↦ 0) (ex2_3_barG α) :=
  let ⟨hc₁, hc₂⟩ := ex2_3_hasCBILevySDECoefficients hα1 hα2
  ⟨gen_of_coeff.{u} hc₁, gen_of_coeff.{u} hc₂⟩

/-- Both equations of Example 2.3 generate affine short-rate models with identical marginal law
transition distributions (`ex2_3_map_eq`). -/
theorem ex2_3_map_eq {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {P₁ : ℝ → Measure Ω₁} {R₁ : ℝ≥0 → Ω₁ → ℝ} {A₁ B₁ : ℝ → ℝ}
    (hsol₁ : IsAutonomousLevyMartingaleSDESolution 0 (ex2_3_nu α) (fun _ ↦ 0) (ex2_3_G α)
      ℱ₁ P₁ R₁)
    (hA₁ : ContDiffOn ℝ 1 A₁ (Ici 0)) (hB₁ : ContDiffOn ℝ 1 B₁ (Ici 0))
    (hA₁0 : A₁ 0 = 0) (hB₁0 : B₁ 0 = 0)
    (hmart₁ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₁ A₁ B₁ T) ℱ₁ (P₁ x))
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₂ : ℝ → Measure Ω₂} {R₂ : ℝ≥0 → Ω₂ → ℝ} {A₂ B₂ : ℝ → ℝ}
    (hsol₂ : IsAutonomousLevyMartingaleSDESolution 0 (ex2_3_barNu α) (fun _ ↦ 0) (ex2_3_barG α)
      ℱ₂ P₂ R₂)
    (hA₂ : ContDiffOn ℝ 1 A₂ (Ici 0)) (hB₂ : ContDiffOn ℝ 1 B₂ (Ici 0))
    (hA₂0 : A₂ 0 = 0) (hB₂0 : B₂ 0 = 0)
    (hmart₂ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₂ A₂ B₂ T) ℱ₂ (P₂ x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) : (P₁ x).map (R₁ t) = (P₂ x).map (R₂ t) := by
  obtain ⟨hc₁, hp₁⟩ := ex2_3_summary hα1 hα2 false
  obtain ⟨hc₂, hp₂⟩ := ex2_3_summary hα1 hα2 true
  have h1 :=
    isConservativeCBIFamily_toCBIParams_of_martingale_bonds hc₁ hsol₁ hA₁ hB₁ hA₁0 hB₁0 hmart₁
  have h2 :=
    isConservativeCBIFamily_toCBIParams_of_martingale_bonds hc₂ hsol₂ hA₂ hB₂ hA₂0 hB₂0 hmart₂
  rw [hp₁] at h1; rw [hp₂] at h2; exact h1.map_eq h2 hx t

/-- **Boundary-drift counterexample for Proposition 2.1(A)(d) (line 387):**
With `d = 1`, `Q = 0`, `ν = Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single 0 1)`, `F ≡ 0`,
and `G _ = EuclideanSpace.single 0 1`, `(G, (Q, ν))` is a generating pair (`IsGeneratingPair`),
`F` is continuous and satisfies the paper's stated bound `b ≥ ∫_{(1, ∞)} (v - 1) ν_{G(0)}(dv)`
(`0 ≥ 0`), yet `b = 0 < 1 / 2 = ∫_{(0, ∞)} v ν_{G(0)}(dv)`, so `HasCBILevySDECoefficients` and
`GeneratesAffineShortRateSDE.{0}` both fail. -/
theorem prop2_1_A_d_counterexample :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      Measure.dirac ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    let F : ℝ → ℝ := fun _ ↦ 0
    let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    Q.PosSemidef ∧ IsLevyMeasure ν ∧
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖) {y | 1 < ‖y‖} ν ∧
      ContinuousOn F (Ici 0) ∧ IsGeneratingPair Q ν G ∧
      (∫ v in Ioi 1, (v - 1) ∂(projectedJumpMeasure ν (G 0))) ≤ F 0 ∧
      ¬ HasCBILevySDECoefficients Q ν F G ∧ ¬ GeneratesAffineShortRateSDE.{0} Q ν F G := by
  intro Q ν F G
  have hν_l : IsLevyMeasure ν := isLevyMeasure_dirac fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
  have hν_m : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖) {y | 1 < ‖y‖} ν :=
    (integrable_dirac (by simp)).integrableOn
  have hproj : ∀ x : ℝ, projectedJumpMeasure ν (G x) = Measure.dirac (1 / 2 : ℝ) := fun x ↦ by
    rw [projectedJumpMeasure_def, Measure.map_dirac,
      show ⟪G x, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫ = (1 / 2 : ℝ) by
        simp [G, EuclideanSpace.inner_single_left]]
    ext s hs; rw [Measure.restrict_apply hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.inter (MeasurableSet.singleton 0).compl)]
    by_cases h : (1 / 2 : ℝ) ∈ s
    · have hm : (1 / 2 : ℝ) ∈ s ∩ {0}ᶜ := ⟨h, by norm_num⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem h]
    · have hnm : (1 / 2 : ℝ) ∉ s ∩ {0}ᶜ := fun h' ↦ h h'.1
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem h]
  have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0 := fun x _ ↦ by
    rw [hproj x, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by norm_num)]
  have h_real_bd : ∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0)) = (1 / 2 : ℝ) := by
    rw [hproj 0, setIntegral_dirac (fun v : ℝ ↦ v) (1 / 2 : ℝ) (Ioi 0)]; simp
  have hnot : ¬ HasCBILevySDECoefficients Q ν F G := by
    rintro ⟨-, -, a, b, hF_eq, hb⟩
    have hF0 : b = 0 := by simpa [F] using (hF_eq le_rfl).symm
    linarith [h_real_bd]
  exact ⟨Matrix.PosSemidef.zero, hν_l, hν_m, continuousOn_const,
    ⟨Matrix.PosSemidef.zero, hν_l, hν_m, continuousOn_const, hno,
      by rw [hproj 0]; exact (integrable_dirac (by simp)).integrableOn, 0, 0, le_rfl,
      isPosMartingaleJumpMeasure_zero, fun _ _ ↦ by simp [Q], fun x _ ↦ by simp [hproj]⟩,
    by rw [hproj 0, setIntegral_dirac (fun v : ℝ ↦ v - 1) (1 / 2 : ℝ) (Ioi 1)]
       simp [F]; norm_num,
    hnot, fun hgen ↦ hnot ((generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{0}
      Matrix.PosSemidef.zero hν_l hν_m continuousOn_const continuousOn_const).mp hgen)⟩

end Papers.arxiv_2402_07503
