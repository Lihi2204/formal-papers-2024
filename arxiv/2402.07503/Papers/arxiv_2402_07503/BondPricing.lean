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

public import Papers.arxiv_2402_07503.LevyProjection
public import Papers.arxiv_2402_07503.MomentCore

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Zero-Coupon Bond Pricing, Riccati Inversion, and $\alpha$-CIR Calibration

Formalization of Section 4 (`\label{section Applications}`, lines `1328–1674` of
`CIR_independent_new12022024.tex`, `arXiv:2402.07503v1`) of
Michał Barski and Rafał Łochowski, *Affine term structure models driven by independent Lévy
processes*, under standard Lean axioms:

1. **Affine bond pricing in canonical $\mathbb{A}_g$ models (§4.1, Theorem 4.1, `(4.2)–(4.4)`)**:
   `agBondB`, `agBondA`, ODE and $C^1$ regularity, martingale discounted bonds, conditional and
   initial bond pricing, and uniqueness (`agBondPricing_theorem`).
2. **Riccati root $\lambda_0$, inverse $\mathcal{G}$, and $\lambda_0^-$ divergence
   (`(4.5)–(4.10)`)**:
   `agRiccatiRoot` (`agRiccatiRoot_pos`, `one_add_branchingMech_riccatiRoot`,
   `deriv_branchingMech_riccatiRoot_neg`), `agInvBondTime`, `rpow_sub_ge_sub_mul_rpow` (`(4.7)`),
   `agInvBondTime_ge_of_alpha_first_eq_two` (`(4.9)`), `tendsto_agInvBondTime_nhdsLT`,
   `agBondB_lt_riccatiRoot`, `agInvBondTime_comp_agBondB` (`(4.10)`), `strictMonoOn_agBondB`, and
   `tendsto_agBondB_atTop`.
3. **Spot rates, calibration error, and $\alpha$-CIR to CIR embedding (§4.2, `(4.11)–(4.12)`)**:
   `agZeroBondPrice0`, `agSpotRate`, `agCalibrationError`, `tendsto_agBondB_alphaCIR_to_cir`,
   `tendsto_agBondA_alphaCIR_to_cir`, `tendsto_agSpotRate_alphaCIR_to_cir`,
   `tendsto_agCalibrationError_alphaCIR_to_cir`, and `exists_alphaCIR_calibrationError_lt_cir_add`.
4. **Joint intended-domain non-vacuity witnesses**:
   `alphaCIRSubcriticalWitness`, `alphaCIRCriticalWitness`,
   `alphaCIRSubcriticalWitness_joint_nonvacuity` ($a = -1 < 0$), and
   `alphaCIRCriticalWitness_joint_nonvacuity` ($a = 0$).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Canonical Bond-Pricing Exponents and Theorem 4.1 -/

/-- Canonical Riccati bond-pricing exponent $B(v)$ for `P : AgParams`
(`\eqref{B indep. coord.}`). -/
def agBondB (P : AgParams) : ℝ → ℝ :=
  (ProbabilityTheory.exists_affineBondExponents_of_cbiParams P.toCBIParams).choose_spec.choose

/-- Canonical affine bond-pricing intercept $A(v) = \int_0^v b B(u)\,\mathrm{d}u$
(`\eqref{A indep. coord.}`). -/
def agBondA (P : AgParams) (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, P.b * agBondB P u

/-- Definitional unfolding of `agBondA`. -/
theorem agBondA_def (P : AgParams) (v : ℝ) :
    agBondA P v = ∫ u in (0 : ℝ)..v, P.b * agBondB P u := by rfl

@[simp, grind =]
theorem agBondB_zero (P : AgParams) : agBondB P 0 = 0 :=
  (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.2.2.2.1

@[simp, grind =]
theorem agBondA_zero (P : AgParams) : agBondA P 0 = 0 := by simp [agBondA_def]

/-- $C^1$ regularity of `agBondB P` on $[0, \infty)$. -/
theorem contDiffOn_agBondB (P : AgParams) : ContDiffOn ℝ 1 (agBondB P) (Ici 0) :=
  (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.2.1

/-- Nonnegativity of `agBondB P v` for $v \ge 0$. -/
theorem agBondB_nonneg (P : AgParams) ⦃v : ℝ⦄ (hv : 0 ≤ v) : 0 ≤ agBondB P v :=
  ((ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.2.2.2.2.2.1 hv).2

/-- Global forward ODE solution property of `agBondB P` on $[0, \infty)$
(`\eqref{B indep. coord.}`). -/
theorem isGlobalODESolutionIci_agBondB (P : AgParams) :
    ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + P.branchingMech y) 0 (agBondB P) := by
  have hode := (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.2.2.2.2.1
  refine ⟨hode.continuousOn, hode.apply_zero, fun v hv ↦ ?_⟩
  have hdv : HasDerivWithinAt (agBondB P)
      (1 + P.toCBIParams.branchingMechanism (agBondB P v)) (Ici 0) v := hode.hasDerivWithinAt hv
  dsimp only; rwa [P.branchingMechanism_toCBIParams (agBondB_nonneg P hv)] at hdv

/-- Within-interval derivative of `agBondB P` at every $v \ge 0$. -/
theorem hasDerivWithinAt_agBondB (P : AgParams) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (agBondB P) (1 + P.branchingMech (agBondB P v)) (Ici 0) v :=
  (isGlobalODESolutionIci_agBondB P).hasDerivWithinAt hv

/-- Classical derivative of `agBondB P` at every $v > 0$. -/
theorem hasDerivAt_agBondB (P : AgParams) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (agBondB P) (1 + P.branchingMech (agBondB P v)) v :=
  (isGlobalODESolutionIci_agBondB P).hasDerivAt hv

/-- Uniqueness of `agBondB P` among nonnegative global ODE solutions on $[0, \infty)$. -/
theorem eqOn_agBondB_of_isGlobalODESolutionIci (P : AgParams) {τ : ℝ → ℝ}
    (hτ : ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + P.branchingMech y) 0 τ)
    (hτ_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ τ v) : EqOn τ (agBondB P) (Ici 0) := by
  refine (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.2.2.2.2.2.2.2 τ
    ⟨hτ.continuousOn, hτ.apply_zero, fun v hv ↦ ?_⟩ hτ_nn
  dsimp only; rw [P.branchingMechanism_toCBIParams (hτ_nn hv)]; exact hτ.hasDerivWithinAt hv

private lemma agBondA_eq_choose_on_Ici (P : AgParams) :
    EqOn (agBondA P)
      (ProbabilityTheory.exists_affineBondExponents_of_cbiParams P.toCBIParams).choose
      (Ici 0) := fun v hv ↦ by
  have hspec := (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec
  rw [agBondA_def, hspec.2.2.2.2.2.2.1 v hv]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def]; dsimp only [agBondB]

/-- $C^1$ regularity of `agBondA P` on $[0, \infty)$. -/
theorem contDiffOn_agBondA (P : AgParams) : ContDiffOn ℝ 1 (agBondA P) (Ici 0) :=
  (ProbabilityTheory.exists_affineBondExponents_of_cbiParams
    P.toCBIParams).choose_spec.choose_spec.1.congr (agBondA_eq_choose_on_Ici P)

/-- Nonnegativity of `agBondA P v` for $v \ge 0$. -/
theorem agBondA_nonneg (P : AgParams) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ agBondA P v := by
  rw [agBondA_def]
  exact intervalIntegral.integral_nonneg hv fun _ hu ↦ mul_nonneg P.hb (agBondB_nonneg P hu.1)

/-- Within-interval derivative of `agBondA P` at $v \ge 0$: $A'(v) = b B(v)$. -/
theorem hasDerivWithinAt_agBondA (P : AgParams) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (agBondA P) (P.b * agBondB P v) (Ici 0) v := by
  let g : ℝ → ℝ := fun u ↦ P.b * agBondB P (max u 0)
  have hg_cont : Continuous g :=
    continuous_const.mul ((isGlobalODESolutionIci_agBondB P).continuousOn.comp_continuous
      (continuous_id.max continuous_const) fun u ↦ le_max_right u 0)
  have hd : HasDerivWithinAt (fun x ↦ ∫ u in (0 : ℝ)..x, g u) (g v) (Ici 0) v :=
    (hg_cont.integral_hasStrictDerivAt 0 v).hasDerivAt.hasDerivWithinAt
  rw [show g v = P.b * agBondB P v by simp [g, max_eq_left hv]] at hd
  refine hd.congr (fun t ht ↦ ?_) ?_ <;>
    · rw [agBondA_def]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by assumption)] at hu; simp [g, max_eq_left hu.1]

/-- Classical derivative of `agBondA P` at every $v > 0$. -/
theorem hasDerivAt_agBondA (P : AgParams) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (agBondA P) (P.b * agBondB P v) v :=
  (hasDerivWithinAt_agBondA P hv.le).hasDerivAt (Ici_mem_nhds hv)

/-- Uniqueness of `agBondA P` on $[0, \infty)$ solving $A' = b B$ with $A(0) = 0$. -/
theorem eqOn_agBondA_of_hasDerivWithinAt (P : AgParams) {A' : ℝ → ℝ}
    (hA'0 : A' 0 = 0) (hA'_cont : ContinuousOn A' (Ici 0))
    (hA'_deriv : ∀ ⦃v : ℝ⦄, 0 ≤ v → HasDerivWithinAt A' (P.b * agBondB P v) (Ici 0) v) :
    EqOn A' (agBondA P) (Ici 0) := fun v hv ↦ by
  have hconst := constant_of_has_deriv_right_zero
    ((hA'_cont.sub (contDiffOn_agBondA P).continuousOn).mono Icc_subset_Ici_self)
    (fun u hu ↦ (((hA'_deriv hu.1).sub (hasDerivWithinAt_agBondA P hu.1)).mono
      (Ici_subset_Ici.mpr hu.1)).congr_deriv (sub_self _)) v ⟨hv, le_rfl⟩
  simp only [Pi.sub_apply, hA'0, agBondA_zero, sub_self] at hconst; exact sub_eq_zero.mp hconst

private lemma finsetProd_exp_sm_bd_int {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsNonnegCadlagMarkovFamily ℱ Prob R)
    {m : ℕ} (t : Fin m → ℝ≥0) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    let F : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Real.exp (-c i * max 0 (R (t i) ω))
    StronglyMeasurable F ∧ (∀ ω, ‖F ω‖ ≤ 1) ∧ (∀ ⦃x : ℝ⦄, 0 ≤ x → Integrable F (Prob x)) := by
  intro F
  have hF_sm : StronglyMeasurable F := by
    rw [show F = ∏ i : Fin m, fun ω ↦ Real.exp (-c i * max 0 (R (t i) ω)) by ext ω; simp [F]]
    exact Finset.stronglyMeasurable_prod Finset.univ fun i _ ↦ (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.max continuous_id))).comp_stronglyMeasurable
      ((hM.stronglyAdapted (t i)).mono (ℱ.le _))
  have hF_bd : ∀ ω, ‖F ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [F]; rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)]
    exact Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc i)) (le_max_left _ _))
  exact ⟨hF_sm, hF_bd, fun x hx ↦
    have : IsProbabilityMeasure (Prob x) := hM.isProbabilityMeasure hx
    Integrable.of_bound hF_sm.aestronglyMeasurable 1 (ae_of_all _ hF_bd)⟩

private lemma condExp_prod_exp_of_isConservativeCBIFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : ProbabilityTheory.CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : ProbabilityTheory.IsConservativeCBIFamily params ℱ Prob R)
    (hcons : params.IsConservative) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t → ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ s : ℝ≥0,
        (Prob x)[fun ω ↦ ∏ i : Fin m, Real.exp (-c i * max 0 (R (s + t i) ω)) | ℱ s]
          =ᵐ[Prob x] fun ω ↦ Real.exp (-A - B * max 0 (R s ω))) := by
  intro m; induction m with
  | zero =>
    intro t _ c _; refine ⟨0, 0, le_rfl, le_rfl, fun x hx s ↦ ?_⟩
    let : IsProbabilityMeasure (Prob x) := hCBI.markov.isProbabilityMeasure hx
    simp only [Finset.univ_eq_empty, Finset.prod_empty, neg_zero, zero_mul, sub_zero, Real.exp_zero]
    exact EventuallyEq.of_eq (condExp_const (ℱ.le s) (1 : ℝ))
  | succ m ih =>
    intro t ht c hc
    let t' : Fin m → ℝ≥0 := fun j ↦ t j.succ - t 0; let c' : Fin m → ℝ := fun j ↦ c j.succ
    obtain ⟨A', B', hA', hB', ih_ce⟩ := ih t'
      (fun _ _ hij ↦ tsub_le_tsub_right (ht (Fin.le_def.mpr (Nat.succ_le_succ hij))) (t 0))
      c' fun j ↦ hc j.succ
    let c₀ : ℝ := c 0 + B'; have hc₀ : 0 ≤ c₀ := add_nonneg (hc 0) hB'
    obtain ⟨ψ, _, hψ_ode, hψ_nn, _⟩ := ProbabilityTheory.exists_unique_riccati_psi params hcons hc₀
    let A : ℝ := A' + ∫ r in (0 : ℝ)..(t 0 : ℝ), params.immigrationMechanism (ψ r)
    let B : ℝ := ψ (t 0 : ℝ)
    refine ⟨A, B, add_nonneg hA' (intervalIntegral.integral_nonneg (t 0).coe_nonneg
      fun r hr ↦ params.immigrationMechanism_nonneg (hψ_nn hr.1)), hψ_nn (t 0).coe_nonneg,
      fun x hx s ↦ ?_⟩
    let : IsProbabilityMeasure (Prob x) := hCBI.markov.isProbabilityMeasure hx
    let Z : Ω → ℝ := fun ω ↦ Real.exp (-c 0 * max 0 (R (s + t 0) ω))
    let Y : Ω → ℝ := fun ω ↦ ∏ j : Fin m, Real.exp (-c' j * max 0 (R ((s + t 0) + t' j) ω))
    have hprod_eq : (fun ω ↦ ∏ i : Fin (m + 1), Real.exp (-c i * max 0 (R (s + t i) ω))) =
        Z * Y := by
      ext ω; rw [Fin.prod_univ_succ]; dsimp only [Z, Y, Pi.mul_apply, c', t']
      congr 1; exact Finset.prod_congr rfl fun j _ ↦
        by rw [add_assoc, add_tsub_cancel_of_le (ht (Fin.zero_le j.succ))]
    have hZ_sm : StronglyMeasurable[ℱ (s + t 0)] Z := (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.max continuous_id))).comp_stronglyMeasurable
      (hCBI.markov.stronglyAdapted (s + t 0))
    obtain ⟨hY_sm, hY_bd, hY_int⟩ :=
      finsetProd_exp_sm_bd_int hCBI.markov (fun j ↦ (s + t 0) + t' j) fun j ↦ hc j.succ
    have hZY_int : Integrable (Z * Y) (Prob x) :=
      Integrable.of_bound ((hZ_sm.mono (ℱ.le _)).mul hY_sm).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          have hZ_le : Z ω ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc 0)) (le_max_left _ _))
          have hY_nn : 0 ≤ Y ω := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
          have hY_le : Y ω ≤ 1 := (Real.norm_of_nonneg hY_nn).symm.trans_le (hY_bd ω)
          rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hY_nn)]
          exact (mul_le_mul_of_nonneg_right hZ_le hY_nn).trans (by linarith))
    let g : ℝ →ᵇ ℝ := ⟨⟨fun y ↦ Real.exp (-A' - c₀ * max 0 y), by fun_prop⟩, Real.exp (-A'),
      fun y₁ y₂ ↦ by
        have hbd (y : ℝ) : Real.exp (-A' - c₀ * max 0 y) ≤ Real.exp (-A') :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hc₀ (le_max_left (0 : ℝ) y)])
        rw [Real.dist_eq, abs_le]; constructor <;>
          linarith [Real.exp_pos (-A' - c₀ * max 0 y₁), Real.exp_pos (-A' - c₀ * max 0 y₂),
            hbd y₁, hbd y₂]⟩
    have hpull : (Prob x)[Z * Y | ℱ (s + t 0)] =ᵐ[Prob x] fun ω ↦ g (R (s + t 0) ω) := by
      refine (condExp_mul_of_stronglyMeasurable_left hZ_sm hZY_int (hY_int hx)).trans ?_
      filter_upwards [ih_ce hx (s + t 0)] with ω hω
      dsimp only [Pi.mul_apply, Z, g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
      rw [hω, ← Real.exp_add]; congr 1; dsimp only [c₀]; ring
    have heval : (fun ω ↦ ∫ ω', g (R (t 0) ω') ∂(Prob (R s ω))) =ᵐ[Prob x]
        fun ω ↦ Real.exp (-A - B * max 0 (R s ω)) := by
      filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
      have hy := hω s
      have hcongr_y : (fun ω' ↦ g (R (t 0) ω')) =ᵐ[Prob (R s ω)] fun ω' ↦ Real.exp (-A') *
          Real.exp (-(0 * ∫ r in (0 : ℝ)..(t 0 : ℝ), R r.toNNReal ω') - c₀ * R (t 0) ω') := by
        filter_upwards [hCBI.markov.ae_nonneg hy] with ω' hω'
        dsimp only [g, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
        rw [max_eq_right (hω' (t 0)), zero_mul, neg_zero, zero_sub, ← Real.exp_add]; ring_nf
      rw [integral_congr_ae hcongr_y, integral_const_mul,
        hCBI.laplacePricing le_rfl hc₀ ψ (by simpa only [zero_add] using hψ_ode) hψ_nn hy (t 0),
        ← Real.exp_add, max_eq_right hy]
      congr 1; dsimp only [A, B]; ring
    rw [hprod_eq]
    exact (condExp_condExp_of_le (ℱ.mono le_self_add) (ℱ.le (s + t 0))).symm.trans
      ((condExp_congr_ae hpull).trans ((hCBI.markov.markov_condExp hx s (t 0) g).trans heval))

private lemma tendsto_riemannSum_of_isCadlag
    {x : ℝ≥0 → ℝ} (hx_cad : IsCadlag x) {s τ : ℝ≥0} (hst : s < τ) :
    let h : ℝ≥0 := τ - s
    let δ (n : ℕ) : ℝ≥0 := h / ((n + 1 : ℕ) : ℝ≥0)
    let S (n : ℕ) : ℝ := ∑ j : Fin (n + 1), (δ n : ℝ) * x (s + ((j : ℕ) + 1 : ℕ) * δ n)
    Tendsto S atTop (𝓝 (∫ r in (s : ℝ)..(τ : ℝ), x r.toNNReal)) := by
  intro h δ S
  have hh_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr (tsub_pos_of_lt hst)
  have hδ_pos (n : ℕ) : 0 < (δ n : ℝ) := div_pos hh_pos (by positivity)
  have hmul (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (δ n : ℝ) = (τ : ℝ) - (s : ℝ) := by
    dsimp only [δ, h]; rw [NNReal.coe_div, NNReal.coe_sub hst.le]; push_cast
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  let k_nat (n : ℕ) (r : ℝ) : ℕ := min n ⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊
  let q (n : ℕ) (r : ℝ) : ℝ≥0 := s + ((k_nat n r + 1 : ℕ) : ℝ≥0) * δ n
  have hk_le_n (n : ℕ) {r : ℝ} (hr : r ∈ Ico (s : ℝ) (τ : ℝ)) :
      ⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊ ≤ n := by
    rw [← Nat.lt_succ_iff, Nat.floor_lt (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le),
      div_lt_iff₀ (hδ_pos n), hmul n]; linarith [hr.2]
  have hS_eq (n : ℕ) : S n = ∫ r in Ico (s : ℝ) (τ : ℝ), x (q n r) := by
    let p (k : ℕ) : ℝ := (s : ℝ) + (k : ℝ) * (δ n : ℝ)
    have hpn : p (n + 1) = (τ : ℝ) := by dsimp only [p]; rw [hmul n]; ring
    have hp_ge (k : ℕ) : (s : ℝ) ≤ p k :=
      le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (hδ_pos n).le)
    have hp_le {k : ℕ} (hk : k < n + 1) : p (k + 1) ≤ (τ : ℝ) :=
      hpn ▸ add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hδ_pos n).le) _
    have hIco_eq : Ico (s : ℝ) (τ : ℝ) = ⋃ k ∈ Finset.range (n + 1), Ico (p k) (p (k + 1)) := by
      ext r; simp only [mem_Ico, Finset.mem_range, mem_iUnion, exists_prop]
      refine ⟨fun hr ↦ ⟨_, Nat.lt_succ_of_le (hk_le_n n hr), ?_, ?_⟩,
        fun ⟨k, hk, h1, h2⟩ ↦ ⟨(hp_ge k).trans h1, h2.trans_le (hp_le hk)⟩⟩
      · have := Nat.floor_le (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le)
        dsimp only [p]; linarith [(le_div_iff₀ (hδ_pos n)).mp this]
      · have := Nat.lt_floor_add_one ((r - (s : ℝ)) / (δ n : ℝ))
        dsimp only [p]; push_cast; linarith [(div_lt_iff₀ (hδ_pos n)).mp this]
    have hdisj : PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) fun k ↦ Ico (p k) (p (k + 1)) :=
      fun i _ j _ hij ↦ by
        rcases lt_or_gt_of_ne hij with h | h <;> refine disjoint_left.mpr fun r h1 h2 ↦ ?_
        · have : p (i + 1) ≤ p j := add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (hδ_pos n).le) _
          linarith [h1.2, h2.1]
        · have : p (j + 1) ≤ p i := add_le_add_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (hδ_pos n).le) _
          linarith [h1.1, h2.2]
    have hconst : ∀ k ∈ Finset.range (n + 1), EqOn (fun r ↦ x (q n r))
        (fun _ ↦ x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n)) (Ico (p k) (p (k + 1))) := fun k hk r hr ↦ by
      have h1 : (k : ℝ) ≤ (r - (s : ℝ)) / (δ n : ℝ) :=
        (le_div_iff₀ (hδ_pos n)).mpr (by dsimp only [p] at hr; linarith [hr.1])
      have h2 : (r - (s : ℝ)) / (δ n : ℝ) < (k : ℝ) + 1 :=
        (div_lt_iff₀ (hδ_pos n)).mpr (by dsimp only [p] at hr; push_cast at hr; linarith [hr.2])
      dsimp only [q, k_nat]
      rw [(Nat.floor_eq_iff (le_trans k.cast_nonneg h1)).mpr ⟨h1, by exact_mod_cast h2⟩,
        min_eq_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hIco_eq, integral_biUnion_finset (Finset.range (n + 1)) (fun _ _ ↦ measurableSet_Ico) hdisj
      fun k hk ↦ (integrableOn_const measure_Ico_lt_top.ne).congr_fun (hconst k hk).symm
        measurableSet_Ico]
    have hsum : ∑ k ∈ Finset.range (n + 1), ∫ r in Ico (p k) (p (k + 1)), x (q n r) =
        ∑ k ∈ Finset.range (n + 1), (δ n : ℝ) * x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [setIntegral_congr_fun measurableSet_Ico (hconst k hk), setIntegral_const,
          Real.volume_real_Ico_of_le (by dsimp only [p]; push_cast; linarith [hδ_pos n]),
          smul_eq_mul]; congr 1; dsimp only [p]; push_cast; ring
    rw [hsum, Finset.sum_range]
  have hint_eq : ∫ r in (s : ℝ)..(τ : ℝ), x r.toNNReal =
      ∫ r in Ico (s : ℝ) (τ : ℝ), x r.toNNReal := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst.le),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  obtain ⟨C, _, hC⟩ :=
    (ProbabilityTheory.isBounded_image_Iic_of_isCadlag hx_cad τ).exists_pos_norm_le
  have hfull (n : ℕ) : s + ((n + 1 : ℕ) : ℝ≥0) * δ n = τ := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hmul n]; ring
  have hq_le (n : ℕ) (r : ℝ) : q n r ≤ τ := by
    dsimp only [q, k_nat]; rw [← hfull n]; gcongr; exact min_le_left _ _
  have hlim : Tendsto (fun n ↦ ∫ r in Ico (s : ℝ) (τ : ℝ), x (q n r)) atTop
      (𝓝 (∫ r in Ico (s : ℝ) (τ : ℝ), x r.toNNReal)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) (Eventually.of_forall
      fun n ↦ ((Measurable.of_discrete (f := fun k : ℕ ↦ x (s + ((k + 1 : ℕ) : ℝ≥0) * δ n))).comp
        (Measurable.min measurable_const (Nat.measurable_floor.comp
          ((measurable_id.sub_const _).div_const _)))).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with r _
        exact hC (x (q n r)) ⟨q n r, hq_le n r, rfl⟩)
      (integrableOn_const measure_Ico_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1
    have hq_gt (n : ℕ) : r.toNNReal < q n r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]; dsimp only [q, k_nat]
      have hk_lt : (r - (s : ℝ)) / (δ n : ℝ) <
          ((⌊(r - (s : ℝ)) / (δ n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      rw [min_eq_right (hk_le_n n hr), NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
      linarith [(div_lt_iff₀ (hδ_pos n)).mp hk_lt]
    have hq_dist : Tendsto (fun n ↦ q n r) atTop (𝓝 r.toNNReal) := by
      rw [← NNReal.tendsto_coe, Real.coe_toNNReal r hr0, Metric.tendsto_atTop]
      intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hh_pos)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr
        (by simpa only [Real.coe_toNNReal r hr0] using NNReal.coe_lt_coe.mpr (hq_gt n)))]
      have hk_ge := (le_div_iff₀ (hδ_pos n)).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hr.1) (hδ_pos n).le))
      have hle_δ : (q n r : ℝ) - r ≤ (δ n : ℝ) := by
        dsimp only [q, k_nat]; rw [min_eq_right (hk_le_n n hr), NNReal.coe_add,
          NNReal.coe_mul, NNReal.coe_natCast]; push_cast; linarith
      have hδ_lt : (δ n : ℝ) < ε := by
        dsimp only [δ, h]; rw [NNReal.coe_div, NNReal.coe_sub hst.le]; push_cast
        have h1 := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by gcongr : ((N : ℝ) + 1) ≤ (n : ℝ) + 1))
          hh_pos.le
        have h2 := (mul_lt_mul_of_pos_left hN hh_pos).trans_eq (mul_div_cancel₀ ε hh_pos.ne')
        rw [show ((τ : ℝ) - (s : ℝ)) / ((n : ℝ) + 1) = (h : ℝ) * (1 / ((n : ℝ) + 1)) from by
          rw [NNReal.coe_sub hst.le]; ring]
        exact h1.trans_lt h2
      linarith
    exact (hx_cad.isRightContinuous r.toNNReal).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_dist
        (Eventually.of_forall hq_gt))
  simpa only [← hS_eq, ← hint_eq] using hlim

private lemma condExp_discount_shift_of_isConservativeCBIFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : ProbabilityTheory.CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hCBI : ProbabilityTheory.IsConservativeCBIFamily params ℱ Prob R) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ (s τ : ℝ≥0), s ≤ τ → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
      (Prob x)[fun ω ↦ Real.exp
          (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) - lam * R τ ω) | ℱ s]
        =ᵐ[Prob x]
      fun ω ↦ ∫ ω', Real.exp
          (-(∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), R r.toNNReal ω') - lam * R (τ - s) ω')
        ∂(Prob (R s ω)) := by
  intro x hx s τ hsτ lam hlam
  let : IsProbabilityMeasure (Prob x) := hCBI.markov.isProbabilityMeasure hx
  rcases eq_or_lt_of_le hsτ with rfl | hst
  · simp only [sub_self, intervalIntegral.integral_same, neg_zero, zero_sub, tsub_self]
    have hsm : StronglyMeasurable[ℱ s] (fun ω ↦ Real.exp (-(lam * R s ω))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_stronglyMeasurable
        (hCBI.markov.stronglyAdapted s)
    have hint : Integrable (fun ω ↦ Real.exp (-(lam * R s ω))) (Prob x) :=
      Integrable.of_bound (hsm.mono (ℱ.le s)).aestronglyMeasurable 1
        ((hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
          exact mul_nonneg hlam (hω s))
    refine (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) hsm hint)).trans ?_
    filter_upwards [hCBI.markov.ae_nonneg hx] with ω hω
    let : IsProbabilityMeasure (Prob (R s ω)) := hCBI.markov.isProbabilityMeasure (hω s)
    have hcongr : (fun ω' ↦ Real.exp (-(lam * R 0 ω'))) =ᵐ[Prob (R s ω)]
        fun _ ↦ Real.exp (-(lam * R s ω)) :=
      (hCBI.markov.ae_init (hω s)).mono fun _ hω' ↦ by dsimp only; rw [hω']
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  · let h : ℝ≥0 := τ - s; let δ (n : ℕ) : ℝ≥0 := h / ((n + 1 : ℕ) : ℝ≥0)
    let t_n (n : ℕ) (j : Fin (n + 1)) : ℝ≥0 := ((j : ℕ) + 1 : ℕ) * δ n
    let c_n (n : ℕ) (j : Fin (n + 1)) : ℝ := if (j : ℕ) = n then (δ n : ℝ) + lam else (δ n : ℝ)
    have ht_mono (n : ℕ) : Monotone (t_n n) := fun _ _ hij ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hij 1)) (δ n).coe_nonneg
    have hc_nn (n : ℕ) (j : Fin (n + 1)) : 0 ≤ c_n n j := by
      dsimp only [c_n]; split_ifs; exacts [add_nonneg (δ n).coe_nonneg hlam, (δ n).coe_nonneg]
    let F_n (n : ℕ) (ω : Ω) : ℝ :=
      ∏ j : Fin (n + 1), Real.exp (-c_n n j * max 0 (R (s + t_n n j) ω))
    let G_n (n : ℕ) (ω' : Ω) : ℝ :=
      ∏ j : Fin (n + 1), Real.exp (-c_n n j * max 0 (R (t_n n j) ω'))
    let F (ω : Ω) : ℝ := Real.exp (-(∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) - lam * R τ ω)
    let G (ω' : Ω) : ℝ :=
      Real.exp (-(∫ r in (0 : ℝ)..((τ : ℝ) - (s : ℝ)), R r.toNNReal ω') - lam * R h ω')
    have hcoeff_eq (n : ℕ) (x_fn : ℝ≥0 → ℝ) :
        (∏ j : Fin (n + 1), Real.exp (-c_n n j * x_fn (t_n n j))) =
        Real.exp (-(∑ j : Fin (n + 1), (δ n : ℝ) * x_fn (t_n n j)) - lam * x_fn h) := by
      rw [← Real.exp_sum]; congr 1; let j₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      have hlast : t_n n j₀ = h := by
        apply NNReal.coe_injective; dsimp only [t_n, δ, j₀]; rw [NNReal.coe_mul, NNReal.coe_div]
        push_cast; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (-c_n n j * x_fn (t_n n j)) =
          ∑ j ∈ Finset.univ.erase j₀, -((δ n : ℝ) * x_fn (t_n n j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [c_n, show (j : ℕ) ≠ n from fun hjn ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hjn)]
      rw [← Finset.add_sum_erase Finset.univ (f := fun j ↦ -c_n n j * x_fn (t_n n j))
          (Finset.mem_univ j₀), hrest,
        ← Finset.sum_neg_distrib (f := fun j ↦ (δ n : ℝ) * x_fn (t_n n j)),
        ← Finset.add_sum_erase Finset.univ (f := fun j ↦ -((δ n : ℝ) * x_fn (t_n n j)))
          (Finset.mem_univ j₀), hlast]
      dsimp only [c_n, j₀]; simp only [↓reduceIte]; ring
    have hF_tend : ∀ᵐ ω ∂(Prob x), Tendsto (fun n ↦ F_n n ω) atTop (𝓝 (F ω)) :=
      (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
        have hRS := tendsto_riemannSum_of_isCadlag (hCBI.markov.isCadlag ω) hst
        have hEq : (fun n ↦ F_n n ω) = fun n ↦ Real.exp
            (-(∑ j : Fin (n + 1), (δ n : ℝ) * R (s + t_n n j) ω) - lam * R τ ω) := funext fun n ↦ by
          dsimp only [F_n]; simp_rw [fun u ↦ max_eq_right (hω u)]
          have hsh := hcoeff_eq n (fun u ↦ R (s + u) ω)
          dsimp only [h] at hsh; rwa [add_tsub_cancel_of_le hst.le] at hsh
        rw [hEq]
        exact Real.continuous_exp.continuousAt.tendsto.comp (hRS.neg.sub_const (lam * R τ ω))
    have hG_tend : ∀ ⦃y : ℝ⦄, 0 ≤ y →
        Tendsto (fun n ↦ ∫ ω', G_n n ω' ∂(Prob y)) atTop (𝓝 (∫ ω', G ω' ∂(Prob y))) := by
      intro y hy; let : IsProbabilityMeasure (Prob y) := hCBI.markov.isProbabilityMeasure hy
      have hG_ae : ∀ᵐ ω' ∂(Prob y), Tendsto (fun n ↦ G_n n ω') atTop (𝓝 (G ω')) :=
        (hCBI.markov.ae_nonneg hy).mono fun ω' hω' ↦ by
          have hRS := tendsto_riemannSum_of_isCadlag (hCBI.markov.isCadlag ω')
            (show (0 : ℝ≥0) < h from tsub_pos_of_lt hst)
          simp only [tsub_zero, zero_add, NNReal.coe_zero] at hRS
          have hEq : (fun n ↦ G_n n ω') = fun n ↦ Real.exp
              (-(∑ j : Fin (n + 1), (δ n : ℝ) * R (t_n n j) ω') - lam * R h ω') :=
            funext fun n ↦ by
              dsimp only [G_n]; simp_rw [fun u ↦ max_eq_right (hω' u)]; exact hcoeff_eq n (R · ω')
          rw [hEq, show G ω' = Real.exp (-(∫ r in (0 : ℝ)..(h : ℝ), R r.toNNReal ω') -
              lam * R h ω') by dsimp only [G]; rw [NNReal.coe_sub hst.le]]
          exact Real.continuous_exp.continuousAt.tendsto.comp (hRS.neg.sub_const (lam * R h ω'))
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (finsetProd_exp_sm_bd_int hCBI.markov (t_n n) (hc_nn n)).1.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ (finsetProd_exp_sm_bd_int hCBI.markov (t_n n) (hc_nn n)).2.1) hG_ae
    have hAB_ex : ∀ n : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        (∀ ⦃y : ℝ⦄, 0 ≤ y → ∫ ω', G_n n ω' ∂(Prob y) = Real.exp (-A - B * y)) ∧
        ((Prob x)[F_n n | ℱ s] =ᵐ[Prob x] fun ω ↦ Real.exp (-A - B * max 0 (R s ω))) := fun n ↦ by
      obtain ⟨A, B, hA, hB, hce⟩ := condExp_prod_exp_of_isConservativeCBIFamily hCBI
        hCBI.isConservative (n + 1) (t_n n) (ht_mono n) (c_n n) (hc_nn n)
      refine ⟨A, B, hA, hB, fun y hy ↦ ?_, hce hx s⟩
      let : IsProbabilityMeasure (Prob y) := hCBI.markov.isProbabilityMeasure hy
      have hcongr_ce : (Prob y)[G_n n | ℱ 0] =ᵐ[Prob y] fun _ ↦ Real.exp (-A - B * y) := by
        filter_upwards [hce hy 0, hCBI.markov.ae_init hy] with ω' hce' hinit'
        simpa only [zero_add, G_n] using hce'.trans (by rw [hinit', max_eq_right hy])
      rw [← integral_condExp (ℱ.le 0) (f := G_n n), integral_congr_ae hcongr_ce,
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    choose A_n B_n hA_n hB_n hG_eval hF_ce using hAB_ex
    let M_n (n : ℕ) (ω : Ω) : ℝ := Real.exp (-A_n n - B_n n * max 0 (R s ω))
    have hM_meas (n : ℕ) : Measurable (M_n n) :=
      (Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul
        (continuous_const.max continuous_id)))).measurable.comp
        ((hCBI.markov.stronglyAdapted s).mono (ℱ.le s)).measurable
    have hM_tend : ∀ᵐ ω ∂(Prob x), Tendsto (fun n ↦ M_n n ω) atTop
        (𝓝 (∫ ω', G ω' ∂(Prob (R s ω)))) :=
      (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
        rw [show (fun n ↦ M_n n ω) = fun n ↦ ∫ ω', G_n n ω' ∂(Prob (R s ω)) from funext fun n ↦
          by dsimp only [M_n]; rw [max_eq_right (hω s), ← hG_eval n (hω s)]]
        exact hG_tend (hω s)
    let H : Ω → ℝ := (Prob x)[F | ℱ s]
    have hH_meas : Measurable H := (stronglyMeasurable_condExp.mono (ℱ.le s)).measurable
    have hF_sm : StronglyMeasurable F := by
      have hadp := hCBI.markov.stronglyAdapted
      have hadp_I := (hadp.isStronglyProgressive_of_isRightContinuous
        fun ω ↦ (hCBI.markov.isCadlag ω).isRightContinuous).stronglyAdapted_timeIntegral
      have hdiff (ω : Ω) : (∫ r in (s : ℝ)..(τ : ℝ), R r.toNNReal ω) =
          (∫ r in (0 : ℝ)..(τ : ℝ), R r.toNNReal ω) -
            ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω := by
        let xPath : ProbabilityTheory.SkorokhodSpace ℝ := ⟨fun u ↦ R u ω, hCBI.markov.isCadlag ω⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (xPath.intervalIntegrable 0 (s : ℝ)) (xPath.intervalIntegrable (s : ℝ) (τ : ℝ))
        dsimp only [xPath, ProbabilityTheory.SkorokhodSpace.coe_mk] at hadj; linarith
      simp_rw [F, hdiff]
      exact Real.continuous_exp.comp_stronglyMeasurable ((((hadp_I τ).mono (ℱ.le τ)).sub
        ((hadp_I s).mono (ℱ.le s))).neg.sub (((hadp τ).mono (ℱ.le τ)).const_mul _))
    have hF_bd : ∀ᵐ ω ∂(Prob x), ‖F ω‖ ≤ 1 := (hCBI.markov.ae_nonneg hx).mono fun ω hω ↦ by
      have hI := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst.le)
        fun r _ ↦ hω r.toNNReal
      dsimp only [F]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [mul_nonneg hlam (hω τ)]
    have hF_int : Integrable F (Prob x) := Integrable.of_bound hF_sm.aestronglyMeasurable 1 hF_bd
    have hFn_props (n : ℕ) : StronglyMeasurable (F_n n) ∧ (∀ ω, ‖F_n n ω‖ ≤ 1) ∧
        Integrable (F_n n) (Prob x) :=
      have hp := finsetProd_exp_sm_bd_int hCBI.markov (fun j ↦ s + t_n n j) (hc_nn n)
      ⟨hp.1, hp.2.1, hp.2.2 hx⟩
    have hL1_tend : Tendsto (fun n ↦ ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(Prob x)) atTop (𝓝 0) := by
      have hnorm_tend : Tendsto (fun n ↦ ∫ ω, ‖F_n n ω - F ω‖ ∂(Prob x)) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
          (fun n ↦ ((hFn_props n).1.sub hF_sm).norm.aestronglyMeasurable) (integrable_const 2)
          (fun n ↦ hF_bd.mono fun ω hω ↦ by
            rw [Real.norm_eq_abs, abs_norm]
            exact (norm_sub_le (F_n n ω) (F ω)).trans (by linarith [(hFn_props n).2.1 ω, hω]))
          (hF_tend.mono fun ω hω ↦ by
            simpa only [Pi.sub_apply, sub_self, norm_zero] using (hω.sub_const (F ω)).norm)
        simpa only [Pi.sub_apply, integral_const, smul_zero] using hdom
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hnorm_tend)
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hMH_eq : (fun ω ↦ ‖M_n n ω - H ω‖) =ᵐ[Prob x]
          fun ω ↦ ‖(Prob x)[F_n n - F | ℱ s] ω‖ := by
        filter_upwards [hF_ce n, condExp_sub (m := ℱ s) (hFn_props n).2.2 hF_int] with ω h1 h2
        dsimp only [M_n, H]; rw [← h1, h2, Pi.sub_apply]
      have hMH_int : Integrable (fun ω ↦ ‖M_n n ω - H ω‖) (Prob x) :=
        ((Integrable.of_bound (hM_meas n).stronglyMeasurable.aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            have hle := mul_nonneg (hB_n n) (le_max_left (0 : ℝ) (R s ω))
            dsimp only [M_n]; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by linarith [hA_n n, hle]))).sub integrable_condExp).norm
      rw [show ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(Prob x) =
          ENNReal.ofReal (∫ ω, ‖M_n n ω - H ω‖ ∂(Prob x)) from by
        rw [ofReal_integral_eq_lintegral_ofReal hMH_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
        exact lintegral_congr_ae (ae_of_all _ fun ω ↦
          (eNorm_norm _).symm.trans (Real.eNorm_eq_ofReal (norm_nonneg _)))]
      exact ENNReal.ofReal_le_ofReal (by
        rw [integral_congr_ae hMH_eq]
        simpa only [Pi.sub_apply] using integral_norm_condExp_le (F_n n - F))
    have hH'_ae : H =ᵐ[Prob x] fun ω ↦ ∫ ω', G ω' ∂(Prob (R s ω)) := by
      let H' : Ω → ℝ := fun ω ↦ ∫ ω', G ω' ∂(Prob (R s ω))
      have hfatou : ∫⁻ ω, ‖H' ω - H ω‖ₑ ∂(Prob x) ≤
          liminf (fun n ↦ ∫⁻ ω, ‖M_n n ω - H ω‖ₑ ∂(Prob x)) atTop := by
        rw [lintegral_congr_ae (hM_tend.mono fun ω hω ↦
          ((hω.sub_const (H ω)).eNorm).liminf_eq.symm)]
        exact lintegral_liminf_le fun n ↦ ((hM_meas n).sub hH_meas).eNorm
      rw [hL1_tend.liminf_eq] at hfatou
      have hae_sub : ∀ᵐ ω ∂(Prob x), ‖H' ω - H ω‖ₑ = 0 :=
        (lintegral_eq_zero_iff' (AEMeasurable.eNorm ((aemeasurable_of_tendsto_metrizable_ae atTop
          (fun n ↦ (hM_meas n).aemeasurable) hM_tend).sub hH_meas.aemeasurable))).mp
          (le_antisymm hfatou zero_le)
      filter_upwards [hae_sub] with ω hω; exact (sub_eq_zero.mp (eNorm_eq_zero.mp hω)).symm
    simpa only [H, F, G, (NNReal.coe_sub hst.le).symm] using hH'_ae

/-- **Theorem 4.1 (`\label{tw o cenach obligacji}`): Affine zero-coupon bond pricing in
$\mathbb{A}_g$ models.** -/
theorem agBondPricing_theorem (P : AgParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} (hAg : IsAgProcess P ℱ Prob R) :
    ContDiffOn ℝ 1 (agBondA P) (Ici 0) ∧
    ContDiffOn ℝ 1 (agBondB P) (Ici 0) ∧
    agBondA P 0 = 0 ∧ agBondB P 0 = 0 ∧
    ODE.IsGlobalODESolutionIci (fun _ y ↦ 1 + P.branchingMech y) 0 (agBondB P) ∧
    (∀ v ≥ 0, HasDerivWithinAt (agBondA P) (P.b * agBondB P v) (Ici 0) v) ∧
    (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T)
        ℱ (Prob x)) ∧
    (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃t T : ℝ≥0⦄, t ≤ T →
      (fun ω ↦ Real.exp (-agBondA P ((T : ℝ) - (t : ℝ)) -
          agBondB P ((T : ℝ) - (t : ℝ)) * R t ω -
          ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) =ᵐ[Prob x]
        (Prob x)[fun ω' ↦ Real.exp (-∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω') | ℱ t]) ∧
    (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      ∫ ω, Real.exp (-∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω) ∂(Prob x) =
        Real.exp (-agBondA P (T : ℝ) - agBondB P (T : ℝ) * x)) ∧
    (∀ A' B' : ℝ → ℝ, A' 0 = 0 → B' 0 = 0 →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (ProbabilityTheory.discountedBondProcess R A' B' T) ℱ (Prob x)) →
      EqOn A' (agBondA P) (Ici 0) ∧ EqOn B' (agBondB P) (Ici 0)) := by
  have hCBI := isAgProcess_iff.mp hAg
  have hB_ode_cbi : ODE.IsGlobalODESolutionIci
      (fun _ y ↦ 1 + P.toCBIParams.branchingMechanism y) 0 (agBondB P) := by
    have hode := isGlobalODESolutionIci_agBondB P
    refine ⟨hode.continuousOn, hode.apply_zero, fun v hv ↦ ?_⟩
    dsimp only; rw [P.branchingMechanism_toCBIParams (agBondB_nonneg P hv)]
    exact hode.hasDerivWithinAt hv
  have hmart_let := hCBI.martingale_discountedBondProcess_of_condExp (contDiffOn_agBondB P)
    hB_ode_cbi (agBondB_nonneg P) (condExp_discount_shift_of_isConservativeCBIFamily hCBI)
  let A_cbi : ℝ → ℝ := fun v ↦ ∫ u in (0 : ℝ)..v, P.toCBIParams.immigrationMechanism (agBondB P u)
  have hA_eq_cbi : EqOn (agBondA P) A_cbi (Ici 0) := fun v _ ↦ by
    rw [agBondA_def]; exact intervalIntegral.integral_congr fun u _ ↦
      by rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def]
  have hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T)
        ℱ (Prob x) := fun x hx T ↦ by
    have heq : ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T =
        ProbabilityTheory.discountedBondProcess R A_cbi (agBondB P) T := by
      ext t ω; by_cases ht : t ≤ T
      · simp [ProbabilityTheory.discountedBondProcess_of_le _ _ _ ht,
          hA_eq_cbi (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))]
      · simp [ProbabilityTheory.discountedBondProcess_of_gt _ _ _ (not_le.mp ht),
          hA_eq_cbi (mem_Ici.mpr le_rfl)]
    rw [heq]; exact hmart_let.2.2.2.1 hx T
  refine ⟨contDiffOn_agBondA P, contDiffOn_agBondB P, agBondA_zero P, agBondB_zero P,
    isGlobalODESolutionIci_agBondB P, fun v hv ↦ hasDerivWithinAt_agBondA P hv, hmart, ?_, ?_, ?_⟩
  · intro x hx t T ht
    have hce := (hmart hx T).condExp_ae_eq ht
    have hT_eq : ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T T =
        fun ω' ↦ Real.exp (-∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω') := by
      ext ω'; rw [ProbabilityTheory.discountedBondProcess_of_le _ _ _ le_rfl, sub_self,
        agBondA_zero, agBondB_zero, zero_mul, sub_zero, sub_zero]
    rw [hT_eq] at hce; filter_upwards [hce] with ω hω
    rw [hω, ProbabilityTheory.discountedBondProcess_of_le R (agBondA P) (agBondB P) ht ω]
    congr 1; ring
  · intro x hx T
    have hlap := hCBI.laplacePricing zero_le_one le_rfl (agBondB P) hB_ode_cbi
      (agBondB_nonneg P) hx T
    simp only [one_mul, zero_mul, sub_zero] at hlap
    rw [hlap, show (∫ s in (0 : ℝ)..(T : ℝ), P.toCBIParams.immigrationMechanism (agBondB P s)) =
      agBondA P (T : ℝ) from (hA_eq_cbi (mem_Ici.mpr T.coe_nonneg)).symm]
  · intro A' B' hA'0 hB'0 hmart'
    have hres := hCBI.eqOn_of_martingale_discountedBondProcess hB_ode_cbi (agBondB_nonneg P)
      (fun v hv ↦ show agBondA P v = _ from hA_eq_cbi hv) hA'0 hB'0 hmart'
    exact ⟨hres.1, hres.2.1⟩

/-! ### 2. Riccati Root $\lambda_0$, Inverse Function $\mathcal{G}$, and Divergence -/

/-- Positive root $\lambda_0 = \inf\{\lambda > 0 : 1 + \mathcal{R}_P(\lambda) = 0\}$ (`(4.5)`). -/
def agRiccatiRoot (P : AgParams) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ 1 + P.branchingMech lam = 0}

/-- Definitional unfolding of `agRiccatiRoot`. -/
theorem agRiccatiRoot_def (P : AgParams) :
    agRiccatiRoot P = sInf {lam : ℝ | 0 < lam ∧ 1 + P.branchingMech lam = 0} := by rfl

/-- Continuity of `P.branchingMech` on $[0, \infty)$. -/
theorem continuousOn_branchingMech (P : AgParams) : ContinuousOn P.branchingMech (Ici 0) := by
  have hsum : ContinuousOn (fun y : ℝ ↦ ∑ k : Fin P.g, P.η k * y ^ P.α k) (Ici 0) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (zero_lt_one.trans (P.hα_mem k).1).le)
  exact ((continuousOn_const.mul continuousOn_id).sub hsum).congr fun _ _ ↦ P.branchingMech_def _

/-- Classical derivative of `P.branchingMech` at $\lambda > 0$. -/
theorem hasDerivAt_branchingMech (P : AgParams) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt P.branchingMech
      (P.a - ∑ k : Fin P.g, P.η k * P.α k * lam ^ (P.α k - 1)) lam := by
  rw [show P.branchingMech = fun y : ℝ ↦ P.a * y - ∑ k : Fin P.g, P.η k * y ^ P.α k from
    funext P.branchingMech_def]
  exact (((hasDerivAt_id' lam).const_mul P.a).sub (HasDerivAt.fun_sum fun k _ ↦
    (Real.hasDerivAt_rpow_const (Or.inl hlam.ne')).const_mul (P.η k))).congr_deriv
      (by simp [mul_assoc])

private lemma strictAntiOn_derivFormula_branchingMech (P : AgParams) :
    StrictAntiOn (fun lam : ℝ ↦ P.a - ∑ k : Fin P.g, P.η k * P.α k * lam ^ (P.α k - 1))
      (Ioi 0) := fun _ hx _ _ hxy ↦
  sub_lt_sub_left (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨P.firstIdx⟩)
    fun k _ ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hx) hxy
      (sub_pos.mpr (P.hα_mem k).1)) (mul_pos (P.hη_pos k) (zero_lt_one.trans (P.hα_mem k).1)))
    P.a

private lemma tendsto_one_add_branchingMech_atBot (P : AgParams) :
    Tendsto (fun lam : ℝ ↦ 1 + P.branchingMech lam) atTop atBot := by
  let k₀ := P.firstIdx; have hα₀ : 1 < P.α k₀ := (P.hα_mem k₀).1
  have hle : ∀ lam ≥ (1 : ℝ), 1 + P.branchingMech lam ≤
      1 + lam * (P.a - P.η k₀ * lam ^ (P.α k₀ - 1)) := fun lam hlam ↦ by
    have hsum_ge := Finset.single_le_sum (f := fun k : Fin P.g ↦ P.η k * lam ^ P.α k)
      (fun k _ ↦ mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg (zero_le_one.trans hlam) _))
      (Finset.mem_univ k₀)
    have hrpow : lam ^ P.α k₀ = lam * lam ^ (P.α k₀ - 1) := by
      rw [← Real.rpow_one_add' (zero_le_one.trans hlam) (by linarith)]; ring_nf
    rw [P.branchingMech_def]
    linarith [hsum_ge, show lam * (P.a - P.η k₀ * lam ^ (P.α k₀ - 1)) =
      P.a * lam - P.η k₀ * lam ^ P.α k₀ by rw [hrpow]; ring]
  have hsub_bot : Tendsto (fun lam : ℝ ↦ P.a - P.η k₀ * lam ^ (P.α k₀ - 1)) atTop atBot :=
    tendsto_atBot.mpr fun B ↦ ((tendsto_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hα₀))
      ((P.a - B) / P.η k₀)).mono fun _ hl ↦ by linarith [(div_le_iff₀' (P.hη_pos k₀)).mp hl])
  refine tendsto_atBot_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono hle)
    (tendsto_atBot.mpr fun B ↦ (((tendsto_atBot.mp hsub_bot (min (-1) (B - 1))).and
      (eventually_ge_atTop (1 : ℝ))).mono fun lam ⟨h1, h2⟩ ↦ by nlinarith [le_min_iff.mp h1]))

private lemma derivFormula_neg_of_root (P : AgParams) {r : ℝ} (hr : 0 < r)
    (hrr : 1 + P.branchingMech r = 0) :
    P.a - ∑ k : Fin P.g, P.η k * P.α k * r ^ (P.α k - 1) < 0 := by
  by_contra hge; push Not at hge
  have hmono : StrictMonoOn (fun y : ℝ ↦ 1 + P.branchingMech y) (Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      ((continuousOn_const.add (continuousOn_branchingMech P)).mono Icc_subset_Ici_self)
      fun y hy ↦ by
        rw [interior_Icc] at hy; rw [((hasDerivAt_branchingMech P hy.1).const_add 1).deriv]
        exact hge.trans_lt (strictAntiOn_derivFormula_branchingMech P hy.1 hr hy.2)
  linarith [hmono ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr, show 1 + P.branchingMech 0 = 1 by simp, hrr]

private lemma one_add_branchingMech_neg_of_root_lt (P : AgParams) {r y : ℝ} (hr : 0 < r)
    (hrr : 1 + P.branchingMech r = 0) (hry : r < y) : 1 + P.branchingMech y < 0 := by
  have hanti : StrictAntiOn (fun u : ℝ ↦ 1 + P.branchingMech u) (Icc r y) :=
    strictAntiOn_of_deriv_neg (convex_Icc r y)
      ((continuousOn_const.add (continuousOn_branchingMech P)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr.le))) fun u hu ↦ by
      rw [interior_Icc] at hu; rw [((hasDerivAt_branchingMech P (hr.trans hu.1)).const_add 1).deriv]
      exact (strictAntiOn_derivFormula_branchingMech P hr (hr.trans hu.1) hu.1).trans
        (derivFormula_neg_of_root P hr hrr)
  linarith [hanti ⟨le_rfl, hry.le⟩ ⟨hry.le, le_rfl⟩ hry, hrr]

private lemma unique_pos_riccatiRoot (P : AgParams) :
    ∃! lam₀ : ℝ, 0 < lam₀ ∧ 1 + P.branchingMech lam₀ = 0 := by
  obtain ⟨M, hM_neg, hM_pos⟩ :=
    ((tendsto_one_add_branchingMech_atBot P).eventually (eventually_lt_atBot 0)).and
      (eventually_gt_atTop (0 : ℝ)) |>.exists
  have h0 : 1 + P.branchingMech 0 = 1 := by simp
  obtain ⟨lam₀, hmem, hroot⟩ := intermediate_value_Icc' hM_pos.le
    ((continuousOn_const.add (continuousOn_branchingMech P)).mono Icc_subset_Ici_self)
    ⟨hM_neg.le, by norm_num [h0]⟩
  have hroot' : 1 + P.branchingMech lam₀ = 0 := hroot
  have hlam₀_pos : 0 < lam₀ := lt_of_le_of_ne hmem.1 fun h ↦ by subst h; linarith [h0, hroot']
  refine ⟨lam₀, ⟨hlam₀_pos, hroot'⟩, fun r ⟨hr, hrr⟩ ↦ ?_⟩
  rcases lt_trichotomy r lam₀ with hlt | rfl | hgt
  · exact absurd hroot' (one_add_branchingMech_neg_of_root_lt P hr hrr hlt).ne
  · rfl
  · exact absurd hrr (one_add_branchingMech_neg_of_root_lt P hlam₀_pos hroot' hgt).ne

private lemma riccatiRoot_mem (P : AgParams) :
    0 < agRiccatiRoot P ∧ 1 + P.branchingMech (agRiccatiRoot P) = 0 := by
  obtain ⟨lam₀, hlam₀, huniq⟩ := unique_pos_riccatiRoot P
  have hset : {lam : ℝ | 0 < lam ∧ 1 + P.branchingMech lam = 0} = {lam₀} := by
    ext r; exact ⟨huniq r, fun h ↦ h ▸ hlam₀⟩
  rw [agRiccatiRoot_def, hset, csInf_singleton]; exact hlam₀

/-- Strict positivity $\lambda_0 > 0$ of `agRiccatiRoot P`. -/
theorem agRiccatiRoot_pos (P : AgParams) : 0 < agRiccatiRoot P := (riccatiRoot_mem P).1

/-- Root identity $1 + \mathcal{R}_P(\lambda_0) = 0$ (`(4.5)`). -/
theorem one_add_branchingMech_riccatiRoot (P : AgParams) :
    1 + P.branchingMech (agRiccatiRoot P) = 0 := (riccatiRoot_mem P).2

/-- Strict positivity $1 + \mathcal{R}_P(y) > 0$ for all $y \in [0, \lambda_0)$. -/
theorem one_add_branchingMech_pos_of_lt (P : AgParams) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < agRiccatiRoot P) : 0 < 1 + P.branchingMech y := by
  by_contra hle; push Not at hle
  have h0 : 1 + P.branchingMech 0 = 1 := by simp
  have hy_pos : 0 < y := lt_of_le_of_ne hy0 fun h ↦ by subst h; linarith [hle, h0]
  obtain ⟨r, hr_mem, hroot⟩ := intermediate_value_Icc' hy_pos.le
    ((continuousOn_const.add (continuousOn_branchingMech P)).mono Icc_subset_Ici_self)
    ⟨hle, by norm_num [h0]⟩
  have hroot' : 1 + P.branchingMech r = 0 := hroot
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by subst h; linarith [hroot', h0]
  obtain ⟨_, _, huniq⟩ := unique_pos_riccatiRoot P
  linarith [(huniq r ⟨hr_pos, hroot'⟩).trans (huniq (agRiccatiRoot P) (riccatiRoot_mem P)).symm,
    hr_mem.2]

/-- Negative derivative $\mathcal{R}_P'(\lambda_0) < 0$ at the Riccati root (`(4.5)`). -/
theorem deriv_branchingMech_riccatiRoot_neg (P : AgParams) :
    deriv P.branchingMech (agRiccatiRoot P) < 0 := by
  rw [(hasDerivAt_branchingMech P (agRiccatiRoot_pos P)).deriv]
  exact derivFormula_neg_of_root P (agRiccatiRoot_pos P) (one_add_branchingMech_riccatiRoot P)

/-- Strict negativity $1 + \mathcal{R}_P(y) < 0$ for all $y > \lambda_0$. -/
theorem one_add_branchingMech_neg_of_gt (P : AgParams) {y : ℝ}
    (hy : agRiccatiRoot P < y) : 1 + P.branchingMech y < 0 :=
  one_add_branchingMech_neg_of_root_lt P (agRiccatiRoot_pos P)
    (one_add_branchingMech_riccatiRoot P) hy

/-- Inverse bond-time function $\mathcal{G}(x) = \int_0^x (1 + \mathcal{R}_P(y))^{-1}\,\mathrm{d}y$
(`\eqref{funkcja G}`, `(4.6)`). -/
def agInvBondTime (P : AgParams) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, (1 + P.branchingMech y)⁻¹

/-- Definitional unfolding of `agInvBondTime`. -/
theorem agInvBondTime_def (P : AgParams) (x : ℝ) :
    agInvBondTime P x = ∫ y in (0 : ℝ)..x, (1 + P.branchingMech y)⁻¹ := by rfl

@[simp, grind =]
theorem agInvBondTime_zero (P : AgParams) : agInvBondTime P 0 = 0 := by
  simp [agInvBondTime_def]

/-- Power estimate `(4.7)`:
$(\lambda_0 - h)^\alpha \ge \lambda_0^\alpha - \alpha \lambda_0^{\alpha - 1} h$
for $h \in (0, \lambda_0)$ and $\alpha \in (1, 2)$. -/
theorem rpow_sub_ge_sub_mul_rpow {lam₀ h α : ℝ} (_hlam₀ : 0 < lam₀)
    (hh0 : 0 < h) (hh : h < lam₀) (hα1 : 1 < α) (_hα2 : α < 2) :
    lam₀ ^ α - α * lam₀ ^ (α - 1) * h ≤ (lam₀ - h) ^ α := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ α)
    (fun y ↦ α * y ^ (α - 1)) (sub_lt_self lam₀ hh0)
    (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (lt_of_lt_of_le (sub_pos.mpr hh) hy.1).ne')
    fun _ hy ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans (sub_pos.mpr hh) hy.1).ne')
  have hc_le :=
    Real.rpow_le_rpow (lt_trans (sub_pos.mpr hh) hc.1).le hc.2.le (sub_nonneg.mpr hα1.le)
  have hslope_le : (lam₀ ^ α - (lam₀ - h) ^ α) / h ≤ α * lam₀ ^ (α - 1) := by
    rw [show lam₀ - (lam₀ - h) = h by ring] at hslope
    rw [← hslope]; exact mul_le_mul_of_nonneg_left hc_le (zero_lt_one.trans hα1).le
  linarith [(div_le_iff₀ hh0).mp hslope_le]

private lemma rpow_sub_ge_sub_mul_rpow_of_le {lam₀ h α : ℝ} (hlam₀ : 0 < lam₀)
    (hh0 : 0 ≤ h) (hh : h ≤ lam₀) (hα1 : 1 < α) (hα2 : α < 2) :
    lam₀ ^ α - α * lam₀ ^ (α - 1) * h ≤ (lam₀ - h) ^ α := by
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos; · simp
  rcases eq_or_lt_of_le hh with hh_eq | hh_lt
  · rw [hh_eq, sub_self, Real.zero_rpow (zero_lt_one.trans hα1).ne']
    have hpow : lam₀ ^ (α - 1) * lam₀ = lam₀ ^ α := by
      rw [← Real.rpow_add_one hlam₀.ne']; simp
    rw [mul_assoc, hpow]; nlinarith [Real.rpow_pos_of_pos hlam₀ α]
  exact rpow_sub_ge_sub_mul_rpow hlam₀ hh_pos hh_lt hα1 hα2

private lemma continuousOn_inv_one_add_branchingMech (P : AgParams) :
    ContinuousOn (fun y : ℝ ↦ (1 + P.branchingMech y)⁻¹) (Ico 0 (agRiccatiRoot P)) :=
  ((continuousOn_const.add (continuousOn_branchingMech P)).mono Ico_subset_Ici_self).inv₀
    fun _ hy ↦ (one_add_branchingMech_pos_of_lt P hy.1 hy.2).ne'

/-- Comparison lower bound `(4.9)` (`\eqref{oszacowanie dla G}`) when $\alpha_1 = 2$. -/
theorem agInvBondTime_ge_of_alpha_first_eq_two (P : AgParams)
    (h2 : P.α P.firstIdx = 2) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < agRiccatiRoot P) :
    ∫ z in (agRiccatiRoot P)⁻¹..(agRiccatiRoot P - x)⁻¹,
        (-deriv P.branchingMech (agRiccatiRoot P) * z - P.η P.firstIdx)⁻¹ ≤
      agInvBondTime P x := by
  set lam₀ := agRiccatiRoot P; have hlam₀ := agRiccatiRoot_pos P
  have hinv_le : lam₀⁻¹ ≤ (lam₀ - x)⁻¹ := inv_anti₀ (sub_pos.mpr hx) (sub_le_self lam₀ hx0)
  have hinv_cont : ContinuousOn (fun z : ℝ ↦ z⁻¹) (Icc lam₀⁻¹ (lam₀ - x)⁻¹) :=
    continuousOn_inv₀.mono fun _ hz ↦ (lt_of_lt_of_le (inv_pos.mpr hlam₀) hz.1).ne'
  have hsubst : agInvBondTime P x =
      ∫ z in lam₀⁻¹..(lam₀ - x)⁻¹, ((1 + P.branchingMech (lam₀ - z⁻¹)) * z ^ 2)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun z : ℝ ↦ lam₀ - z⁻¹) (f' := fun z : ℝ ↦ (z ^ 2)⁻¹)
      (fun z hz ↦ by
        rw [uIcc_of_le hinv_le] at hz
        exact ((hasDerivAt_const z lam₀).sub (hasDerivAt_inv
          (lt_of_lt_of_le (inv_pos.mpr hlam₀) hz.1).ne')).congr_deriv (by ring))
      (by rw [uIcc_of_le hinv_le]; exact (continuousOn_pow 2).inv₀ fun _ hz ↦
          (sq_pos_of_pos (lt_of_lt_of_le (inv_pos.mpr hlam₀) hz.1)).ne')
      ((continuousOn_inv_one_add_branchingMech P).mono (by
        rw [uIcc_of_le hinv_le]; rintro _ ⟨z, hz, rfl⟩
        exact ⟨sub_nonneg.mpr (inv_le_of_inv_le₀ hlam₀ hz.1),
          sub_lt_self lam₀ (inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr hlam₀) hz.1))⟩))
    simp only [inv_inv, sub_self, sub_sub_cancel] at hcomp; rw [agInvBondTime_def, ← hcomp]
    exact intervalIntegral.integral_congr fun z _ ↦ by dsimp only [comp_apply]; rw [mul_inv]
  have hsplit (y : ℝ) : ∑ k : Fin P.g, P.η k * y ^ P.α k = P.η P.firstIdx * y ^ 2 +
      ∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * y ^ P.α k := by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ P.η k * y ^ P.α k) (Finset.mem_univ _), h2,
      Real.rpow_two]
  have hS0 : (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * lam₀ ^ P.α k) =
      1 + P.a * lam₀ - P.η P.firstIdx * lam₀ ^ 2 := by
    have hrt := one_add_branchingMech_riccatiRoot P
    rw [P.branchingMech_def, hsplit lam₀] at hrt; linarith
  have hS1 : (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * P.α k * lam₀ ^ (P.α k - 1)) =
      P.a - 2 * P.η P.firstIdx * lam₀ - deriv P.branchingMech lam₀ := by
    rw [(hasDerivAt_branchingMech P hlam₀).deriv,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ P.η k * P.α k * lam₀ ^ (P.α k - 1))
        (Finset.mem_univ _), h2, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; linarith
  have hden_le : ∀ z ∈ Icc lam₀⁻¹ (lam₀ - x)⁻¹,
      0 < (1 + P.branchingMech (lam₀ - z⁻¹)) * z ^ 2 ∧
        (1 + P.branchingMech (lam₀ - z⁻¹)) * z ^ 2 ≤
          (-deriv P.branchingMech lam₀ * z - P.η P.firstIdx) := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_lt_of_le (inv_pos.mpr hlam₀) hz.1
    have hzinv_pos : 0 < z⁻¹ := inv_pos.mpr hz_pos
    have hzinv_le : z⁻¹ ≤ lam₀ := inv_le_of_inv_le₀ hlam₀ hz.1
    refine ⟨mul_pos (one_add_branchingMech_pos_of_lt P (sub_nonneg.mpr hzinv_le)
      (sub_lt_self lam₀ hzinv_pos)) (sq_pos_of_pos hz_pos), ?_⟩
    have hz_mul_sum : z ^ 2 * ∑ k ∈ Finset.univ.erase P.firstIdx,
          P.η k * (lam₀ ^ P.α k - P.α k * lam₀ ^ (P.α k - 1) * z⁻¹) =
        z ^ 2 * (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * lam₀ ^ P.α k) -
          z * (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * P.α k * lam₀ ^ (P.α k - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hz_pos.ne']
    have hrest_ge := Finset.sum_le_sum fun k (hk : k ∈ Finset.univ.erase P.firstIdx) ↦
      mul_le_mul_of_nonneg_left (rpow_sub_ge_sub_mul_rpow_of_le hlam₀ hzinv_pos.le hzinv_le
        (P.hα_mem k).1 (P.α_lt_two_of_ne_first (Finset.mem_erase.mp hk).1)) (P.hη_pos k).le
    have hbm_le : (1 + P.branchingMech (lam₀ - z⁻¹)) * z ^ 2 ≤
        z ^ 2 * (1 + P.a * (lam₀ - z⁻¹) - P.η P.firstIdx * (lam₀ - z⁻¹) ^ 2) -
          z ^ 2 * ∑ k ∈ Finset.univ.erase P.firstIdx,
            P.η k * (lam₀ ^ P.α k - P.α k * lam₀ ^ (P.α k - 1) * z⁻¹) := by
      rw [P.branchingMech_def, hsplit (lam₀ - z⁻¹)]
      linarith [mul_le_mul_of_nonneg_left hrest_ge (sq_nonneg z)]
    have hid : z ^ 2 * (1 + P.a * (lam₀ - z⁻¹) - P.η P.firstIdx * (lam₀ - z⁻¹) ^ 2) -
          (z ^ 2 * (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * lam₀ ^ P.α k) -
            z * (∑ k ∈ Finset.univ.erase P.firstIdx, P.η k * P.α k * lam₀ ^ (P.α k - 1))) =
        (-deriv P.branchingMech lam₀ * z - P.η P.firstIdx) := by
      rw [hS0, hS1]; field_simp [hz_pos.ne']; ring
    linarith [hbm_le, hz_mul_sum, hid]
  rw [hsubst]
  refine intervalIntegral.integral_mono_on hinv_le
    (((continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).inv₀ fun z hz ↦
      ((hden_le z hz).1.trans_le (hden_le z hz).2).ne').intervalIntegrable_of_Icc hinv_le)
    (((((continuousOn_const.add (continuousOn_branchingMech P)).comp
        (continuousOn_const.sub hinv_cont) fun z hz ↦
          sub_nonneg.mpr (inv_le_of_inv_le₀ hlam₀ hz.1)).mul
      (continuousOn_pow 2)).inv₀ fun z hz ↦
        (hden_le z hz).1.ne').intervalIntegrable_of_Icc hinv_le)
    fun z hz ↦ (inv_le_inv₀ ((hden_le z hz).1.trans_le (hden_le z hz).2) (hden_le z hz).1).mpr
      (hden_le z hz).2

private lemma one_add_branchingMech_le_neg_deriv_mul (P : AgParams) {y : ℝ}
    (hy0 : 0 ≤ y) (hy : y < agRiccatiRoot P) :
    1 + P.branchingMech y ≤ (-deriv P.branchingMech (agRiccatiRoot P)) * (agRiccatiRoot P - y) := by
  set lam₀ := agRiccatiRoot P; have hlam₀ := agRiccatiRoot_pos P
  have h_open : ∀ u ∈ Ioo 0 lam₀,
      1 + P.branchingMech u ≤ (-deriv P.branchingMech lam₀) * (lam₀ - u) := fun u hu ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ 1 + P.branchingMech t)
      (fun t ↦ P.a - ∑ k : Fin P.g, P.η k * P.α k * t ^ (P.α k - 1)) hu.2
      ((continuousOn_const.add (continuousOn_branchingMech P)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu.1.le)))
      fun _ ht ↦ (hasDerivAt_branchingMech P (hu.1.trans ht.1)).const_add 1
    have hd_gt : deriv P.branchingMech lam₀ <
        P.a - ∑ k : Fin P.g, P.η k * P.α k * c ^ (P.α k - 1) :=
      (hasDerivAt_branchingMech P hlam₀).deriv ▸
        strictAntiOn_derivFormula_branchingMech P (hu.1.trans hc.1) hlam₀ hc.2
    rw [one_add_branchingMech_riccatiRoot P, zero_sub] at hslope
    linarith [(lt_div_iff₀ (sub_pos.mpr hu.2)).mp (hslope.symm ▸ hd_gt)]
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · exact le_of_tendsto_of_tendsto
      (((continuousOn_const.add (continuousOn_branchingMech P)) 0 le_rfl).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsGT hlam₀) h_open)
  · exact h_open y ⟨hy_pos, hy⟩

/-- Divergence $\lim_{x \to \lambda_0^-} \mathcal{G}(x) = +\infty$ for all `P : AgParams`. -/
theorem tendsto_agInvBondTime_nhdsLT (P : AgParams) :
    Tendsto (agInvBondTime P) (𝓝[<] (agRiccatiRoot P)) atTop := by
  set lam₀ := agRiccatiRoot P; have hlam₀ := agRiccatiRoot_pos P
  have hd_pos : 0 < -deriv P.branchingMech lam₀ :=
    neg_pos.mpr (deriv_branchingMech_riccatiRoot_neg P)
  have hbound : ∀ x ∈ Ico (0 : ℝ) lam₀,
      (-deriv P.branchingMech lam₀)⁻¹ * (Real.log lam₀ - Real.log (lam₀ - x)) ≤
        agInvBondTime P x := fun x hx ↦ by
    have hint_lhs : ContinuousOn (fun y : ℝ ↦ ((-deriv P.branchingMech lam₀) * (lam₀ - y))⁻¹)
        (Icc 0 x) := (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).inv₀
      fun _ hy ↦ (mul_pos hd_pos (sub_pos.mpr (hy.2.trans_lt hx.2))).ne'
    have hmono := intervalIntegral.integral_mono_on hx.1
      (hint_lhs.intervalIntegrable_of_Icc (μ := volume) hx.1)
      (((continuousOn_inv_one_add_branchingMech P).mono (Icc_subset_Ico_right
        hx.2)).intervalIntegrable_of_Icc (μ := volume) hx.1) fun y hy ↦
      (inv_le_inv₀ (mul_pos hd_pos (sub_pos.mpr (hy.2.trans_lt hx.2)))
        (one_add_branchingMech_pos_of_lt P hy.1 (hy.2.trans_lt hx.2))).mpr
        (one_add_branchingMech_le_neg_deriv_mul P hy.1 (hy.2.trans_lt hx.2))
    have heval : ∫ y in (0 : ℝ)..x, ((-deriv P.branchingMech lam₀) * (lam₀ - y))⁻¹ =
        (-deriv P.branchingMech lam₀)⁻¹ * (Real.log lam₀ - Real.log (lam₀ - x)) := by
      have hint_sub : IntervalIntegrable (fun y : ℝ ↦ (lam₀ - y)⁻¹) volume 0 x :=
        ((continuousOn_const.sub continuousOn_id).inv₀ fun _ (hy : _ ∈ Icc 0 x) ↦
          (sub_pos.mpr (hy.2.trans_lt hx.2)).ne').intervalIntegrable_of_Icc hx.1
      rw [show (fun y : ℝ ↦ ((-deriv P.branchingMech lam₀) * (lam₀ - y))⁻¹) =
          fun y : ℝ ↦ (-deriv P.branchingMech lam₀)⁻¹ * (lam₀ - y)⁻¹ from
          funext fun _ ↦ mul_inv _ _, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -Real.log (lam₀ - t))
          (fun y hy ↦ by
            rw [uIcc_of_le hx.1] at hy
            refine (((hasDerivAt_const y lam₀).sub (hasDerivAt_id y)).log
              (sub_pos.mpr (hy.2.trans_lt hx.2)).ne').neg.congr_deriv ?_
            dsimp only [Pi.sub_apply, id_eq]; rw [zero_sub, neg_div, neg_neg, one_div])
          hint_sub]
      simp only [sub_zero]; ring
    rwa [heval] at hmono
  have hlog_top : Tendsto (fun x : ℝ ↦
      (-deriv P.branchingMech lam₀)⁻¹ * (Real.log lam₀ - Real.log (lam₀ - x)))
      (𝓝[<] lam₀) atTop := by
    have hsub0 : Tendsto (fun x : ℝ ↦ lam₀ - x) (𝓝[<] lam₀) (𝓝 (lam₀ - lam₀)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self] at hsub0
    have hbot := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsub0, eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ sub_pos.mpr hx⟩)
    refine tendsto_atTop.mpr fun B ↦ (tendsto_atBot.mp hbot
      (Real.log lam₀ - B * (-deriv P.branchingMech lam₀))).mono fun x hx ↦ ?_
    dsimp only [Function.comp_def] at hx; rw [← div_eq_inv_mul, le_div_iff₀ hd_pos]; linarith
  exact tendsto_atTop_mono' (𝓝[<] lam₀) (eventually_of_mem (Ico_mem_nhdsLT hlam₀) hbound) hlog_top

/-- Strict monotonicity of `agInvBondTime P` on $[0, \lambda_0)$. -/
theorem strictMonoOn_agInvBondTime (P : AgParams) :
    StrictMonoOn (agInvBondTime P) (Ico 0 (agRiccatiRoot P)) := fun a ha b hb hab ↦ by
  rw [agInvBondTime_def, agInvBondTime_def, ← intervalIntegral.integral_add_adjacent_intervals
    (((continuousOn_inv_one_add_branchingMech P).mono
      (Icc_subset_Ico_right ha.2)).intervalIntegrable_of_Icc ha.1)
    (((continuousOn_inv_one_add_branchingMech P).mono
      (Icc_subset_Ico ha.1 hb.2)).intervalIntegrable_of_Icc hab.le)]
  have hpos : 0 < ∫ y in a..b, (1 + P.branchingMech y)⁻¹ := intervalIntegral.integral_pos hab
    ((continuousOn_inv_one_add_branchingMech P).mono (Icc_subset_Ico ha.1 hb.2))
    (fun _ hy ↦ (inv_pos.mpr (one_add_branchingMech_pos_of_lt P (ha.1.trans hy.1.le)
      (hy.2.trans_lt hb.2))).le)
    ⟨a, left_mem_Icc.mpr hab.le, inv_pos.mpr (one_add_branchingMech_pos_of_lt P ha.1 ha.2)⟩
  linarith

private lemma monotoneOn_agBondB_of_lt (P : AgParams) {T : ℝ}
    (hB_lt : ∀ v ∈ Icc 0 T, agBondB P v < agRiccatiRoot P) :
    MonotoneOn (agBondB P) (Icc 0 T) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    ((isGlobalODESolutionIci_agBondB P).continuousOn_Icc T)
    (fun _ hr ↦ by
      rw [interior_Icc] at hr
      exact (hasDerivAt_agBondB P hr.1).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      rw [interior_Icc] at hr; rw [(hasDerivAt_agBondB P hr.1).deriv]
      exact (one_add_branchingMech_pos_of_lt P (agBondB_nonneg P hr.1.le)
        (hB_lt r (Ioo_subset_Icc_self hr))).le

private lemma agInvBondTime_comp_agBondB_of_lt (P : AgParams) {T : ℝ} (hT : 0 ≤ T)
    (hB_lt : ∀ v ∈ Icc 0 T, agBondB P v < agRiccatiRoot P) :
    ∀ v ∈ Icc 0 T, agInvBondTime P (agBondB P v) = v := by
  let g : ℝ → ℝ := fun y ↦ (1 + P.branchingMech (max 0 (min (agBondB P T) y)))⁻¹
  have hg_cont : Continuous g := (continuousOn_inv_one_add_branchingMech P).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_lt (agRiccatiRoot_pos P)
        (lt_of_le_of_lt (min_le_left _ _) (hB_lt T ⟨hT, le_rfl⟩))⟩
  let G_ext : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, g y
  have hG_sderiv (x : ℝ) : HasStrictDerivAt G_ext (g x) x := hg_cont.integral_hasStrictDerivAt 0 x
  have hmono := monotoneOn_agBondB_of_lt P hB_lt
  have hdiff_cont : ContinuousOn (fun v : ℝ ↦ G_ext (agBondB P v) - v) (Icc 0 T) :=
    ((continuous_iff_continuousAt.mpr fun x ↦
        (hG_sderiv x).hasDerivAt.continuousAt).comp_continuousOn
      ((isGlobalODESolutionIci_agBondB P).continuousOn_Icc T)).sub continuousOn_id
  intro v hv
  have hconst := constant_of_has_deriv_right_zero (hdiff_cont.mono (Icc_subset_Icc_right hv.2))
    (fun r hr ↦ by
      have hv_le := hmono (Ico_subset_Icc_self ⟨hr.1, hr.2.trans_le hv.2⟩) ⟨hT, le_rfl⟩
        (hr.2.le.trans hv.2)
      have hBr_nn := agBondB_nonneg P hr.1
      have hcomp := (hG_sderiv (agBondB P r)).hasDerivAt.comp_hasDerivWithinAt r
        ((hasDerivWithinAt_agBondB P hr.1).mono (Ici_subset_Ici.mpr hr.1))
      rw [show g (agBondB P r) = (1 + P.branchingMech (agBondB P r))⁻¹ by
          simp [g, min_eq_right hv_le, max_eq_right hBr_nn],
        inv_mul_cancel₀ (one_add_branchingMech_pos_of_lt P hBr_nn
          (hB_lt r ⟨hr.1, hr.2.le.trans hv.2⟩)).ne'] at hcomp
      exact (hcomp.sub (hasDerivAt_id' r).hasDerivWithinAt).congr_deriv (sub_self 1))
    v ⟨hv.1, le_rfl⟩
  have hG_eq : G_ext (agBondB P v) = agInvBondTime P (agBondB P v) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (agBondB_nonneg P hv.1)] at hy
    simp [g, min_eq_right (hy.2.trans (hmono hv ⟨hT, le_rfl⟩ hv.2)), max_eq_right hy.1]
  linarith [hconst, hG_eq, show G_ext (agBondB P 0) - 0 = 0 by simp [G_ext]]

/-- Uniform strict bound $B(v) < \lambda_0$ for all $v \ge 0$. -/
theorem agBondB_lt_riccatiRoot (P : AgParams) {v : ℝ} (hv : 0 ≤ v) :
    agBondB P v < agRiccatiRoot P := by
  by_contra hge; push Not at hge; set lam₀ := agRiccatiRoot P
  let B_ext : ℝ → ℝ := fun r ↦ agBondB P (max r 0)
  have hB_cont : Continuous B_ext := (isGlobalODESolutionIci_agBondB P).continuousOn.comp_continuous
    (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  let S : Set ℝ := Icc 0 v ∩ B_ext ⁻¹' Ici lam₀
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.1⟩
  let v₀ : ℝ := sInf S
  have hv₀_mem : v₀ ∈ S := (isClosed_Icc.inter (isClosed_Ici.preimage hB_cont)).csInf_mem
    ⟨v, ⟨hv, le_rfl⟩, by simpa [B_ext, max_eq_left hv] using hge⟩ hS_bdd
  have hv₀_B : lam₀ ≤ agBondB P v₀ := by simpa [B_ext, max_eq_left hv₀_mem.1.1] using hv₀_mem.2
  have hv₀_pos : 0 < v₀ := lt_of_le_of_ne hv₀_mem.1.1 fun h0 ↦ by
    have : lam₀ ≤ agBondB P 0 := h0 ▸ hv₀_B; linarith [agBondB_zero P, agRiccatiRoot_pos P]
  have hbefore : ∀ r ∈ Ico 0 v₀, agBondB P r < lam₀ := fun r hr ↦ by
    by_contra hnot
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hv₀_mem.1.2⟩,
      by simpa [B_ext, max_eq_left hr.1] using not_lt.mp hnot⟩) hr.2
  have hcont_v₀ : Tendsto (agBondB P) (𝓝[<] v₀) (𝓝 (agBondB P v₀)) :=
    ((isGlobalODESolutionIci_agBondB P).continuousOn v₀ hv₀_mem.1.1).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hv₀_pos) Ico_subset_Ici_self))
  have hv₀_eq : agBondB P v₀ = lam₀ := le_antisymm
    (le_of_tendsto hcont_v₀
      (eventually_of_mem (Ico_mem_nhdsLT hv₀_pos) fun r hr ↦ (hbefore r hr).le))
    hv₀_B
  have hG_v₀ : Tendsto (fun r ↦ agInvBondTime P (agBondB P r)) (𝓝[<] v₀) (𝓝 v₀) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem (Ico_mem_nhdsLT hv₀_pos) fun r hr ↦
        (agInvBondTime_comp_agBondB_of_lt P hr.1
          (fun _ hu ↦ hbefore _ ⟨hu.1, hu.2.trans_lt hr.2⟩) r ⟨hr.1, le_rfl⟩).symm)
  exact not_tendsto_atTop_of_tendsto_nhds hG_v₀ ((tendsto_agInvBondTime_nhdsLT P).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨by dsimp only [lam₀] at hv₀_eq; rwa [← hv₀_eq],
        eventually_of_mem (Ico_mem_nhdsLT hv₀_pos) hbefore⟩))

/-- Exact inversion identity `(4.10)`: $\mathcal{G}(B(v)) = v$ for all $v \ge 0$. -/
theorem agInvBondTime_comp_agBondB (P : AgParams) {v : ℝ} (hv : 0 ≤ v) :
    agInvBondTime P (agBondB P v) = v :=
  agInvBondTime_comp_agBondB_of_lt P hv (fun _ hu ↦ agBondB_lt_riccatiRoot P hu.1) v ⟨hv, le_rfl⟩

/-- Strict monotonicity of `agBondB P` on $[0, \infty)$. -/
theorem strictMonoOn_agBondB (P : AgParams) : StrictMonoOn (agBondB P) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (isGlobalODESolutionIci_agBondB P).continuousOn
    fun v hv ↦ by
      rw [interior_Ici] at hv; rw [(hasDerivAt_agBondB P hv).deriv]
      exact one_add_branchingMech_pos_of_lt P (agBondB_nonneg P hv.le)
        (agBondB_lt_riccatiRoot P hv.le)

/-- Long-maturity asymptotic convergence $\lim_{v \to +\infty} B(v) = \lambda_0$. -/
theorem tendsto_agBondB_atTop (P : AgParams) :
    Tendsto (agBondB P) atTop (𝓝 (agRiccatiRoot P)) := by
  set lam₀ := agRiccatiRoot P
  have hbdd : BddAbove (range fun v : ℝ≥0 ↦ agBondB P (v : ℝ)) :=
    ⟨lam₀, by rintro _ ⟨v, rfl⟩; exact (agBondB_lt_riccatiRoot P v.coe_nonneg).le⟩
  let L : ℝ := ⨆ v : ℝ≥0, agBondB P (v : ℝ)
  have htend_real : Tendsto (agBondB P) atTop (𝓝 L) := by
    have htend_nn := tendsto_atTop_ciSup (fun a b hab ↦
      (strictMonoOn_agBondB P).monotoneOn a.coe_nonneg b.coe_nonneg
        (NNReal.coe_le_coe.mpr hab)) hbdd
    rw [Metric.tendsto_atTop] at htend_nn ⊢
    intro ε hε; obtain ⟨N, hN⟩ := htend_nn ε hε; refine ⟨(N : ℝ), fun v hv ↦ ?_⟩
    have hv0 : 0 ≤ v := N.coe_nonneg.trans hv
    simpa [Real.coe_toNNReal v hv0] using
      hN v.toNNReal (NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal v hv0]))
  suffices hL_eq : L = lam₀ by rwa [hL_eq] at htend_real
  by_contra hne
  have hL_lt := lt_of_le_of_ne (ciSup_le fun v ↦ (agBondB_lt_riccatiRoot P v.coe_nonneg).le) hne
  have hL_nn : 0 ≤ L := le_ciSup_of_le hbdd 0 (by simp)
  let V : ℝ := max 0 (agInvBondTime P L + 1); have hV_nn : 0 ≤ V := le_max_left _ _
  have hV_le : V ≤ agInvBondTime P L := by
    rw [← agInvBondTime_comp_agBondB P hV_nn]
    exact (strictMonoOn_agInvBondTime P).monotoneOn
      ⟨agBondB_nonneg P hV_nn, agBondB_lt_riccatiRoot P hV_nn⟩ ⟨hL_nn, hL_lt⟩
      (le_ciSup hbdd ⟨V, hV_nn⟩)
  linarith [le_max_right (0 : ℝ) (agInvBondTime P L + 1)]

/-! ### 3. Spot Rates, Calibration Error, and $\alpha$-CIR to CIR Embedding -/

/-- Zero-coupon bond price $P(0, v) = e^{-A(v) - B(v) r_0}$ (`\eqref{affine prices tw}`). -/
def agZeroBondPrice0 (P : AgParams) (r₀ v : ℝ) : ℝ :=
  Real.exp (-agBondA P v - agBondB P v * r₀)

/-- Definitional unfolding of `agZeroBondPrice0`. -/
theorem agZeroBondPrice0_def (P : AgParams) (r₀ v : ℝ) :
    agZeroBondPrice0 P r₀ v = Real.exp (-agBondA P v - agBondB P v * r₀) := by rfl

@[simp, grind =]
theorem agZeroBondPrice0_zero (P : AgParams) (r₀ : ℝ) : agZeroBondPrice0 P r₀ 0 = 1 := by
  simp [agZeroBondPrice0_def]

/-- Strict positivity of `agZeroBondPrice0`. -/
theorem agZeroBondPrice0_pos (P : AgParams) (r₀ v : ℝ) : 0 < agZeroBondPrice0 P r₀ v :=
  Real.exp_pos _

/-- Discount bound $P(0, v) \le 1$ when $r_0 \ge 0$ and $v \ge 0$. -/
theorem agZeroBondPrice0_le_one (P : AgParams) {r₀ v : ℝ} (hr₀ : 0 ≤ r₀) (hv : 0 ≤ v) :
    agZeroBondPrice0 P r₀ v ≤ 1 := by
  rw [agZeroBondPrice0_def, Real.exp_le_one_iff]
  linarith [agBondA_nonneg P hv, mul_nonneg (agBondB_nonneg P hv) hr₀]

/-- Model spot rate $y(T) = \frac{1}{T}\left(\frac{1}{P(0, T)} - 1\right)$ (`(4.11)`). -/
def agSpotRate (P : AgParams) (r₀ T : ℝ) : ℝ := (1 / T) * (1 / agZeroBondPrice0 P r₀ T - 1)

/-- Definitional unfolding of `agSpotRate`. -/
theorem agSpotRate_def (P : AgParams) (r₀ T : ℝ) :
    agSpotRate P r₀ T = (1 / T) * (1 / agZeroBondPrice0 P r₀ T - 1) := by rfl

/-- Nonnegativity of `agSpotRate P r₀ T` for $r_0 \ge 0$ and $T > 0$. -/
theorem agSpotRate_nonneg (P : AgParams) {r₀ T : ℝ} (hr₀ : 0 ≤ r₀) (hT : 0 < T) :
    0 ≤ agSpotRate P r₀ T :=
  agSpotRate_def P r₀ T ▸ mul_nonneg (one_div_nonneg.mpr hT.le) (sub_nonneg.mpr
    ((one_le_div (agZeroBondPrice0_pos P r₀ T)).mpr (agZeroBondPrice0_le_one P hr₀ hT.le)))

/-- Relative spot-rate calibration error (`(4.12)`). -/
def agCalibrationError {N : ℕ} (T yHat : Fin N → ℝ) (P : AgParams) (r₀ : ℝ) : ℝ :=
  ∑ i : Fin N, (agSpotRate P r₀ (T i) - yHat i) ^ 2 / (yHat i) ^ 2

/-- Definitional unfolding of `agCalibrationError`. -/
theorem agCalibrationError_def {N : ℕ} (T yHat : Fin N → ℝ) (P : AgParams) (r₀ : ℝ) :
    agCalibrationError T yHat P r₀ =
      ∑ i : Fin N, (agSpotRate P r₀ (T i) - yHat i) ^ 2 / (yHat i) ^ 2 := by rfl

/-- Nonnegativity of `agCalibrationError`. -/
theorem agCalibrationError_nonneg {N : ℕ} (T yHat : Fin N → ℝ) (P : AgParams) (r₀ : ℝ) :
    0 ≤ agCalibrationError T yHat P r₀ :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma cir_branchingMech_eq (a b d₁ : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (y : ℝ) :
    (AgParams.cir a b d₁ hb hd₁).branchingMech y = a * y - (1 / 2) * d₁ * y ^ 2 := by
  rw [AgParams.branchingMech_def]
  change a * y - ∑ _ : Fin 1, (1 / 2) * d₁ * y ^ (2 : ℝ) = _
  simp

private lemma alphaCIR_branchingMech_eq (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hα : α ∈ Ioo 1 2) (y : ℝ) :
    (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα).branchingMech y =
      a * y - (1 / 2) * d₁ * y ^ 2 - d₂ * canonicalStableConst α * y ^ α := by
  rw [AgParams.branchingMech_def]
  change a * y - ∑ k : Fin 2,
      (if (k : ℕ) = 0 then (1 / 2) * d₁ else d₂ * canonicalStableConst α) *
        y ^ (if (k : ℕ) = 0 then (2 : ℝ) else α) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero,
    Real.rpow_two]
  ring

private lemma alphaCIR_agBondB_le_cir (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hα : α ∈ Ioo 1 2) {v : ℝ} (hv : 0 ≤ v) :
    agBondB (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) v ≤
      agBondB (AgParams.cir a b d₁ hb hd₁) v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos; · simp
  let P_a := AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα
  let P_c := AgParams.cir a b d₁ hb hd₁
  let F : ℝ → ℝ → ℝ := fun _ y ↦ 1 + a * max 0 y - (1 / 2) * d₁ * (max 0 y) ^ 2
  have hF_lip : ∀ t ∈ Ioo 0 v, ∀ y₁ y₂ : ℝ, y₂ ≤ y₁ → F t y₁ - F t y₂ ≤ |a| * (y₁ - y₂) := by
    intro _ _ y₁ y₂ hy
    have hdiff_le : max 0 y₁ - max 0 y₂ ≤ y₁ - y₂ := by
      rcases le_total 0 y₁ with h1 | h1 <;> rcases le_total 0 y₂ with h2 | h2 <;>
        simp [h1, h2] <;> linarith
    have hsq_nn : 0 ≤ (1 / 2) * d₁ * ((max 0 y₁) ^ 2 - (max 0 y₂) ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [le_max_left (0 : ℝ) y₂, max_le_max_left 0 hy])
    have ha_le : a * (max 0 y₁ - max 0 y₂) ≤ |a| * (y₁ - y₂) :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr (max_le_max_left 0 hy))).trans
        (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg a))
    dsimp only [F]; linarith
  refine ODE.ode_comparison_le_of_le (abs_nonneg a)
    ((isGlobalODESolutionIci_agBondB P_a).continuousOn_Icc v)
    ((isGlobalODESolutionIci_agBondB P_c).continuousOn_Icc v)
    (fun t ht ↦ hasDerivAt_agBondB P_a ht.1) (fun t ht ↦ hasDerivAt_agBondB P_c ht.1) hF_lip
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by simp) v ⟨hv, le_rfl⟩
  · have hnn := agBondB_nonneg P_a ht.1.le
    rw [alphaCIR_branchingMech_eq a b d₁ d₂ α hb hd₁ hd₂ hα]; dsimp only [F]
    rw [max_eq_right hnn]
    linarith [mul_nonneg (mul_nonneg hd₂.le (canonicalStableConst_pos hα.1 hα.2.le).le)
      (Real.rpow_nonneg hnn α)]
  · rw [cir_branchingMech_eq a b d₁ hb hd₁]; dsimp only [F]
    rw [max_eq_right (agBondB_nonneg P_c ht.1.le)]; linarith

private lemma cir_sub_alphaCIR_agBondB_le (a b d₁ d₂ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hα : α ∈ Ioo 1 2) {V u : ℝ} (hV : 0 ≤ V) (hu : u ∈ Icc 0 V) :
    0 ≤ agBondB (AgParams.cir a b d₁ hb hd₁) u -
        agBondB (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) u ∧
      agBondB (AgParams.cir a b d₁ hb hd₁) u -
        agBondB (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) u ≤
          d₂ * (canonicalStableConst α * (agRiccatiRoot (AgParams.cir a b d₁ hb hd₁)) ^ α *
            V * Real.exp (|a| * V)) := by
  let P_a := AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα
  let P_c := AgParams.cir a b d₁ hb hd₁
  refine ⟨sub_nonneg.mpr (alphaCIR_agBondB_le_cir a b d₁ d₂ α hb hd₁ hd₂ hα hu.1), ?_⟩
  rcases eq_or_lt_of_le hV with rfl | _
  · have : u = 0 := le_antisymm hu.2 hu.1; subst this; simp
  let lam_c := agRiccatiRoot P_c; let M : ℝ := canonicalStableConst α * lam_c ^ α
  have hM_nn : 0 ≤ M := mul_nonneg (canonicalStableConst_pos hα.1 hα.2.le).le
    (Real.rpow_nonneg (agRiccatiRoot_pos P_c).le _)
  let f : ℝ → ℝ := fun t ↦ Real.exp (-|a| * t) * (agBondB P_c t - agBondB P_a t) - d₂ * M * t
  have he (t : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (-|a| * r))
      (-|a| * Real.exp (-|a| * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-|a|)).exp
  have hf_anti : AntitoneOn f (Icc 0 V) := antitoneOn_of_deriv_nonpos (convex_Icc 0 V)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((isGlobalODESolutionIci_agBondB P_c).continuousOn_Icc V).sub
        ((isGlobalODESolutionIci_agBondB P_a).continuousOn_Icc V))).sub
      (continuousOn_const.mul continuousOn_id))
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (((he t).mul ((hasDerivAt_agBondB P_c ht.1).sub (hasDerivAt_agBondB P_a ht.1))).sub
        ((hasDerivAt_id' t).const_mul (d₂ * M))).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      have hfd := ((he t).mul ((hasDerivAt_agBondB P_c ht.1).sub
        (hasDerivAt_agBondB P_a ht.1))).sub ((hasDerivAt_id' t).const_mul (d₂ * M))
      simp only [mul_one, Pi.sub_apply] at hfd; rw [show deriv f t = _ from hfd.deriv]
      set B_c := agBondB P_c t; set B_a := agBondB P_a t
      have hba_le := alphaCIR_agBondB_le_cir a b d₁ d₂ α hb hd₁ hd₂ hα ht.1.le
      have hpow_le := Real.rpow_le_rpow (agBondB_nonneg P_a ht.1.le)
        (hba_le.trans (agBondB_lt_riccatiRoot P_c ht.1.le).le) (zero_lt_one.trans hα.1).le
      have h_lin : -|a| * (B_c - B_a) +
          ((1 + P_c.branchingMech B_c) - (1 + P_a.branchingMech B_a)) ≤ d₂ * M := by
        rw [cir_branchingMech_eq, alphaCIR_branchingMech_eq]
        have hq : 0 ≤ (1 / 2) * d₁ * (B_c ^ 2 - B_a ^ 2) := mul_nonneg (by positivity)
          (by nlinarith [agBondB_nonneg P_a ht.1.le, agBondB_nonneg P_c ht.1.le])
        have ha_bd := mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr hba_le)
        have hM_bd : d₂ * canonicalStableConst α * B_a ^ α ≤ d₂ * M := by
          dsimp only [M]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le
            (canonicalStableConst_pos hα.1 hα.2.le).le) hd₂.le
        linarith
      rw [show (-|a| * Real.exp (-|a| * t)) * (B_c - B_a) + Real.exp (-|a| * t) *
          ((1 + P_c.branchingMech B_c) - (1 + P_a.branchingMech B_a)) = Real.exp (-|a| * t) *
          (-|a| * (B_c - B_a) + ((1 + P_c.branchingMech B_c) - (1 + P_a.branchingMech B_a)))
        by ring]
      have hmul_le := (mul_le_mul_of_nonneg_left h_lin (Real.exp_pos (-|a| * t)).le).trans
        (mul_le_of_le_one_left (mul_nonneg hd₂.le hM_nn) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg a)) ht.1.le)))
      linarith
  have hf0 := hf_anti ⟨le_rfl, hV⟩ hu hu.1
  simp only [f, mul_zero, Real.exp_zero, agBondB_zero, sub_self] at hf0
  have hm := mul_le_mul_of_nonneg_left (show Real.exp (-|a| * u) *
      (agBondB P_c u - agBondB P_a u) ≤ d₂ * M * u by linarith) (Real.exp_pos (|a| * u)).le
  rw [← mul_assoc, ← Real.exp_add, show |a| * u + -|a| * u = 0 by ring, Real.exp_zero,
    one_mul] at hm
  have h2 := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a)))
    (mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hd₂.le hM_nn))
    (mul_nonneg (mul_nonneg hd₂.le hM_nn) hu.1) (Real.exp_pos _).le
  linarith [hm, h2, show Real.exp (|a| * V) * (d₂ * M * V) =
    d₂ * (canonicalStableConst α * lam_c ^ α * V * Real.exp (|a| * V)) by dsimp only [M]; ring]

private lemma tendsto_of_cir_sub_le_mul {f : (d₂ : ℝ) → 0 < d₂ → ℝ} {L C : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ d₂ (hd₂ : 0 < d₂), 0 ≤ L - f d₂ hd₂ ∧ L - f d₂ hd₂ ≤ d₂ * C) :
    Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then f d₂ hd₂ else 0) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  refine eventually_of_mem (Ioo_mem_nhdsGT (div_pos hε (by positivity : 0 < C + 1)))
    fun d₂ hd₂ ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true hd₂.1), Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (hbd d₂ hd₂.1).1]
  have hlt : d₂ * C < ε := by
    rcases eq_or_lt_of_le hC with rfl | hC_pos
    · simpa using hε
    · calc d₂ * C < (ε / (C + 1)) * (C + 1) :=
          mul_lt_mul hd₂.2 (by linarith) hC_pos (div_pos hε (by positivity)).le
        _ = ε := div_mul_cancel₀ ε (by positivity)
  exact (hbd d₂ hd₂.1).2.trans_lt hlt

/-- Convergence of $\alpha$-CIR $B$ to CIR $B$ as $d_2 \to 0^+$. -/
theorem tendsto_agBondB_alphaCIR_to_cir (a b d₁ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hα : α ∈ Ioo 1 2) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then
        agBondB (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) v else 0)
      (𝓝[>] 0) (𝓝 (agBondB (AgParams.cir a b d₁ hb hd₁) v)) :=
  tendsto_of_cir_sub_le_mul (mul_nonneg (mul_nonneg (mul_nonneg (canonicalStableConst_pos hα.1
    hα.2.le).le (Real.rpow_nonneg (agRiccatiRoot_pos _).le _)) hv) (Real.exp_pos _).le)
    fun d₂ hd₂ ↦ cir_sub_alphaCIR_agBondB_le a b d₁ d₂ α hb hd₁ hd₂ hα hv ⟨hv, le_rfl⟩

/-- Convergence of $\alpha$-CIR $A$ to CIR $A$ as $d_2 \to 0^+$. -/
theorem tendsto_agBondA_alphaCIR_to_cir (a b d₁ α : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hα : α ∈ Ioo 1 2) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then
        agBondA (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) v else 0)
      (𝓝[>] 0) (𝓝 (agBondA (AgParams.cir a b d₁ hb hd₁) v)) := by
  let P_c := AgParams.cir a b d₁ hb hd₁
  let C : ℝ := b * v * (canonicalStableConst α * (agRiccatiRoot P_c) ^ α * v * Real.exp (|a| * v))
  have hC_nn : 0 ≤ C := by
    have := (canonicalStableConst_pos hα.1 hα.2.le).le
    have := Real.rpow_nonneg (agRiccatiRoot_pos P_c).le α; positivity
  refine tendsto_of_cir_sub_le_mul hC_nn fun d₂ hd₂ ↦ ?_
  let P_a := AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα
  have hcont (P : AgParams) : IntervalIntegrable (fun u ↦ b * agBondB P u) volume 0 v :=
    (continuousOn_const.mul ((isGlobalODESolutionIci_agBondB P).continuousOn_Icc
      v)).intervalIntegrable_of_Icc hv
  have hA_diff : agBondA P_c v - agBondA P_a v =
      ∫ u in (0 : ℝ)..v, b * (agBondB P_c u - agBondB P_a u) := by
    rw [agBondA_def, agBondA_def, show P_c.b = b from rfl, show P_a.b = b from rfl,
      ← intervalIntegral.integral_sub (hcont P_c) (hcont P_a)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hA_diff]
  refine ⟨intervalIntegral.integral_nonneg hv fun u hu ↦ mul_nonneg hb (sub_nonneg.mpr
      (alphaCIR_agBondB_le_cir a b d₁ d₂ α hb hd₁ hd₂ hα hu.1)), ?_⟩
  have hmono := intervalIntegral.integral_mono_on hv
    ((continuousOn_const.mul (((isGlobalODESolutionIci_agBondB P_c).continuousOn_Icc v).sub
      ((isGlobalODESolutionIci_agBondB P_a).continuousOn_Icc v))).intervalIntegrable_of_Icc
      (μ := volume) hv) (intervalIntegrable_const (μ := volume)) fun u hu ↦
    mul_le_mul_of_nonneg_left (cir_sub_alphaCIR_agBondB_le a b d₁ d₂ α hb hd₁ hd₂ hα hv hu).2 hb
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  refine hmono.trans_eq ?_; dsimp only [C]; ring

/-- Convergence of $\alpha$-CIR model spot rate `(4.11)` to CIR spot rate as $d_2 \to 0^+$. -/
theorem tendsto_agSpotRate_alphaCIR_to_cir (a b d₁ α r₀ T : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁)
    (hα : α ∈ Ioo 1 2) (hT : 0 < T) :
    Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then
        agSpotRate (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) r₀ T else 0)
      (𝓝[>] 0) (𝓝 (agSpotRate (AgParams.cir a b d₁ hb hd₁) r₀ T)) := by
  have hP0 : Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then
        agZeroBondPrice0 (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) r₀ T else 0)
      (𝓝[>] 0) (𝓝 (agZeroBondPrice0 (AgParams.cir a b d₁ hb hd₁) r₀ T)) :=
    (Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_agBondA_alphaCIR_to_cir a b d₁ α hb hd₁ hα hT.le).neg).sub
        ((tendsto_agBondB_alphaCIR_to_cir a b d₁ α hb hd₁ hα hT.le).mul_const r₀))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ (hd₂ : 0 < _) ↦
        by simp [hd₂, agZeroBondPrice0_def])
  exact ((((tendsto_const_nhds (x := (1 : ℝ))).div hP0
    (agZeroBondPrice0_pos _ _ _).ne').sub_const 1).const_mul (1 / T)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ (hd₂ : 0 < _) ↦ by simp [hd₂, agSpotRate_def])

/-- Convergence of $\alpha$-CIR calibration error `(4.12)` to CIR error as $d_2 \to 0^+$. -/
theorem tendsto_agCalibrationError_alphaCIR_to_cir {N : ℕ} (T yHat : Fin N → ℝ)
    (a b d₁ α r₀ : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (hα : α ∈ Ioo 1 2)
    (hT : ∀ i, 0 < T i) :
    Tendsto (fun d₂ : ℝ ↦ if hd₂ : 0 < d₂ then
        agCalibrationError T yHat (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) r₀ else 0)
      (𝓝[>] 0) (𝓝 (agCalibrationError T yHat (AgParams.cir a b d₁ hb hd₁) r₀)) := by
  let f (i : Fin N) (d₂ : ℝ) : ℝ := if hd₂ : 0 < d₂ then
    (agSpotRate (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) r₀ (T i) - yHat i) ^ 2 /
      (yHat i) ^ 2 else 0
  refine (tendsto_finset_sum_real Finset.univ f
    (fun i ↦ (agSpotRate (AgParams.cir a b d₁ hb hd₁) r₀ (T i) - yHat i) ^ 2 / (yHat i) ^ 2)
    fun i _ ↦ (((tendsto_agSpotRate_alphaCIR_to_cir a b d₁ α r₀ (T i) hb hd₁ hα
      (hT i)).sub_const (yHat i)).pow 2).div_const ((yHat i) ^ 2) |>.congr'
        (eventually_of_mem self_mem_nhdsWithin fun _ (hd₂ : 0 < _) ↦ by simp [f, hd₂])).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ (hd₂ : 0 < _) ↦ by
      simp [f, hd₂, agCalibrationError_def])

/-- Hence $\inf_{d_2 > 0} \mathrm{Error}(\alpha\text{-CIR}) \le \mathrm{Error}(\text{CIR})$. -/
theorem exists_alphaCIR_calibrationError_lt_cir_add {N : ℕ} (T yHat : Fin N → ℝ)
    (a b d₁ α r₀ : ℝ) (hb : 0 ≤ b) (hd₁ : 0 < d₁) (hα : α ∈ Ioo 1 2)
    (hT : ∀ i, 0 < T i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d₂ : ℝ) (hd₂ : 0 < d₂),
      agCalibrationError T yHat (AgParams.alphaCIR a b d₁ d₂ α hb hd₁ hd₂ hα) r₀ <
        agCalibrationError T yHat (AgParams.cir a b d₁ hb hd₁) r₀ + ε := by
  have hev :=
    (tendsto_agCalibrationError_alphaCIR_to_cir T yHat a b d₁ α r₀ hb hd₁ hα hT).eventually
      (gt_mem_nhds (lt_add_of_pos_right (agCalibrationError T yHat (AgParams.cir a b d₁ hb hd₁) r₀)
        hε))
  obtain ⟨d₂, hd₂_lt, hd₂_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨d₂, hd₂_pos, by simpa only [dite_eq_left_of_eq_true (eq_true hd₂_pos)] using hd₂_lt⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Subcritical $\alpha$-CIR parameter tuple
($a = -1 < 0, b = 1/2, d_1 = 1, d_2 = 1/10, \alpha = 3/2$). -/
def alphaCIRSubcriticalWitness : AgParams :=
  AgParams.alphaCIR (-1) (1 / 2) 1 (1 / 10) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)

/-- Critical $\alpha$-CIR parameter tuple ($a = 0, b = 1/2, d_1 = 1, d_2 = 1/10, \alpha = 3/2$). -/
def alphaCIRCriticalWitness : AgParams :=
  AgParams.alphaCIR 0 (1 / 2) 1 (1 / 10) (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)

/-- Joint intended-domain non-vacuity witness on `alphaCIRSubcriticalWitness` ($a = -1 < 0$). -/
theorem alphaCIRSubcriticalWitness_joint_nonvacuity :
    let P := alphaCIRSubcriticalWitness
    let r₀ : ℝ := 1
    let p : ℝ := 5 / 4
    P.a < 0 ∧ 0 < P.b ∧ P.α P.firstIdx = 2 ∧ P.α P.lastIdx = 3 / 2 ∧
    P.α P.lastIdx < 2 ∧ 0 < r₀ ∧ p ∈ Ioo 1 (P.α P.lastIdx) ∧ 0 < agRiccatiRoot P ∧
    (∀ ⦃v : ℝ⦄, 0 ≤ v → agBondB P v < agRiccatiRoot P ∧ agInvBondTime P (agBondB P v) = v) ∧
    0 < agZeroBondPrice0 P r₀ 1 ∧ 0 ≤ agSpotRate P r₀ 1 ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (Prob : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ), IsAgProcess P ℱ Prob R) ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}, IsAgProcess P ℱ Prob R →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T)
          ℱ (Prob x)) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃t T : ℝ≥0⦄, t ≤ T →
        (fun ω ↦ Real.exp (-agBondA P ((T : ℝ) - (t : ℝ)) -
            agBondB P ((T : ℝ) - (t : ℝ)) * R t ω -
            ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) =ᵐ[Prob x]
          (Prob x)[fun ω' ↦ Real.exp (-∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω') | ℱ t]) := by
  intro P r₀ p
  have hα1 : P.α P.lastIdx = 3 / 2 := by
    change (if (1 : ℕ) = 0 then (2 : ℝ) else 3 / 2) = 3 / 2; simp
  obtain ⟨Ω, mΩ, ℱ, Prob, R, _, _, hAg, _⟩ := exists_isAgProcess.{0} P
  refine ⟨by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1 / 2; norm_num,
    by change (if (0 : ℕ) = 0 then (2 : ℝ) else 3 / 2) = 2; simp, hα1,
    by rw [hα1]; norm_num, zero_lt_one, by rw [hα1]; constructor <;> norm_num [p],
    agRiccatiRoot_pos P, fun v hv ↦ ⟨agBondB_lt_riccatiRoot P hv, agInvBondTime_comp_agBondB P hv⟩,
    agZeroBondPrice0_pos P r₀ 1, agSpotRate_nonneg P zero_le_one zero_lt_one,
    ⟨Ω, mΩ, ℱ, Prob, R, hAg⟩, fun hAg' ↦
      ⟨(agBondPricing_theorem P hAg').2.2.2.2.2.2.1,
        (agBondPricing_theorem P hAg').2.2.2.2.2.2.2.1⟩⟩

/-- Joint intended-domain non-vacuity witness on `alphaCIRCriticalWitness` ($a = 0$). -/
theorem alphaCIRCriticalWitness_joint_nonvacuity :
    let P := alphaCIRCriticalWitness
    let r₀ : ℝ := 1
    let p : ℝ := 5 / 4
    P.a = 0 ∧ 0 < P.b ∧ P.α P.firstIdx = 2 ∧ P.α P.lastIdx = 3 / 2 ∧
    P.α P.lastIdx < 2 ∧ 0 < r₀ ∧ p ∈ Ioo 1 (P.α P.lastIdx) ∧ 0 < agRiccatiRoot P ∧
    (∀ ⦃v : ℝ⦄, 0 ≤ v → agBondB P v < agRiccatiRoot P ∧ agInvBondTime P (agBondB P v) = v) ∧
    0 < agZeroBondPrice0 P r₀ 1 ∧ 0 ≤ agSpotRate P r₀ 1 ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (Prob : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ), IsAgProcess P ℱ Prob R) ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}, IsAgProcess P ℱ Prob R →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (ProbabilityTheory.discountedBondProcess R (agBondA P) (agBondB P) T)
          ℱ (Prob x)) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃t T : ℝ≥0⦄, t ≤ T →
        (fun ω ↦ Real.exp (-agBondA P ((T : ℝ) - (t : ℝ)) -
            agBondB P ((T : ℝ) - (t : ℝ)) * R t ω -
            ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω)) =ᵐ[Prob x]
          (Prob x)[fun ω' ↦ Real.exp (-∫ s in (0 : ℝ)..(T : ℝ), R s.toNNReal ω') | ℱ t]) := by
  intro P r₀ p
  have hα1 : P.α P.lastIdx = 3 / 2 := by
    change (if (1 : ℕ) = 0 then (2 : ℝ) else 3 / 2) = 3 / 2; simp
  obtain ⟨Ω, mΩ, ℱ, Prob, R, _, _, hAg, _⟩ := exists_isAgProcess.{0} P
  refine ⟨rfl, by change (0 : ℝ) < 1 / 2; norm_num,
    by change (if (0 : ℕ) = 0 then (2 : ℝ) else 3 / 2) = 2; simp, hα1,
    by rw [hα1]; norm_num, zero_lt_one, by rw [hα1]; constructor <;> norm_num [p],
    agRiccatiRoot_pos P, fun v hv ↦ ⟨agBondB_lt_riccatiRoot P hv, agInvBondTime_comp_agBondB P hv⟩,
    agZeroBondPrice0_pos P r₀ 1, agSpotRate_nonneg P zero_le_one zero_lt_one,
    ⟨Ω, mΩ, ℱ, Prob, R, hAg⟩, fun hAg' ↦
      ⟨(agBondPricing_theorem P hAg').2.2.2.2.2.2.1,
        (agBondPricing_theorem P hAg').2.2.2.2.2.2.2.1⟩⟩

end Papers.arxiv_2402_07503
