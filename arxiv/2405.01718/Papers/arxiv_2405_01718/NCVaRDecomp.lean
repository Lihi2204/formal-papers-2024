module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.Operators

import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# NCVaR Reduction and Decomposition Theorem (Eq. (7) and Theorem 1)

Formalization of the decision-dependent Radon–Nikodym reduction (`\eqref{eq:ncvar_prob}`) and the
$\mathrm{NCVaR}$ Decomposition Theorem (Theorem 1) from Section 4 of Xinyi Ni and Lifeng Lai,
*Robust Risk-Sensitive Reinforcement Learning
with Conditional Value-at-Risk* (`arXiv:2405.01718v1`):

1. **Decision-dependent Radon–Nikodym reduction to $\mathrm{NCVaR}$** (`\eqref{eq:ncvar_prob}`):
   compactness attainment, measure-theoretic and finite composition of decision-dependent
   Radon–Nikodym ambiguity sets with the $\mathrm{CVaR}$ dual budget, trajectory-level and
   finite-state robust $\mathrm{CVaR}$ to $\mathrm{NCVaR}$ identities, and constant-budget
   trajectory reduction.
2. **Theorem 1 (`\label{thm:EVaRdec}`, $\mathrm{NCVaR}$ Decomposition) and confidence scaling**:
   one-step likelihood-ratio representation over `ncvarXiSet`, two-stage product decomposition
   on $S \times \Omega'$, normalized confidence scaling, and a varying-budget feasibility
   counterexample (`exists_varying_budget_empty_ncvarXiSet_fin2`).

## Main declarations

* `isGreatest_sum_mul_finNCVaRAmbiguitySet`,
  `ncvarRiskBudget_comp_le`,
  `biUnion_ncvarRiskBudget_one_rnRiskBudget`,
  `sSup_ncvarRiskBudget_one_rvExpectedShortfall_eq`,
  `sSup_ncvarRiskBudget_one_cvar_eq_ncvarTrajectoryPolicyVal`,
  `sInf_sSup_ncvarRiskBudget_one_eq_ncvarTrajectoryOptVal`,
  `biUnion_finNCVaRAmbiguitySet_one_finRnAmbiguitySet`,
  `isGreatest_finNCVaRAmbiguitySet_one_finCVaR`,
  `sSup_finNCVaRAmbiguitySet_one_finCVaR_eq_finNCVaR`,
  `ncvarTrajectoryPolicyVal_const_eq_cvarPolicyVal`,
  `ncvarTrajectoryOptVal_const_eq_cvarOptVal`.
* `finNCVaR_const_eq_sSup_ncvarXiSet`,
  `ncvarBellmanActionVal_const_eq_finNCVaR`,
  `exists_isGreatest_ncvarXiSet`,
  `finNCVaRAmbiguitySet_div_eq`,
  `isProbDist_prod_cond`,
  `mem_finNCVaRAmbiguitySet_prod_of_mem_ncvarXiSet`,
  `finNCVaR_prod_decomp`, `finNCVaR_prod_const_decomp`,
  `finNCVaR_twoStage_prod_decomp`,
  `mul_mem_Icc_of_mem_ncvarXiSet`,
  `div_mem_Icc_zero_one_of_mem_ncvarXiSet`,
  `exists_ncvarXiSet_mul_gt_one_fin2`,
  `exists_varying_budget_empty_ncvarXiSet_fin2`.

## Source correspondence

* Section 4: `\eqref{eq:ncvar_prob}` and Theorem 1.

## Formalization Notes

* In Theorem 1 and `\eqref{eq:EBO}`, for
  $\xi \in \mathcal{U}_{\mathrm{NCVaR}}(y, \kappa(x, a), P(\cdot \mid x, a))$ with
  $\kappa(x, a) > 1$, the unnormalized next-step confidence level $y \xi(x')$ takes values in
  $[0, \kappa(x, a)]$ (`mul_mem_Icc_of_mem_ncvarXiSet`) and can exceed $1$
  (`exists_ncvarXiSet_mul_gt_one_fin2`), exiting $\mathcal{Y} = (0, 1]$, whereas normalizing via
  $y' = y \xi(x') / \kappa(x, a)$ keeps the confidence domain in $[0, 1]$
  (`div_mem_Icc_zero_one_of_mem_ncvarXiSet`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

universe u

/-! ### 1. Decision-Dependent Radon–Nikodym Reduction to NCVaR -/

section DecisionDependentReduction

/-- Attainment of the supremum in `finNCVaR p α κ Z` whenever $0 < \alpha$, $\kappa \ge 0$, and
$\alpha \le \sum_\omega p(\omega) \kappa(\omega)$. -/
theorem isGreatest_sum_mul_finNCVaRAmbiguitySet {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, 0 ≤ κ ω)
    (hsum : α ≤ ∑ ω, p ω * κ ω) (Z : Ω → ℝ) :
    IsGreatest ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ)
      (finNCVaR p α κ Z) := by
  have hcomp : IsCompact ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finNCVaRAmbiguitySet p α κ) :=
    (isCompact_finNCVaRAmbiguitySet p α κ).image (by fun_prop)
  obtain ⟨m, hm⟩ := hcomp.exists_isGreatest
    ((finNCVaRAmbiguitySet_nonempty_iff hp hα hκ).mpr hsum |>.image _)
  rwa [finNCVaR_apply, hm.csSup_eq]

/-- Measure-theoretic composition of decision-dependent Radon–Nikodym ambiguity
`ncvarRiskBudget P 1 κ` with the $\mathrm{CVaR}_\alpha$ dual budget `rnRiskBudget Ptilde α⁻¹`
lands inside `ncvarRiskBudget P α κ`. -/
theorem ncvarRiskBudget_comp_le {Ω : Type*} [MeasurableSpace Ω] {P Ptilde Q : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) {κ : Ω → ℝ} (hκ : ∀ ω, 0 ≤ κ ω)
    (hPt : Ptilde ∈ ncvarRiskBudget P 1 κ) (hQ : Q ∈ rnRiskBudget Ptilde α⁻¹) :
    Q ∈ ncvarRiskBudget P α κ := by
  rw [mem_ncvarRiskBudget_iff] at hPt ⊢
  obtain ⟨_, hPtP, hrn_Pt⟩ := hPt; obtain ⟨hQ_prob, hQPt, hrn_Q⟩ := hQ
  refine ⟨hQ_prob, hQPt.trans hPtP, ?_⟩
  have hPt_eq : Ptilde = P.withDensity (Ptilde.rnDeriv P) :=
    (Measure.withDensity_rnDeriv_eq Ptilde P hPtP).symm
  have hrn_Q_aeP : ∀ᵐ ω ∂P, Ptilde.rnDeriv P ω ≠ 0 → (Q.rnDeriv Ptilde ω).toReal ≤ α⁻¹ :=
    (ae_withDensity_iff (Measure.measurable_rnDeriv Ptilde P)).mp (hPt_eq ▸ hrn_Q)
  filter_upwards [hrn_Pt, hrn_Q_aeP, (Measure.rnDeriv_mul_rnDeriv hQPt).symm]
    with ω hω_Pt hω_Q hω_mul
  rw [div_one] at hω_Pt; rw [hω_mul, Pi.mul_apply, ENNReal.toReal_mul, div_eq_inv_mul]
  by_cases hPt0 : Ptilde.rnDeriv P ω = 0
  · simp [hPt0, mul_nonneg (inv_nonneg.mpr hα.le) (hκ ω)]
  · exact mul_le_mul (hω_Q hPt0) hω_Pt ENNReal.toReal_nonneg (inv_nonneg.mpr hα.le)

/-- **Measure-theoretic composition of decision-dependent Radon–Nikodym ambiguity with the
$\mathrm{CVaR}_\alpha$ dual budget (`\eqref{eq:ncvar_prob}`)**: for any probability space
$(\Omega, P)$, $\alpha \in (0, 1]$, and budget $\kappa : \Omega \to \mathbb{R}$ satisfying
$1 \le \kappa(\omega)$ everywhere,
$$\bigcup_{\tilde{P} \in \mathrm{ncvarRiskBudget}\,P\,1\,\kappa}
\mathrm{rnRiskBudget}\,\tilde{P}\,\alpha^{-1} = \mathrm{ncvarRiskBudget}\,P\,\alpha\,\kappa.$$ -/
theorem biUnion_ncvarRiskBudget_one_rnRiskBudget {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {κ : Ω → ℝ} (hκ : ∀ ω, 1 ≤ κ ω) :
    (⋃ Ptilde ∈ ncvarRiskBudget P 1 κ, rnRiskBudget Ptilde α⁻¹) =
      ncvarRiskBudget P α κ := by
  ext Q
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨Ptilde, hPt, hQ⟩
    exact ncvarRiskBudget_comp_le hα.1 (fun ω ↦ zero_le_one.trans (hκ ω)) hPt hQ
  · intro hQ
    obtain ⟨hQ_prob, hQP, hrn_Q⟩ := mem_ncvarRiskBudget_iff.mp hQ
    let L : Ω → ℝ := fun ω ↦ α * (Q.rnDeriv P ω).toReal
    let U : Ω → ℝ := fun ω ↦ max (L ω) 1
    have hL_meas : Measurable L :=
      (Measure.measurable_rnDeriv Q P).ennreal_toReal.const_mul α
    have hU_meas : Measurable U := hL_meas.max measurable_const
    have hL_nn : ∀ ω, 0 ≤ L ω := fun ω ↦ mul_nonneg hα.1.le ENNReal.toReal_nonneg
    have hL_le_U : ∀ ω, L ω ≤ U ω := fun ω ↦ le_max_left _ _
    have h1_le_U : ∀ ω, 1 ≤ U ω := fun ω ↦ le_max_right _ _
    have hU_le_κ : ∀ᵐ ω ∂P, U ω ≤ κ ω := by
      filter_upwards [hrn_Q] with ω hω
      refine max_le ?_ (hκ ω)
      have h1 := mul_le_mul_of_nonneg_left hω hα.1.le
      dsimp only [L]; rwa [mul_div_cancel₀ _ hα.1.ne'] at h1
    have hL_int : Integrable L P := Measure.integrable_toReal_rnDeriv.const_mul α
    have hU_int : Integrable U P := hL_int.sup (integrable_const 1)
    have hiL : ∫ ω, L ω ∂P = α := by
      rw [integral_const_mul, Measure.integral_toReal_rnDeriv hQP, probReal_univ, mul_one]
    have h1_le_iU : 1 ≤ ∫ ω, U ω ∂P := by
      have h1 : ∫ ω, (1 : ℝ) ∂P ≤ ∫ ω, U ω ∂P :=
        integral_mono (integrable_const 1) hU_int h1_le_U
      simpa using h1
    rcases h1_le_iU.eq_or_lt with hU_eq | hU_lt
    · have hU_ae : (fun ω ↦ U ω - 1) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ sub_nonneg.mpr (h1_le_U ω))
          (hU_int.sub (integrable_const 1))).mp (by
            rw [integral_sub hU_int (integrable_const 1), integral_const, probReal_univ,
              smul_eq_mul, mul_one, ← hU_eq, sub_self])
      have hrn_le : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal ≤ α⁻¹ := by
        filter_upwards [hU_ae] with ω hω
        have hU1 : U ω = 1 := sub_eq_zero.mp hω
        have hL1 : L ω ≤ 1 := (hL_le_U ω).trans_eq hU1
        simpa [mul_one] using (le_inv_mul_iff₀ hα.1).mpr hL1
      exact ⟨P, self_mem_ncvarRiskBudget P zero_lt_one (fun ω ↦ by simpa using hκ ω),
        ⟨hQ_prob, hQP, hrn_le⟩⟩
    · set iU : ℝ := ∫ ω, U ω ∂P
      have hdenom : 0 < iU - α := sub_pos.mpr (hα.2.trans_lt hU_lt)
      set t : ℝ := (1 - α) / (iU - α)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.2) hdenom.le
      have h1t0 : 0 ≤ 1 - t :=
        sub_nonneg.mpr ((div_le_one hdenom).mpr (sub_le_sub_right h1_le_iU α))
      let g : Ω → ℝ := fun ω ↦ (1 - t) * L ω + t * U ω
      have hg_meas : Measurable g := (hL_meas.const_mul (1 - t)).add (hU_meas.const_mul t)
      have hg_enn_meas : Measurable fun ω ↦ ENNReal.ofReal (g ω) := hg_meas.ennreal_ofReal
      have hL_le_g : ∀ ω, L ω ≤ g ω := fun ω ↦ by
        dsimp only [g]; linarith [mul_le_mul_of_nonneg_left (hL_le_U ω) ht0]
      have hg_le_U : ∀ ω, g ω ≤ U ω := fun ω ↦ by
        dsimp only [g]; linarith [mul_le_mul_of_nonneg_left (hL_le_U ω) h1t0]
      have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ (hL_nn ω).trans (hL_le_g ω)
      have hg_int : Integrable g P := (hL_int.const_mul (1 - t)).add (hU_int.const_mul t)
      have hi_g : ∫ ω, g ω ∂P = 1 := by
        have hi1 : ∫ ω, (1 - t) * L ω ∂P = (1 - t) * α := by
          rw [integral_const_mul, hiL]
        have hi2 : ∫ ω, t * U ω ∂P = t * iU := integral_const_mul t U
        calc ∫ ω, g ω ∂P
            = ∫ ω, (1 - t) * L ω ∂P + ∫ ω, t * U ω ∂P :=
              integral_add (hL_int.const_mul (1 - t)) (hU_int.const_mul t)
          _ = (1 - t) * α + t * iU := by rw [hi1, hi2]
          _ = α + t * (iU - α) := by ring
          _ = 1 := by rw [div_mul_cancel₀ (1 - α) hdenom.ne']; ring
      let Ptilde : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (g ω)
      have hPt_univ : Ptilde Set.univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn),
          hi_g, ENNReal.ofReal_one]
      let _ : IsProbabilityMeasure Ptilde := ⟨hPt_univ⟩
      have hPtP : Ptilde ≪ P := withDensity_absolutelyContinuous _ _
      have hrn_Pt : Ptilde.rnDeriv P =ᵐ[P] fun ω ↦ ENNReal.ofReal (g ω) :=
        Measure.rnDeriv_withDensity P hg_enn_meas
      have hPt_mem : Ptilde ∈ ncvarRiskBudget P 1 κ := by
        refine mem_ncvarRiskBudget_iff.mpr ⟨‹IsProbabilityMeasure Ptilde›, hPtP, ?_⟩
        filter_upwards [hrn_Pt, hU_le_κ] with ω hω_dens hω_κ
        rw [hω_dens, ENNReal.toReal_ofReal (hg_nn ω), div_one]
        exact (hg_le_U ω).trans hω_κ
      have hQPt : Q ≪ Ptilde := by
        refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
        rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hg_enn_meas] at hPs
        have h_rn0 : ∀ᵐ ω ∂P, ω ∈ s → Q.rnDeriv P ω = 0 := by
          filter_upwards [hPs, Q.rnDeriv_lt_top P] with ω hω_g htop hωs
          have hg0 : g ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hω_g hωs)) (hg_nn ω)
          have hL0 : L ω = 0 := le_antisymm ((hL_le_g ω).trans_eq hg0) (hL_nn ω)
          have hr0 : (Q.rnDeriv P ω).toReal = 0 :=
            (mul_eq_zero.mp hL0).resolve_left hα.1.ne'
          exact (ENNReal.toReal_eq_zero_iff _).mp hr0 |>.resolve_right htop.ne
        have hQs : Q s = ∫⁻ ω in s, Q.rnDeriv P ω ∂P := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q P hQP, withDensity_apply _ hs]
        rw [hQs, setLIntegral_eq_zero_iff hs (Measure.measurable_rnDeriv Q P)]
        exact h_rn0
      have hg_pos_Pt : ∀ᵐ ω ∂Ptilde, 0 < g ω := by
        have hg0_meas : MeasurableSet ({ω | g ω = 0} : Set Ω) :=
          hg_meas (measurableSet_singleton 0)
        have hzero : Ptilde {ω | g ω = 0} = 0 := by
          change (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) {ω | g ω = 0} = 0
          rw [withDensity_apply _ hg0_meas, setLIntegral_eq_zero_iff hg0_meas hg_enn_meas]
          exact Filter.Eventually.of_forall fun ω hω ↦ by simp [Set.mem_ofPred_eq.mp hω]
        rw [ae_iff]
        have hsub : {ω | ¬ (0 < g ω)} ⊆ {ω | g ω = 0} := fun ω hω ↦
          le_antisymm (not_lt.mp hω) (hg_nn ω)
        exact le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
      have hrn_QPt : ∀ᵐ ω ∂Ptilde, (Q.rnDeriv Ptilde ω).toReal ≤ α⁻¹ := by
        filter_upwards [hPtP (Measure.rnDeriv_mul_rnDeriv (κ := P) hQPt), hPtP hrn_Pt,
          hg_pos_Pt] with ω hmul hdens hg_pos
        have h_eq : (Q.rnDeriv Ptilde ω * Ptilde.rnDeriv P ω).toReal = (Q.rnDeriv P ω).toReal :=
          congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, hdens, ENNReal.toReal_ofReal (hg_nn ω)] at h_eq
        have hle : (Q.rnDeriv Ptilde ω).toReal * g ω ≤ α⁻¹ * g ω := by
          rw [h_eq]
          calc (Q.rnDeriv P ω).toReal = α⁻¹ * L ω := by
                dsimp only [L]; rw [inv_mul_cancel_left₀ hα.1.ne']
            _ ≤ α⁻¹ * g ω := mul_le_mul_of_nonneg_left (hL_le_g ω) (inv_nonneg.mpr hα.1.le)
        exact le_of_mul_le_mul_right hle hg_pos
      exact ⟨Ptilde, hPt_mem, ⟨hQ_prob, hQPt, hrn_QPt⟩⟩

/-- **Measure-theoretic $\mathrm{NCVaR}$ reduction (`\eqref{eq:ncvar_prob}`)**: for any probability
space $(\Omega, P)$, $\alpha \in (0, 1]$, $\kappa(\omega) \ge 1$ everywhere, and bounded measurable
$Z : \Omega \to \mathbb{R}$,
$$\sup_{\tilde{P} \in \mathrm{ncvarRiskBudget}\,P\,1\,\kappa}
\mathrm{rvExpectedShortfall}\,\tilde{P}\,(1 - \alpha)\,Z =
\mathrm{ncvar}\,P\,\alpha\,\kappa\,Z.$$ -/
theorem sSup_ncvarRiskBudget_one_rvExpectedShortfall_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {κ : Ω → ℝ} (hκ : ∀ ω, 1 ≤ κ ω) {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    sSup ((fun Ptilde : Measure Ω ↦ rvExpectedShortfall Ptilde (1 - α) Z) ''
      ncvarRiskBudget P 1 κ) = ncvar P α κ Z := by
  rcases hZ_bdd with ⟨M, hZM⟩
  have hZ_le : ∀ Q : Measure Ω, IsProbabilityMeasure Q → ∫ ω, Z ω ∂Q ≤ max M 0 := fun Q _ ↦ by
    have hZ_int := (integrable_exp_mul_of_measurable_of_bdd Q 1 hZ_meas ⟨M, hZM⟩).1
    have hmono := integral_mono hZ_int (integrable_const (max M 0)) fun ω ↦
      (le_abs_self (Z ω)).trans ((hZM ω).trans (le_max_left M 0))
    simpa using hmono
  have hunion := biUnion_ncvarRiskBudget_one_rnRiskBudget (P := P) hα hκ
  have hpt_eq : ∀ Ptilde ∈ ncvarRiskBudget P 1 κ,
      rvExpectedShortfall Ptilde (1 - α) Z =
        sSup ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' rnRiskBudget Ptilde α⁻¹) :=
    fun Ptilde hPt ↦ by
      let _ : IsProbabilityMeasure Ptilde := (mem_ncvarRiskBudget_iff.mp hPt).1
      exact rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα hZ_meas ⟨M, hZM⟩
  have hP_mem : P ∈ ncvarRiskBudget P 1 κ :=
    self_mem_ncvarRiskBudget P zero_lt_one (fun ω ↦ by simpa using hκ ω)
  have hnc_ne : (ncvarRiskBudget P α κ).Nonempty := ⟨P, self_mem_ncvarRiskBudget P hα.1
    (fun ω ↦ hα.2.trans (hκ ω))⟩
  have hnc_bdd : BddAbove ((fun Q : Measure Ω ↦ ∫ ω, Z ω ∂Q) '' ncvarRiskBudget P α κ) :=
    ⟨max M 0, by rintro _ ⟨Q, hQ, rfl⟩; exact hZ_le Q (mem_ncvarRiskBudget_iff.mp hQ).1⟩
  have houter_ne : ((fun Ptilde : Measure Ω ↦ rvExpectedShortfall Ptilde (1 - α) Z) ''
      ncvarRiskBudget P 1 κ).Nonempty := ⟨_, ⟨P, hP_mem, rfl⟩⟩
  rw [ncvar_apply]
  refine le_antisymm (csSup_le houter_ne ?_) (csSup_le (hnc_ne.image _) ?_)
  · rintro _ ⟨Ptilde, hPt, rfl⟩
    dsimp only; rw [hpt_eq Ptilde hPt]
    let _ : IsProbabilityMeasure Ptilde := (mem_ncvarRiskBudget_iff.mp hPt).1
    refine csSup_le ⟨∫ ω, Z ω ∂Ptilde,
      ⟨Ptilde, self_mem_rnRiskBudget Ptilde (one_le_inv₀ hα.1 |>.mpr hα.2), rfl⟩⟩ ?_
    rintro _ ⟨Q, hQ_rn, rfl⟩
    refine le_csSup hnc_bdd ⟨Q, ?_, rfl⟩
    rw [← hunion, Set.mem_iUnion₂]; exact ⟨Ptilde, hPt, hQ_rn⟩
  · rintro _ ⟨Q, hQ_mem, rfl⟩
    rw [← hunion, Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ_rn⟩ := hQ_mem
    let _ : IsProbabilityMeasure Ptilde := (mem_ncvarRiskBudget_iff.mp hPt).1
    have hinner_bdd : BddAbove ((fun Q' : Measure Ω ↦ ∫ ω, Z ω ∂Q') '' rnRiskBudget Ptilde α⁻¹) :=
      ⟨max M 0, by rintro _ ⟨Q', hQ', rfl⟩; exact hZ_le Q' hQ'.1⟩
    have houter_bdd : BddAbove ((fun Ptilde' : Measure Ω ↦
        rvExpectedShortfall Ptilde' (1 - α) Z) '' ncvarRiskBudget P 1 κ) :=
      ⟨max M 0, by
        rintro _ ⟨Ptilde', hPt', rfl⟩
        dsimp only; rw [hpt_eq Ptilde' hPt']
        let _ := (mem_ncvarRiskBudget_iff.mp hPt').1
        refine csSup_le ⟨∫ ω, Z ω ∂Ptilde',
          ⟨Ptilde', self_mem_rnRiskBudget Ptilde' (one_le_inv₀ hα.1 |>.mpr hα.2), rfl⟩⟩ ?_
        rintro _ ⟨Q', hQ', rfl⟩; exact hZ_le Q' hQ'.1⟩
    exact (le_csSup hinner_bdd ⟨Q, hQ_rn, rfl⟩).trans ((hpt_eq Ptilde hPt).symm ▸
      le_csSup houter_bdd ⟨Ptilde, hPt, rfl⟩)

/-- **Trajectory-level Eq. (7) policy reduction (`\eqref{eq:ncvar_prob}`)**: for any trajectory
budget $\kappa : (\mathbb{N} \to S \times A) \to \mathbb{R}$ with $1 \le \kappa(\omega)$,
maximizing trajectory $\mathrm{CVaR}_\alpha$ over `ncvarRiskBudget (MDP.trajMeasure P π x₀) 1 κ`
coincides with `ncvarTrajectoryPolicyVal P C κ γ α π x₀`. -/
theorem sSup_ncvarRiskBudget_one_cvar_eq_ncvarTrajectoryPolicyVal {S A : Type u}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ : (ℕ → S × A) → ℝ} (hκ : ∀ ω, 1 ≤ κ ω)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    sSup ((fun Ptilde : Measure (ℕ → S × A) ↦
      rvExpectedShortfall Ptilde (1 - α) (MDP.discountedReturn C γ)) ''
        ncvarRiskBudget (MDP.trajMeasure P π x₀) 1 κ) =
      ncvarTrajectoryPolicyVal P C κ γ α π x₀ := by
  rw [ncvarTrajectoryPolicyVal_apply]
  exact sSup_ncvarRiskBudget_one_rvExpectedShortfall_eq hα hκ
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩

/-- **Trajectory-level Eq. (7) optimal-value reduction (`\eqref{eq:ncvar_prob}`)**. -/
theorem sInf_sSup_ncvarRiskBudget_one_eq_ncvarTrajectoryOptVal {S A : Type u}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] [Countable S] [Countable A]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ : (ℕ → S × A) → ℝ} (hκ : ∀ ω, 1 ≤ κ ω)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
      sSup ((fun Ptilde : Measure (ℕ → S × A) ↦
        rvExpectedShortfall Ptilde (1 - α) (MDP.discountedReturn C γ)) ''
          ncvarRiskBudget (MDP.trajMeasure P π x₀) 1 κ)) =
      ncvarTrajectoryOptVal P C κ γ α x₀ := by
  rw [ncvarTrajectoryOptVal_apply]
  congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [sSup_ncvarRiskBudget_one_cvar_eq_ncvarTrajectoryPolicyVal P hγ₀ hγ₁ hC hκ hα π x₀]

/-- **Exact composition of finite decision-dependent Radon–Nikodym ambiguity with the
$\mathrm{CVaR}_\alpha$ dual budget**: for any probability distribution $p : \Omega \to \mathbb{R}$,
$\alpha \in (0, 1]$, and budget $\kappa : \Omega \to \mathbb{R}$ with $1 \le \kappa(\omega)$,
$$\bigcup_{\tilde{p} \in \mathrm{finNCVaRAmbiguitySet}\,p\,1\,\kappa}
\mathrm{finRnAmbiguitySet}\,\tilde{p}\,\alpha^{-1} =
\mathrm{finNCVaRAmbiguitySet}\,p\,\alpha\,\kappa.$$ -/
theorem biUnion_finNCVaRAmbiguitySet_one_finRnAmbiguitySet {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {κ : Ω → ℝ} (hκ : ∀ ω, 1 ≤ κ ω) :
    (⋃ ptilde ∈ finNCVaRAmbiguitySet p 1 κ, finRnAmbiguitySet ptilde α⁻¹) =
      finNCVaRAmbiguitySet p α κ := by
  ext q
  simp only [Set.mem_iUnion, exists_prop, mem_finNCVaRAmbiguitySet_iff, mem_finRnAmbiguitySet_iff]
  constructor
  · rintro ⟨ptilde, ⟨_, hpt_le⟩, hq, hq_le⟩
    refine ⟨hq, fun ω ↦ (hq_le ω).trans ?_⟩
    calc α⁻¹ * ptilde ω ≤ α⁻¹ * ((κ ω / 1) * p ω) :=
          mul_le_mul_of_nonneg_left (hpt_le ω) (inv_nonneg.mpr hα.1.le)
      _ = (κ ω / α) * p ω := by ring
  · rintro ⟨hq, hq_le⟩
    let L : Ω → ℝ := fun ω ↦ α * q ω; let U : Ω → ℝ := fun ω ↦ κ ω * p ω
    have hL_nn : ∀ ω, 0 ≤ L ω := fun ω ↦ mul_nonneg hα.1.le (hq.nonneg ω)
    have hLU : ∀ ω, L ω ≤ U ω := fun ω ↦ by
      have h := mul_le_mul_of_nonneg_left (hq_le ω) hα.1.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hα.1.ne'] at h
    have hsumL : ∑ ω, L ω = α := by dsimp only [L]; rw [← Finset.mul_sum, hq.sum_eq_one, mul_one]
    have hsumU_ge : 1 ≤ ∑ ω, U ω := by
      rw [← hp.sum_eq_one]
      exact Finset.sum_le_sum fun ω _ ↦ le_mul_of_one_le_left (hp.nonneg ω) (hκ ω)
    rcases (hα.2.trans hsumU_ge).eq_or_lt with hU_eq | hU_lt
    · have hα1 : α = 1 := le_antisymm hα.2 (hsumU_ge.trans_eq hU_eq.symm)
      subst hα1; exact ⟨q, ⟨hq, fun ω ↦ by simpa using hq_le ω⟩, hq, fun ω ↦ by simp⟩
    · have hdenom : 0 < (∑ ω, U ω) - α := sub_pos.mpr hU_lt
      let t : ℝ := (1 - α) / ((∑ ω, U ω) - α)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.2) hdenom.le
      have h1t0 : 0 ≤ 1 - t :=
        sub_nonneg.mpr ((div_le_one hdenom).mpr (sub_le_sub_right hsumU_ge α))
      let ptilde : Ω → ℝ := fun ω ↦ (1 - t) * L ω + t * U ω
      have hL_le_pt : ∀ ω, L ω ≤ ptilde ω := fun ω ↦ by
        dsimp only [ptilde]; linarith [mul_le_mul_of_nonneg_left (hLU ω) ht0]
      have hpt_le_U : ∀ ω, ptilde ω ≤ U ω := fun ω ↦ by
        dsimp only [ptilde]; linarith [mul_le_mul_of_nonneg_left (hLU ω) h1t0]
      have hpt_prob : IsProbDist ptilde := by
        refine ⟨fun ω ↦ (hL_nn ω).trans (hL_le_pt ω), ?_⟩
        have hsum1 : ∑ ω, (1 - t) * L ω = (1 - t) * ∑ ω, L ω := (Finset.mul_sum _ _ _).symm
        have hsum2 : ∑ ω, t * U ω = t * ∑ ω, U ω := (Finset.mul_sum _ _ _).symm
        calc ∑ ω, ptilde ω = (1 - t) * (∑ ω, L ω) + t * (∑ ω, U ω) := by
              dsimp only [ptilde]; rw [Finset.sum_add_distrib, hsum1, hsum2]
          _ = (1 - t) * α + t * ((∑ ω, U ω) - α) + t * α := by rw [hsumL]; ring
          _ = 1 := by rw [div_mul_cancel₀ (1 - α) hdenom.ne']; ring
      exact ⟨ptilde, ⟨hpt_prob, fun ω ↦ by simpa [U] using hpt_le_U ω⟩, hq,
        fun ω ↦ (le_inv_mul_iff₀ hα.1).mpr (hL_le_pt ω)⟩

/-- **Decision-dependent robust discrete $\mathrm{CVaR}$ equivalence (`IsGreatest` form)**:
maximizing $\mathrm{finCVaR}\,\tilde{p}\,(1 - \alpha)\,Z$ over the decision-dependent Radon–Nikodym
ambiguity set $\mathrm{finNCVaRAmbiguitySet}\,p\,1\,\kappa$ attains
$\mathrm{finNCVaR}\,p\,\alpha\,\kappa\,Z$. -/
theorem isGreatest_finNCVaRAmbiguitySet_one_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {κ : Ω → ℝ} (hκ : ∀ ω, 1 ≤ κ ω) (Z : Ω → ℝ) :
    IsGreatest
      ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - α) Z) '' finNCVaRAmbiguitySet p 1 κ)
      (finNCVaR p α κ Z) := by
  have hsum : α ≤ ∑ ω, p ω * κ ω := by
    calc α ≤ 1 := hα.2
      _ = ∑ ω, p ω := hp.sum_eq_one.symm
      _ ≤ ∑ ω, p ω * κ ω :=
          Finset.sum_le_sum fun ω _ ↦ le_mul_of_one_le_right (hp.nonneg ω) (hκ ω)
  have hgreat := isGreatest_sum_mul_finNCVaRAmbiguitySet hp hα.1
    (fun ω ↦ zero_le_one.trans (hκ ω)) hsum Z
  have hunion := biUnion_finNCVaRAmbiguitySet_one_finRnAmbiguitySet hp hα hκ
  have hpt_eq : ∀ ptilde ∈ finNCVaRAmbiguitySet p 1 κ,
      finCVaR ptilde (1 - α) Z =
        sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finRnAmbiguitySet ptilde α⁻¹) :=
    fun ptilde hpt ↦ by
      have hpt_prob : IsProbDist ptilde := (mem_finNCVaRAmbiguitySet_iff.mp hpt).1
      have h1 := finNCVaR_const_eq_finCVaR hpt_prob 1 hα.1 hα.2 Z
      have hset : finNCVaRAmbiguitySet ptilde α (fun _ ↦ 1) = finRnAmbiguitySet ptilde α⁻¹ := by
        ext q; simp [div_eq_inv_mul]
      rw [div_one] at h1; rw [← h1, finNCVaR_apply, hset]
  have hpt_le : ∀ ptilde ∈ finNCVaRAmbiguitySet p 1 κ,
      finCVaR ptilde (1 - α) Z ≤ finNCVaR p α κ Z := fun ptilde hpt_mem ↦ by
    have hpt_prob : IsProbDist ptilde := (mem_finNCVaRAmbiguitySet_iff.mp hpt_mem).1
    rw [hpt_eq ptilde hpt_mem]
    refine csSup_le ⟨∑ ω, ptilde ω * Z ω, ptilde,
      self_mem_finRnAmbiguitySet hpt_prob (one_le_inv₀ hα.1 |>.mpr hα.2), rfl⟩ ?_
    rintro _ ⟨q', hq'_rn, rfl⟩; refine hgreat.2 ⟨q', ?_, rfl⟩
    rw [← hunion, Set.mem_iUnion₂]; exact ⟨ptilde, hpt_mem, hq'_rn⟩
  refine ⟨?_, by rintro _ ⟨ptilde, hpt_mem, rfl⟩; exact hpt_le ptilde hpt_mem⟩
  obtain ⟨q, hq_mem, hq_val⟩ := hgreat.1; dsimp only at hq_val
  rw [← hunion, Set.mem_iUnion₂] at hq_mem; obtain ⟨ptilde, hpt_mem, hq_rn⟩ := hq_mem
  refine ⟨ptilde, hpt_mem, le_antisymm (hpt_le ptilde hpt_mem) ?_⟩
  dsimp only; rw [← hq_val, hpt_eq ptilde hpt_mem]
  have hset : finRnAmbiguitySet ptilde α⁻¹ = finNCVaRAmbiguitySet ptilde α (fun _ ↦ 1) := by
    ext q'; simp [div_eq_inv_mul]
  have hcomp : IsCompact ((fun q' : Ω → ℝ ↦ ∑ ω, q' ω * Z ω) ''
      finRnAmbiguitySet ptilde α⁻¹) := by
    rw [hset]; exact (isCompact_finNCVaRAmbiguitySet ptilde α (fun _ ↦ 1)).image (by fun_prop)
  exact le_csSup hcomp.bddAbove ⟨q, hq_rn, rfl⟩

/-- **Decision-dependent robust discrete $\mathrm{CVaR}$ equivalence (`sSup` form)**:
$$\sup_{\tilde{p} \in \mathrm{finNCVaRAmbiguitySet}\,p\,1\,\kappa}
\mathrm{finCVaR}\,\tilde{p}\,(1 - \alpha)\,Z = \mathrm{finNCVaR}\,p\,\alpha\,\kappa\,Z.$$ -/
theorem sSup_finNCVaRAmbiguitySet_one_finCVaR_eq_finNCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {κ : Ω → ℝ} (hκ : ∀ ω, 1 ≤ κ ω) (Z : Ω → ℝ) :
    sSup ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - α) Z) '' finNCVaRAmbiguitySet p 1 κ) =
      finNCVaR p α κ Z :=
  (isGreatest_finNCVaRAmbiguitySet_one_finCVaR hp hα hκ Z).csSup_eq

/-- With a constant trajectory budget $\kappa \equiv K$ satisfying $0 < \alpha \le K$,
`ncvarTrajectoryPolicyVal` reduces to `cvarPolicyVal` at confidence level $\alpha / K$. -/
theorem ncvarTrajectoryPolicyVal_const_eq_cvarPolicyVal {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (P : S → A → PMF S) {C : S → A → ℝ}
    {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (K : ℝ) {α : ℝ} (hα : 0 < α) (hK : α ≤ K) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ncvarTrajectoryPolicyVal P C (fun _ ↦ K) γ α π x₀ =
      cvarPolicyVal P C γ (α / K) π x₀ := by
  rw [ncvarTrajectoryPolicyVal_apply, cvarPolicyVal_apply]
  exact ncvar_const_eq_rvExpectedShortfall K hα hK
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩

/-- With a constant trajectory budget $\kappa \equiv K$ satisfying $0 < \alpha \le K$,
`ncvarTrajectoryOptVal` reduces to `cvarOptVal` at confidence level $\alpha / K$. -/
theorem ncvarTrajectoryOptVal_const_eq_cvarOptVal {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] (P : S → A → PMF S) {C : S → A → ℝ}
    {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (K : ℝ) {α : ℝ} (hα : 0 < α) (hK : α ≤ K) (x₀ : S) :
    ncvarTrajectoryOptVal P C (fun _ ↦ K) γ α x₀ =
      cvarOptVal P C γ (α / K) x₀ := by
  rw [ncvarTrajectoryOptVal_apply, cvarOptVal_apply]
  congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [ncvarTrajectoryPolicyVal_const_eq_cvarPolicyVal P hγ₀ hγ₁ hC K hα hK π x₀]

end DecisionDependentReduction

/-! ### 2. Theorem 1: NCVaR Decomposition and Confidence-Domain Scaling -/

section NCVaRDecomposition

/-- One-step likelihood-ratio representation of `finNCVaR` with constant budget $\kappa_{x,a}$ in
terms of `ncvarXiSet y κxa p`. -/
theorem finNCVaR_const_eq_sSup_ncvarXiSet {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsProbDist p) (y κxa : ℝ) (v : S → ℝ) :
    finNCVaR p y (fun _ ↦ κxa) v =
      sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * v x' * p x') '' ncvarXiSet y κxa p) := by
  rw [finNCVaR_apply]
  congr 1; ext val; simp only [Set.mem_image, mem_finNCVaRAmbiguitySet_iff, mem_ncvarXiSet_iff]
  constructor
  · rintro ⟨q, ⟨hq, hq_le⟩, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hq.exists_pos
    have hpx₀_pos : 0 < p x₀ := by
      by_contra! hp0
      have hp_eq0 : p x₀ = 0 := le_antisymm hp0 (hp.nonneg x₀)
      linarith [(hq_le x₀).trans_eq (by rw [hp_eq0, mul_zero])]
    have hκy_nn : 0 ≤ κxa / y :=
      nonneg_of_mul_nonneg_left (hx₀.trans_le (hq_le x₀)).le hpx₀_pos
    let ξ : S → ℝ := fun x' ↦ if p x' = 0 then 0 else q x' / p x'
    have hξp : ∀ x', ξ x' * p x' = q x' := fun x' ↦ by
      dsimp only [ξ]; split_ifs with hp0
      · rw [zero_mul, le_antisymm ((hq_le x').trans_eq (by rw [hp0, mul_zero])) (hq.nonneg x')]
      · exact div_mul_cancel₀ (q x') hp0
    refine ⟨ξ, ⟨fun x' ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [ξ]; split_ifs with hp0
      · exact ⟨le_rfl, hκy_nn⟩
      · have hp_pos : 0 < p x' := lt_of_le_of_ne (hp.nonneg x') (Ne.symm hp0)
        exact ⟨div_nonneg (hq.nonneg x') hp_pos.le, (div_le_iff₀ hp_pos).mpr (hq_le x')⟩
    · rw [Finset.sum_congr rfl fun x' _ ↦ hξp x', hq.sum_eq_one]
    · exact Finset.sum_congr rfl fun x' _ ↦ by rw [← hξp x']; ring
  · rintro ⟨ξ, ⟨hξ_bounds, hξ_sum⟩, rfl⟩
    refine ⟨fun x' ↦ ξ x' * p x', ⟨⟨fun x' ↦ mul_nonneg (hξ_bounds x').1 (hp.nonneg x'), hξ_sum⟩,
      fun x' ↦ mul_le_mul_of_nonneg_right (hξ_bounds x').2 (hp.nonneg x')⟩,
      Finset.sum_congr rfl fun x' _ ↦ by ring⟩

/-- When the next-state value function is independent of the confidence level,
`ncvarBellmanActionVal` coincides with
$C(x, a) + \gamma\,\mathrm{finNCVaR}(P(\cdot \mid x, a), y, \kappa(x, a), v)$. -/
theorem ncvarBellmanActionVal_const_eq_finNCVaR {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (v : S → ℝ) (x : S) (y : ℝ) (a : A) :
    ncvarBellmanActionVal P C κ γ (fun x' _ ↦ v x') x y a =
      C x a + γ * finNCVaR (P x a).toProbDist y (fun _ ↦ κ x a) v := by
  rw [ncvarBellmanActionVal_apply,
    finNCVaR_const_eq_sSup_ncvarXiSet (P x a).isProbDist_toProbDist y (κ x a) v]; rfl

/-- Attainment of the one-step maximization over `ncvarXiSet y κxa p` whenever
$0 < y \le \kappa_{x,a}$. -/
theorem exists_isGreatest_ncvarXiSet {S : Type*} [Fintype S] {y κxa : ℝ}
    (hy : 0 < y) (hyκ : y ≤ κxa) {p : S → ℝ} (hp : IsProbDist p) (v : S → ℝ) :
    IsGreatest ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * v x' * p x') '' ncvarXiSet y κxa p)
      (sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * v x' * p x') '' ncvarXiSet y κxa p)) := by
  have hcomp : IsCompact
      ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * v x' * p x') '' ncvarXiSet y κxa p) :=
    (isCompact_ncvarXiSet y κxa p).image (by fun_prop)
  obtain ⟨m, hm⟩ := hcomp.exists_isGreatest (((nonempty_ncvarXiSet_iff hy hp).mpr hyκ).image _)
  rwa [hm.csSup_eq]

/-- Scaling invariance of `finNCVaRAmbiguitySet`: dividing the confidence level by $\kappa_1$
is equivalent to multiplying the budget by $\kappa_1$. -/
theorem finNCVaRAmbiguitySet_div_eq {Ω' : Type*} [Fintype Ω'] (p₂ : Ω' → ℝ)
    (y' κ₁ : ℝ) (κ₂ : Ω' → ℝ) :
    finNCVaRAmbiguitySet p₂ (y' / κ₁) κ₂ =
      finNCVaRAmbiguitySet p₂ y' (fun ω' ↦ κ₁ * κ₂ ω') := by
  ext q; simp only [mem_finNCVaRAmbiguitySet_iff, div_div_eq_mul_div, mul_comm (κ₂ _)]

/-- Product probability distribution on $S \times \Omega'$ from a marginal distribution
$p : S \to \mathbb{R}$ and conditional distributions $P_2 : S \to \Omega' \to \mathbb{R}$. -/
theorem isProbDist_prod_cond {S Ω' : Type*} [Fintype S] [Fintype Ω']
    {p : S → ℝ} (hp : IsProbDist p) {P₂ : S → Ω' → ℝ} (hP₂ : ∀ x', IsProbDist (P₂ x')) :
    IsProbDist (fun ω : S × Ω' ↦ p ω.1 * P₂ ω.1 ω.2) := by
  refine ⟨fun ω ↦ mul_nonneg (hp.nonneg ω.1) ((hP₂ ω.1).nonneg ω.2), ?_⟩
  rw [Fintype.sum_prod_type]
  calc ∑ x' : S, ∑ ω' : Ω', p x' * P₂ x' ω'
      = ∑ x' : S, p x' * ∑ ω' : Ω', P₂ x' ω' :=
        Finset.sum_congr rfl fun x' _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x' : S, p x' * 1 := Finset.sum_congr rfl fun x' _ ↦ by rw [(hP₂ x').sum_eq_one]
    _ = 1 := by simp [hp.sum_eq_one]

/-- Composing a first-stage perturbation $\xi \in \mathrm{ncvarXiSet}\,y\,\kappa_1\,p$ and
second-stage conditional distributions
$q_{x'} \in \mathrm{finNCVaRAmbiguitySet}\,(P_2 x')\,(y \xi(x'))\,(\kappa_2 x')$
produces a joint distribution $Q(x', \omega') = p(x') \xi(x') q_{x'}(\omega')$ in the joint
$\mathrm{NCVaR}$ ambiguity set on $S \times \Omega'$. -/
theorem mem_finNCVaRAmbiguitySet_prod_of_mem_ncvarXiSet {S Ω' : Type*} [Fintype S] [Fintype Ω']
    {p : S → ℝ} (hp : IsProbDist p) {y κ₁ : ℝ} (hy : 0 < y)
    {κ₂ : S → Ω' → ℝ} (hκ₂ : ∀ x' ω', 0 ≤ κ₂ x' ω')
    {P₂ : S → Ω' → ℝ} (hP₂ : ∀ x', IsProbDist (P₂ x'))
    {ξ : S → ℝ} (hξ : ξ ∈ ncvarXiSet y κ₁ p)
    {q : S → Ω' → ℝ} (hq_prob : ∀ x', IsProbDist (q x'))
    (hq_mem : ∀ x', 0 < ξ x' → q x' ∈ finNCVaRAmbiguitySet (P₂ x') (y * ξ x') (κ₂ x')) :
    (fun ω : S × Ω' ↦ p ω.1 * ξ ω.1 * q ω.1 ω.2) ∈
      finNCVaRAmbiguitySet (fun ω : S × Ω' ↦ p ω.1 * P₂ ω.1 ω.2) y
        (fun ω : S × Ω' ↦ κ₂ ω.1 ω.2) := by
  rw [mem_ncvarXiSet_iff] at hξ
  rw [mem_finNCVaRAmbiguitySet_iff]
  refine ⟨⟨fun ω ↦ mul_nonneg (mul_nonneg (hp.nonneg ω.1) (hξ.1 ω.1).1)
      ((hq_prob ω.1).nonneg ω.2), ?_⟩, fun ⟨x', ω'⟩ ↦ ?_⟩
  · rw [Fintype.sum_prod_type]
    calc ∑ x' : S, ∑ ω' : Ω', p x' * ξ x' * q x' ω'
        = ∑ x' : S, (p x' * ξ x') * ∑ ω' : Ω', q x' ω' :=
          Finset.sum_congr rfl fun x' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ x' : S, ξ x' * p x' := Finset.sum_congr rfl fun x' _ ↦ by
          rw [(hq_prob x').sum_eq_one, mul_one, mul_comm]
      _ = 1 := hξ.2
  · dsimp only
    rcases (hξ.1 x').1.eq_or_lt with hξ0 | hξ_pos
    · rw [← hξ0, mul_zero, zero_mul]
      exact mul_nonneg (div_nonneg (hκ₂ x' ω') hy.le)
        (mul_nonneg (hp.nonneg x') ((hP₂ x').nonneg ω'))
    · calc p x' * ξ x' * q x' ω'
          ≤ p x' * ξ x' * ((κ₂ x' ω' / (y * ξ x')) * P₂ x' ω') :=
            mul_le_mul_of_nonneg_left ((mem_finNCVaRAmbiguitySet_iff.mp (hq_mem x' hξ_pos)).2 ω')
              (mul_nonneg (hp.nonneg x') hξ_pos.le)
        _ = (κ₂ x' ω' / y) * (p x' * P₂ x' ω') * (ξ x' / ξ x') := by ring
        _ = (κ₂ x' ω' / y) * (p x' * P₂ x' ω') := by rw [div_self hξ_pos.ne', mul_one]

/-- **Theorem 1 (`\label{thm:EVaRdec}`, Two-Stage Conditional $\mathrm{NCVaR}$ Decomposition on
$S \times \Omega'$)**: for a first-stage distribution $p : S \to \mathbb{R}$, second-stage
conditional distributions $P_2 : S \to \Omega' \to \mathbb{R}$, confidence level $y > 0$ with
$y \le \kappa_1$, and budget $\kappa_2 : S \to \Omega' \to \mathbb{R}$ with $\kappa_2 \ge 0$ and
$\sum_{\omega'} P_2(x', \omega') \kappa_2(x', \omega') = \kappa_1$ for all $x' \in S$,
$$\mathrm{finNCVaR}\,P\,y\,\kappa_2\,Z =
\sup_{\xi \in \mathrm{ncvarXiSet}\,y\,\kappa_1\,p}
\sum_{x' \in S} \xi(x') \cdot
\mathrm{finNCVaR}\,(P_2 x')\,(y \xi(x'))\,(\kappa_2 x')\,(Z(x', \cdot)) \cdot p(x').$$ -/
theorem finNCVaR_prod_decomp {S Ω' : Type*} [Fintype S] [Fintype Ω']
    {p : S → ℝ} (hp : IsProbDist p) {P₂ : S → Ω' → ℝ} (hP₂ : ∀ x', IsProbDist (P₂ x'))
    {y κ₁ : ℝ} (hy : 0 < y) (hyκ₁ : y ≤ κ₁)
    {κ₂ : S → Ω' → ℝ} (hκ₂ : ∀ x' ω', 0 ≤ κ₂ x' ω')
    (hκ_sum : ∀ x', ∑ ω', P₂ x' ω' * κ₂ x' ω' = κ₁)
    (Z : S × Ω' → ℝ) :
    finNCVaR (fun ω : S × Ω' ↦ p ω.1 * P₂ ω.1 ω.2) y (fun ω ↦ κ₂ ω.1 ω.2) Z =
      sSup ((fun ξ : S → ℝ ↦ ∑ x' : S,
        ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x') ''
          ncvarXiSet y κ₁ p) := by
  classical
  set P : S × Ω' → ℝ := fun ω ↦ p ω.1 * P₂ ω.1 ω.2
  have hP : IsProbDist P := isProbDist_prod_cond hp hP₂
  have hP_sum : y ≤ ∑ ω : S × Ω', P ω * κ₂ ω.1 ω.2 := by
    rw [Fintype.sum_prod_type]
    have heq : (∑ x' : S, ∑ ω' : Ω', P (x', ω') * κ₂ x' ω') = κ₁ := by
      calc ∑ x' : S, ∑ ω' : Ω', p x' * P₂ x' ω' * κ₂ x' ω'
          = ∑ x' : S, p x' * ∑ ω' : Ω', P₂ x' ω' * κ₂ x' ω' := Finset.sum_congr rfl fun x' _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω' _ ↦ by ring
        _ = ∑ x' : S, p x' * κ₁ := Finset.sum_congr rfl fun x' _ ↦ by rw [hκ_sum x']
        _ = κ₁ := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
    exact hyκ₁.trans_eq heq.symm
  have hJ_ne : (finNCVaRAmbiguitySet P y (fun ω ↦ κ₂ ω.1 ω.2)).Nonempty :=
    (finNCVaRAmbiguitySet_nonempty_iff hP hy (fun ω ↦ hκ₂ ω.1 ω.2)).mpr hP_sum
  have hJ_bdd : BddAbove ((fun Q : S × Ω' → ℝ ↦ ∑ ω, Q ω * Z ω) ''
      finNCVaRAmbiguitySet P y (fun ω ↦ κ₂ ω.1 ω.2)) :=
    ((isCompact_finNCVaRAmbiguitySet P y (fun ω ↦ κ₂ ω.1 ω.2)).image (by fun_prop)).bddAbove
  have hXi_ne : (ncvarXiSet y κ₁ p).Nonempty := (nonempty_ncvarXiSet_iff hy hp).mpr hyκ₁
  set M : ℝ := ∑ ω : S × Ω', |Z ω|
  have hZ_le_M : ∀ x' ω', Z (x', ω') ≤ M := fun x' ω' ↦
    (le_abs_self (Z (x', ω'))).trans
      (Finset.single_le_sum (f := fun ω : S × Ω' ↦ |Z ω|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x', ω')))
  have hXi_bdd : BddAbove ((fun ξ : S → ℝ ↦ ∑ x' : S,
      ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x') ''
        ncvarXiSet y κ₁ p) := by
    refine ⟨M, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
    rw [mem_ncvarXiSet_iff] at hξ
    calc ∑ x' : S, ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x'
        ≤ ∑ x' : S, ξ x' * M * p x' := by
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          rcases (hξ.1 x').1.eq_or_lt with hξ0 | hξ_pos
          · rw [← hξ0, zero_mul, zero_mul, zero_mul, zero_mul]
          · have hyξ_le : y * ξ x' ≤ ∑ ω', P₂ x' ω' * κ₂ x' ω' := by
              rw [hκ_sum x']; exact (le_div_iff₀' hy).mp (hξ.1 x').2
            obtain ⟨q₂, hq₂, hq₂_eq⟩ := (isGreatest_sum_mul_finNCVaRAmbiguitySet (hP₂ x')
              (mul_pos hy hξ_pos) (hκ₂ x') hyξ_le (fun ω' ↦ Z (x', ω'))).1
            have hq₂_prob : IsProbDist q₂ := (mem_finNCVaRAmbiguitySet_iff.mp hq₂).1
            have hle_M : finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) ≤ M := by
              rw [← hq₂_eq]
              calc ∑ ω', q₂ ω' * Z (x', ω') ≤ ∑ ω', q₂ ω' * M := Finset.sum_le_sum fun ω' _ ↦
                    mul_le_mul_of_nonneg_left (hZ_le_M x' ω') (hq₂_prob.nonneg ω')
                _ = M := by rw [← Finset.sum_mul, hq₂_prob.sum_eq_one, one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle_M hξ_pos.le) (hp.nonneg x')
      _ = (∑ x' : S, ξ x' * p x') * M := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = M := by rw [hξ.2, one_mul]
  rw [finNCVaR_apply]
  refine le_antisymm (csSup_le (hJ_ne.image _) ?_) (csSup_le (hXi_ne.image _) ?_)
  · rintro _ ⟨Q, hQ_mem, rfl⟩
    rw [mem_finNCVaRAmbiguitySet_iff] at hQ_mem
    obtain ⟨hQ_prob, hQ_le⟩ := hQ_mem
    let m : S → ℝ := fun x' ↦ ∑ ω' : Ω', Q (x', ω')
    have hm_nn : ∀ x', 0 ≤ m x' := fun x' ↦ Finset.sum_nonneg fun ω' _ ↦ hQ_prob.nonneg (x', ω')
    have hm_le : ∀ x', m x' ≤ (κ₁ / y) * p x' := fun x' ↦ by
      calc ∑ ω' : Ω', Q (x', ω')
          ≤ ∑ ω' : Ω', (κ₂ x' ω' / y) * (p x' * P₂ x' ω') :=
            Finset.sum_le_sum fun ω' _ ↦ hQ_le (x', ω')
        _ = ((∑ ω' : Ω', P₂ x' ω' * κ₂ x' ω') / y) * p x' := by
            rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun ω' _ ↦ by ring
        _ = (κ₁ / y) * p x' := by rw [hκ_sum x']
    let ξ : S → ℝ := fun x' ↦ if p x' = 0 then 0 else m x' / p x'
    have hξp : ∀ x', ξ x' * p x' = m x' := fun x' ↦ by
      dsimp only [ξ]; split_ifs with hp0
      · rw [zero_mul, le_antisymm ((hm_le x').trans_eq (by rw [hp0, mul_zero])) (hm_nn x')]
      · exact div_mul_cancel₀ (m x') hp0
    have hξ_bounds : ∀ x', 0 ≤ ξ x' ∧ ξ x' ≤ κ₁ / y := fun x' ↦ by
      dsimp only [ξ]; split_ifs with hp0
      · exact ⟨le_rfl, div_nonneg (hy.le.trans hyκ₁) hy.le⟩
      · have hp_pos : 0 < p x' := lt_of_le_of_ne (hp.nonneg x') (Ne.symm hp0)
        exact ⟨div_nonneg (hm_nn x') hp_pos.le, (div_le_iff₀ hp_pos).mpr (hm_le x')⟩
    have hξ_mem : ξ ∈ ncvarXiSet y κ₁ p := mem_ncvarXiSet_iff.mpr ⟨hξ_bounds, by
      rw [Finset.sum_congr rfl fun x' _ ↦ hξp x', ← Fintype.sum_prod_type, hQ_prob.sum_eq_one]⟩
    refine (le_trans ?_ (le_csSup hXi_bdd ⟨ξ, hξ_mem, rfl⟩))
    dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_le_sum fun x' _ ↦ ?_
    rcases (hm_nn x').eq_or_lt with hm0 | hm_pos
    · have hQ0 : ∀ ω', Q (x', ω') = 0 := fun ω' ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω'' _ ↦ hQ_prob.nonneg (x', ω''))).mp hm0.symm
          ω' (Finset.mem_univ ω')
      have hLHS0 : (∑ ω' : Ω', Q (x', ω') * Z (x', ω')) = 0 :=
        Finset.sum_eq_zero fun ω' _ ↦ by rw [hQ0 ω', zero_mul]
      have hRHS0 : ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x' = 0 := by
        rw [show ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x' =
          (ξ x' * p x') * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) by ring,
          hξp x', ← hm0, zero_mul]
      rw [hLHS0, hRHS0]
    · have hp_pos : 0 < p x' := by
        by_contra! hp_le0; have hp0 : p x' = 0 := le_antisymm hp_le0 (hp.nonneg x')
        linarith [(hm_le x').trans_eq (by rw [hp0, mul_zero])]
      have hξ_pos : 0 < ξ x' := by
        dsimp only [ξ]; rw [ite_eq_right hp_pos.ne']; exact div_pos hm_pos hp_pos
      let q₂ : Ω' → ℝ := fun ω' ↦ Q (x', ω') / m x'
      have hq₂_mem : q₂ ∈ finNCVaRAmbiguitySet (P₂ x') (y * ξ x') (κ₂ x') := by
        rw [mem_finNCVaRAmbiguitySet_iff]
        refine ⟨⟨fun ω' ↦ div_nonneg (hQ_prob.nonneg (x', ω')) hm_pos.le,
          by dsimp only [q₂]; rw [← Finset.sum_div, div_self hm_pos.ne']⟩, fun ω' ↦ ?_⟩
        dsimp only [q₂]; rw [div_le_iff₀ hm_pos]
        calc Q (x', ω') ≤ (κ₂ x' ω' / y) * (p x' * P₂ x' ω') := hQ_le (x', ω')
          _ = (κ₂ x' ω' / (y * ξ x')) * P₂ x' ω' * (ξ x' * p x') := by
              have hξ_ne : ξ x' ≠ 0 := hξ_pos.ne'; field_simp
          _ = (κ₂ x' ω' / (y * ξ x')) * P₂ x' ω' * m x' := by rw [hξp x']
      have hyξ_le : y * ξ x' ≤ ∑ ω', P₂ x' ω' * κ₂ x' ω' := by
        rw [hκ_sum x']; exact (le_div_iff₀' hy).mp (hξ_bounds x').2
      have hq₂_le : (∑ ω', q₂ ω' * Z (x', ω')) ≤
          finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) :=
        (isGreatest_sum_mul_finNCVaRAmbiguitySet (hP₂ x') (mul_pos hy hξ_pos)
          (hκ₂ x') hyξ_le (fun ω' ↦ Z (x', ω'))).2 ⟨q₂, hq₂_mem, rfl⟩
      calc ∑ ω' : Ω', Q (x', ω') * Z (x', ω')
          = m x' * ∑ ω' : Ω', q₂ ω' * Z (x', ω') := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω' _ ↦ ?_
            dsimp only [q₂]; rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
        _ ≤ m x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) :=
            mul_le_mul_of_nonneg_left hq₂_le hm_pos.le
        _ = ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x' := by
            rw [← hξp x']; ring
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    have hq_exists : ∀ x' : S, ∃ q₂ : Ω' → ℝ, IsProbDist q₂ ∧
        (0 < ξ x' → q₂ ∈ finNCVaRAmbiguitySet (P₂ x') (y * ξ x') (κ₂ x') ∧
          ∑ ω', q₂ ω' * Z (x', ω') =
            finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω'))) := fun x' ↦ by
      rcases (hξ'.1 x').1.eq_or_lt with hξ0 | hξ_pos
      · exact ⟨P₂ x', hP₂ x', fun hpos ↦ absurd hpos (by linarith)⟩
      · have hyξ_le : y * ξ x' ≤ ∑ ω', P₂ x' ω' * κ₂ x' ω' := by
          rw [hκ_sum x']; exact (le_div_iff₀' hy).mp (hξ'.1 x').2
        obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ := (isGreatest_sum_mul_finNCVaRAmbiguitySet (hP₂ x')
          (mul_pos hy hξ_pos) (hκ₂ x') hyξ_le (fun ω' ↦ Z (x', ω'))).1
        exact ⟨q₂, (mem_finNCVaRAmbiguitySet_iff.mp hq₂_mem).1, fun _ ↦ ⟨hq₂_mem, hq₂_eq⟩⟩
    choose q hq_prob hq_spec using hq_exists
    let Q : S × Ω' → ℝ := fun ω ↦ p ω.1 * ξ ω.1 * q ω.1 ω.2
    have hQ_mem : Q ∈ finNCVaRAmbiguitySet P y (fun ω ↦ κ₂ ω.1 ω.2) :=
      mem_finNCVaRAmbiguitySet_prod_of_mem_ncvarXiSet hp hy hκ₂ hP₂ hξ hq_prob
        (fun x' hpos ↦ (hq_spec x' hpos).1)
    have hQ_sum : (∑ ω : S × Ω', Q ω * Z ω) =
        ∑ x' : S, ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x' := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rcases (hξ'.1 x').1.eq_or_lt with hξ0 | hξ_pos
      · simp [Q, ← hξ0]
      · calc ∑ ω' : Ω', p x' * ξ x' * q x' ω' * Z (x', ω')
            = p x' * ξ x' * ∑ ω' : Ω', q x' ω' * Z (x', ω') := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω' _ ↦ by ring
          _ = ξ x' * finNCVaR (P₂ x') (y * ξ x') (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x' := by
              rw [(hq_spec x' hξ_pos).2]; ring
    dsimp only; rw [← hQ_sum]; exact le_csSup hJ_bdd ⟨Q, hQ_mem, rfl⟩

/-- Corollary of `finNCVaR_prod_decomp` when the budget $\kappa_1$ is determined at the first stage
(constant across $\Omega'$). -/
theorem finNCVaR_prod_const_decomp {S Ω' : Type*} [Fintype S] [Fintype Ω']
    {p : S → ℝ} (hp : IsProbDist p) {P₂ : S → Ω' → ℝ} (hP₂ : ∀ x', IsProbDist (P₂ x'))
    {y κ₁ : ℝ} (hy : 0 < y) (hyκ₁ : y ≤ κ₁) (Z : S × Ω' → ℝ) :
    finNCVaR (fun ω : S × Ω' ↦ p ω.1 * P₂ ω.1 ω.2) y (fun _ ↦ κ₁) Z =
      sSup ((fun ξ : S → ℝ ↦ ∑ x' : S,
        ξ x' * finNCVaR (P₂ x') (y * ξ x') (fun _ ↦ κ₁) (fun ω' ↦ Z (x', ω')) * p x') ''
          ncvarXiSet y κ₁ p) :=
  finNCVaR_prod_decomp hp hP₂ hy hyκ₁ (fun _ _ ↦ (hy.trans_le hyκ₁).le)
    (fun x' ↦ by rw [← Finset.sum_mul, (hP₂ x').sum_eq_one, one_mul]) Z

/-- Two-stage normalized-confidence decomposition identity on $S \times \Omega'$: evaluating the
second-stage conditional `finNCVaR` at normalized confidence $y \xi(x') / \kappa_1$ with budget
$\kappa_2(x')$ equals evaluating at unnormalized confidence $y \xi(x')$ with product budget
$\kappa_1 \cdot \kappa_2(x')$. -/
theorem finNCVaR_twoStage_prod_decomp {S Ω' : Type*} [Fintype S] [Fintype Ω']
    (p : S → ℝ) (P₂ : S → Ω' → ℝ) (y κ₁ : ℝ) (κ₂ : S → Ω' → ℝ) (Z : S × Ω' → ℝ) :
    sSup ((fun ξ : S → ℝ ↦ ∑ x' : S,
      ξ x' * finNCVaR (P₂ x') (y * ξ x' / κ₁) (κ₂ x') (fun ω' ↦ Z (x', ω')) * p x') ''
        ncvarXiSet y κ₁ p) =
      sSup ((fun ξ : S → ℝ ↦ ∑ x' : S,
        ξ x' * finNCVaR (P₂ x') (y * ξ x') (fun ω' ↦ κ₁ * κ₂ x' ω') (fun ω' ↦ Z (x', ω')) *
          p x') '' ncvarXiSet y κ₁ p) := by
  congr 1; ext val; simp only [Set.mem_image]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  have heq : ∀ x' : S,
      finNCVaR (P₂ x') (y * ξ x' / κ₁) (κ₂ x') (fun ω' ↦ Z (x', ω')) =
        finNCVaR (P₂ x') (y * ξ x') (fun ω' ↦ κ₁ * κ₂ x' ω') (fun ω' ↦ Z (x', ω')) := fun x' ↦ by
    rw [finNCVaR_apply, finNCVaR_apply,
      finNCVaRAmbiguitySet_div_eq (P₂ x') (y * ξ x') κ₁ (κ₂ x')]
  simp only [heq]

/-- For $0 < y$ and $\xi \in \mathrm{ncvarXiSet}\,y\,\kappa_{x,a}\,p$, the unnormalized next-step
confidence level $y \xi(x')$ belongs to $[0, \kappa_{x,a}]$. -/
theorem mul_mem_Icc_of_mem_ncvarXiSet {S : Type*} [Fintype S] {y κxa : ℝ} (hy : 0 < y)
    {p : S → ℝ} {ξ : S → ℝ} (hξ : ξ ∈ ncvarXiSet y κxa p) (x' : S) :
    y * ξ x' ∈ Set.Icc 0 κxa := by
  rw [mem_ncvarXiSet_iff] at hξ
  exact ⟨mul_nonneg hy.le (hξ.1 x').1,
    (mul_le_mul_of_nonneg_left (hξ.1 x').2 hy.le).trans_eq (mul_div_cancel₀ κxa hy.ne')⟩

/-- For $0 < y$, $0 < \kappa_{x,a}$, and $\xi \in \mathrm{ncvarXiSet}\,y\,\kappa_{x,a}\,p$, the
normalized next-step confidence level $y \xi(x') / \kappa_{x,a}$ always belongs to $[0, 1]$. -/
theorem div_mem_Icc_zero_one_of_mem_ncvarXiSet {S : Type*} [Fintype S] {y κxa : ℝ}
    (hy : 0 < y) (hκ : 0 < κxa) {p : S → ℝ} {ξ : S → ℝ}
    (hξ : ξ ∈ ncvarXiSet y κxa p) (x' : S) :
    y * ξ x' / κxa ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (mul_mem_Icc_of_mem_ncvarXiSet hy hξ x').1 hκ.le,
    (div_le_one hκ).mpr (mul_mem_Icc_of_mem_ncvarXiSet hy hξ x').2⟩

/-- Explicit `Fin 2` witness demonstrating that when $\kappa_{x,a} = 2 > 1$ and
$y = 3/4 \in (0, 1]$, there exists $\xi \in \mathrm{ncvarXiSet}\,y\,\kappa_{x,a}\,p$ for the
uniform distribution $p = (1/2, 1/2)$ whose unnormalized next-step confidence $y \xi(0) = 3/2$
strictly exceeds $1$. -/
theorem exists_ncvarXiSet_mul_gt_one_fin2 :
    ∃ ξ ∈ ncvarXiSet (3 / 4 : ℝ) 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)),
      (3 / 4 : ℝ) * ξ 0 = 3 / 2 ∧ (1 : ℝ) < (3 / 4 : ℝ) * ξ 0 := by
  let ξ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  refine ⟨ξ, mem_ncvarXiSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ξ] <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num [ξ]⟩, by norm_num [ξ], by norm_num [ξ]⟩

/-- **Varying-budget feasibility obstruction**: with first-stage budget $\kappa_0 = 2$,
second-stage budget $\kappa_1 = 1$, uniform $p = (1/2, 1/2)$, and $y = 3/4$, the first-stage
perturbation $\xi_0 = (2, 0) \in \mathrm{ncvarXiSet}\,(3/4)\,2\,p$ gives unnormalized
second-stage confidence $(3/4)\,\xi_0(0) = 3/2 > \kappa_1 = 1$, for which
$\mathrm{ncvarXiSet}\,((3/4)\,\xi_0(0))\,1\,p$ is empty. -/
theorem exists_varying_budget_empty_ncvarXiSet_fin2 :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ (κ₀ κ₁ y : ℝ) (ξ₀ : Fin 2 → ℝ),
      1 ≤ κ₀ ∧ 1 ≤ κ₁ ∧ y ∈ Set.Ioc (0 : ℝ) 1 ∧
      ξ₀ ∈ ncvarXiSet y κ₀ p ∧
      ncvarXiSet (y * ξ₀ 0) κ₁ p = ∅ := by
  intro p
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  let ξ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  refine ⟨2, 1, 3 / 4, ξ₀, by norm_num, le_rfl, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact mem_ncvarXiSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [ξ₀] <;> norm_num,
      by rw [Fin.sum_univ_two]; norm_num [ξ₀, p]⟩
  · refine Set.not_nonempty_iff_eq_empty.mp ?_
    rw [nonempty_ncvarXiSet_iff (by norm_num [ξ₀]) hp]
    norm_num [ξ₀]

end NCVaRDecomposition

end Papers.arxiv_2405_01718
