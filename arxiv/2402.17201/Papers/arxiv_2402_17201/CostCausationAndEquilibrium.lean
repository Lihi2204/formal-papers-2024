module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v3), https://arxiv.org/abs/2402.17201v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17201.MemberAndBenchmark

/-!
# Cost-Causation Conformity, Centralized Welfare, and Stackelberg Equilibrium

Verification of Axioms 1--4 and the cost-causation principle for `oesAwarePolicy` (Lemma 2),
explicit solution and monotonicity of the centralized aggregate-OE community welfare problem
(Lemma 3), and pointwise and stochastic Stackelberg equilibrium optimality (Theorem 1),
formalizing Section III-C (`MktMech.tex`), `appendixB_v2/CostCausation_v2.tex`,
`appendixB/IndRat.tex`, `appendixB_v2/WelfareLem_v2.tex`, and `appendixB_v2/Equilibrium_v2.tex`
of `arXiv:2402.17201v3`.

## Main declarations

- `EnergyCommunity.oesAwarePolicy_hasUniformVolumetricCharge`,
  `EnergyCommunity.oesAwarePolicy_isMonotoneCostCausing`,
  `EnergyCommunity.oesAwarePolicy_isIndividuallyRational`,
  `EnergyCommunity.oesAwarePolicy_isProfitNeutral`,
  `EnergyCommunity.oesAwarePolicy_conformsCostCausation`: Lemma 2 (`lem:CostCausation`).
- `EnergyCommunity.effRegimePrice`, `EnergyCommunity.oeAllocationSlack`,
  `EnergyCommunity.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack`: exact
  three-term nonnegative slack decomposition underlying Individual Rationality and Corollary 1.
- `EnergyCommunity.centralizedWelfare`, `EnergyCommunity.optCentralizedWelfare`,
  `EnergyCommunity.isMaxOn_centralizedWelfare`,
  `EnergyCommunity.optCentralizedWelfare_monotone`: Lemma 3 (`lem:CentralizedWelfare`).
- `EnergyCommunity.oesAware_pointwise_welfare_max`,
  `EnergyCommunity.expectedWelfare_oesAwarePolicy_eq_integral_optCentralizedWelfare`,
  `EnergyCommunity.integral_centralizedWelfare_le_integral_optCentralizedWelfare`,
  `EnergyCommunity.integral_centralizedWelfare_le_expectedWelfare_oesAwarePolicy`,
  `EnergyCommunity.oesAware_isStackelbergEquilibrium`: Theorem 1 (`thm:Equilibrium`,
  `\eqref{eq:SurplusMax_model2}`).

## Source correspondence

- `MktMech.tex:209-211`, `appendixB_v2/CostCausation_v2.tex`,
  and `appendixB/IndRat.tex` (covering all 25 regime pairs and general `[d̲_i, d̄_i]`).
- `appendixB_v2/WelfareLem_v2.tex` (`\label{lem:CentralizedWelfare}`, `\eqref{eq:MaxCentralW}`).
- `MktMech.tex:220-227` (`\label{thm:Equilibrium}`, `\eqref{eq:SurplusMax_model2}`) and
  `appendixB_v2/Equilibrium_v2.tex`.

## Formalization Notes

- `appendixB_v2/WelfareLem_v2.tex:4` writes strict box bounds `0 < d_i < d̄_i` in the display
  for Lemma 3; the formalization uses the closed box `d_i ∈ [d̲_i, d̄_i]` (`ECmodel.tex:23`
  and `MktMech.tex:224`) so clamped corner optima remain feasible (`optMemberCons_mem_memberBox`).
- `appendixB/IndRat.tex:5` assumes non-binding device limits `[0, d̄_i]` for brevity; here all
  25 regime pairs and arbitrary closed `[d̲_i, d̄_i]` boxes are proved without restriction.
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set

namespace EnergyCommunity

section CostCausation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Uniform volumetric charge across all community members under `oesAwarePolicy`. -/
theorem oesAwarePolicy_hasUniformVolumetricCharge (r : ι → ℝ) :
    HasUniformVolumetricCharge P.oesAwarePolicy r := by
  rw [hasUniformVolumetricCharge_iff]
  intro i j z₁ z₂ hz
  simp only [oesAwarePolicy_volumetric, hz]

/-- Monotonicity and cost-causation of `oesAwarePolicy`: its volumetric charge is monotone
non-decreasing in `z_i` (since `π* ≥ 0`) and vanishes at `z_i = 0`. -/
theorem oesAwarePolicy_isMonotoneCostCausing (r : ι → ℝ) :
    IsMonotoneCostCausing P.oesAwarePolicy r := by
  rw [isMonotoneCostCausing_iff]
  intro i
  refine ⟨fun z₁ z₂ hz ↦ ?_, by simp⟩
  simp only [oesAwarePolicy_volumetric]
  exact mul_le_mul_of_nonneg_left hz (P.optPrice_nonneg (rTotal r))

/-- Effective NEM-band reference price `p_eff(r_𝒩) ∈ [π⁻, π⁺]` used in the three-term
individual-rationality decomposition: `π⁺` on `r_𝒩 ≤ σ_1`, `π⁻` on `r_𝒩 ≥ σ_4` (when
`σ_1 < r_𝒩`), and `π*(r_𝒩)` on `(σ_1, σ_4)`. -/
noncomputable def effRegimePrice (rN : ℝ) : ℝ :=
  if rN ≤ P.sigma1 then P.buyRate
  else if P.sigma4 ≤ rN then P.sellRate
  else P.optPrice rN

theorem effRegimePrice_def (rN : ℝ) :
    P.effRegimePrice rN =
      if rN ≤ P.sigma1 then P.buyRate
      else if P.sigma4 ≤ rN then P.sellRate
      else P.optPrice rN := by
  unfold effRegimePrice; rfl

theorem effRegimePrice_mem_Icc (rN : ℝ) :
    P.effRegimePrice rN ∈ Set.Icc P.sellRate P.buyRate := by
  rw [effRegimePrice_def]
  split_ifs with h1 h4
  · exact ⟨P.sell_le_buy, le_rfl⟩
  · exact ⟨le_rfl, P.sell_le_buy⟩
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    have h4lt : rN < P.sigma4 := lt_of_not_ge h4
    by_cases h2 : rN < P.sigma2
    · rw [P.optPrice_of_mem_Ioo_12 h1gt h2]
      exact ⟨P.sell_le_buy, le_rfl⟩
    · have h2ge : P.sigma2 ≤ rN := not_lt.mp h2
      by_cases h3 : rN ≤ P.sigma3
      · rw [P.optPrice_of_mem_Icc_23 h1gt h2ge h3]
        exact P.chiZero_mem_Icc rN
      · rw [P.optPrice_of_mem_Ioo_34 (lt_of_not_ge h3) h4lt]
        exact ⟨le_rfl, P.sell_le_buy⟩

/-- Non-volumetric OE-slack rent gained by member `i` at benchmark net consumption `z_b` under
`oesAwarePolicy`. -/
noncomputable def oeAllocationSlack (i : ι) (rN z_b : ℝ) : ℝ :=
  if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * (P.aBar i - z_b)
  else if P.sigma4 ≤ rN then (P.sellRate - P.chiMinus rN) * (z_b - P.aUnder i)
  else 0

theorem oeAllocationSlack_def (i : ι) (rN z_b : ℝ) :
    P.oeAllocationSlack i rN z_b =
      if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * (P.aBar i - z_b)
      else if P.sigma4 ≤ rN then (P.sellRate - P.chiMinus rN) * (z_b - P.aUnder i)
      else 0 := by
  unfold oeAllocationSlack; rfl

theorem oeAllocationSlack_nonneg {i : ι} {rN z_b : ℝ}
    (hz : z_b ∈ Set.Icc (P.zLo i) (P.zHi i)) :
    0 ≤ P.oeAllocationSlack i rN z_b := by
  rw [oeAllocationSlack_def]
  split_ifs with h1 h4
  · exact mul_nonneg (sub_nonneg.mpr (P.buyRate_le_chiPlus rN))
      (sub_nonneg.mpr (hz.2.trans (P.zHi_le_aBar i)))
  · exact mul_nonneg (sub_nonneg.mpr (P.chiMinus_le_sellRate rN))
      (sub_nonneg.mpr ((P.aUnder_le_zLo i).trans hz.1))
  · exact le_rfl

/-- Exact three-term nonnegative decomposition relating `benchmarkSurplus i (r i) db` to
`memberSurplus oesAwarePolicy r i (optMemberCons i r)` for all `db ∈ 𝒟_i` across all community
and benchmark operating regimes and arbitrary closed device boxes `[d̲_i, d̄_i]`. -/
theorem benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack
    {i : ι} {r : ι → ℝ} {db : EuclideanSpace ℝ κ} (hdb : db ∈ P.memberBox i) :
    P.benchmarkSurplus i (r i) db +
        (P.nemPayment (netCons db (r i)) -
          P.effRegimePrice (rTotal r) * netCons db (r i)) +
        P.oeAllocationSlack i (rTotal r) (netCons db (r i)) +
        ∑ k, P.modulus i k / 2 * (db k - P.optMemberCons i r k) ^ 2 ≤
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
  have hgap := P.memberSurplus_le_opt_with_gap (r := r) hdb
  simp only [benchmarkSurplus_def, memberSurplus_def, oesAwarePolicy_payment,
    effRegimePrice_def, oeAllocationSlack_def] at hgap ⊢
  by_cases h1 : rTotal r ≤ P.sigma1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    simp only [P.optPrice_of_le_sigma1 h1, P.nonVolReward_of_le_sigma1 i h1,
      netCons_def] at hgap ⊢
    linarith
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1, ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
    by_cases h4 : P.sigma4 ≤ rTotal r
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]
      have h3 : P.sigma3 ≤ rTotal r := P.sigma3_le_sigma4.trans h4
      by_cases h3lt : P.sigma3 < rTotal r
      · simp only [P.optPrice_of_ge_sigma4_of_gt h3lt h4, P.nonVolReward_of_ge_sigma4 i h4,
          netCons_def] at hgap ⊢
        linarith
      · have er3 : rTotal r = P.sigma3 := le_antisymm (not_lt.mp h3lt) h3
        have er4 : rTotal r = P.sigma4 := le_antisymm ((not_lt.mp h3lt).trans P.sigma3_le_sigma4) h4
        have hchiZ : P.chiZero (rTotal r) = P.sellRate := by rw [er3, P.chiZero_sigma3]
        have hchiM : P.chiMinus (rTotal r) = P.sellRate := by rw [er4, P.chiMinus_sigma4]
        simp only [P.optPrice_of_mem_Icc_23 h1gt (P.sigma2_le_sigma3.trans er3.ge) er3.le,
          P.nonVolReward_of_ge_sigma4 i h4, hchiZ, hchiM, netCons_def] at hgap ⊢
        linarith
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4, ite_eq_right_iff.mpr fun hy ↦ absurd hy h4]
      simp only [P.nonVolReward_of_mem_Ioo_14 i h1gt (lt_of_not_ge h4), netCons_def] at hgap ⊢
      linarith

/-- Individual rationality of `oesAwarePolicy` at `optMemberCons` against all benchmark-feasible
schedules. -/
theorem oesAwarePolicy_isIndividuallyRational (r : ι → ℝ) :
    P.IsIndividuallyRational P.oesAwarePolicy r (fun i ↦ P.optMemberCons i r) := by
  rw [isIndividuallyRational_iff]
  intro i
  refine ⟨P.optMemberCons_mem_memberBox i r, fun db hdb ↦ ?_⟩
  rw [isBenchmarkFeasible_iff] at hdb
  have hmain := P.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack (r := r) hdb.1
  have h1 : 0 ≤ P.nemPayment (netCons db (r i)) -
      P.effRegimePrice (rTotal r) * netCons db (r i) :=
    sub_nonneg.mpr (P.mul_le_nemPayment_of_mem_Icc (P.effRegimePrice_mem_Icc (rTotal r))
      (netCons db (r i)))
  have h2 : 0 ≤ P.oeAllocationSlack i (rTotal r) (netCons db (r i)) :=
    P.oeAllocationSlack_nonneg hdb.2
  have h3 : 0 ≤ ∑ k, P.modulus i k / 2 * (db k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  linarith

/-- Profit neutrality (budget balance) of `oesAwarePolicy` at `optMemberCons` whenever
`CommunityRealizable P r`. -/
theorem oesAwarePolicy_isProfitNeutral [Nonempty ι] {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    P.IsProfitNeutral P.oesAwarePolicy r (fun i ↦ P.optMemberCons i r) := by
  rw [isProfitNeutral_iff]
  have hdiff := P.paymentDifference_eq hr
  dsimp only at hdiff
  have hsum : ∑ i, P.oesAwarePolicy.payment r i (netCons (P.optMemberCons i r) (r i)) =
      (∑ i, P.oesAwarePolicy.volumetric r i (netCons (P.optMemberCons i r) (r i))) -
        ∑ i, P.nonVolReward i (rTotal r) := by
    simp only [oesAwarePolicy_payment, oesAwarePolicy_volumetric, Finset.sum_sub_distrib]
  have heq_opt (i : ι) : P.memberDemand i (P.optPrice (rTotal r)) = P.optMemberCons i r :=
    (P.optMemberCons_def i r).symm
  simp_rw [heq_opt] at hdiff
  rw [hsum, P.sum_nonVolReward (rTotal r)]
  linarith

/-- Cost-causation conformity: `(oesAwarePolicy, fun i ↦ optMemberCons i r)` satisfies uniform
volumetric charges, monotone cost-causation, individual rationality, and profit neutrality
whenever `CommunityRealizable P r`. -/
theorem oesAwarePolicy_conformsCostCausation [Nonempty ι] {r : ι → ℝ}
    (hr : P.CommunityRealizable r) :
    P.ConformsCostCausation P.oesAwarePolicy r (fun i ↦ P.optMemberCons i r) := by
  rw [conformsCostCausation_iff]
  exact ⟨P.oesAwarePolicy_hasUniformVolumetricCharge r,
    P.oesAwarePolicy_isMonotoneCostCausing r,
    P.oesAwarePolicy_isIndividuallyRational r,
    P.oesAwarePolicy_isProfitNeutral hr⟩

end CostCausation

section CentralizedWelfare

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Realization-wise centralized community welfare
`∑ i, U_i(d_i) - P^{NEM}(∑ i, (1ᵀ d_i - r_i))`. -/
noncomputable def centralizedWelfare (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) : ℝ :=
  (∑ i, P.memberUtility i (d i)) - P.nemPayment (aggNetCons d r)

theorem centralizedWelfare_def (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) :
    P.centralizedWelfare r d = (∑ i, P.memberUtility i (d i)) - P.nemPayment (aggNetCons d r) := by
  unfold centralizedWelfare; rfl

/-- Optimal centralized community welfare `W^{*,NEM}_𝒩(r)` evaluated at `optMemberCons`. -/
noncomputable def optCentralizedWelfare (r : ι → ℝ) : ℝ :=
  P.centralizedWelfare r (fun i ↦ P.optMemberCons i r)

theorem optCentralizedWelfare_def (r : ι → ℝ) :
    P.optCentralizedWelfare r = P.centralizedWelfare r (fun i ↦ P.optMemberCons i r) := by
  unfold optCentralizedWelfare; rfl

/-- Strong-concavity quadratic gap at `optMemberCons` for `centralizedWelfare` over all
aggregate-OE feasible schedules `{d | P.IsAggregateOEFeasible r d}`. -/
theorem centralizedWelfare_le_opt_with_gap {r : ι → ℝ} (hr : P.CommunityRealizable r)
    {d : ι → EuclideanSpace ℝ κ} (hd : P.IsAggregateOEFeasible r d) :
    P.centralizedWelfare r d +
        ∑ i, ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 ≤
      P.optCentralizedWelfare r := by
  rw [isAggregateOEFeasible_iff] at hd
  rw [optCentralizedWelfare_def, centralizedWelfare_def, centralizedWelfare_def]
  have hlo : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hhi : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  have hsum_gap : (∑ i, P.memberUtility i (d i)) - P.optPrice (rTotal r) * aggCons d +
        ∑ i, ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 ≤
      (∑ i, P.memberUtility i (P.optMemberCons i r)) -
        P.optPrice (rTotal r) * aggCons (fun i ↦ P.optMemberCons i r) := by
    have hmem : ∀ i, P.memberUtility i (d i) - P.optPrice (rTotal r) * totalCons (d i) +
          ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 ≤
        P.memberUtility i (P.optMemberCons i r) -
          P.optPrice (rTotal r) * totalCons (P.optMemberCons i r) := by
      intro i
      rw [P.optMemberCons_def i r]
      exact P.sub_linear_le_sub_of_memberDemand (μ := P.optPrice (rTotal r)) (hd.1 i)
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmem i
    simpa only [aggCons_def, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] using htot
  have hcons_star : aggCons (fun i ↦ P.optMemberCons i r) =
      P.aggDemand (P.optPrice (rTotal r)) := P.aggCons_optMemberCons r
  by_cases h1 : rTotal r ≤ P.sigma1
  · have hnet_star : aggNetCons (fun i ↦ P.optMemberCons i r) r = P.aggZHi := by
      rw [aggNetCons_eq_sub, hcons_star, P.aggDemand_optPrice_of_le_sigma1 h1 hlo]; ring
    have hnem_star : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r) r) =
        P.buyRate * P.aggZHi := by
      rw [hnet_star, P.nemPayment_of_nonneg P.aggZHi_nonneg]
    have hc_star : aggCons (fun i ↦ P.optMemberCons i r) = rTotal r + P.aggZHi := by
      rw [hcons_star, P.aggDemand_optPrice_of_le_sigma1 h1 hlo]
    have hnem_d : P.buyRate * aggNetCons d r ≤ P.nemPayment (aggNetCons d r) :=
      P.mul_le_nemPayment_of_mem_Icc ⟨P.sell_le_buy, le_rfl⟩ (aggNetCons d r)
    have hmu : 0 ≤ P.optPrice (rTotal r) - P.buyRate := by
      rw [P.optPrice_of_le_sigma1 h1]; exact sub_nonneg.mpr (P.buyRate_le_chiPlus (rTotal r))
    have hzd : aggCons d ≤ rTotal r + P.aggZHi := by
      have hz := hd.2.2; rw [aggNetCons_eq_sub] at hz; linarith
    have hprod : 0 ≤ (P.optPrice (rTotal r) - P.buyRate) * (rTotal r + P.aggZHi - aggCons d) :=
      mul_nonneg hmu (sub_nonneg.mpr hzd)
    rw [hc_star] at hsum_gap
    rw [hnem_star]
    rw [aggNetCons_eq_sub] at hnem_d ⊢
    nlinarith
  · have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
    by_cases h2 : rTotal r < P.sigma2
    · have hp : P.optPrice (rTotal r) = P.buyRate := P.optPrice_of_mem_Ioo_12 h1gt h2
      have hnet_star : aggNetCons (fun i ↦ P.optMemberCons i r) r = P.sigma2 - rTotal r := by
        rw [aggNetCons_eq_sub, hcons_star, hp, P.sigma2_def]
      have hz0 : 0 ≤ aggNetCons (fun i ↦ P.optMemberCons i r) r := by
        rw [hnet_star]; rw [P.sigma1_def] at h1gt; linarith
      have hnem_star : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r) r) =
          P.buyRate * aggNetCons (fun i ↦ P.optMemberCons i r) r :=
        P.nemPayment_of_nonneg hz0
      have hnem_d : P.buyRate * aggNetCons d r ≤ P.nemPayment (aggNetCons d r) :=
        P.mul_le_nemPayment_of_mem_Icc ⟨P.sell_le_buy, le_rfl⟩ (aggNetCons d r)
      rw [hp] at hsum_gap
      simp only [aggNetCons_eq_sub] at hnem_star hnem_d ⊢
      rw [hnem_star]
      linarith
    · have h2ge : P.sigma2 ≤ rTotal r := not_lt.mp h2
      by_cases h3 : rTotal r ≤ P.sigma3
      · have hc_star : aggCons (fun i ↦ P.optMemberCons i r) = rTotal r := by
          rw [hcons_star, P.aggDemand_optPrice_of_mem_Icc_23 h2ge h3]
        have hnet_star : aggNetCons (fun i ↦ P.optMemberCons i r) r = 0 := by
          rw [aggNetCons_eq_sub, hc_star, sub_self]
        have hnem_star : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r) r) = 0 := by
          rw [hnet_star, P.nemPayment_zero]
        have hp_mem : P.optPrice (rTotal r) ∈ Set.Icc P.sellRate P.buyRate := by
          rw [P.optPrice_of_mem_Icc_23 h1gt h2ge h3]; exact P.chiZero_mem_Icc (rTotal r)
        have hnem_d : P.optPrice (rTotal r) * aggNetCons d r ≤ P.nemPayment (aggNetCons d r) :=
          P.mul_le_nemPayment_of_mem_Icc hp_mem (aggNetCons d r)
        rw [hc_star] at hsum_gap
        rw [hnem_star]
        rw [aggNetCons_eq_sub] at hnem_d ⊢
        nlinarith
      · have h3gt : P.sigma3 < rTotal r := lt_of_not_ge h3
        by_cases h4 : rTotal r < P.sigma4
        · have hp : P.optPrice (rTotal r) = P.sellRate := P.optPrice_of_mem_Ioo_34 h3gt h4
          have hnet_star : aggNetCons (fun i ↦ P.optMemberCons i r) r = P.sigma3 - rTotal r := by
            rw [aggNetCons_eq_sub, hcons_star, hp, P.sigma3_def]
          have hz0 : aggNetCons (fun i ↦ P.optMemberCons i r) r ≤ 0 := by
            rw [hnet_star]; linarith
          have hnem_star : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r) r) =
              P.sellRate * aggNetCons (fun i ↦ P.optMemberCons i r) r :=
            P.nemPayment_of_nonpos hz0
          have hnem_d : P.sellRate * aggNetCons d r ≤ P.nemPayment (aggNetCons d r) :=
            P.mul_le_nemPayment_of_mem_Icc ⟨le_rfl, P.sell_le_buy⟩ (aggNetCons d r)
          rw [hp] at hsum_gap
          simp only [aggNetCons_eq_sub] at hnem_star hnem_d ⊢
          rw [hnem_star]
          linarith
        · have h4ge : P.sigma4 ≤ rTotal r := not_lt.mp h4
          have hp : P.optPrice (rTotal r) = P.chiMinus (rTotal r) :=
            P.optPrice_of_ge_sigma4_of_gt h3gt h4ge
          have hc_star : aggCons (fun i ↦ P.optMemberCons i r) = rTotal r + P.aggZLo := by
            rw [hcons_star, P.aggDemand_optPrice_of_ge_sigma4 h4ge hhi]
          have hnet_star : aggNetCons (fun i ↦ P.optMemberCons i r) r = P.aggZLo := by
            rw [aggNetCons_eq_sub, hc_star]; ring
          have hnem_star : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r) r) =
              P.sellRate * P.aggZLo := by
            rw [hnet_star, P.nemPayment_of_nonpos P.aggZLo_nonpos]
          have hnem_d : P.sellRate * aggNetCons d r ≤ P.nemPayment (aggNetCons d r) :=
            P.mul_le_nemPayment_of_mem_Icc ⟨le_rfl, P.sell_le_buy⟩ (aggNetCons d r)
          have hmu : P.optPrice (rTotal r) - P.sellRate ≤ 0 := by
            rw [hp]; exact sub_nonpos.mpr (P.chiMinus_le_sellRate (rTotal r))
          have hzd : rTotal r + P.aggZLo ≤ aggCons d := by
            have hz := hd.2.1; rw [aggNetCons_eq_sub] at hz; linarith
          have hprod : 0 ≤ (P.optPrice (rTotal r) - P.sellRate) *
              (rTotal r + P.aggZLo - aggCons d) :=
            mul_nonneg_of_nonpos_of_nonpos hmu (sub_nonpos.mpr hzd)
          rw [hc_star] at hsum_gap
          rw [hnem_star]
          rw [aggNetCons_eq_sub] at hnem_d ⊢
          nlinarith

/-- Centralized welfare optimality: `optMemberCons` maximizes `centralizedWelfare r` over all
aggregate-OE feasible consumption schedules on closed device boxes `[d̲_i, d̄_i]`. -/
theorem isMaxOn_centralizedWelfare {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    IsMaxOn (P.centralizedWelfare r) {d | P.IsAggregateOEFeasible r d}
      (fun i ↦ P.optMemberCons i r) := by
  intro d hd
  have hgap := P.centralizedWelfare_le_opt_with_gap hr hd
  have hsq : 0 ≤ ∑ i, ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  change P.centralizedWelfare r d ≤ P.optCentralizedWelfare r
  linarith

/-- Uniqueness of the centralized welfare-maximizing schedule `optMemberCons`. -/
theorem eq_optMemberCons_of_isMaxOn_centralizedWelfare {r : ι → ℝ} (hr : P.CommunityRealizable r)
    {d : ι → EuclideanSpace ℝ κ} (hd : P.IsAggregateOEFeasible r d)
    (hmax : IsMaxOn (P.centralizedWelfare r) {x | P.IsAggregateOEFeasible r x} d) :
    d = fun i ↦ P.optMemberCons i r := by
  have hgap := P.centralizedWelfare_le_opt_with_gap hr hd
  have hfeas_star : P.IsAggregateOEFeasible r (fun i ↦ P.optMemberCons i r) := by
    rw [isAggregateOEFeasible_iff]
    exact ⟨fun i ↦ P.optMemberCons_mem_memberBox i r, P.optAggNetCons_mem_Icc hr⟩
  have hle : P.optCentralizedWelfare r ≤ P.centralizedWelfare r d := hmax hfeas_star
  have hsum0 : ∑ i, ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 ≤ 0 := by
    linarith
  have hterm0 : ∀ i k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 = 0 := by
    have hnonneg_i : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ∑ k, P.modulus i k / 2 * (d i k - P.optMemberCons i r k) ^ 2 := fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ by have hm := (P.modulus_pos i k).le; positivity
    intro i k
    have hsum_i_le : ∑ k', P.modulus i k' / 2 * (d i k' - P.optMemberCons i r k') ^ 2 ≤ 0 :=
      (Finset.single_le_sum hnonneg_i (Finset.mem_univ i)).trans hsum0
    have hnonneg_k : ∀ k' ∈ (Finset.univ : Finset κ),
        0 ≤ P.modulus i k' / 2 * (d i k' - P.optMemberCons i r k') ^ 2 := fun k' _ ↦ by
      have hm := (P.modulus_pos i k').le; positivity
    have hle_k := Finset.single_le_sum hnonneg_k (Finset.mem_univ k)
    exact le_antisymm (hle_k.trans hsum_i_le) (hnonneg_k k (Finset.mem_univ k))
  ext i k
  have hk := hterm0 i k
  have hpos : 0 < P.modulus i k / 2 := half_pos (P.modulus_pos i k)
  have hsq : (d i k - P.optMemberCons i r k) ^ 2 = 0 :=
    (mul_eq_zero.mp hk).resolve_left hpos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Five-regime piecewise formula for the centralized maximum community welfare
`W^{*,NEM}_𝒩(r)` under `P.CommunityRealizable r`. -/
theorem optCentralizedWelfare_pieces {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    P.optCentralizedWelfare r =
      if rTotal r ≤ P.sigma1 then
        (∑ i, P.memberUtility i (P.memberDemand i (P.chiPlus (rTotal r)))) - P.buyRate * P.aggZHi
      else if rTotal r < P.sigma2 then
        (∑ i, P.memberUtility i (P.memberDemand i P.buyRate)) -
          P.buyRate * (P.aggDemand P.buyRate - rTotal r)
      else if rTotal r ≤ P.sigma3 then
        ∑ i, P.memberUtility i (P.optMemberCons i r)
      else if rTotal r < P.sigma4 then
        (∑ i, P.memberUtility i (P.memberDemand i P.sellRate)) -
          P.sellRate * (P.aggDemand P.sellRate - rTotal r)
      else
        (∑ i, P.memberUtility i (P.optMemberCons i r)) - P.sellRate * P.aggZLo := by
  rw [optCentralizedWelfare_def, centralizedWelfare_def, P.optAggNetCons_eq hr]
  by_cases h1 : rTotal r ≤ P.sigma1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    simp only [optMemberCons_def, P.optPrice_of_le_sigma1 h1,
      P.nemPayment_of_nonneg P.aggZHi_nonneg]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1, ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
    by_cases h2 : rTotal r < P.sigma2
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      simp only [optMemberCons_def, P.optPrice_of_mem_Ioo_12 h1gt h2]
      rw [P.nemPayment_of_nonneg]
      rw [← P.sigma2_def]; rw [P.sigma1_def] at h1gt; linarith
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2, ite_eq_right_iff.mpr fun hy ↦ absurd hy h2]
      by_cases h3 : rTotal r ≤ P.sigma3
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
          P.nemPayment_zero, sub_zero]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h3, ite_eq_right_iff.mpr fun hy ↦ absurd hy h3]
        have h3gt : P.sigma3 < rTotal r := lt_of_not_ge h3
        by_cases h4 : rTotal r < P.sigma4
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn, ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]
          simp only [optMemberCons_def, P.optPrice_of_mem_Ioo_34 h3gt h4]
          rw [P.nemPayment_of_nonpos]
          rw [← P.sigma3_def]; linarith
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4,
            ite_eq_right_iff.mpr fun hy ↦ absurd hy h4,
            P.nemPayment_of_nonpos P.aggZLo_nonpos]

private theorem nemPayment_monotone : Monotone P.nemPayment := by
  intro a b hab
  rw [P.nemPayment_eq_max, P.nemPayment_eq_max]
  exact max_le_max (mul_le_mul_of_nonneg_left hab P.buy_nonneg)
    (mul_le_mul_of_nonneg_left hab P.sell_nonneg)

private theorem aggNetCons_optMemberCons_antitone {r₁ r₂ : ι → ℝ}
    (hr₁ : P.CommunityRealizable r₁) (hr₂ : P.CommunityRealizable r₂)
    (hr : rTotal r₁ ≤ rTotal r₂) :
    aggNetCons (fun i ↦ P.optMemberCons i r₂) r₂ ≤
      aggNetCons (fun i ↦ P.optMemberCons i r₁) r₁ := by
  rw [P.optAggNetCons_eq hr₁, P.optAggNetCons_eq hr₂]
  have hlo1 : P.aggDLo ≤ rTotal r₁ + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr₁
  have hhi2 : rTotal r₂ + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr₂
  split_ifs with ha1 hb1 ha2 hb2 hc1 hc2 hd1 hd2 <;>
    simp only [← P.sigma2_def, ← P.sigma3_def, P.sigma1_def, P.sigma4_def] at * <;>
    linarith [P.aggZHi_nonneg, P.aggZLo_nonpos, P.sigma1_le_sigma2, P.sigma2_le_sigma3,
      P.sigma3_le_sigma4]

/-- Monotonicity of the centralized maximum welfare `W^{*,NEM}_𝒩` in aggregate renewable
generation: if `rTotal r₁ ≤ rTotal r₂` and both profiles are `CommunityRealizable`, then
`P.optCentralizedWelfare r₁ ≤ P.optCentralizedWelfare r₂`. -/
theorem optCentralizedWelfare_monotone {r₁ r₂ : ι → ℝ} (hr₁ : P.CommunityRealizable r₁)
    (hr₂ : P.CommunityRealizable r₂) (hr : rTotal r₁ ≤ rTotal r₂) :
    P.optCentralizedWelfare r₁ ≤ P.optCentralizedWelfare r₂ := by
  rw [optCentralizedWelfare_def, centralizedWelfare_def, optCentralizedWelfare_def,
    centralizedWelfare_def]
  have hutil : ∑ i, P.memberUtility i (P.optMemberCons i r₁) ≤
      ∑ i, P.memberUtility i (P.optMemberCons i r₂) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [memberUtility_def, memberUtility_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbox1 := P.optMemberCons_mem_memberBox i r₁
    have hbox2 := P.optMemberCons_mem_memberBox i r₂
    rw [mem_memberBox_iff] at hbox1 hbox2
    have h01 : 0 ≤ P.optMemberCons i r₁ k := (P.dLo_nonneg i k).trans (hbox1 k).1
    have h02 : 0 ≤ P.optMemberCons i r₂ k := (P.dLo_nonneg i k).trans (hbox2 k).1
    have hd_le : P.optMemberCons i r₁ k ≤ P.optMemberCons i r₂ k := by
      rw [optMemberCons_def, optMemberCons_def]
      exact P.memberDemand_antitone_coord i k (P.optPrice_antitone hr)
    exact P.monotoneOn_utility i k h01 h02 hd_le
  have hnem : P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r₂) r₂) ≤
      P.nemPayment (aggNetCons (fun i ↦ P.optMemberCons i r₁) r₁) :=
    P.nemPayment_monotone (P.aggNetCons_optMemberCons_antitone hr₁ hr₂ hr)
  linarith

end CentralizedWelfare

section StackelbergEquilibrium

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Pointwise welfare equivalence: under `oesAwarePolicy` and `optMemberCons`, aggregate member
surplus equals centralized maximum welfare `optCentralizedWelfare r`. -/
theorem sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare [Nonempty ι] {r : ι → ℝ}
    (hr : P.CommunityRealizable r) :
    ∑ i, P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
      P.optCentralizedWelfare r := by
  have hpn := P.oesAwarePolicy_isProfitNeutral hr
  rw [isProfitNeutral_iff] at hpn
  simp only [memberSurplus_def, Finset.sum_sub_distrib]
  rw [hpn, optCentralizedWelfare_def, centralizedWelfare_def]

/-- Pointwise upper-level dominance: for every realization `r` with `CommunityRealizable P r`
and every realization-wise admissible `(χ, ψ)`, the aggregate member surplus under `(χ, ψ)` is
bounded above by `optCentralizedWelfare r` (`oesAwarePolicy` at `optMemberCons`). -/
theorem oesAware_pointwise_welfare_max [Nonempty ι] {r : ι → ℝ} (hr : P.CommunityRealizable r)
    {χ : PricingPolicy ι} {ψ : (ι → ℝ) → ι → EuclideanSpace ℝ κ}
    (hadm : P.IsAdmissibleAt χ ψ r) :
    ∑ i, P.memberSurplus χ r i (ψ r i) ≤
      ∑ i, P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
  rw [P.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare hr]
  rw [isAdmissibleAt_iff] at hadm
  have hcc := hadm.2.1
  rw [conformsCostCausation_iff] at hcc
  have hpn := hcc.2.2.2
  rw [isProfitNeutral_iff] at hpn
  have hsum : ∑ i, P.memberSurplus χ r i (ψ r i) = P.centralizedWelfare r (ψ r) := by
    simp only [memberSurplus_def, Finset.sum_sub_distrib]
    rw [hpn, centralizedWelfare_def]
  rw [hsum]
  exact P.isMaxOn_centralizedWelfare hr hadm.2.2

private theorem optPrice_le_maxMarg (rN : ℝ) : P.optPrice rN ≤ P.maxMarg := by
  rw [optPrice_def]
  split_ifs
  · exact (P.chiPlus_mem_Icc rN).2
  · exact P.buyRate_le_maxMarg
  · exact (P.chiZero_mem_Icc rN).2.trans P.buyRate_le_maxMarg
  · exact P.sell_le_buy.trans P.buyRate_le_maxMarg
  · exact ((P.chiMinus_le_sellRate rN).trans P.sell_le_buy).trans P.buyRate_le_maxMarg

private theorem abs_nonVolReward_le (i : ι) (rN : ℝ) :
    |P.nonVolReward i rN| ≤ P.maxMarg * max |P.aBar i| |P.aUnder i| := by
  rw [nonVolReward_def]
  split_ifs
  · rw [abs_mul]
    have h1 : |P.chiPlus rN - P.buyRate| ≤ P.maxMarg := by
      have hmem := P.chiPlus_mem_Icc rN
      rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)]
      linarith [P.buy_nonneg, hmem.2]
    exact mul_le_mul h1 (le_max_left _ _) (abs_nonneg _)
      (P.buy_nonneg.trans P.buyRate_le_maxMarg)
  · rw [abs_mul]
    have h1 : |P.chiMinus rN - P.sellRate| ≤ P.maxMarg := by
      have hmem := P.chiMinus_mem_Icc rN
      rw [abs_of_nonpos (sub_nonpos.mpr hmem.2)]
      linarith [hmem.1, P.sell_le_buy, P.buyRate_le_maxMarg]
    exact mul_le_mul h1 (le_max_right _ _) (abs_nonneg _)
      (P.buy_nonneg.trans P.buyRate_le_maxMarg)
  · rw [abs_zero]
    exact mul_nonneg (P.buy_nonneg.trans P.buyRate_le_maxMarg)
      (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Measurability of the equilibrium member surplus `ω ↦ S_i^{χ*}(d_i*(R ω) | R ω)`. -/
theorem measurable_optMemberSurplus {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i)) (i : ι) :
    Measurable (fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω))) := by
  have h_rTotal : Measurable (fun ω ↦ rTotal (R ω)) := by
    have heq : (fun ω ↦ rTotal (R ω)) = fun ω ↦ ∑ j, R ω j :=
      funext fun ω ↦ rTotal_def (R ω)
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ hR_meas j
  have h_optPrice : Measurable (fun ω ↦ P.optPrice (rTotal (R ω))) :=
    P.measurable_optPrice.comp h_rTotal
  have h_coord : ∀ k, Measurable (fun ω ↦ P.optMemberCons i (R ω) k) := by
    intro k
    have heq : (fun ω ↦ P.optMemberCons i (R ω) k) =
        fun ω ↦ clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) (P.optPrice (rTotal (R ω))) :=
      funext fun ω ↦ by rw [optMemberCons_def, memberDemand_apply]
    rw [heq]
    have hcont := continuous_clampedInv (P.dLo_le_dHi i k) (P.modulus_pos i k)
      (P.strongConcaveOn_utility i k) (P.hasDerivAt_utility i k) (P.continuousOn_margUtil i k)
    exact hcont.measurable.comp h_optPrice
  have h_util_k : ∀ k, Measurable (fun ω ↦ P.utility i k (P.optMemberCons i (R ω) k)) := by
    intro k
    have hcont_proj : Continuous (fun x : ℝ ↦
        P.utility i k (Set.projIcc (P.dLo i k) (P.dHi i k) (P.dLo_le_dHi i k) x)) :=
      (P.continuousOn_utility i k).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun x ↦ (Set.projIcc _ _ (P.dLo_le_dHi i k) x).2
    have heq : (fun ω ↦ P.utility i k (P.optMemberCons i (R ω) k)) =
        fun ω ↦ P.utility i k (Set.projIcc (P.dLo i k) (P.dHi i k) (P.dLo_le_dHi i k)
          (P.optMemberCons i (R ω) k)) := by
      ext ω
      have hmem := P.optMemberCons_mem_memberBox i (R ω)
      rw [mem_memberBox_iff] at hmem
      rw [Set.projIcc_of_mem (P.dLo_le_dHi i k) (hmem k)]
    rw [heq]
    exact hcont_proj.measurable.comp (h_coord k)
  have h_util : Measurable (fun ω ↦ P.memberUtility i (P.optMemberCons i (R ω))) := by
    have heq : (fun ω ↦ P.memberUtility i (P.optMemberCons i (R ω))) =
        fun ω ↦ ∑ k, P.utility i k (P.optMemberCons i (R ω) k) :=
      funext fun ω ↦ memberUtility_def _ _ _
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ h_util_k k
  have h_cons : Measurable (fun ω ↦ totalCons (P.optMemberCons i (R ω))) := by
    have heq : (fun ω ↦ totalCons (P.optMemberCons i (R ω))) =
        fun ω ↦ ∑ k, P.optMemberCons i (R ω) k :=
      funext fun ω ↦ totalCons_def _
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ h_coord k
  have h_rew : Measurable (fun ω ↦ P.nonVolReward i (rTotal (R ω))) :=
    (P.measurable_nonVolReward i).comp h_rTotal
  have heq : (fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω))) =
      fun ω ↦ P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * (totalCons (P.optMemberCons i (R ω)) - R ω i) +
        P.nonVolReward i (rTotal (R ω)) := by
    ext ω
    rw [memberSurplus_def, oesAwarePolicy_payment, netCons_def]
    ring
  rw [heq]
  exact (h_util.sub (h_optPrice.mul (h_cons.sub (hR_meas i)))).add h_rew

/-- Integrability of the equilibrium member surplus under finite-measure integrable `R`. -/
theorem integrable_optMemberSurplus {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ) (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ) (i : ι) :
    Integrable (fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)))
      ℙ := by
  let U_bound : ℝ := ∑ k, max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)|
  let C_bound : ℝ :=
    U_bound + P.maxMarg * max |P.memberDLo i| |P.memberDHi i| +
      P.maxMarg * max |P.aBar i| |P.aUnder i|
  have hdom : Integrable (fun ω ↦ C_bound + P.maxMarg * ‖R ω i‖) ℙ :=
    (integrable_const C_bound).add ((hR_int i).norm.const_mul P.maxMarg)
  refine hdom.mono' (P.measurable_optMemberSurplus R hR_meas i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, memberSurplus_def, oesAwarePolicy_payment, netCons_def]
  have heq_s : P.memberUtility i (P.optMemberCons i (R ω)) -
      (P.optPrice (rTotal (R ω)) * (totalCons (P.optMemberCons i (R ω)) - R ω i) -
        P.nonVolReward i (rTotal (R ω))) =
      P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω)) +
        P.optPrice (rTotal (R ω)) * R ω i + P.nonVolReward i (rTotal (R ω)) := by ring
  rw [heq_s]
  have hU_le : |P.memberUtility i (P.optMemberCons i (R ω))| ≤ U_bound := by
    rw [memberUtility_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hmem := P.optMemberCons_mem_memberBox i (R ω)
    rw [mem_memberBox_iff] at hmem
    have h0lo : 0 ≤ P.dLo i k := P.dLo_nonneg i k
    have h0d : 0 ≤ P.optMemberCons i (R ω) k := h0lo.trans (hmem k).1
    have h0hi : 0 ≤ P.dHi i k := h0d.trans (hmem k).2
    have hloU : P.utility i k (P.dLo i k) ≤ P.utility i k (P.optMemberCons i (R ω) k) :=
      P.monotoneOn_utility i k h0lo h0d (hmem k).1
    have hhiU : P.utility i k (P.optMemberCons i (R ω) k) ≤ P.utility i k (P.dHi i k) :=
      P.monotoneOn_utility i k h0d h0hi (hmem k).2
    have hmax1 : |P.utility i k (P.dLo i k)| ≤
        max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)| := le_max_left _ _
    have hmax2 : |P.utility i k (P.dHi i k)| ≤
        max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)| := le_max_right _ _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (P.utility i k (P.dLo i k))],
      by linarith [le_abs_self (P.utility i k (P.dHi i k))]⟩
  have hP_nonneg : 0 ≤ P.optPrice (rTotal (R ω)) := P.optPrice_nonneg _
  have hP_le : P.optPrice (rTotal (R ω)) ≤ P.maxMarg := P.optPrice_le_maxMarg _
  have hP_abs : |P.optPrice (rTotal (R ω))| ≤ P.maxMarg := by
    rwa [abs_of_nonneg hP_nonneg]
  have hC_abs : |totalCons (P.optMemberCons i (R ω))| ≤ max |P.memberDLo i| |P.memberDHi i| := by
    have hI := P.totalCons_mem_Icc_of_mem_memberBox (P.optMemberCons_mem_memberBox i (R ω))
    rw [abs_le]
    exact ⟨by linarith [hI.1, neg_abs_le (P.memberDLo i),
        le_max_left |P.memberDLo i| |P.memberDHi i|],
      by linarith [hI.2, le_abs_self (P.memberDHi i),
        le_max_right |P.memberDLo i| |P.memberDHi i|]⟩
  have hPC : |P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω))| ≤
      P.maxMarg * max |P.memberDLo i| |P.memberDHi i| := by
    rw [abs_mul]
    exact mul_le_mul hP_abs hC_abs (abs_nonneg _) (P.buy_nonneg.trans P.buyRate_le_maxMarg)
  have hPR : |P.optPrice (rTotal (R ω)) * R ω i| ≤ P.maxMarg * ‖R ω i‖ := by
    rw [abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hP_abs (abs_nonneg _)
  have hA : |P.nonVolReward i (rTotal (R ω))| ≤ P.maxMarg * max |P.aBar i| |P.aUnder i| :=
    P.abs_nonVolReward_le i (rTotal (R ω))
  have htri1 : |P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω)) +
        P.optPrice (rTotal (R ω)) * R ω i + P.nonVolReward i (rTotal (R ω))| ≤
      |P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω)) +
        P.optPrice (rTotal (R ω)) * R ω i| + |P.nonVolReward i (rTotal (R ω))| := abs_add_le _ _
  have htri2 : |P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω)) +
        P.optPrice (rTotal (R ω)) * R ω i| ≤
      |P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω))| +
        |P.optPrice (rTotal (R ω)) * R ω i| := abs_add_le _ _
  have htri3 : |P.memberUtility i (P.optMemberCons i (R ω)) -
        P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω))| ≤
      |P.memberUtility i (P.optMemberCons i (R ω))| +
        |P.optPrice (rTotal (R ω)) * totalCons (P.optMemberCons i (R ω))| := abs_sub _ _
  dsimp only [C_bound]
  linarith

/-- Integrability of the optimal centralized community welfare `ω ↦ optCentralizedWelfare (R ω)`
under a finite-measure measurable, integrable, `CommunityRealizable` renewable process `R`. -/
theorem integrable_optCentralizedWelfare {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ) (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω)) :
    Integrable (fun ω ↦ P.optCentralizedWelfare (R ω)) ℙ := by
  by_cases hne : Nonempty ι
  · have heq : (fun ω ↦ P.optCentralizedWelfare (R ω)) =
        fun ω ↦ ∑ i, P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) :=
      funext fun ω ↦ (P.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare (hR_real ω)).symm
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      P.integrable_optMemberSurplus R hR_meas hR_int i
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hu : (Finset.univ : Finset ι) = ∅ := @Finset.univ_eq_empty ι _ hEmpty
    have heq : (fun ω ↦ P.optCentralizedWelfare (R ω)) = fun _ ↦ 0 := by
      ext ω
      rw [optCentralizedWelfare_def, centralizedWelfare_def, aggNetCons_def, hu]
      simp
    rw [heq]
    exact integrable_zero Ω ℝ ℙ

/-- Expected community welfare under `(oesAwarePolicy, optMemberCons)` equals the Bochner integral
of the centralized maximum community welfare `optCentralizedWelfare (R ω)`. -/
theorem expectedWelfare_oesAwarePolicy_eq_integral_optCentralizedWelfare [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω)) :
    P.expectedWelfare ℙ R P.oesAwarePolicy (fun r i ↦ P.optMemberCons i r) =
      ∫ ω, P.optCentralizedWelfare (R ω) ∂ℙ := by
  rw [expectedWelfare_def]
  have hsum : ∑ i, ∫ ω, P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) ∂ℙ =
      ∫ ω, ∑ i, P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) ∂ℙ :=
    (integral_finsetSum Finset.univ fun i _ ↦
      P.integrable_optMemberSurplus R hR_meas hR_int i).symm
  rw [hsum]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    P.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare (hR_real ω))

/-- Expected centralized welfare optimality: for every random consumption schedule
`D : Ω → ι → EuclideanSpace ℝ κ` that is aggregate-OE feasible pointwise and has integrable
centralized welfare, its expected centralized welfare is bounded above by
`∫ ω, P.optCentralizedWelfare (R ω) ∂ℙ`. -/
theorem integral_centralizedWelfare_le_integral_optCentralizedWelfare
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω))
    (D : Ω → ι → EuclideanSpace ℝ κ)
    (hD_feas : ∀ ω, P.IsAggregateOEFeasible (R ω) (D ω))
    (hD_int : Integrable (fun ω ↦ P.centralizedWelfare (R ω) (D ω)) ℙ) :
    ∫ ω, P.centralizedWelfare (R ω) (D ω) ∂ℙ ≤ ∫ ω, P.optCentralizedWelfare (R ω) ∂ℙ :=
  integral_mono hD_int (P.integrable_optCentralizedWelfare R hR_meas hR_int hR_real) fun ω ↦
    P.isMaxOn_centralizedWelfare (hR_real ω) (hD_feas ω)

/-- Decentralized achievement of expected centralized social welfare: for every pointwise
aggregate-OE feasible random schedule `D` with integrable centralized welfare, its expected
centralized welfare is bounded above by `expectedWelfare ℙ R oesAwarePolicy optMemberCons`. -/
theorem integral_centralizedWelfare_le_expectedWelfare_oesAwarePolicy [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω))
    (D : Ω → ι → EuclideanSpace ℝ κ)
    (hD_feas : ∀ ω, P.IsAggregateOEFeasible (R ω) (D ω))
    (hD_int : Integrable (fun ω ↦ P.centralizedWelfare (R ω) (D ω)) ℙ) :
    ∫ ω, P.centralizedWelfare (R ω) (D ω) ∂ℙ ≤
      P.expectedWelfare ℙ R P.oesAwarePolicy (fun r i ↦ P.optMemberCons i r) := by
  rw [P.expectedWelfare_oesAwarePolicy_eq_integral_optCentralizedWelfare ℙ R hR_meas hR_int
    hR_real]
  exact P.integral_centralizedWelfare_le_integral_optCentralizedWelfare ℙ R hR_meas hR_int
    hR_real D hD_feas hD_int

/-- Stochastic Stackelberg equilibrium optimality: `(oesAwarePolicy, fun r i ↦ optMemberCons i r)`
is a Stackelberg equilibrium on any finite measure space `(Ω, ℙ)` with measurable, integrable,
`CommunityRealizable` renewable process `R`, maximizing expected community social welfare over all
admissible mechanisms `(χ, ψ)`. -/
theorem oesAware_isStackelbergEquilibrium [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω)) :
    P.IsStackelbergEquilibrium ℙ R P.oesAwarePolicy (fun r i ↦ P.optMemberCons i r) := by
  rw [isStackelbergEquilibrium_iff]
  have h_int_star : ∀ i, Integrable
      (fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω))) ℙ :=
    fun i ↦ P.integrable_optMemberSurplus R hR_meas hR_int i
  have hadm_star :
      P.IsAdmissibleMechanism ℙ R P.oesAwarePolicy (fun r i ↦ P.optMemberCons i r) := by
    rw [isAdmissibleMechanism_iff]
    refine ⟨fun ω ↦ ?_, h_int_star⟩
    rw [isAdmissibleAt_iff, isFollowerOptimal_iff, isAggregateOEFeasible_iff]
    exact ⟨fun i ↦ ⟨P.optMemberCons_mem_memberBox i (R ω),
        fun d' hd' ↦ P.isMaxOn_optMemberCons i (R ω) hd'⟩,
      P.oesAwarePolicy_conformsCostCausation (hR_real ω),
      ⟨fun i ↦ P.optMemberCons_mem_memberBox i (R ω), P.optAggNetCons_mem_Icc (hR_real ω)⟩⟩
  refine ⟨hadm_star, ?_, ?_⟩
  · intro ψ hψ ω i
    exact P.isMaxOn_optMemberCons i (R ω) (hψ ω i)
  · intro χ ψ hadm
    rw [expectedWelfare_def, expectedWelfare_def]
    rw [isAdmissibleMechanism_iff] at hadm
    have hsum1 : ∑ i, ∫ ω, P.memberSurplus χ (R ω) i (ψ (R ω) i) ∂ℙ =
        ∫ ω, ∑ i, P.memberSurplus χ (R ω) i (ψ (R ω) i) ∂ℙ :=
      (integral_finsetSum Finset.univ fun i _ ↦ hadm.2 i).symm
    have hsum2 : ∑ i, ∫ ω, P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) ∂ℙ =
        ∫ ω, ∑ i, P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) ∂ℙ :=
      (integral_finsetSum Finset.univ fun i _ ↦ h_int_star i).symm
    rw [hsum1, hsum2]
    refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hadm.2 i)
      (integrable_finsetSum Finset.univ fun i _ ↦ h_int_star i) fun ω ↦ ?_
    exact P.oesAware_pointwise_welfare_max (hR_real ω) (hadm.1 ω)

end StackelbergEquilibrium

end EnergyCommunity

end Papers.arxiv_2402_17201
