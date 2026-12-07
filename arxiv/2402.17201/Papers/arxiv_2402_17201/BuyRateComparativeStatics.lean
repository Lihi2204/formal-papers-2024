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

public import Papers.arxiv_2402_17201.OEMonotonicity

/-!
# Proposition 2 & Table I: Import-Tariff Comparative Statics (`π⁺`)

Complete regime-by-regime comparative statics of the member Value of Community `VoC_i(r)` with
respect to the retail import rate `π⁺` (`withBuyRate`), formalizing Proposition 2, all 25 red
`π⁺` entries across the `5 × 5` `(r_𝒩, r_i)` regime grid of
Table I (`\label{tab:PropDepiction}`, `VoC.tex:41-61`), and `appendixB_v2/CompStatics.tex:22-46` of
`arXiv:2402.17201v3`.

## Main declarations

- `EnergyCommunity.benchOptSurplus_withBuyRate_bounds`: global revealed-preference bounds on
  the benchmark surplus shift under an import-rate change.
- `EnergyCommunity.memberVoC_withBuyRate_lt_sigma1`,
  `EnergyCommunity.memberVoC_withBuyRate_regime2_*`,
  `EnergyCommunity.memberVoC_withBuyRate_ge_sigma2`,
  `EnergyCommunity.memberVoC_withBuyRate_ge_sigma2_ge_delta2`: all 25 `π⁺` cells of Table I's
  `5 × 5` grid (5 member-renewable rows `×` 5 community-renewable columns).
- `EnergyCommunity.prop2_table1_withBuyRate`: unified 25-cell summary for `π⁺`.

## Source correspondence

- `VoC.tex:30-61` (`\label{prop:VoCwithpi}`, Table I `\label{tab:PropDepiction}`) and
  `appendixB_v2/CompStatics.tex:22-46`.
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set

namespace EnergyCommunity

section BuyRateComparativeStatics

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

theorem withBuyRate_memberBox (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).memberBox i = P.memberBox i := by
  rw [memberBox_def, memberBox_def]
  simp_rw [P.withBuyRate_dLo πPlus' hle, P.withBuyRate_dHi πPlus' hle]

theorem withBuyRate_memberUtility (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι)
    (d : EuclideanSpace ℝ κ) :
    (P.withBuyRate πPlus' hle).memberUtility i d = P.memberUtility i d := by
  rw [memberUtility_def, memberUtility_def]
  simp_rw [P.withBuyRate_utility πPlus' hle]

theorem withBuyRate_memberDemand (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) (μ : ℝ) :
    (P.withBuyRate πPlus' hle).memberDemand i μ = P.memberDemand i μ := by
  ext k
  rw [memberDemand_apply, memberDemand_apply, P.withBuyRate_dLo πPlus' hle,
    P.withBuyRate_dHi πPlus' hle]
  have hm : (P.withBuyRate πPlus' hle).margUtil i k = P.margUtil i k :=
    funext fun d ↦ P.withBuyRate_margUtil πPlus' hle i k d
  rw [hm]

theorem withBuyRate_aggDemand (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (μ : ℝ) :
    (P.withBuyRate πPlus' hle).aggDemand μ = P.aggDemand μ := by
  rw [aggDemand_def, aggDemand_def]
  simp_rw [P.withBuyRate_memberDemand πPlus' hle]

theorem withBuyRate_sigma2 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma2 = P.aggDemand πPlus' := by
  rw [sigma2_def, P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_buyRate]

theorem withBuyRate_sigma1 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma1 = P.aggDemand πPlus' - P.aggZHi := by
  rw [sigma1_def, P.withBuyRate_sigma2 πPlus' hle, P.withBuyRate_aggZHi]

theorem withBuyRate_sigma3 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma3 = P.sigma3 := by
  rw [sigma3_def, sigma3_def, P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_sellRate]

theorem withBuyRate_sigma4 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma4 = P.sigma4 := by
  rw [sigma4_def, sigma4_def, P.withBuyRate_sigma3 πPlus' hle, P.withBuyRate_aggZLo]

theorem withBuyRate_delta2 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta2 i = totalCons (P.memberDemand i πPlus') := by
  rw [delta2_def, P.withBuyRate_memberDemand πPlus' hle, P.withBuyRate_buyRate]

theorem withBuyRate_delta1 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta1 i = totalCons (P.memberDemand i πPlus') - P.zHi i := by
  rw [delta1_def, P.withBuyRate_delta2 πPlus' hle, P.withBuyRate_zHi]

theorem withBuyRate_delta3 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta3 i = P.delta3 i := by
  rw [delta3_def, delta3_def, P.withBuyRate_memberDemand πPlus' hle, P.withBuyRate_sellRate]

theorem withBuyRate_delta4 (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta4 i = P.delta4 i := by
  rw [delta4_def, delta4_def, P.withBuyRate_delta3 πPlus' hle, P.withBuyRate_zLo]

theorem withBuyRate_aBar (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).aBar i = P.aBar i := by
  rw [aBar_def, aBar_def, P.withBuyRate_aggZHi]
  simp_rw [P.withBuyRate_zHi πPlus' hle]

theorem withBuyRate_aUnder (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).aUnder i = P.aUnder i := by
  rw [aUnder_def, aUnder_def, P.withBuyRate_aggZLo]
  simp_rw [P.withBuyRate_zLo πPlus' hle]

theorem withBuyRate_chiMinus (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (rN : ℝ) :
    (P.withBuyRate πPlus' hle).chiMinus rN = P.chiMinus rN := by
  rw [chiMinus_def, chiMinus_def]
  simp_rw [P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_sellRate, P.withBuyRate_aggZLo]

theorem withBuyRate_memberRealizable (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus')
    (i : ι) (r_i : ℝ) :
    (P.withBuyRate πPlus' hle).MemberRealizable i r_i ↔ P.MemberRealizable i r_i := by
  simp only [memberRealizable_iff, memberDLo_def, memberDHi_def, P.withBuyRate_zLo,
    P.withBuyRate_zHi]
  simp_rw [P.withBuyRate_dLo πPlus' hle, P.withBuyRate_dHi πPlus' hle]

theorem withBuyRate_communityRealizable (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (r : ι → ℝ) :
    (P.withBuyRate πPlus' hle).CommunityRealizable r ↔ P.CommunityRealizable r := by
  simp only [communityRealizable_iff, P.withBuyRate_memberRealizable πPlus' hle]

theorem withBuyRate_delta2_le {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta2 i ≤ P.delta2 i := by
  rw [P.withBuyRate_delta2 πPlus' hle, P.delta2_def i]
  exact P.totalCons_memberDemand_antitone i hbuy

theorem withBuyRate_delta1_le {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).delta1 i ≤ P.delta1 i := by
  have h2 := P.withBuyRate_delta2_le hle hbuy i
  rw [P.withBuyRate_delta2 πPlus' hle, P.delta2_def i] at h2
  rw [P.withBuyRate_delta1 πPlus' hle, P.delta1_def i, P.delta2_def i]
  linarith

theorem withBuyRate_sigma2_le {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma2 ≤ P.sigma2 := by
  rw [P.withBuyRate_sigma2 πPlus' hle, P.sigma2_def]
  exact P.aggDemand_antitone hbuy

theorem withBuyRate_sigma1_le {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sigma1 ≤ P.sigma1 := by
  rw [P.withBuyRate_sigma1 πPlus' hle, P.sigma1_def, P.sigma2_def]
  linarith [P.aggDemand_antitone hbuy]

theorem nemPayment_withBuyRate_sub (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (z : ℝ) :
    (P.withBuyRate πPlus' hle).nemPayment z - P.nemPayment z =
      (πPlus' - P.buyRate) * max z 0 := by
  by_cases hz : 0 ≤ z
  · rw [(P.withBuyRate πPlus' hle).nemPayment_of_nonneg hz, P.nemPayment_of_nonneg hz,
      P.withBuyRate_buyRate, max_eq_left hz]
    ring
  · have hzlt : z < 0 := lt_of_not_ge hz
    rw [(P.withBuyRate πPlus' hle).nemPayment_of_nonpos hzlt.le, P.nemPayment_of_nonpos hzlt.le,
      P.withBuyRate_sellRate, max_eq_right hzlt.le]
    ring

/-- Global revealed-preference lower and upper bounds on the benchmark surplus change under an
increase `π⁺ ≤ πPlus'` in the import rate. -/
theorem benchOptSurplus_withBuyRate_bounds {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    -(πPlus' - P.buyRate) * max (netCons (P.benchOptCons i r_i) r_i) 0 ≤
        (P.withBuyRate πPlus' hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i ∧
      (P.withBuyRate πPlus' hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i ≤
        -(πPlus' - P.buyRate) *
          max (netCons ((P.withBuyRate πPlus' hle).benchOptCons i r_i) r_i) 0 := by
  let P' := P.withBuyRate πPlus' hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withBuyRate_memberRealizable πPlus' hle i r_i).2 hr
  have hfeas1 : P'.IsBenchmarkFeasible i r_i (P.benchOptCons i r_i) := by
    have h := P.benchOptCons_isBenchmarkFeasible hr
    rw [isBenchmarkFeasible_iff] at h ⊢
    rw [P.withBuyRate_memberBox πPlus' hle, P.withBuyRate_zLo πPlus' hle,
      P.withBuyRate_zHi πPlus' hle]
    exact h
  have hfeas2 : P.IsBenchmarkFeasible i r_i (P'.benchOptCons i r_i) := by
    have h := P'.benchOptCons_isBenchmarkFeasible hr'
    rw [isBenchmarkFeasible_iff] at h ⊢
    rw [P.withBuyRate_memberBox πPlus' hle, P.withBuyRate_zLo πPlus' hle,
      P.withBuyRate_zHi πPlus' hle] at h
    exact h
  have h1' := P'.isMaxOn_benchOptCons hr' hfeas1
  have h2' := P.isMaxOn_benchOptCons hr hfeas2
  rw [← P'.benchOptSurplus_def] at h1'
  rw [← P.benchOptSurplus_def] at h2'
  change P'.benchmarkSurplus i r_i (P.benchOptCons i r_i) ≤ P'.benchOptSurplus i r_i at h1'
  change P.benchmarkSurplus i r_i (P'.benchOptCons i r_i) ≤ P.benchOptSurplus i r_i at h2'
  rw [benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def] at h1' h2'
  rw [benchOptSurplus_def, benchOptSurplus_def]
  have hn1 := P.nemPayment_withBuyRate_sub πPlus' hle (netCons (P.benchOptCons i r_i) r_i)
  have hn2 := P.nemPayment_withBuyRate_sub πPlus' hle (netCons (P'.benchOptCons i r_i) r_i)
  dsimp only [P'] at h1' h2' hn2 ⊢
  rw [P.withBuyRate_memberUtility πPlus' hle, P.withBuyRate_memberUtility πPlus' hle] at h1'
  rw [benchmarkSurplus_def, benchmarkSurplus_def, P.withBuyRate_memberUtility πPlus' hle]
  constructor <;> linarith

theorem benchOptSurplus_withBuyRate_le {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    (P.withBuyRate πPlus' hle).benchOptSurplus i r_i ≤ P.benchOptSurplus i r_i := by
  have hb := (P.benchOptSurplus_withBuyRate_bounds hle hr).2
  have h0 : 0 ≤ (πPlus' - P.buyRate) *
      max (netCons ((P.withBuyRate πPlus' hle).benchOptCons i r_i) r_i) 0 :=
    mul_nonneg (sub_nonneg.mpr hbuy) (le_max_right _ _)
  linarith

theorem benchOptSurplus_withBuyRate_of_le_delta1 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i)
    (h1' : r_i ≤ (P.withBuyRate πPlus' hle).delta1 i) :
    (P.withBuyRate πPlus' hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i =
      -(πPlus' - P.buyRate) * P.zHi i := by
  let P' := P.withBuyRate πPlus' hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withBuyRate_memberRealizable πPlus' hle i r_i).2 hr
  have h1 : r_i ≤ P.delta1 i := h1'.trans (P.withBuyRate_delta1_le hle hbuy i)
  have hb := P.benchOptSurplus_withBuyRate_bounds hle hr
  have hnet : netCons (P.benchOptCons i r_i) r_i = P.zHi i := by
    rw [netCons_def,
      P.totalCons_benchOptCons_of_le_delta1 h1 (P.memberRealizable_iff.mp hr).2.1]
    ring
  have hnet' : netCons (P'.benchOptCons i r_i) r_i = P.zHi i := by
    rw [netCons_def,
      P'.totalCons_benchOptCons_of_le_delta1 h1' (P'.memberRealizable_iff.mp hr').2.1,
      P.withBuyRate_zHi]
    ring
  dsimp only [P'] at hb hnet' ⊢
  rw [hnet, hnet', max_eq_left (P.zHi_nonneg i)] at hb
  linarith

theorem benchOptSurplus_withBuyRate_of_ge_delta2 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i)
    (h2 : P.delta2 i ≤ r_i) :
    (P.withBuyRate πPlus' hle).benchOptSurplus i r_i = P.benchOptSurplus i r_i := by
  let P' := P.withBuyRate πPlus' hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withBuyRate_memberRealizable πPlus' hle i r_i).2 hr
  have h2' : P'.delta2 i ≤ r_i := (P.withBuyRate_delta2_le hle hbuy i).trans h2
  have hb := P.benchOptSurplus_withBuyRate_bounds hle hr
  have hnet : netCons (P.benchOptCons i r_i) r_i ≤ 0 := by
    have hp : P.delta1 i < r_i ∨ P.delta1 i = r_i :=
      lt_or_eq_of_le ((P.delta1_le_delta2 i).trans h2)
    rcases hp with h1gt | heq
    · by_cases h3 : r_i ≤ P.delta3 i
      · rw [netCons_def, P.totalCons_benchOptCons_of_mem_Icc_23 h2 h3]; linarith
      · have h3gt : P.delta3 i < r_i := lt_of_not_ge h3
        by_cases h4 : r_i < P.delta4 i
        · rw [netCons_def, benchOptCons_def, P.benchPrice_of_mem_Ioo_34 h3gt h4,
            ← P.delta3_def i]
          linarith [P.delta2_le_delta3 i]
        · rw [netCons_def, P.totalCons_benchOptCons_of_ge_delta4 (not_lt.mp h4)
            (P.memberRealizable_iff.mp hr).2.2]
          linarith [P.delta2_le_delta3 i, P.delta3_le_delta4 i, P.zLo_nonpos i]
    · have hz0 : P.zHi i = 0 := by
        have hd1 : P.delta1 i = P.delta2 i - P.zHi i := P.delta1_def i
        have hz_nonneg : 0 ≤ P.zHi i := P.zHi_nonneg i
        linarith
      have hfeas_lo : P.memberDLo i - P.delta1 i ≤ P.zHi i := by
        rw [heq]; exact (P.memberRealizable_iff.mp hr).2.1
      rw [← heq, netCons_def, P.totalCons_benchOptCons_of_le_delta1 le_rfl hfeas_lo]
      linarith
  have hnet' : netCons (P'.benchOptCons i r_i) r_i ≤ 0 := by
    have hp : P'.delta1 i < r_i ∨ P'.delta1 i = r_i :=
      lt_or_eq_of_le ((P'.delta1_le_delta2 i).trans h2')
    rcases hp with h1gt' | heq'
    · by_cases h3' : r_i ≤ P'.delta3 i
      · rw [netCons_def, P'.totalCons_benchOptCons_of_mem_Icc_23 h2' h3']; linarith
      · have h3gt' : P'.delta3 i < r_i := lt_of_not_ge h3'
        by_cases h4' : r_i < P'.delta4 i
        · rw [netCons_def, benchOptCons_def, P'.benchPrice_of_mem_Ioo_34 h3gt' h4',
            ← P'.delta3_def i]
          linarith [P'.delta2_le_delta3 i]
        · rw [netCons_def, P'.totalCons_benchOptCons_of_ge_delta4 (not_lt.mp h4')
            (P'.memberRealizable_iff.mp hr').2.2]
          linarith [P'.delta2_le_delta3 i, P'.delta3_le_delta4 i, P'.zLo_nonpos i]
    · have hz0 : P'.zHi i = 0 := by
        have hd1' : P'.delta1 i = P'.delta2 i - P'.zHi i := P'.delta1_def i
        have hz_nonneg' : 0 ≤ P'.zHi i := P'.zHi_nonneg i
        linarith
      have hfeas_lo' : P'.memberDLo i - P'.delta1 i ≤ P'.zHi i := by
        rw [heq']; exact (P'.memberRealizable_iff.mp hr').2.1
      rw [← heq', netCons_def, P'.totalCons_benchOptCons_of_le_delta1 le_rfl hfeas_lo']
      linarith
  dsimp only [P'] at hb hnet' ⊢
  rw [max_eq_right hnet, max_eq_right hnet'] at hb
  linarith

private lemma chiPlus_withBuyRate_eq_of_lt_sigma1 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {rN : ℝ} (hr1' : rN < (P.withBuyRate πPlus' hle).sigma1)
    (hfeas : P.aggDLo ≤ rN + P.aggZHi) :
    (P.withBuyRate πPlus' hle).chiPlus rN = P.chiPlus rN := by
  let P' := P.withBuyRate πPlus' hle
  have hfeas' : P'.aggDLo ≤ rN + P'.aggZHi := by
    dsimp only [P']
    rw [aggDLo_def] at hfeas ⊢
    rw [P.withBuyRate_aggZHi]
    simp only [memberDLo_def, P.withBuyRate_dLo] at hfeas ⊢
    exact hfeas
  have hlt' : πPlus' < P'.chiPlus rN := by
    rw [← P.withBuyRate_buyRate πPlus' hle]
    exact P'.buyRate_lt_chiPlus hr1' hfeas'
  have hmax_lt : πPlus' < P'.maxMarg := hlt'.trans_le (P'.chiPlus_mem_Icc rN).2
  have hmax_eq : P'.maxMarg = P.maxMarg := by
    have hlt_copy := hmax_lt
    rw [maxMarg_def] at hlt_copy
    dsimp only [P'] at hlt_copy
    rw [P.withBuyRate_buyRate] at hlt_copy
    simp_rw [P.withBuyRate_margUtil πPlus' hle, P.withBuyRate_dLo πPlus' hle] at hlt_copy
    have hlt_sum : πPlus' < ∑ p : ι × κ, |P.margUtil p.1 p.2 (P.dLo p.1 p.2)| :=
      (lt_max_iff.mp hlt_copy).resolve_left (lt_irrefl _)
    rw [maxMarg_def, maxMarg_def]
    dsimp only [P']
    rw [P.withBuyRate_buyRate]
    simp_rw [P.withBuyRate_margUtil πPlus' hle, P.withBuyRate_dLo πPlus' hle]
    rw [max_eq_right hlt_sum.le, max_eq_right (hbuy.trans hlt_sum.le)]
  rw [P'.chiPlus_def, P.chiPlus_def, hmax_eq]
  dsimp only [P']
  simp_rw [P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_buyRate, P.withBuyRate_aggZHi]
  congr 1
  ext μ
  simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
  constructor
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · exact Or.inl ⟨⟨hbuy.trans h1, h2⟩, hd⟩
    · exact Or.inr rfl
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · refine Or.inl ⟨⟨?_, h2⟩, hd⟩
      by_contra hlt
      push Not at hlt
      have hmem : πPlus' ∈ {ν ∈ Icc πPlus' P.maxMarg |
          P.aggDemand ν ≤ rN + P.aggZHi} ∪ {P.maxMarg} :=
        Or.inl ⟨⟨le_rfl, hmax_eq ▸ hmax_lt.le⟩, (P.aggDemand_antitone hlt.le).trans hd⟩
      have hle_sInf : P'.chiPlus rN ≤ πPlus' := by
        rw [P'.chiPlus_def, hmax_eq]
        dsimp only [P']
        simp_rw [P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_buyRate, P.withBuyRate_aggZHi]
        refine csInf_le ⟨πPlus', fun ν hν ↦ ?_⟩ hmem
        rcases hν with ⟨hI, _⟩ | rfl
        · exact hI.1
        · exact hmax_eq ▸ hmax_lt.le
      linarith
    · exact Or.inr rfl

private lemma chiZero_withBuyRate_eq_of_ge_sigma2 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {rN : ℝ} (hr2 : P.sigma2 ≤ rN) :
    (P.withBuyRate πPlus' hle).chiZero rN = P.chiZero rN := by
  let P' := P.withBuyRate πPlus' hle
  rw [P'.chiZero_def, P.chiZero_def]
  dsimp only [P']
  simp_rw [P.withBuyRate_aggDemand πPlus' hle, P.withBuyRate_sellRate, P.withBuyRate_buyRate]
  have hmem0 : P.buyRate ∈ {μ ∈ Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪ {P.buyRate} :=
    Or.inr rfl
  have hmem1 : P.buyRate ∈ {μ ∈ Icc P.sellRate πPlus' | P.aggDemand μ ≤ rN} ∪ {πPlus'} := by
    refine Or.inl ⟨⟨P.sell_le_buy, hbuy⟩, ?_⟩
    rw [← P.sigma2_def]; exact hr2
  have hlo0 : ∀ μ ∈ {μ ∈ Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪ {P.buyRate},
      P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  have hlo1 : ∀ μ ∈ {μ ∈ Icc P.sellRate πPlus' | P.aggDemand μ ≤ rN} ∪ {πPlus'},
      P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact hle
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨P.buyRate, hmem0⟩ fun μ hμ ↦ ?_
    rcases hμ with ⟨hI, hd⟩ | rfl
    · exact csInf_le ⟨P.sellRate, hlo1⟩ (Or.inl ⟨⟨hI.1, hI.2.trans hbuy⟩, hd⟩)
    · exact csInf_le ⟨P.sellRate, hlo1⟩ hmem1
  · refine le_csInf ⟨P.buyRate, hmem1⟩ fun μ hμ ↦ ?_
    rcases hμ with ⟨hI, hd⟩ | rfl
    · by_cases hle_b : μ ≤ P.buyRate
      · exact csInf_le ⟨P.sellRate, hlo0⟩ (Or.inl ⟨⟨hI.1, hle_b⟩, hd⟩)
      · exact csInf_le_of_le ⟨P.sellRate, hlo0⟩ hmem0 (le_of_not_ge hle_b)
    · exact csInf_le_of_le ⟨P.sellRate, hlo0⟩ hmem0 hbuy

private lemma memberVoC_eq_zero_of_mem_Ioo_12_Icc {r : ι → ℝ}
    (hr1 : P.sigma1 < rTotal r) (hr2 : rTotal r < P.sigma2) {i : ι}
    (hri : P.MemberRealizable i (r i))
    (hi1 : P.delta1 i ≤ r i) (hi2 : r i ≤ P.delta2 i) :
    P.memberVoC i r = 0 := by
  have hr4 : rTotal r < P.sigma4 :=
    hr2.trans_le (P.sigma2_le_sigma3.trans P.sigma3_le_sigma4)
  have hfeas : P.IsBenchmarkFeasible i (r i) (P.memberDemand i P.buyRate) := by
    rw [isBenchmarkFeasible_iff]
    refine ⟨P.memberDemand_mem_memberBox i P.buyRate, ?_, ?_⟩
    · rw [netCons_def, ← P.delta2_def i]; linarith [P.zLo_nonpos i]
    · rw [netCons_def, ← P.delta2_def i]; rw [P.delta1_def i] at hi1; linarith
  have hle1 : P.memberVoC i r ≤ 0 := by
    rw [memberVoC_def, memberSurplus_def, oesAwarePolicy_payment,
      P.optPrice_of_mem_Ioo_12 hr1 hr2, P.nonVolReward_of_mem_Ioo_14 i hr1 hr4,
      optMemberCons_def, P.optPrice_of_mem_Ioo_12 hr1 hr2,
      ← P.nemPayment_of_nonneg (by rw [netCons_def, ← P.delta2_def i]; linarith)]
    have hmax' := P.isMaxOn_benchOptCons hri hfeas
    rw [← P.benchOptSurplus_def] at hmax'
    change P.benchmarkSurplus i (r i) (P.memberDemand i P.buyRate) ≤
      P.benchOptSurplus i (r i) at hmax'
    rw [benchmarkSurplus_def] at hmax'
    linarith
  exact le_antisymm hle1 (P.memberVoC_nonneg hri)

/-- When `r_𝒩 < σ_1(πPlus')`, increasing the retail import rate from `π⁺` to `πPlus'` weakly
decreases `memberVoC i r` for every member renewable level `r_i`. -/
theorem memberVoC_withBuyRate_lt_sigma1 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1' : rTotal r < (P.withBuyRate πPlus' hle).sigma1) (i : ι) :
    (P.withBuyRate πPlus' hle).memberVoC i r ≤ P.memberVoC i r := by
  let P' := P.withBuyRate πPlus' hle
  have hr1 : rTotal r ≤ P.sigma1 := hr1'.le.trans (P.withBuyRate_sigma1_le hle hbuy)
  have hfeas : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hchi : P'.chiPlus (rTotal r) = P.chiPlus (rTotal r) :=
    P.chiPlus_withBuyRate_eq_of_lt_sigma1 hle hbuy hr1' hfeas
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_of_le_sigma1 hr1'.le, P.optPrice_of_le_sigma1 hr1, hchi]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withBuyRate_memberDemand πPlus' hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) -
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
        -(πPlus' - P.buyRate) * P.aBar i := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withBuyRate_memberUtility πPlus' hle, hd_eq, hp_eq,
      P'.nonVolReward_of_le_sigma1 i hr1'.le, P.nonVolReward_of_le_sigma1 i hr1,
      hchi, P.withBuyRate_buyRate, P.withBuyRate_aBar]
    ring
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hbench_lo := (P.benchOptSurplus_withBuyRate_bounds hle hri).1
  have hmax_le : max (netCons (P.benchOptCons i (r i)) (r i)) 0 ≤ P.zHi i :=
    max_le (P.isBenchmarkFeasible_iff.mp (P.benchOptCons_isBenchmarkFeasible hri)).2.2
      (P.zHi_nonneg i)
  have ha_ge : P.zHi i ≤ P.aBar i := P.zHi_le_aBar i
  have h0 : 0 ≤ πPlus' - P.buyRate := sub_nonneg.mpr hbuy
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp ⊢
  nlinarith

private lemma memberSurplus_withBuyRate_regime2_bounds {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ}
    (hr1 : P.sigma1 < rTotal r) (hr2' : rTotal r < (P.withBuyRate πPlus' hle).sigma2) (i : ι) :
    -(πPlus' - P.buyRate) * (P.delta2 i - r i) ≤
        (P.withBuyRate πPlus' hle).memberSurplus (P.withBuyRate πPlus' hle).oesAwarePolicy r i
          ((P.withBuyRate πPlus' hle).optMemberCons i r) -
        P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) ∧
      (P.withBuyRate πPlus' hle).memberSurplus (P.withBuyRate πPlus' hle).oesAwarePolicy r i
          ((P.withBuyRate πPlus' hle).optMemberCons i r) -
        P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) ≤
        -(πPlus' - P.buyRate) * ((P.withBuyRate πPlus' hle).delta2 i - r i) := by
  let P' := P.withBuyRate πPlus' hle
  have hr2 : rTotal r < P.sigma2 := hr2'.trans_le (P.withBuyRate_sigma2_le hle hbuy)
  have hr1' : P'.sigma1 < rTotal r := (P.withBuyRate_sigma1_le hle hbuy).trans_lt hr1
  have hr4 : rTotal r < P.sigma4 :=
    hr2.trans_le (P.sigma2_le_sigma3.trans P.sigma3_le_sigma4)
  have hr4' : rTotal r < P'.sigma4 := by rw [P.withBuyRate_sigma4]; exact hr4
  have hp : P.optPrice (rTotal r) = P.buyRate := P.optPrice_of_mem_Ioo_12 hr1 hr2
  have hp' : P'.optPrice (rTotal r) = πPlus' := by
    rw [P'.optPrice_of_mem_Ioo_12 hr1' hr2', P.withBuyRate_buyRate]
  have hrew : P.nonVolReward i (rTotal r) = 0 := P.nonVolReward_of_mem_Ioo_14 i hr1 hr4
  have hrew' : P'.nonVolReward i (rTotal r) = 0 := P'.nonVolReward_of_mem_Ioo_14 i hr1' hr4'
  have hbox1 : P'.optMemberCons i r ∈ P.memberBox i := by
    rw [← P.withBuyRate_memberBox πPlus' hle]; exact P'.optMemberCons_mem_memberBox i r
  have hbox2 : P.optMemberCons i r ∈ P'.memberBox i := by
    rw [P.withBuyRate_memberBox πPlus' hle]; exact P.optMemberCons_mem_memberBox i r
  have hm1' : P.memberSurplus P.oesAwarePolicy r i (P'.optMemberCons i r) ≤
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) :=
    P.isMaxOn_optMemberCons i r hbox1
  have hm2' : P'.memberSurplus P'.oesAwarePolicy r i (P.optMemberCons i r) ≤
      P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) :=
    P'.isMaxOn_optMemberCons i r hbox2
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp, hrew] at hm1'
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp', hrew', P.withBuyRate_memberUtility πPlus' hle,
    P.withBuyRate_memberUtility πPlus' hle] at hm2'
  have htc : totalCons (P.optMemberCons i r) = P.delta2 i := by
    rw [optMemberCons_def, hp, P.delta2_def i]
  have htc' : totalCons (P'.optMemberCons i r) = P'.delta2 i := by
    rw [optMemberCons_def, hp', P.withBuyRate_memberDemand πPlus' hle,
      P.withBuyRate_delta2 πPlus' hle]
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp, hp', hrew, hrew', P.withBuyRate_memberUtility πPlus' hle]
  simp only [netCons_def] at hm1' hm2' ⊢
  rw [htc, htc'] at hm1' hm2' ⊢
  dsimp only [P'] at hm1' hm2' ⊢
  constructor <;> linarith

/-- When `r_𝒩 ∈ (σ_1, σ_2(πPlus'))` and `r_i ≤ Δ_1^i(πPlus')`, increasing the retail import rate
from `π⁺` to `πPlus'` weakly decreases `memberVoC i r`. -/
theorem memberVoC_withBuyRate_regime2_le_delta1 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1 : P.sigma1 < rTotal r) (hr2' : rTotal r < (P.withBuyRate πPlus' hle).sigma2)
    {i : ι} (hi : r i ≤ (P.withBuyRate πPlus' hle).delta1 i) :
    (P.withBuyRate πPlus' hle).memberVoC i r ≤ P.memberVoC i r := by
  have hs := (P.memberSurplus_withBuyRate_regime2_bounds hle hbuy hr1 hr2' i).2
  have hb := P.benchOptSurplus_withBuyRate_of_le_delta1 hle hbuy
    ((P.communityRealizable_iff.mp hr) i) hi
  have h0 : 0 ≤ πPlus' - P.buyRate := sub_nonneg.mpr hbuy
  have hdel : P.zHi i ≤ (P.withBuyRate πPlus' hle).delta2 i - r i := by
    have h1 := hi
    rw [P.withBuyRate_delta1 πPlus' hle] at h1
    rw [P.withBuyRate_delta2 πPlus' hle]
    linarith
  rw [memberVoC_def, memberVoC_def]
  nlinarith

/-- When `r_𝒩 ∈ (σ_1, σ_2(πPlus'))` and `r_i ∈ [Δ_1^i, Δ_2^i(πPlus')]`, `memberVoC i r = 0` is
invariant under increasing the retail import rate from `π⁺` to `πPlus'`. -/
theorem memberVoC_withBuyRate_regime2_mem_Icc {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1 : P.sigma1 < rTotal r) (hr2' : rTotal r < (P.withBuyRate πPlus' hle).sigma2)
    {i : ι} (hi1 : P.delta1 i ≤ r i) (hi2 : r i ≤ (P.withBuyRate πPlus' hle).delta2 i) :
    (P.withBuyRate πPlus' hle).memberVoC i r = P.memberVoC i r := by
  let P' := P.withBuyRate πPlus' hle
  have hr2 : rTotal r < P.sigma2 := hr2'.trans_le (P.withBuyRate_sigma2_le hle hbuy)
  have hr1' : P'.sigma1 < rTotal r := (P.withBuyRate_sigma1_le hle hbuy).trans_lt hr1
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hri' : P'.MemberRealizable i (r i) :=
    (P.withBuyRate_memberRealizable πPlus' hle i (r i)).2 hri
  have h0 : P.memberVoC i r = 0 :=
    P.memberVoC_eq_zero_of_mem_Ioo_12_Icc hr1 hr2 hri hi1
      (hi2.trans (P.withBuyRate_delta2_le hle hbuy i))
  have h0' : P'.memberVoC i r = 0 :=
    P'.memberVoC_eq_zero_of_mem_Ioo_12_Icc hr1' hr2' hri'
      ((P.withBuyRate_delta1_le hle hbuy i).trans hi1) hi2
  rw [h0', h0]

/-- When `r_𝒩 ∈ (σ_1, σ_2(πPlus'))` and `r_i ≥ Δ_2^i`, increasing the retail import rate from `π⁺`
to `πPlus'` weakly increases `memberVoC i r`. -/
theorem memberVoC_withBuyRate_regime2_ge_delta2 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1 : P.sigma1 < rTotal r) (hr2' : rTotal r < (P.withBuyRate πPlus' hle).sigma2)
    {i : ι} (hi : P.delta2 i ≤ r i) :
    P.memberVoC i r ≤ (P.withBuyRate πPlus' hle).memberVoC i r := by
  have hs := (P.memberSurplus_withBuyRate_regime2_bounds hle hbuy hr1 hr2' i).1
  have hb := P.benchOptSurplus_withBuyRate_of_ge_delta2 hle hbuy
    ((P.communityRealizable_iff.mp hr) i) hi
  have h0 : 0 ≤ πPlus' - P.buyRate := sub_nonneg.mpr hbuy
  rw [memberVoC_def, memberVoC_def]
  nlinarith

/-- When `r_𝒩 ≥ σ_2` and `r_𝒩 > σ_1`, increasing the retail import rate from `π⁺` to `πPlus'`
weakly increases `memberVoC i r` for every member renewable level `r_i`. -/
theorem memberVoC_withBuyRate_ge_sigma2 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1 : P.sigma1 < rTotal r) (hr2 : P.sigma2 ≤ rTotal r) (i : ι) :
    P.memberVoC i r ≤ (P.withBuyRate πPlus' hle).memberVoC i r := by
  let P' := P.withBuyRate πPlus' hle
  have hr1' : P'.sigma1 < rTotal r := (P.withBuyRate_sigma1_le hle hbuy).trans_lt hr1
  have hr2' : P'.sigma2 ≤ rTotal r := (P.withBuyRate_sigma2_le hle hbuy).trans hr2
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_def, P.optPrice_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr hr2'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr hr2)]
    dsimp only [P']
    simp_rw [P.withBuyRate_sigma3 πPlus' hle, P.withBuyRate_sigma4 πPlus' hle,
      P.withBuyRate_sellRate πPlus' hle, P.chiZero_withBuyRate_eq_of_ge_sigma2 hle hbuy hr2,
      P.withBuyRate_chiMinus πPlus' hle]
  have hrew_eq : P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    rw [P'.nonVolReward_def, P.nonVolReward_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1)]
    dsimp only [P']
    simp_rw [P.withBuyRate_sigma4 πPlus' hle, P.withBuyRate_sellRate πPlus' hle,
      P.withBuyRate_chiMinus πPlus' hle, P.withBuyRate_aUnder πPlus' hle]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withBuyRate_memberDemand πPlus' hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) =
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withBuyRate_memberUtility πPlus' hle, hd_eq, hp_eq, hrew_eq]
  have hbench := P.benchOptSurplus_withBuyRate_le hle hbuy ((P.communityRealizable_iff.mp hr) i)
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp ⊢
  linarith

/-- When `r_𝒩 ≥ σ_2`, `r_𝒩 > σ_1`, and `r_i ≥ Δ_2^i`, `memberVoC i r` is invariant under
increasing the retail import rate from `π⁺` to `πPlus'`. -/
theorem memberVoC_withBuyRate_ge_sigma2_ge_delta2 {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r)
    (hr1 : P.sigma1 < rTotal r) (hr2 : P.sigma2 ≤ rTotal r)
    {i : ι} (hi : P.delta2 i ≤ r i) :
    (P.withBuyRate πPlus' hle).memberVoC i r = P.memberVoC i r := by
  let P' := P.withBuyRate πPlus' hle
  have hr1' : P'.sigma1 < rTotal r := (P.withBuyRate_sigma1_le hle hbuy).trans_lt hr1
  have hr2' : P'.sigma2 ≤ rTotal r := (P.withBuyRate_sigma2_le hle hbuy).trans hr2
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_def, P.optPrice_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr hr2'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr hr2)]
    dsimp only [P']
    simp_rw [P.withBuyRate_sigma3 πPlus' hle, P.withBuyRate_sigma4 πPlus' hle,
      P.withBuyRate_sellRate πPlus' hle, P.chiZero_withBuyRate_eq_of_ge_sigma2 hle hbuy hr2,
      P.withBuyRate_chiMinus πPlus' hle]
  have hrew_eq : P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    rw [P'.nonVolReward_def, P.nonVolReward_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr1)]
    dsimp only [P']
    simp_rw [P.withBuyRate_sigma4 πPlus' hle, P.withBuyRate_sellRate πPlus' hle,
      P.withBuyRate_chiMinus πPlus' hle, P.withBuyRate_aUnder πPlus' hle]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withBuyRate_memberDemand πPlus' hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) =
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withBuyRate_memberUtility πPlus' hle, hd_eq, hp_eq, hrew_eq]
  have hbench := P.benchOptSurplus_withBuyRate_of_ge_delta2 hle hbuy
    ((P.communityRealizable_iff.mp hr) i) hi
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp ⊢
  linarith

end BuyRateComparativeStatics

section BuyRateTable1Summary

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Unified comparative-statics summary across all community and member renewable generation
regimes for an increase `π⁺ ≤ πPlus'` in the retail import rate. -/
theorem prop2_table1_withBuyRate {πPlus' : ℝ} (hle : P.sellRate ≤ πPlus')
    (hbuy : P.buyRate ≤ πPlus') {r : ι → ℝ} (hr : P.CommunityRealizable r) (i : ι) :
    (rTotal r < (P.withBuyRate πPlus' hle).sigma1 →
      (P.withBuyRate πPlus' hle).memberVoC i r ≤ P.memberVoC i r) ∧
    (P.sigma1 < rTotal r ∧ rTotal r < (P.withBuyRate πPlus' hle).sigma2 →
      (r i ≤ (P.withBuyRate πPlus' hle).delta1 i →
        (P.withBuyRate πPlus' hle).memberVoC i r ≤ P.memberVoC i r) ∧
      (P.delta1 i ≤ r i ∧ r i ≤ (P.withBuyRate πPlus' hle).delta2 i →
        (P.withBuyRate πPlus' hle).memberVoC i r = P.memberVoC i r) ∧
      (P.delta2 i ≤ r i →
        P.memberVoC i r ≤ (P.withBuyRate πPlus' hle).memberVoC i r)) ∧
    (P.sigma1 < rTotal r ∧ P.sigma2 ≤ rTotal r →
      P.memberVoC i r ≤ (P.withBuyRate πPlus' hle).memberVoC i r ∧
      (P.delta2 i ≤ r i →
        (P.withBuyRate πPlus' hle).memberVoC i r = P.memberVoC i r)) :=
  ⟨fun hr1' ↦ P.memberVoC_withBuyRate_lt_sigma1 hle hbuy hr hr1' i,
   fun ⟨hr1, hr2'⟩ ↦
     ⟨fun hi ↦ P.memberVoC_withBuyRate_regime2_le_delta1 hle hbuy hr hr1 hr2' hi,
      fun ⟨hi1, hi2⟩ ↦ P.memberVoC_withBuyRate_regime2_mem_Icc hle hbuy hr hr1 hr2' hi1 hi2,
      fun hi ↦ P.memberVoC_withBuyRate_regime2_ge_delta2 hle hbuy hr hr1 hr2' hi⟩,
   fun ⟨hr1, hr2⟩ ↦
     ⟨P.memberVoC_withBuyRate_ge_sigma2 hle hbuy hr hr1 hr2 i,
      fun hi ↦ P.memberVoC_withBuyRate_ge_sigma2_ge_delta2 hle hbuy hr hr1 hr2 hi⟩⟩

end BuyRateTable1Summary

end EnergyCommunity

end Papers.arxiv_2402_17201
