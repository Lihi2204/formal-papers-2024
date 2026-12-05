module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v1), https://arxiv.org/abs/2402.17201v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17201.OEMonotonicity

/-!
# Proposition 2 & Table I: Export-Tariff Comparative Statics (`π⁻`)

Complete regime-by-regime comparative statics of the member Value of Community `VoC_i(r)` with
respect to the retail export rate `π⁻` (`withSellRate`), formalizing Proposition 2, all 25 blue
`π⁻` entries across the `5 × 5` `(r_𝒩, r_i)` regime grid of
Table I (`\label{tab:PropDepiction}`, `VoC.tex:41-61`), and `appendixB_v2/CompStatics.tex:47-72` of
`arXiv:2402.17201v1`.

## Main declarations

- `EnergyCommunity.benchOptSurplus_withSellRate_bounds`: global revealed-preference bounds on
  the benchmark surplus shift under an export-rate change.
- `EnergyCommunity.memberVoC_withSellRate_lt_sigma3_le_delta3`,
  `EnergyCommunity.memberVoC_withSellRate_lt_sigma3`,
  `EnergyCommunity.memberVoC_withSellRate_regime4_*`,
  `EnergyCommunity.memberVoC_withSellRate_gt_sigma4`: all 25 `π⁻` cells of Table I's `5 × 5` grid
  (5 member-renewable rows `×` 5 community-renewable columns).
- `EnergyCommunity.prop2_table1_withSellRate`: unified 25-cell summary for `π⁻`.

## Source correspondence

- `VoC.tex:30-61` (`\label{prop:VoCwithpi}`, Table I `\label{tab:PropDepiction}`) and
  `appendixB_v2/CompStatics.tex:47-72`.

## Formalization Notes

- `VoC.tex:35` (Proposition 2, bullet 4) prints `r_i ≤ Δ_4^i` for the condition under which `VoC_i`
  increases with `π⁻` when `r_𝒩 ∈ (σ_3, σ_4)`, whereas `appendixB_v2/CompStatics.tex:59-64` and
  Table I (`\label{tab:PropDepiction}`, row 5 `r_i ≥ Δ_4^i`, col 4 `r_𝒩 ∈ (σ_3, σ_4)`) show the
  correct condition is `r_i ≥ Δ_4^i` (`memberVoC_withSellRate_regime4_ge_delta4`).
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set

namespace EnergyCommunity

section SellRateComparativeStatics

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

theorem withSellRate_memberBox (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).memberBox i = P.memberBox i := by
  rw [memberBox_def, memberBox_def]
  simp_rw [P.withSellRate_dLo πMinus' h0 hle, P.withSellRate_dHi πMinus' h0 hle]

theorem withSellRate_memberUtility (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (d : EuclideanSpace ℝ κ) :
    (P.withSellRate πMinus' h0 hle).memberUtility i d = P.memberUtility i d := by
  rw [memberUtility_def, memberUtility_def]
  simp_rw [P.withSellRate_utility πMinus' h0 hle]

theorem withSellRate_memberDemand (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (μ : ℝ) :
    (P.withSellRate πMinus' h0 hle).memberDemand i μ = P.memberDemand i μ := by
  ext k
  rw [memberDemand_apply, memberDemand_apply, P.withSellRate_dLo πMinus' h0 hle,
    P.withSellRate_dHi πMinus' h0 hle]
  have hm : (P.withSellRate πMinus' h0 hle).margUtil i k = P.margUtil i k :=
    funext fun d ↦ P.withSellRate_margUtil πMinus' h0 hle i k d
  rw [hm]

theorem withSellRate_aggDemand (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (μ : ℝ) :
    (P.withSellRate πMinus' h0 hle).aggDemand μ = P.aggDemand μ := by
  rw [aggDemand_def, aggDemand_def]
  simp_rw [P.withSellRate_memberDemand πMinus' h0 hle]

theorem withSellRate_maxMarg (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).maxMarg = P.maxMarg := by
  rw [maxMarg_def, maxMarg_def, P.withSellRate_buyRate]
  simp_rw [P.withSellRate_margUtil πMinus' h0 hle, P.withSellRate_dLo πMinus' h0 hle]

theorem withSellRate_sigma2 (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).sigma2 = P.sigma2 := by
  rw [sigma2_def, sigma2_def, P.withSellRate_aggDemand πMinus' h0 hle, P.withSellRate_buyRate]

theorem withSellRate_sigma1 (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).sigma1 = P.sigma1 := by
  rw [sigma1_def, sigma1_def, P.withSellRate_sigma2 πMinus' h0 hle, P.withSellRate_aggZHi]

theorem withSellRate_sigma3 (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).sigma3 = P.aggDemand πMinus' := by
  rw [sigma3_def, P.withSellRate_aggDemand πMinus' h0 hle, P.withSellRate_sellRate]

theorem withSellRate_sigma4 (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).sigma4 = P.aggDemand πMinus' - P.aggZLo := by
  rw [sigma4_def, P.withSellRate_sigma3 πMinus' h0 hle, P.withSellRate_aggZLo]

theorem withSellRate_delta2 (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta2 i = P.delta2 i := by
  rw [delta2_def, delta2_def, P.withSellRate_memberDemand πMinus' h0 hle, P.withSellRate_buyRate]

theorem withSellRate_delta1 (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta1 i = P.delta1 i := by
  rw [delta1_def, delta1_def, P.withSellRate_delta2 πMinus' h0 hle, P.withSellRate_zHi]

theorem withSellRate_delta3 (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta3 i = totalCons (P.memberDemand i πMinus') := by
  rw [delta3_def, P.withSellRate_memberDemand πMinus' h0 hle, P.withSellRate_sellRate]

theorem withSellRate_delta4 (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta4 i = totalCons (P.memberDemand i πMinus') - P.zLo i := by
  rw [delta4_def, P.withSellRate_delta3 πMinus' h0 hle, P.withSellRate_zLo]

theorem withSellRate_aBar (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).aBar i = P.aBar i := by
  rw [aBar_def, aBar_def, P.withSellRate_aggZHi]
  simp_rw [P.withSellRate_zHi πMinus' h0 hle]

theorem withSellRate_aUnder (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).aUnder i = P.aUnder i := by
  rw [aUnder_def, aUnder_def, P.withSellRate_aggZLo]
  simp_rw [P.withSellRate_zLo πMinus' h0 hle]

theorem withSellRate_chiPlus (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (rN : ℝ) :
    (P.withSellRate πMinus' h0 hle).chiPlus rN = P.chiPlus rN := by
  rw [chiPlus_def, chiPlus_def]
  simp_rw [P.withSellRate_aggDemand πMinus' h0 hle, P.withSellRate_buyRate,
    P.withSellRate_maxMarg πMinus' h0 hle, P.withSellRate_aggZHi]

theorem withSellRate_memberRealizable (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (r_i : ℝ) :
    (P.withSellRate πMinus' h0 hle).MemberRealizable i r_i ↔ P.MemberRealizable i r_i := by
  simp only [memberRealizable_iff, memberDLo_def, memberDHi_def, P.withSellRate_zLo,
    P.withSellRate_zHi]
  simp_rw [P.withSellRate_dLo πMinus' h0 hle, P.withSellRate_dHi πMinus' h0 hle]

theorem withSellRate_communityRealizable (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (r : ι → ℝ) :
    (P.withSellRate πMinus' h0 hle).CommunityRealizable r ↔ P.CommunityRealizable r := by
  simp only [communityRealizable_iff, P.withSellRate_memberRealizable πMinus' h0 hle]

theorem withSellRate_delta3_le {πMinus' : ℝ} (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate)
    (hsell : P.sellRate ≤ πMinus') (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta3 i ≤ P.delta3 i := by
  rw [P.withSellRate_delta3 πMinus' h0 hle, P.delta3_def i]
  exact P.totalCons_memberDemand_antitone i hsell

theorem withSellRate_delta4_le {πMinus' : ℝ} (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate)
    (hsell : P.sellRate ≤ πMinus') (i : ι) :
    (P.withSellRate πMinus' h0 hle).delta4 i ≤ P.delta4 i := by
  have h3 := P.withSellRate_delta3_le h0 hle hsell i
  rw [P.withSellRate_delta3 πMinus' h0 hle, P.delta3_def i] at h3
  rw [P.withSellRate_delta4 πMinus' h0 hle, P.delta4_def i, P.delta3_def i]
  linarith

theorem withSellRate_sigma3_le {πMinus' : ℝ} (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate)
    (hsell : P.sellRate ≤ πMinus') :
    (P.withSellRate πMinus' h0 hle).sigma3 ≤ P.sigma3 := by
  rw [P.withSellRate_sigma3 πMinus' h0 hle, P.sigma3_def]
  exact P.aggDemand_antitone hsell

theorem withSellRate_sigma4_le {πMinus' : ℝ} (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate)
    (hsell : P.sellRate ≤ πMinus') :
    (P.withSellRate πMinus' h0 hle).sigma4 ≤ P.sigma4 := by
  rw [P.withSellRate_sigma4 πMinus' h0 hle, P.sigma4_def, P.sigma3_def]
  linarith [P.aggDemand_antitone hsell]

theorem nemPayment_withSellRate_sub (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (z : ℝ) :
    (P.withSellRate πMinus' h0 hle).nemPayment z - P.nemPayment z =
      (πMinus' - P.sellRate) * min z 0 := by
  by_cases hz : 0 ≤ z
  · rw [(P.withSellRate πMinus' h0 hle).nemPayment_of_nonneg hz, P.nemPayment_of_nonneg hz,
      P.withSellRate_buyRate, min_eq_right hz]
    ring
  · have hzlt : z < 0 := lt_of_not_ge hz
    rw [(P.withSellRate πMinus' h0 hle).nemPayment_of_nonpos hzlt.le,
      P.nemPayment_of_nonpos hzlt.le, P.withSellRate_sellRate, min_eq_left hzlt.le]
    ring

/-- Global revealed-preference lower and upper bounds on the benchmark surplus change under an
increase `π⁻ ≤ πMinus'` in the export rate. -/
theorem benchOptSurplus_withSellRate_bounds {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) {i : ι} {r_i : ℝ} (hr : P.MemberRealizable i r_i) :
    -(πMinus' - P.sellRate) * min (netCons (P.benchOptCons i r_i) r_i) 0 ≤
        (P.withSellRate πMinus' h0 hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i ∧
      (P.withSellRate πMinus' h0 hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i ≤
        -(πMinus' - P.sellRate) *
          min (netCons ((P.withSellRate πMinus' h0 hle).benchOptCons i r_i) r_i) 0 := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withSellRate_memberRealizable πMinus' h0 hle i r_i).2 hr
  have hfeas1 : P'.IsBenchmarkFeasible i r_i (P.benchOptCons i r_i) := by
    have h := P.benchOptCons_isBenchmarkFeasible hr
    rw [isBenchmarkFeasible_iff] at h ⊢
    rw [P.withSellRate_memberBox πMinus' h0 hle, P.withSellRate_zLo πMinus' h0 hle,
      P.withSellRate_zHi πMinus' h0 hle]
    exact h
  have hfeas2 : P.IsBenchmarkFeasible i r_i (P'.benchOptCons i r_i) := by
    have h := P'.benchOptCons_isBenchmarkFeasible hr'
    rw [isBenchmarkFeasible_iff] at h ⊢
    rw [P.withSellRate_memberBox πMinus' h0 hle, P.withSellRate_zLo πMinus' h0 hle,
      P.withSellRate_zHi πMinus' h0 hle] at h
    exact h
  have h1' := P'.isMaxOn_benchOptCons hr' hfeas1
  have h2' := P.isMaxOn_benchOptCons hr hfeas2
  rw [← P'.benchOptSurplus_def] at h1'
  rw [← P.benchOptSurplus_def] at h2'
  change P'.benchmarkSurplus i r_i (P.benchOptCons i r_i) ≤ P'.benchOptSurplus i r_i at h1'
  change P.benchmarkSurplus i r_i (P'.benchOptCons i r_i) ≤ P.benchOptSurplus i r_i at h2'
  rw [benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def] at h1' h2'
  rw [benchOptSurplus_def, benchOptSurplus_def]
  have hn1 := P.nemPayment_withSellRate_sub πMinus' h0 hle (netCons (P.benchOptCons i r_i) r_i)
  have hn2 := P.nemPayment_withSellRate_sub πMinus' h0 hle (netCons (P'.benchOptCons i r_i) r_i)
  dsimp only [P'] at h1' h2' hn2 ⊢
  rw [P.withSellRate_memberUtility πMinus' h0 hle,
    P.withSellRate_memberUtility πMinus' h0 hle] at h1'
  rw [benchmarkSurplus_def, benchmarkSurplus_def, P.withSellRate_memberUtility πMinus' h0 hle]
  constructor <;> linarith

theorem benchOptSurplus_withSellRate_ge {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {i : ι} {r_i : ℝ}
    (hr : P.MemberRealizable i r_i) :
    P.benchOptSurplus i r_i ≤ (P.withSellRate πMinus' h0 hle).benchOptSurplus i r_i := by
  have hb := (P.benchOptSurplus_withSellRate_bounds h0 hle hr).1
  have hnonpos : (πMinus' - P.sellRate) * min (netCons (P.benchOptCons i r_i) r_i) 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsell) (min_le_right _ _)
  linarith

theorem benchOptSurplus_withSellRate_of_le_delta3 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {i : ι} {r_i : ℝ}
    (hr : P.MemberRealizable i r_i) (h3' : r_i ≤ (P.withSellRate πMinus' h0 hle).delta3 i) :
    (P.withSellRate πMinus' h0 hle).benchOptSurplus i r_i = P.benchOptSurplus i r_i := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withSellRate_memberRealizable πMinus' h0 hle i r_i).2 hr
  have h3 : r_i ≤ P.delta3 i := h3'.trans (P.withSellRate_delta3_le h0 hle hsell i)
  have hb := P.benchOptSurplus_withSellRate_bounds h0 hle hr
  have hnet : 0 ≤ netCons (P.benchOptCons i r_i) r_i := by
    by_cases h1 : r_i ≤ P.delta1 i
    · rw [netCons_def,
        P.totalCons_benchOptCons_of_le_delta1 h1 (P.memberRealizable_iff.mp hr).2.1]
      linarith [P.zHi_nonneg i]
    · have h1gt : P.delta1 i < r_i := lt_of_not_ge h1
      by_cases h2 : r_i < P.delta2 i
      · rw [netCons_def, benchOptCons_def, P.benchPrice_of_mem_Ioo_12 h1gt h2, ← P.delta2_def i]
        linarith
      · rw [netCons_def, P.totalCons_benchOptCons_of_mem_Icc_23 (not_lt.mp h2) h3]; linarith
  have hnet' : 0 ≤ netCons (P'.benchOptCons i r_i) r_i := by
    by_cases h1' : r_i ≤ P'.delta1 i
    · rw [netCons_def,
        P'.totalCons_benchOptCons_of_le_delta1 h1' (P'.memberRealizable_iff.mp hr').2.1]
      linarith [P'.zHi_nonneg i]
    · have h1gt' : P'.delta1 i < r_i := lt_of_not_ge h1'
      by_cases h2' : r_i < P'.delta2 i
      · rw [netCons_def, benchOptCons_def, P'.benchPrice_of_mem_Ioo_12 h1gt' h2',
          ← P'.delta2_def i]
        linarith
      · rw [netCons_def, P'.totalCons_benchOptCons_of_mem_Icc_23 (not_lt.mp h2') h3']; linarith
  dsimp only [P'] at hb hnet' ⊢
  rw [min_eq_right hnet, min_eq_right hnet'] at hb
  linarith

theorem benchOptSurplus_withSellRate_of_ge_delta4 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {i : ι} {r_i : ℝ}
    (hr : P.MemberRealizable i r_i) (h4 : P.delta4 i ≤ r_i) :
    (P.withSellRate πMinus' h0 hle).benchOptSurplus i r_i - P.benchOptSurplus i r_i =
      -(πMinus' - P.sellRate) * P.zLo i := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr' : P'.MemberRealizable i r_i :=
    (P.withSellRate_memberRealizable πMinus' h0 hle i r_i).2 hr
  have h4' : P'.delta4 i ≤ r_i := (P.withSellRate_delta4_le h0 hle hsell i).trans h4
  have hb := P.benchOptSurplus_withSellRate_bounds h0 hle hr
  have hnet : netCons (P.benchOptCons i r_i) r_i = P.zLo i := by
    rw [netCons_def,
      P.totalCons_benchOptCons_of_ge_delta4 h4 (P.memberRealizable_iff.mp hr).2.2]
    ring
  have hnet' : netCons (P'.benchOptCons i r_i) r_i = P.zLo i := by
    rw [netCons_def,
      P'.totalCons_benchOptCons_of_ge_delta4 h4' (P'.memberRealizable_iff.mp hr').2.2,
      P.withSellRate_zLo]
    ring
  dsimp only [P'] at hb hnet' ⊢
  rw [hnet, hnet', min_eq_left (P.zLo_nonpos i)] at hb
  linarith

private lemma chiZero_withSellRate_eq_of_lt_sigma3 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {rN : ℝ}
    (hr3' : rN < (P.withSellRate πMinus' h0 hle).sigma3) :
    (P.withSellRate πMinus' h0 hle).chiZero rN = P.chiZero rN := by
  let P' := P.withSellRate πMinus' h0 hle
  have hagg : rN < P.aggDemand πMinus' := by
    rw [← P.withSellRate_sigma3 πMinus' h0 hle]; exact hr3'
  rw [P'.chiZero_def, P.chiZero_def]
  dsimp only [P']
  simp_rw [P.withSellRate_aggDemand πMinus' h0 hle, P.withSellRate_sellRate,
    P.withSellRate_buyRate]
  congr 1
  ext μ
  simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
  constructor
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · exact Or.inl ⟨⟨hsell.trans h1, h2⟩, hd⟩
    · exact Or.inr rfl
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · refine Or.inl ⟨⟨?_, h2⟩, hd⟩
      by_contra hlt
      push Not at hlt
      have hanti := P.aggDemand_antitone hlt.le
      linarith
    · exact Or.inr rfl

private lemma chiMinus_withSellRate_eq_of_gt_sigma4 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {rN : ℝ}
    (hr4 : P.sigma4 < rN) (hfeas : rN + P.aggZLo ≤ P.aggDHi) :
    (P.withSellRate πMinus' h0 hle).chiMinus rN = P.chiMinus rN := by
  let P' := P.withSellRate πMinus' h0 hle
  have hlt : P.chiMinus rN < P.sellRate := P.chiMinus_lt_sellRate hr4 hfeas
  rw [P'.chiMinus_def, P.chiMinus_def]
  dsimp only [P']
  simp_rw [P.withSellRate_aggDemand πMinus' h0 hle, P.withSellRate_sellRate,
    P.withSellRate_aggZLo]
  congr 1
  ext μ
  simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
  constructor
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · refine Or.inl ⟨⟨h1, ?_⟩, hd⟩
      by_contra hgt
      push Not at hgt
      have hge : μ ≤ P.chiMinus rN := by
        have hmem : P.sellRate ∈ {ν ∈ Icc 0 P.sellRate |
            rN + P.aggZLo ≤ P.aggDemand ν} ∪ {0} :=
          Or.inl ⟨⟨P.sell_nonneg, le_rfl⟩, hd.trans (P.aggDemand_antitone hgt.le)⟩
        have hle_sup : P.sellRate ≤ P.chiMinus rN := by
          rw [P.chiMinus_def]
          refine le_csSup ⟨P.sellRate, fun ν hν ↦ ?_⟩ hmem
          rcases hν with ⟨hI, _⟩ | rfl
          · exact hI.2
          · exact P.sell_nonneg
        linarith
      linarith
    · exact Or.inr rfl
  · rintro (⟨⟨h1, h2⟩, hd⟩ | rfl)
    · exact Or.inl ⟨⟨h1, h2.trans hsell⟩, hd⟩
    · exact Or.inr rfl

private lemma memberVoC_eq_zero_of_mem_Ioo_34_Icc {r : ι → ℝ}
    (hr3 : P.sigma3 < rTotal r) (hr4 : rTotal r < P.sigma4) {i : ι}
    (hri : P.MemberRealizable i (r i))
    (hi1 : P.delta3 i ≤ r i) (hi2 : r i ≤ P.delta4 i) :
    P.memberVoC i r = 0 := by
  have hr1 : P.sigma1 < rTotal r :=
    (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt hr3
  have hfeas : P.IsBenchmarkFeasible i (r i) (P.memberDemand i P.sellRate) := by
    rw [isBenchmarkFeasible_iff]
    refine ⟨P.memberDemand_mem_memberBox i P.sellRate, ?_, ?_⟩
    · rw [netCons_def, ← P.delta3_def i]; rw [P.delta4_def i] at hi2; linarith
    · rw [netCons_def, ← P.delta3_def i]; linarith [P.zHi_nonneg i]
  have hle1 : P.memberVoC i r ≤ 0 := by
    rw [memberVoC_def, memberSurplus_def, oesAwarePolicy_payment,
      P.optPrice_of_mem_Ioo_34 hr3 hr4, P.nonVolReward_of_mem_Ioo_14 i hr1 hr4,
      optMemberCons_def, P.optPrice_of_mem_Ioo_34 hr3 hr4,
      ← P.nemPayment_of_nonpos (by rw [netCons_def, ← P.delta3_def i]; linarith)]
    have hmax' := P.isMaxOn_benchOptCons hri hfeas
    rw [← P.benchOptSurplus_def] at hmax'
    change P.benchmarkSurplus i (r i) (P.memberDemand i P.sellRate) ≤
      P.benchOptSurplus i (r i) at hmax'
    rw [benchmarkSurplus_def] at hmax'
    linarith
  exact le_antisymm hle1 (P.memberVoC_nonneg hri)

/-- When `r_𝒩 < σ_3(πMinus')`, `r_𝒩 < σ_4`, and `r_i ≤ Δ_3^i(πMinus')`, `memberVoC i r` is
invariant under increasing the retail export rate from `π⁻` to `πMinus'`. -/
theorem memberVoC_withSellRate_lt_sigma3_le_delta3 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr3' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma3)
    (hr4 : rTotal r < P.sigma4) {i : ι} (hi : r i ≤ (P.withSellRate πMinus' h0 hle).delta3 i) :
    (P.withSellRate πMinus' h0 hle).memberVoC i r = P.memberVoC i r := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr3 : rTotal r ≤ P.sigma3 := hr3'.le.trans (P.withSellRate_sigma3_le h0 hle hsell)
  have hr4' : rTotal r < P'.sigma4 := hr3'.trans_le P'.sigma3_le_sigma4
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_def, P.optPrice_def]
    dsimp only [P']
    simp_rw [P.withSellRate_sigma1 πMinus' h0 hle, P.withSellRate_sigma2 πMinus' h0 hle,
      P.withSellRate_buyRate πMinus' h0 hle, P.withSellRate_chiPlus πMinus' h0 hle,
      P.chiZero_withSellRate_eq_of_lt_sigma3 h0 hle hsell hr3']
    by_cases h1 : rTotal r ≤ P.sigma1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
      by_cases h2 : rTotal r < P.sigma2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
          ite_eq_left_iff.mpr fun hn ↦ absurd hr3'.le hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hr3 hn]
  have hrew_eq : P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    rw [P'.nonVolReward_def, P.nonVolReward_def]
    dsimp only [P']
    simp_rw [P.withSellRate_sigma1 πMinus' h0 hle, P.withSellRate_buyRate πMinus' h0 hle,
      P.withSellRate_chiPlus πMinus' h0 hle, P.withSellRate_aBar πMinus' h0 hle]
    by_cases h1 : rTotal r ≤ P.sigma1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr4'),
        ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr4)]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withSellRate_memberDemand πMinus' h0 hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) =
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withSellRate_memberUtility πMinus' h0 hle, hd_eq, hp_eq, hrew_eq]
  have hbench := P.benchOptSurplus_withSellRate_of_le_delta3 h0 hle hsell
    ((P.communityRealizable_iff.mp hr) i) hi
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp ⊢
  linarith

/-- When `r_𝒩 < σ_3(πMinus')` and `r_𝒩 < σ_4`, increasing the retail export rate from `π⁻` to
`πMinus'` weakly decreases `memberVoC i r` for every member renewable level `r_i`. -/
theorem memberVoC_withSellRate_lt_sigma3 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr3' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma3)
    (hr4 : rTotal r < P.sigma4) (i : ι) :
    (P.withSellRate πMinus' h0 hle).memberVoC i r ≤ P.memberVoC i r := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr3 : rTotal r ≤ P.sigma3 := hr3'.le.trans (P.withSellRate_sigma3_le h0 hle hsell)
  have hr4' : rTotal r < P'.sigma4 := hr3'.trans_le P'.sigma3_le_sigma4
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_def, P.optPrice_def]
    dsimp only [P']
    simp_rw [P.withSellRate_sigma1 πMinus' h0 hle, P.withSellRate_sigma2 πMinus' h0 hle,
      P.withSellRate_buyRate πMinus' h0 hle, P.withSellRate_chiPlus πMinus' h0 hle,
      P.chiZero_withSellRate_eq_of_lt_sigma3 h0 hle hsell hr3']
    by_cases h1 : rTotal r ≤ P.sigma1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
      by_cases h2 : rTotal r < P.sigma2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
          ite_eq_left_iff.mpr fun hn ↦ absurd hr3'.le hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hr3 hn]
  have hrew_eq : P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    rw [P'.nonVolReward_def, P.nonVolReward_def]
    dsimp only [P']
    simp_rw [P.withSellRate_sigma1 πMinus' h0 hle, P.withSellRate_buyRate πMinus' h0 hle,
      P.withSellRate_chiPlus πMinus' h0 hle, P.withSellRate_aBar πMinus' h0 hle]
    by_cases h1 : rTotal r ≤ P.sigma1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr4'),
        ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hr4)]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withSellRate_memberDemand πMinus' h0 hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) =
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withSellRate_memberUtility πMinus' h0 hle, hd_eq, hp_eq, hrew_eq]
  have hbench := P.benchOptSurplus_withSellRate_ge h0 hle hsell
    ((P.communityRealizable_iff.mp hr) i)
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp ⊢
  linarith

private lemma memberSurplus_withSellRate_regime4_bounds {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr3 : P.sigma3 < rTotal r) (hr4' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma4) (i : ι) :
    -(πMinus' - P.sellRate) * (P.delta3 i - r i) ≤
        (P.withSellRate πMinus' h0 hle).memberSurplus (P.withSellRate πMinus' h0 hle).oesAwarePolicy
          r i ((P.withSellRate πMinus' h0 hle).optMemberCons i r) -
        P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) ∧
      (P.withSellRate πMinus' h0 hle).memberSurplus (P.withSellRate πMinus' h0 hle).oesAwarePolicy
          r i ((P.withSellRate πMinus' h0 hle).optMemberCons i r) -
        P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) ≤
        -(πMinus' - P.sellRate) * ((P.withSellRate πMinus' h0 hle).delta3 i - r i) := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr4 : rTotal r < P.sigma4 := hr4'.trans_le (P.withSellRate_sigma4_le h0 hle hsell)
  have hr3' : P'.sigma3 < rTotal r := (P.withSellRate_sigma3_le h0 hle hsell).trans_lt hr3
  have hr1 : P.sigma1 < rTotal r :=
    (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt hr3
  have hr1' : P'.sigma1 < rTotal r := by rw [P.withSellRate_sigma1]; exact hr1
  have hp : P.optPrice (rTotal r) = P.sellRate := P.optPrice_of_mem_Ioo_34 hr3 hr4
  have hp' : P'.optPrice (rTotal r) = πMinus' := by
    rw [P'.optPrice_of_mem_Ioo_34 hr3' hr4', P.withSellRate_sellRate]
  have hrew : P.nonVolReward i (rTotal r) = 0 := P.nonVolReward_of_mem_Ioo_14 i hr1 hr4
  have hrew' : P'.nonVolReward i (rTotal r) = 0 := P'.nonVolReward_of_mem_Ioo_14 i hr1' hr4'
  have hbox1 : P'.optMemberCons i r ∈ P.memberBox i := by
    rw [← P.withSellRate_memberBox πMinus' h0 hle]; exact P'.optMemberCons_mem_memberBox i r
  have hbox2 : P.optMemberCons i r ∈ P'.memberBox i := by
    rw [P.withSellRate_memberBox πMinus' h0 hle]; exact P.optMemberCons_mem_memberBox i r
  have hm1' : P.memberSurplus P.oesAwarePolicy r i (P'.optMemberCons i r) ≤
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) :=
    P.isMaxOn_optMemberCons i r hbox1
  have hm2' : P'.memberSurplus P'.oesAwarePolicy r i (P.optMemberCons i r) ≤
      P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) :=
    P'.isMaxOn_optMemberCons i r hbox2
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp, hrew] at hm1'
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp', hrew', P.withSellRate_memberUtility πMinus' h0 hle,
    P.withSellRate_memberUtility πMinus' h0 hle] at hm2'
  have htc : totalCons (P.optMemberCons i r) = P.delta3 i := by
    rw [optMemberCons_def, hp, P.delta3_def i]
  have htc' : totalCons (P'.optMemberCons i r) = P'.delta3 i := by
    rw [optMemberCons_def, hp', P.withSellRate_memberDemand πMinus' h0 hle,
      P.withSellRate_delta3 πMinus' h0 hle]
  rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hp, hp', hrew, hrew', P.withSellRate_memberUtility πMinus' h0 hle]
  simp only [netCons_def] at hm1' hm2' ⊢
  rw [htc, htc'] at hm1' hm2' ⊢
  dsimp only [P'] at hm1' hm2' ⊢
  constructor <;> linarith

/-- When `r_𝒩 ∈ (σ_3, σ_4(πMinus'))` and `r_i ≤ Δ_3^i(πMinus')`, increasing the retail export rate
from `π⁻` to `πMinus'` weakly decreases `memberVoC i r`. -/
theorem memberVoC_withSellRate_regime4_le_delta3 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr3 : P.sigma3 < rTotal r)
    (hr4' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma4)
    {i : ι} (hi : r i ≤ (P.withSellRate πMinus' h0 hle).delta3 i) :
    (P.withSellRate πMinus' h0 hle).memberVoC i r ≤ P.memberVoC i r := by
  have hs := (P.memberSurplus_withSellRate_regime4_bounds h0 hle hsell hr3 hr4' i).2
  have hb := P.benchOptSurplus_withSellRate_of_le_delta3 h0 hle hsell
    ((P.communityRealizable_iff.mp hr) i) hi
  have h0_sub : 0 ≤ πMinus' - P.sellRate := sub_nonneg.mpr hsell
  have hdel : 0 ≤ (P.withSellRate πMinus' h0 hle).delta3 i - r i := sub_nonneg.mpr hi
  rw [memberVoC_def, memberVoC_def]
  nlinarith

/-- When `r_𝒩 ∈ (σ_3, σ_4(πMinus'))` and `r_i ∈ [Δ_3^i, Δ_4^i(πMinus')]`, `memberVoC i r = 0` is
invariant under increasing the retail export rate from `π⁻` to `πMinus'`. -/
theorem memberVoC_withSellRate_regime4_mem_Icc {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr3 : P.sigma3 < rTotal r)
    (hr4' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma4)
    {i : ι} (hi1 : P.delta3 i ≤ r i) (hi2 : r i ≤ (P.withSellRate πMinus' h0 hle).delta4 i) :
    (P.withSellRate πMinus' h0 hle).memberVoC i r = P.memberVoC i r := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr4 : rTotal r < P.sigma4 := hr4'.trans_le (P.withSellRate_sigma4_le h0 hle hsell)
  have hr3' : P'.sigma3 < rTotal r := (P.withSellRate_sigma3_le h0 hle hsell).trans_lt hr3
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hri' : P'.MemberRealizable i (r i) :=
    (P.withSellRate_memberRealizable πMinus' h0 hle i (r i)).2 hri
  have h0_eq : P.memberVoC i r = 0 :=
    P.memberVoC_eq_zero_of_mem_Ioo_34_Icc hr3 hr4 hri hi1
      (hi2.trans (P.withSellRate_delta4_le h0 hle hsell i))
  have h0'_eq : P'.memberVoC i r = 0 :=
    P'.memberVoC_eq_zero_of_mem_Ioo_34_Icc hr3' hr4' hri'
      ((P.withSellRate_delta3_le h0 hle hsell i).trans hi1) hi2
  rw [h0'_eq, h0_eq]

/-- When `r_𝒩 ∈ (σ_3, σ_4(πMinus'))` and `r_i ≥ Δ_4^i`, increasing the retail export rate from `π⁻`
to `πMinus'` weakly increases `memberVoC i r`. -/
theorem memberVoC_withSellRate_regime4_ge_delta4 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr3 : P.sigma3 < rTotal r)
    (hr4' : rTotal r < (P.withSellRate πMinus' h0 hle).sigma4)
    {i : ι} (hi : P.delta4 i ≤ r i) :
    P.memberVoC i r ≤ (P.withSellRate πMinus' h0 hle).memberVoC i r := by
  have hs := (P.memberSurplus_withSellRate_regime4_bounds h0 hle hsell hr3 hr4' i).1
  have hb := P.benchOptSurplus_withSellRate_of_ge_delta4 h0 hle hsell
    ((P.communityRealizable_iff.mp hr) i) hi
  have h0_sub : 0 ≤ πMinus' - P.sellRate := sub_nonneg.mpr hsell
  have hdel : P.delta3 i - r i ≤ P.zLo i := by
    rw [P.delta4_def i] at hi; linarith
  rw [memberVoC_def, memberVoC_def]
  nlinarith

/-- When `r_𝒩 > σ_4`, increasing the retail export rate from `π⁻` to `πMinus'` weakly increases
`memberVoC i r` for every member renewable level `r_i`. -/
theorem memberVoC_withSellRate_gt_sigma4 {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (hr4 : P.sigma4 < rTotal r) (i : ι) :
    P.memberVoC i r ≤ (P.withSellRate πMinus' h0 hle).memberVoC i r := by
  let P' := P.withSellRate πMinus' h0 hle
  have hr4' : P'.sigma4 ≤ rTotal r := (P.withSellRate_sigma4_le h0 hle hsell).trans hr4.le
  have hr3 : P.sigma3 < rTotal r := P.sigma3_le_sigma4.trans_lt hr4
  have hr3' : P'.sigma3 < rTotal r := (P.withSellRate_sigma3_le h0 hle hsell).trans_lt hr3
  have hfeas : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  have hchi : P'.chiMinus (rTotal r) = P.chiMinus (rTotal r) :=
    P.chiMinus_withSellRate_eq_of_gt_sigma4 h0 hle hsell hr4 hfeas
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_of_ge_sigma4_of_gt hr3' hr4',
      P.optPrice_of_ge_sigma4_of_gt hr3 hr4.le, hchi]
  have hd_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [optMemberCons_def, optMemberCons_def, P.withSellRate_memberDemand πMinus' h0 hle, hp_eq]
  have hsurp : P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) -
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
        -(πMinus' - P.sellRate) * P.aUnder i := by
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withSellRate_memberUtility πMinus' h0 hle, hd_eq, hp_eq,
      P'.nonVolReward_of_ge_sigma4 i hr4', P.nonVolReward_of_ge_sigma4 i hr4.le,
      hchi, P.withSellRate_sellRate, P.withSellRate_aUnder]
    ring
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hri' : P'.MemberRealizable i (r i) :=
    (P.withSellRate_memberRealizable πMinus' h0 hle i (r i)).2 hri
  have hbench_hi := (P.benchOptSurplus_withSellRate_bounds h0 hle hri).2
  have hmin_ge : P.zLo i ≤ min (netCons (P'.benchOptCons i (r i)) (r i)) 0 := by
    refine le_min ?_ (P.zLo_nonpos i)
    have hfeas_b := (P'.isBenchmarkFeasible_iff.mp (P'.benchOptCons_isBenchmarkFeasible hri')).2.1
    rw [P.withSellRate_zLo] at hfeas_b
    exact hfeas_b
  have ha_le : P.aUnder i ≤ P.zLo i := P.aUnder_le_zLo i
  have h0_sub : 0 ≤ πMinus' - P.sellRate := sub_nonneg.mpr hsell
  rw [memberVoC_def, memberVoC_def]
  dsimp only [P'] at hsurp hmin_ge ⊢
  nlinarith

end SellRateComparativeStatics

section SellRateTable1Summary

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Unified comparative-statics summary across all community and member renewable generation
regimes for an increase `π⁻ ≤ πMinus'` in the retail export rate. -/
theorem prop2_table1_withSellRate {πMinus' : ℝ} (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (hsell : P.sellRate ≤ πMinus') {r : ι → ℝ}
    (hr : P.CommunityRealizable r) (i : ι) :
    (rTotal r < (P.withSellRate πMinus' h0 hle).sigma3 ∧ rTotal r < P.sigma4 →
      (r i ≤ (P.withSellRate πMinus' h0 hle).delta3 i →
        (P.withSellRate πMinus' h0 hle).memberVoC i r = P.memberVoC i r) ∧
      (P.withSellRate πMinus' h0 hle).memberVoC i r ≤ P.memberVoC i r) ∧
    (P.sigma3 < rTotal r ∧ rTotal r < (P.withSellRate πMinus' h0 hle).sigma4 →
      (r i ≤ (P.withSellRate πMinus' h0 hle).delta3 i →
        (P.withSellRate πMinus' h0 hle).memberVoC i r ≤ P.memberVoC i r) ∧
      (P.delta3 i ≤ r i ∧ r i ≤ (P.withSellRate πMinus' h0 hle).delta4 i →
        (P.withSellRate πMinus' h0 hle).memberVoC i r = P.memberVoC i r) ∧
      (P.delta4 i ≤ r i →
        P.memberVoC i r ≤ (P.withSellRate πMinus' h0 hle).memberVoC i r)) ∧
    (P.sigma4 < rTotal r →
      P.memberVoC i r ≤ (P.withSellRate πMinus' h0 hle).memberVoC i r) :=
  ⟨fun ⟨hr3', hr4⟩ ↦
     ⟨fun hi ↦ P.memberVoC_withSellRate_lt_sigma3_le_delta3 h0 hle hsell hr hr3' hr4 hi,
      P.memberVoC_withSellRate_lt_sigma3 h0 hle hsell hr hr3' hr4 i⟩,
   fun ⟨hr3, hr4'⟩ ↦
     ⟨fun hi ↦ P.memberVoC_withSellRate_regime4_le_delta3 h0 hle hsell hr hr3 hr4' hi,
      fun ⟨hi1, hi2⟩ ↦ P.memberVoC_withSellRate_regime4_mem_Icc h0 hle hsell hr hr3 hr4' hi1 hi2,
      fun hi ↦ P.memberVoC_withSellRate_regime4_ge_delta4 h0 hle hsell hr hr3 hr4' hi⟩,
   fun hr4 ↦ P.memberVoC_withSellRate_gt_sigma4 h0 hle hsell hr hr4 i⟩

end SellRateTable1Summary

end EnergyCommunity

end Papers.arxiv_2402_17201
