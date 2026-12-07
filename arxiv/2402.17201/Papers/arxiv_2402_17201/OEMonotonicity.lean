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

public import Papers.arxiv_2402_17201.ValueOfCommunity

/-!
# Proposition 2 & Table I: Operating-Envelope Monotonicity, Invariance, and Parameter Updaters

Exogenous parameter-variation constructors (`withAggZHi`, `withAggZLo`, `withBuyRate`,
`withSellRate`) together with congruence lemmas, exact invariance of `memberVoC` and `communityVoC`
when the varied aggregate operating envelope is non-binding (`r_𝒩 > σ_1` for `z̄_𝒩` and `r_𝒩 < σ_4`
for `z̲_𝒩`), and monotonicity of `communityVoC`, `expectedCommunityVoC`, and conditionally of
`memberVoC` with respect to `(z̄_𝒩, z̲_𝒩)`, formalizing Proposition 2,
the 40 `0` ("unchanged") OE entries of Table I, and
`appendixB_v2/CompStatics.tex:3-21` of `arXiv:2402.17201v3`.

## Main declarations

- `EnergyCommunity.withAggZHi`, `EnergyCommunity.withAggZLo`, `EnergyCommunity.withBuyRate`,
  `EnergyCommunity.withSellRate`: constructors updating a single exogenous parameter.
- `EnergyCommunity.memberVoC_withAggZHi_eq_of_gt_sigma1`,
  `EnergyCommunity.communityVoC_withAggZHi_eq_of_gt_sigma1`,
  `EnergyCommunity.memberVoC_withAggZLo_eq_of_lt_sigma4`,
  `EnergyCommunity.communityVoC_withAggZLo_eq_of_lt_sigma4`: exact invariance (`=`) on non-binding
  aggregate operating-envelope regimes (covering all 20 teal `0` entries and 20 orange `0` entries
  of Table I across all 5 member rows).
- `EnergyCommunity.communityVoC_mono_aggZHi`, `EnergyCommunity.expectedCommunityVoC_mono_aggZHi`,
  `EnergyCommunity.communityVoC_anti_aggZLo`, `EnergyCommunity.expectedCommunityVoC_anti_aggZLo`:
  global OE monotonicity of aggregate and expected community VoC.
- `EnergyCommunity.memberVoC_mono_aggZHi_of_le`,
  `EnergyCommunity.memberVoC_anti_aggZLo_of_le`: conditional individual member VoC monotonicity
  in `(z̄_𝒩, z̲_𝒩)`.

## Source correspondence

- `VoC.tex:30-61` and
  `appendixB_v2/CompStatics.tex:3-21`.

## Formalization Notes

- `appendixB_v2/CompStatics.tex:4-20` drops the implicit `∂χ⁺/∂z̄_𝒩 · (ā_i - z_i*)` and
  `∂χ⁻/∂z̲_𝒩 · (a̲_i - z_i*)` terms when differentiating individual `VoC_i` with respect to `z̄_𝒩`
  and `z̲_𝒩`; aggregate `communityVoC` and `expectedCommunityVoC` are unconditionally monotone in
  `(z̄_𝒩, z̲_𝒩)`, while individual `memberVoC` monotonicity holds under `ā_i ≤ z_i*` (resp.
  `z_i* ≤ a̲_i`) and can reverse otherwise (see `ExamplesAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set

namespace EnergyCommunity

section ParameterUpdaters

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Update `aggZHi` (`z̄_𝒩`) while keeping all other community parameters fixed. -/
def withAggZHi (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') : EnergyCommunity ι κ :=
  { P with
    aggZHi := zHi'
    aggZHi_nonneg := (Finset.sum_nonneg fun i _ ↦ P.zHi_nonneg i).trans hsum
    sum_zHi_le := hsum }

/-- Update `aggZLo` (`z̲_𝒩`) while keeping all other community parameters fixed. -/
def withAggZLo (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) : EnergyCommunity ι κ :=
  { P with
    aggZLo := zLo'
    aggZLo_nonpos := hsum.trans (Finset.sum_nonpos fun i _ ↦ P.zLo_nonpos i)
    aggZLo_le_sum := hsum }

/-- Update `buyRate` (`π⁺`) while keeping all other community parameters fixed. -/
def withBuyRate (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') : EnergyCommunity ι κ :=
  { P with
    buyRate := πPlus'
    sell_le_buy := hle }

/-- Update `sellRate` (`π⁻`) while keeping all other community parameters fixed. -/
def withSellRate (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    EnergyCommunity ι κ :=
  { P with
    sellRate := πMinus'
    sell_nonneg := h0
    sell_le_buy := hle }

section UpdaterCongruence

theorem withAggZHi_buyRate (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).buyRate = P.buyRate := by
  unfold withAggZHi; rfl

theorem withAggZHi_sellRate (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).sellRate = P.sellRate := by
  unfold withAggZHi; rfl

theorem withAggZHi_aggZHi (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).aggZHi = zHi' := by
  unfold withAggZHi; rfl

theorem withAggZHi_aggZLo (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).aggZLo = P.aggZLo := by
  unfold withAggZHi; rfl

theorem withAggZHi_zHi (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (i : ι) :
    (P.withAggZHi zHi' hsum).zHi i = P.zHi i := by
  unfold withAggZHi; rfl

theorem withAggZHi_memberBox (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (i : ι) :
    (P.withAggZHi zHi' hsum).memberBox i = P.memberBox i := by
  rw [memberBox_def, memberBox_def]; unfold withAggZHi; rfl

theorem withAggZHi_memberUtility (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (i : ι)
    (d : EuclideanSpace ℝ κ) :
    (P.withAggZHi zHi' hsum).memberUtility i d = P.memberUtility i d := by
  rw [memberUtility_def, memberUtility_def]; unfold withAggZHi; rfl

theorem withAggZHi_memberDemand (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (i : ι) (μ : ℝ) :
    (P.withAggZHi zHi' hsum).memberDemand i μ = P.memberDemand i μ := by
  rw [memberDemand_def, memberDemand_def]; unfold withAggZHi; rfl

theorem withAggZHi_aggDemand (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (μ : ℝ) :
    (P.withAggZHi zHi' hsum).aggDemand μ = P.aggDemand μ := by
  rw [aggDemand_def, aggDemand_def]
  simp_rw [P.withAggZHi_memberDemand zHi' hsum]

theorem withAggZHi_maxMarg (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).maxMarg = P.maxMarg := by
  rw [maxMarg_def, maxMarg_def]; unfold withAggZHi; rfl

theorem withAggZHi_sigma2 (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).sigma2 = P.sigma2 := by
  rw [sigma2_def, sigma2_def, P.withAggZHi_aggDemand zHi' hsum, P.withAggZHi_buyRate]

theorem withAggZHi_sigma1 (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).sigma1 = P.sigma2 - zHi' := by
  rw [sigma1_def, P.withAggZHi_sigma2 zHi' hsum, P.withAggZHi_aggZHi]

theorem withAggZHi_sigma3 (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).sigma3 = P.sigma3 := by
  rw [sigma3_def, sigma3_def, P.withAggZHi_aggDemand zHi' hsum, P.withAggZHi_sellRate]

theorem withAggZHi_sigma4 (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') :
    (P.withAggZHi zHi' hsum).sigma4 = P.sigma4 := by
  rw [sigma4_def, sigma4_def, P.withAggZHi_sigma3 zHi' hsum, P.withAggZHi_aggZLo]

theorem withAggZHi_chiZero (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (rN : ℝ) :
    (P.withAggZHi zHi' hsum).chiZero rN = P.chiZero rN := by
  rw [chiZero_def, chiZero_def]
  simp_rw [P.withAggZHi_aggDemand zHi' hsum, P.withAggZHi_sellRate, P.withAggZHi_buyRate]

theorem withAggZHi_chiMinus (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (rN : ℝ) :
    (P.withAggZHi zHi' hsum).chiMinus rN = P.chiMinus rN := by
  rw [chiMinus_def, chiMinus_def]
  simp_rw [P.withAggZHi_aggDemand zHi' hsum, P.withAggZHi_sellRate, P.withAggZHi_aggZLo]

theorem withAggZHi_aUnder (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (i : ι) :
    (P.withAggZHi zHi' hsum).aUnder i = P.aUnder i := by
  rw [aUnder_def, aUnder_def, P.withAggZHi_aggZLo]; unfold withAggZHi; rfl

theorem withAggZHi_nemPayment (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (z : ℝ) :
    (P.withAggZHi zHi' hsum).nemPayment z = P.nemPayment z := by
  rw [nemPayment_def, nemPayment_def, nemPrice_def, nemPrice_def]
  unfold withAggZHi; rfl

theorem withAggZHi_centralizedWelfare (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi')
    (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) :
    (P.withAggZHi zHi' hsum).centralizedWelfare r d = P.centralizedWelfare r d := by
  rw [centralizedWelfare_def, centralizedWelfare_def]
  simp_rw [P.withAggZHi_memberUtility zHi' hsum, P.withAggZHi_nemPayment zHi' hsum]

theorem withAggZHi_benchOptSurplus (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi')
    (i : ι) (r_i : ℝ) :
    (P.withAggZHi zHi' hsum).benchOptSurplus i r_i = P.benchOptSurplus i r_i := by
  rw [benchOptSurplus_def, benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def,
    benchOptCons_def, benchOptCons_def, benchPrice_def, benchPrice_def,
    delta1_def, delta1_def, delta2_def, delta2_def, delta4_def, delta4_def, delta3_def, delta3_def,
    benchMuPlus_def, benchMuPlus_def, benchMuZero_def, benchMuZero_def,
    benchMuMinus_def, benchMuMinus_def]
  simp_rw [P.withAggZHi_memberUtility zHi' hsum, P.withAggZHi_nemPayment zHi' hsum,
    P.withAggZHi_memberDemand zHi' hsum, P.withAggZHi_maxMarg zHi' hsum,
    P.withAggZHi_buyRate, P.withAggZHi_sellRate]
  unfold withAggZHi; rfl

theorem withAggZHi_communityRealizable (zHi' : ℝ) (hsum : ∑ i, P.zHi i ≤ zHi') (r : ι → ℝ) :
    (P.withAggZHi zHi' hsum).CommunityRealizable r ↔ P.CommunityRealizable r := by
  simp only [communityRealizable_iff, memberRealizable_iff, memberDLo_def, memberDHi_def]
  unfold withAggZHi; rfl

theorem withAggZLo_buyRate (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).buyRate = P.buyRate := by
  unfold withAggZLo; rfl

theorem withAggZLo_sellRate (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).sellRate = P.sellRate := by
  unfold withAggZLo; rfl

theorem withAggZLo_aggZHi (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).aggZHi = P.aggZHi := by
  unfold withAggZLo; rfl

theorem withAggZLo_aggZLo (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).aggZLo = zLo' := by
  unfold withAggZLo; rfl

theorem withAggZLo_zLo (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (i : ι) :
    (P.withAggZLo zLo' hsum).zLo i = P.zLo i := by
  unfold withAggZLo; rfl

theorem withAggZLo_memberBox (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (i : ι) :
    (P.withAggZLo zLo' hsum).memberBox i = P.memberBox i := by
  rw [memberBox_def, memberBox_def]; unfold withAggZLo; rfl

theorem withAggZLo_memberUtility (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (i : ι)
    (d : EuclideanSpace ℝ κ) :
    (P.withAggZLo zLo' hsum).memberUtility i d = P.memberUtility i d := by
  rw [memberUtility_def, memberUtility_def]; unfold withAggZLo; rfl

theorem withAggZLo_memberDemand (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (i : ι) (μ : ℝ) :
    (P.withAggZLo zLo' hsum).memberDemand i μ = P.memberDemand i μ := by
  rw [memberDemand_def, memberDemand_def]; unfold withAggZLo; rfl

theorem withAggZLo_aggDemand (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (μ : ℝ) :
    (P.withAggZLo zLo' hsum).aggDemand μ = P.aggDemand μ := by
  rw [aggDemand_def, aggDemand_def]
  simp_rw [P.withAggZLo_memberDemand zLo' hsum]

theorem withAggZLo_maxMarg (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).maxMarg = P.maxMarg := by
  rw [maxMarg_def, maxMarg_def]; unfold withAggZLo; rfl

theorem withAggZLo_sigma2 (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).sigma2 = P.sigma2 := by
  rw [sigma2_def, sigma2_def, P.withAggZLo_aggDemand zLo' hsum, P.withAggZLo_buyRate]

theorem withAggZLo_sigma1 (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).sigma1 = P.sigma1 := by
  rw [sigma1_def, sigma1_def, P.withAggZLo_sigma2 zLo' hsum, P.withAggZLo_aggZHi]

theorem withAggZLo_sigma3 (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).sigma3 = P.sigma3 := by
  rw [sigma3_def, sigma3_def, P.withAggZLo_aggDemand zLo' hsum, P.withAggZLo_sellRate]

theorem withAggZLo_sigma4 (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) :
    (P.withAggZLo zLo' hsum).sigma4 = P.sigma3 - zLo' := by
  rw [sigma4_def, P.withAggZLo_sigma3 zLo' hsum, P.withAggZLo_aggZLo]

theorem withAggZLo_chiPlus (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (rN : ℝ) :
    (P.withAggZLo zLo' hsum).chiPlus rN = P.chiPlus rN := by
  rw [chiPlus_def, chiPlus_def]
  simp_rw [P.withAggZLo_aggDemand zLo' hsum, P.withAggZLo_buyRate, P.withAggZLo_maxMarg,
    P.withAggZLo_aggZHi]

theorem withAggZLo_chiZero (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (rN : ℝ) :
    (P.withAggZLo zLo' hsum).chiZero rN = P.chiZero rN := by
  rw [chiZero_def, chiZero_def]
  simp_rw [P.withAggZLo_aggDemand zLo' hsum, P.withAggZLo_sellRate, P.withAggZLo_buyRate]

theorem withAggZLo_aBar (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (i : ι) :
    (P.withAggZLo zLo' hsum).aBar i = P.aBar i := by
  rw [aBar_def, aBar_def, P.withAggZLo_aggZHi]; unfold withAggZLo; rfl

theorem withAggZLo_nemPayment (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (z : ℝ) :
    (P.withAggZLo zLo' hsum).nemPayment z = P.nemPayment z := by
  rw [nemPayment_def, nemPayment_def, nemPrice_def, nemPrice_def]
  unfold withAggZLo; rfl

theorem withAggZLo_centralizedWelfare (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i)
    (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ) :
    (P.withAggZLo zLo' hsum).centralizedWelfare r d = P.centralizedWelfare r d := by
  rw [centralizedWelfare_def, centralizedWelfare_def]
  simp_rw [P.withAggZLo_memberUtility zLo' hsum, P.withAggZLo_nemPayment zLo' hsum]

theorem withAggZLo_benchOptSurplus (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i)
    (i : ι) (r_i : ℝ) :
    (P.withAggZLo zLo' hsum).benchOptSurplus i r_i = P.benchOptSurplus i r_i := by
  rw [benchOptSurplus_def, benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def,
    benchOptCons_def, benchOptCons_def, benchPrice_def, benchPrice_def,
    delta1_def, delta1_def, delta2_def, delta2_def, delta4_def, delta4_def, delta3_def, delta3_def,
    benchMuPlus_def, benchMuPlus_def, benchMuZero_def, benchMuZero_def,
    benchMuMinus_def, benchMuMinus_def]
  simp_rw [P.withAggZLo_memberUtility zLo' hsum, P.withAggZLo_nemPayment zLo' hsum,
    P.withAggZLo_memberDemand zLo' hsum, P.withAggZLo_maxMarg zLo' hsum,
    P.withAggZLo_buyRate, P.withAggZLo_sellRate]
  unfold withAggZLo; rfl

theorem withAggZLo_communityRealizable (zLo' : ℝ) (hsum : zLo' ≤ ∑ i, P.zLo i) (r : ι → ℝ) :
    (P.withAggZLo zLo' hsum).CommunityRealizable r ↔ P.CommunityRealizable r := by
  simp only [communityRealizable_iff, memberRealizable_iff, memberDLo_def, memberDHi_def]
  unfold withAggZLo; rfl

theorem withBuyRate_buyRate (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).buyRate = πPlus' := by
  unfold withBuyRate; rfl

theorem withBuyRate_sellRate (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).sellRate = P.sellRate := by
  unfold withBuyRate; rfl

theorem withBuyRate_dLo (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) (k : κ) :
    (P.withBuyRate πPlus' hle).dLo i k = P.dLo i k := by
  unfold withBuyRate; rfl

theorem withBuyRate_dHi (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) (k : κ) :
    (P.withBuyRate πPlus' hle).dHi i k = P.dHi i k := by
  unfold withBuyRate; rfl

theorem withBuyRate_zLo (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).zLo i = P.zLo i := by
  unfold withBuyRate; rfl

theorem withBuyRate_zHi (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) :
    (P.withBuyRate πPlus' hle).zHi i = P.zHi i := by
  unfold withBuyRate; rfl

theorem withBuyRate_aggZLo (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).aggZLo = P.aggZLo := by
  unfold withBuyRate; rfl

theorem withBuyRate_aggZHi (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') :
    (P.withBuyRate πPlus' hle).aggZHi = P.aggZHi := by
  unfold withBuyRate; rfl

theorem withBuyRate_utility (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) (k : κ) (d : ℝ) :
    (P.withBuyRate πPlus' hle).utility i k d = P.utility i k d := by
  unfold withBuyRate; rfl

theorem withBuyRate_margUtil (πPlus' : ℝ) (hle : P.sellRate ≤ πPlus') (i : ι) (k : κ) (d : ℝ) :
    (P.withBuyRate πPlus' hle).margUtil i k d = P.margUtil i k d := by
  unfold withBuyRate; rfl

theorem withSellRate_buyRate (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).buyRate = P.buyRate := by
  unfold withSellRate; rfl

theorem withSellRate_sellRate (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).sellRate = πMinus' := by
  unfold withSellRate; rfl

theorem withSellRate_dLo (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (k : κ) :
    (P.withSellRate πMinus' h0 hle).dLo i k = P.dLo i k := by
  unfold withSellRate; rfl

theorem withSellRate_dHi (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (k : κ) :
    (P.withSellRate πMinus' h0 hle).dHi i k = P.dHi i k := by
  unfold withSellRate; rfl

theorem withSellRate_zLo (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).zLo i = P.zLo i := by
  unfold withSellRate; rfl

theorem withSellRate_zHi (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) :
    (P.withSellRate πMinus' h0 hle).zHi i = P.zHi i := by
  unfold withSellRate; rfl

theorem withSellRate_aggZLo (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).aggZLo = P.aggZLo := by
  unfold withSellRate; rfl

theorem withSellRate_aggZHi (πMinus' : ℝ) (h0 : 0 ≤ πMinus') (hle : πMinus' ≤ P.buyRate) :
    (P.withSellRate πMinus' h0 hle).aggZHi = P.aggZHi := by
  unfold withSellRate; rfl

theorem withSellRate_utility (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (k : κ) (d : ℝ) :
    (P.withSellRate πMinus' h0 hle).utility i k d = P.utility i k d := by
  unfold withSellRate; rfl

theorem withSellRate_margUtil (πMinus' : ℝ) (h0 : 0 ≤ πMinus')
    (hle : πMinus' ≤ P.buyRate) (i : ι) (k : κ) (d : ℝ) :
    (P.withSellRate πMinus' h0 hle).margUtil i k d = P.margUtil i k d := by
  unfold withSellRate; rfl

end UpdaterCongruence

end ParameterUpdaters

section OEMonotonicity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

private lemma optPrice_le_buyRate_of_gt_sigma1' {rN : ℝ} (h1 : P.sigma1 < rN) :
    P.optPrice rN ≤ P.buyRate := by
  rw [optPrice_def]
  split_ifs
  · linarith
  · exact le_rfl
  · exact (P.chiZero_mem_Icc rN).2
  · exact P.sell_le_buy
  · exact (P.chiMinus_le_sellRate rN).trans P.sell_le_buy

private lemma sellRate_le_optPrice_of_le_sigma3' {rN : ℝ} (h3 : rN ≤ P.sigma3) :
    P.sellRate ≤ P.optPrice rN := by
  by_cases h1 : rN ≤ P.sigma1
  · rw [P.optPrice_of_le_sigma1 h1]
    exact P.sell_le_buy.trans (P.buyRate_le_chiPlus rN)
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    by_cases h2 : rN < P.sigma2
    · rw [P.optPrice_of_mem_Ioo_12 h1gt h2]
      exact P.sell_le_buy
    · rw [P.optPrice_of_mem_Icc_23 h1gt (not_lt.mp h2) h3]
      exact (P.chiZero_mem_Icc rN).1

private lemma optPrice_le_sellRate_of_gt_sigma1_ge_sigma4 {rN : ℝ}
    (h1 : P.sigma1 < rN) (h4 : P.sigma4 ≤ rN) : P.optPrice rN ≤ P.sellRate := by
  by_cases h3 : P.sigma3 < rN
  · rw [P.optPrice_of_ge_sigma4_of_gt h3 h4]
    exact P.chiMinus_le_sellRate rN
  · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans h4)
    rw [P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1 er3]

private lemma nonVolReward_eq_of_gt_sigma1_ge_sigma4 {i : ι} {rN : ℝ}
    (h1 : P.sigma1 < rN) (h4 : P.sigma4 ≤ rN) :
    P.nonVolReward i rN = (P.optPrice rN - P.sellRate) * P.aUnder i := by
  rw [P.nonVolReward_of_ge_sigma4 i h4]
  by_cases h3 : P.sigma3 < rN
  · rw [P.optPrice_of_ge_sigma4_of_gt h3 h4]
  · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans h4)
    have er4 : rN = P.sigma4 := le_antisymm ((not_lt.mp h3).trans P.sigma3_le_sigma4) h4
    rw [P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1 er3, er4, P.chiMinus_sigma4]

/-- Aggregate `communityVoC` increases monotonically when the aggregate import operating envelope
`z̄_𝒩` is relaxed (`z̄_𝒩 ≤ z̄_𝒩'`). -/
theorem communityVoC_mono_aggZHi [Nonempty ι] {zHi' : ℝ} (hsum : ∑ i, P.zHi i ≤ zHi')
    (hle : P.aggZHi ≤ zHi') {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    P.communityVoC r ≤ (P.withAggZHi zHi' hsum).communityVoC r := by
  let P' := P.withAggZHi zHi' hsum
  have hr' : P'.CommunityRealizable r := (P.withAggZHi_communityRealizable zHi' hsum r).2 hr
  rw [communityVoC_def, communityVoC_def]
  simp only [memberVoC_def, Finset.sum_sub_distrib, P.withAggZHi_benchOptSurplus zHi' hsum]
  rw [P.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare hr,
    P'.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare hr',
    optCentralizedWelfare_def]
  have hfeas' : P'.IsAggregateOEFeasible r (fun i ↦ P.optMemberCons i r) := by
    rw [isAggregateOEFeasible_iff]
    have hmem := P.optAggNetCons_mem_Icc hr
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · rw [P.withAggZHi_memberBox zHi' hsum]
      exact P.optMemberCons_mem_memberBox i r
    · rw [P.withAggZHi_aggZLo]; exact hmem.1
    · rw [P.withAggZHi_aggZHi]; exact hmem.2.trans hle
  have hmax := P'.isMaxOn_centralizedWelfare hr' hfeas'
  rw [← P'.optCentralizedWelfare_def] at hmax
  dsimp only [P'] at hmax ⊢
  change (P.withAggZHi zHi' hsum).centralizedWelfare r (fun i ↦ P.optMemberCons i r) ≤
    (P.withAggZHi zHi' hsum).optCentralizedWelfare r at hmax
  rw [P.withAggZHi_centralizedWelfare zHi' hsum] at hmax
  exact sub_le_sub_right hmax _

/-- Expected community value of community increases monotonically when the aggregate import
operating envelope `z̄_𝒩` is relaxed (`z̄_𝒩 ≤ z̄_𝒩'`). -/
theorem expectedCommunityVoC_mono_aggZHi [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i)) (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω)) {zHi' : ℝ} (hsum : ∑ i, P.zHi i ≤ zHi')
    (hle : P.aggZHi ≤ zHi') :
    P.expectedCommunityVoC ℙ R ≤ (P.withAggZHi zHi' hsum).expectedCommunityVoC ℙ R := by
  let P' := P.withAggZHi zHi' hsum
  rw [P.expectedCommunityVoC_eq_integral R hR_meas hR_int,
    P'.expectedCommunityVoC_eq_integral R hR_meas hR_int]
  have hint1 : Integrable (fun ω ↦ P.communityVoC (R ω)) ℙ := by
    simp_rw [communityVoC_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ P.integrable_memberVoC R hR_meas hR_int i
  have hint2 : Integrable (fun ω ↦ P'.communityVoC (R ω)) ℙ := by
    simp_rw [communityVoC_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ P'.integrable_memberVoC R hR_meas hR_int i
  exact integral_mono hint1 hint2 fun ω ↦ P.communityVoC_mono_aggZHi hsum hle (hR_real ω)

/-- Aggregate `communityVoC` increases monotonically when the aggregate export operating envelope
`z̲_𝒩` is relaxed (`z̲_𝒩' ≤ z̲_𝒩`). -/
theorem communityVoC_anti_aggZLo [Nonempty ι] {zLo' : ℝ} (hsum : zLo' ≤ ∑ i, P.zLo i)
    (hle : zLo' ≤ P.aggZLo) {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    P.communityVoC r ≤ (P.withAggZLo zLo' hsum).communityVoC r := by
  let P' := P.withAggZLo zLo' hsum
  have hr' : P'.CommunityRealizable r := (P.withAggZLo_communityRealizable zLo' hsum r).2 hr
  rw [communityVoC_def, communityVoC_def]
  simp only [memberVoC_def, Finset.sum_sub_distrib, P.withAggZLo_benchOptSurplus zLo' hsum]
  rw [P.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare hr,
    P'.sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare hr',
    optCentralizedWelfare_def]
  have hfeas' : P'.IsAggregateOEFeasible r (fun i ↦ P.optMemberCons i r) := by
    rw [isAggregateOEFeasible_iff]
    have hmem := P.optAggNetCons_mem_Icc hr
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · rw [P.withAggZLo_memberBox zLo' hsum]
      exact P.optMemberCons_mem_memberBox i r
    · rw [P.withAggZLo_aggZLo]; exact hle.trans hmem.1
    · rw [P.withAggZLo_aggZHi]; exact hmem.2
  have hmax := P'.isMaxOn_centralizedWelfare hr' hfeas'
  rw [← P'.optCentralizedWelfare_def] at hmax
  dsimp only [P'] at hmax ⊢
  change (P.withAggZLo zLo' hsum).centralizedWelfare r (fun i ↦ P.optMemberCons i r) ≤
    (P.withAggZLo zLo' hsum).optCentralizedWelfare r at hmax
  rw [P.withAggZLo_centralizedWelfare zLo' hsum] at hmax
  exact sub_le_sub_right hmax _

/-- Expected community value of community increases monotonically when the aggregate export
operating envelope `z̲_𝒩` is relaxed (`z̲_𝒩' ≤ z̲_𝒩`). -/
theorem expectedCommunityVoC_anti_aggZLo [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i)) (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ)
    (hR_real : ∀ ω, P.CommunityRealizable (R ω)) {zLo' : ℝ} (hsum : zLo' ≤ ∑ i, P.zLo i)
    (hle : zLo' ≤ P.aggZLo) :
    P.expectedCommunityVoC ℙ R ≤ (P.withAggZLo zLo' hsum).expectedCommunityVoC ℙ R := by
  let P' := P.withAggZLo zLo' hsum
  rw [P.expectedCommunityVoC_eq_integral R hR_meas hR_int,
    P'.expectedCommunityVoC_eq_integral R hR_meas hR_int]
  have hint1 : Integrable (fun ω ↦ P.communityVoC (R ω)) ℙ := by
    simp_rw [communityVoC_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ P.integrable_memberVoC R hR_meas hR_int i
  have hint2 : Integrable (fun ω ↦ P'.communityVoC (R ω)) ℙ := by
    simp_rw [communityVoC_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦ P'.integrable_memberVoC R hR_meas hR_int i
  exact integral_mono hint1 hint2 fun ω ↦ P.communityVoC_anti_aggZLo hsum hle (hR_real ω)

private lemma optPrice_withAggZHi_le {zHi' : ℝ} (hsum : ∑ i, P.zHi i ≤ zHi')
    (hle : P.aggZHi ≤ zHi') (rN : ℝ) :
    (P.withAggZHi zHi' hsum).optPrice rN ≤ P.optPrice rN := by
  let P' := P.withAggZHi zHi' hsum
  have hsig1 : P'.sigma1 ≤ P.sigma1 := by
    rw [P.withAggZHi_sigma1 zHi' hsum, P.sigma1_def]; linarith
  have hchi : P'.chiPlus rN ≤ P.chiPlus rN := by
    rw [P'.chiPlus_def, P.chiPlus_def]
    dsimp only [P']
    simp_rw [P.withAggZHi_buyRate zHi' hsum, P.withAggZHi_maxMarg zHi' hsum,
      P.withAggZHi_aggDemand zHi' hsum, P.withAggZHi_aggZHi zHi' hsum]
    refine csInf_le_csInf ⟨P.buyRate, fun μ hμ ↦ ?_⟩ ⟨P.maxMarg, Or.inr rfl⟩ fun μ hμ ↦ ?_
    · rcases hμ with ⟨hI, _⟩ | rfl
      · exact hI.1
      · exact P.buyRate_le_maxMarg
    · rcases hμ with ⟨hI, hle_r⟩ | hmem
      · exact Or.inl ⟨hI, by linarith⟩
      · exact Or.inr hmem
  by_cases h1 : rN ≤ P.sigma1
  · rw [P.optPrice_of_le_sigma1 h1]
    by_cases h1' : rN ≤ P'.sigma1
    · rw [P'.optPrice_of_le_sigma1 h1']; exact hchi
    · have h1gt' : P'.sigma1 < rN := lt_of_not_ge h1'
      exact (P'.optPrice_le_buyRate_of_gt_sigma1' h1gt').trans
        (by rw [P.withAggZHi_buyRate]; exact P.buyRate_le_chiPlus rN)
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    have h1gt' : P'.sigma1 < rN := hsig1.trans_lt h1gt
    rw [P'.optPrice_def, P.optPrice_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    dsimp only [P']
    simp_rw [P.withAggZHi_sigma2 zHi' hsum, P.withAggZHi_sigma3 zHi' hsum,
      P.withAggZHi_sigma4 zHi' hsum, P.withAggZHi_buyRate zHi' hsum,
      P.withAggZHi_sellRate zHi' hsum, P.withAggZHi_chiZero zHi' hsum,
      P.withAggZHi_chiMinus zHi' hsum]
    exact le_rfl

private lemma le_optPrice_withAggZLo {zLo' : ℝ} (hsum : zLo' ≤ ∑ i, P.zLo i)
    (hle : zLo' ≤ P.aggZLo) (rN : ℝ) :
    P.optPrice rN ≤ (P.withAggZLo zLo' hsum).optPrice rN := by
  let P' := P.withAggZLo zLo' hsum
  have hsig4 : P.sigma4 ≤ P'.sigma4 := by
    rw [P.withAggZLo_sigma4 zLo' hsum, P.sigma4_def]; linarith
  have hchi : P.chiMinus rN ≤ P'.chiMinus rN := by
    rw [P.chiMinus_def, P'.chiMinus_def]
    dsimp only [P']
    simp_rw [P.withAggZLo_sellRate zLo' hsum, P.withAggZLo_aggDemand zLo' hsum,
      P.withAggZLo_aggZLo zLo' hsum]
    refine csSup_le_csSup ⟨P.sellRate, fun μ hμ ↦ ?_⟩ ⟨0, Or.inr rfl⟩ fun μ hμ ↦ ?_
    · rcases hμ with ⟨hI, _⟩ | rfl
      · exact hI.2
      · exact P.sell_nonneg
    · rcases hμ with ⟨hI, hge_r⟩ | hmem
      · exact Or.inl ⟨hI, by linarith⟩
      · exact Or.inr hmem
  by_cases h1 : rN ≤ P.sigma1
  · have h1' : rN ≤ P'.sigma1 := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1
    rw [P.optPrice_of_le_sigma1 h1, P'.optPrice_of_le_sigma1 h1', P.withAggZLo_chiPlus zLo' hsum]
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    have h1gt' : P'.sigma1 < rN := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1gt
    by_cases h4 : P.sigma4 ≤ rN
    · by_cases h4' : P'.sigma4 ≤ rN
      · by_cases h3 : P.sigma3 < rN
        · have h3' : P'.sigma3 < rN := by rw [P.withAggZLo_sigma3 zLo' hsum]; exact h3
          rw [P.optPrice_of_ge_sigma4_of_gt h3 h4, P'.optPrice_of_ge_sigma4_of_gt h3' h4']
          exact hchi
        · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans h4)
          have er3' : rN = P'.sigma3 := by rw [P.withAggZLo_sigma3 zLo' hsum]; exact er3
          rw [P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt er3,
            P'.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt' er3', P.withAggZLo_sellRate]
      · have h4lt' : rN < P'.sigma4 := lt_of_not_ge h4'
        have h3 : P.sigma3 ≤ rN := P.sigma3_le_sigma4.trans h4
        by_cases h3lt : P.sigma3 < rN
        · have h3lt' : P'.sigma3 < rN := by rw [P.withAggZLo_sigma3 zLo' hsum]; exact h3lt
          rw [P.optPrice_of_ge_sigma4_of_gt h3lt h4, P'.optPrice_of_mem_Ioo_34 h3lt' h4lt',
            P.withAggZLo_sellRate]
          exact P.chiMinus_le_sellRate rN
        · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3lt) h3
          have er3' : rN = P'.sigma3 := by rw [P.withAggZLo_sigma3 zLo' hsum]; exact er3
          rw [P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt er3,
            P'.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt' er3', P.withAggZLo_sellRate]
    · have h4lt : rN < P.sigma4 := lt_of_not_ge h4
      have h4lt' : rN < P'.sigma4 := h4lt.trans_le hsig4
      rw [P'.optPrice_def, P.optPrice_def,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt'),
        ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
      dsimp only [P']
      simp_rw [P.withAggZLo_sigma2 zLo' hsum, P.withAggZLo_sigma3 zLo' hsum,
        P.withAggZLo_buyRate zLo' hsum, P.withAggZLo_sellRate zLo' hsum,
        P.withAggZLo_chiZero zLo' hsum]
      by_cases h2 : rN < P.sigma2
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy h2]
        by_cases h3 : rN ≤ P.sigma3
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn]
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h3,
            ite_eq_right_iff.mpr fun hy ↦ absurd hy h3,
            ite_eq_left_iff.mpr fun hn ↦ absurd h4lt' hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd h4lt hn]

/-- Exact invariance of individual `memberVoC` with respect to relaxing the aggregate import
operating envelope (`z̄_𝒩 ≤ z̄_𝒩'`) whenever the import operating envelope does not bind
(`σ_1 < r_𝒩`). -/
theorem memberVoC_withAggZHi_eq_of_gt_sigma1 {i : ι} {r : ι → ℝ} {zHi' : ℝ}
    (hsum : ∑ j, P.zHi j ≤ zHi') (hle : P.aggZHi ≤ zHi') (hgt : P.sigma1 < rTotal r) :
    (P.withAggZHi zHi' hsum).memberVoC i r = P.memberVoC i r := by
  let P' := P.withAggZHi zHi' hsum
  have hsig1 : P'.sigma1 ≤ P.sigma1 := by
    rw [P.withAggZHi_sigma1 zHi' hsum, P.sigma1_def]; linarith
  have h1gt' : P'.sigma1 < rTotal r := hsig1.trans_lt hgt
  have hp_eq : P'.optPrice (rTotal r) = P.optPrice (rTotal r) := by
    rw [P'.optPrice_def, P.optPrice_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hgt)]
    dsimp only [P']
    simp_rw [P.withAggZHi_sigma2 zHi' hsum, P.withAggZHi_sigma3 zHi' hsum,
      P.withAggZHi_sigma4 zHi' hsum, P.withAggZHi_buyRate zHi' hsum,
      P.withAggZHi_sellRate zHi' hsum, P.withAggZHi_chiZero zHi' hsum,
      P.withAggZHi_chiMinus zHi' hsum]
  have hrew_eq : P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    rw [P'.nonVolReward_def, P.nonVolReward_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt'),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr hgt)]
    dsimp only [P']
    simp_rw [P.withAggZHi_sigma4 zHi' hsum, P.withAggZHi_sellRate zHi' hsum,
      P.withAggZHi_chiMinus zHi' hsum, P.withAggZHi_aUnder zHi' hsum]
  have hcons_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [P'.optMemberCons_def, P.optMemberCons_def, hp_eq, P.withAggZHi_memberDemand zHi' hsum]
  rw [memberVoC_def, memberVoC_def, P.withAggZHi_benchOptSurplus zHi' hsum,
    memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hcons_eq, P.withAggZHi_memberUtility zHi' hsum, hp_eq, hrew_eq]

/-- Exact invariance of aggregate `communityVoC` with respect to relaxing the aggregate import
operating envelope (`z̄_𝒩 ≤ z̄_𝒩'`) whenever `σ_1 < r_𝒩`. -/
theorem communityVoC_withAggZHi_eq_of_gt_sigma1 {r : ι → ℝ} {zHi' : ℝ}
    (hsum : ∑ j, P.zHi j ≤ zHi') (hle : P.aggZHi ≤ zHi') (hgt : P.sigma1 < rTotal r) :
    (P.withAggZHi zHi' hsum).communityVoC r = P.communityVoC r := by
  rw [communityVoC_def, communityVoC_def]
  exact Finset.sum_congr rfl fun i _ ↦ P.memberVoC_withAggZHi_eq_of_gt_sigma1 hsum hle hgt

/-- Exact invariance of individual `memberVoC` with respect to relaxing the aggregate export
operating envelope (`z̲_𝒩' ≤ z̲_𝒩`) whenever the export operating envelope does not bind
(`r_𝒩 < σ_4`). -/
theorem memberVoC_withAggZLo_eq_of_lt_sigma4 {i : ι} {r : ι → ℝ} {zLo' : ℝ}
    (hsum : zLo' ≤ ∑ j, P.zLo j) (hle : zLo' ≤ P.aggZLo) (hlt : rTotal r < P.sigma4) :
    (P.withAggZLo zLo' hsum).memberVoC i r = P.memberVoC i r := by
  let P' := P.withAggZLo zLo' hsum
  have hsig4 : P.sigma4 ≤ P'.sigma4 := by
    rw [P.withAggZLo_sigma4 zLo' hsum, P.sigma4_def]; linarith
  have h4lt' : rTotal r < P'.sigma4 := hlt.trans_le hsig4
  have hp_rew : P'.optPrice (rTotal r) = P.optPrice (rTotal r) ∧
      P'.nonVolReward i (rTotal r) = P.nonVolReward i (rTotal r) := by
    by_cases h1 : rTotal r ≤ P.sigma1
    · have h1' : rTotal r ≤ P'.sigma1 := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1
      refine ⟨?_, ?_⟩
      · rw [P'.optPrice_of_le_sigma1 h1', P.optPrice_of_le_sigma1 h1,
          P.withAggZLo_chiPlus zLo' hsum]
      · rw [P'.nonVolReward_of_le_sigma1 i h1', P.nonVolReward_of_le_sigma1 i h1,
          P.withAggZLo_chiPlus zLo' hsum, P.withAggZLo_buyRate zLo' hsum,
          P.withAggZLo_aBar zLo' hsum]
    · have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
      have h1gt' : P'.sigma1 < rTotal r := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1gt
      refine ⟨?_, ?_⟩
      · rw [P'.optPrice_def, P.optPrice_def,
          ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt'),
          ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
        dsimp only [P']
        simp_rw [P.withAggZLo_sigma2 zLo' hsum, P.withAggZLo_sigma3 zLo' hsum,
          P.withAggZLo_buyRate zLo' hsum, P.withAggZLo_sellRate zLo' hsum,
          P.withAggZLo_chiZero zLo' hsum]
        by_cases h2 : rTotal r < P.sigma2
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
            ite_eq_right_iff.mpr fun hy ↦ absurd hy h2]
          by_cases h3 : rTotal r ≤ P.sigma3
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn]
          · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h3,
              ite_eq_right_iff.mpr fun hy ↦ absurd hy h3,
              ite_eq_left_iff.mpr fun hn ↦ absurd h4lt' hn,
              ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
      · rw [P'.nonVolReward_of_mem_Ioo_14 i h1gt' h4lt',
          P.nonVolReward_of_mem_Ioo_14 i h1gt hlt]
  have hcons_eq : P'.optMemberCons i r = P.optMemberCons i r := by
    rw [P'.optMemberCons_def, P.optMemberCons_def, hp_rew.1, P.withAggZLo_memberDemand zLo' hsum]
  rw [memberVoC_def, memberVoC_def, P.withAggZLo_benchOptSurplus zLo' hsum,
    memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
    hcons_eq, P.withAggZLo_memberUtility zLo' hsum, hp_rew.1, hp_rew.2]

/-- Exact invariance of aggregate `communityVoC` with respect to relaxing the aggregate export
operating envelope (`z̲_𝒩' ≤ z̲_𝒩`) whenever `r_𝒩 < σ_4`. -/
theorem communityVoC_withAggZLo_eq_of_lt_sigma4 {r : ι → ℝ} {zLo' : ℝ}
    (hsum : zLo' ≤ ∑ j, P.zLo j) (hle : zLo' ≤ P.aggZLo) (hlt : rTotal r < P.sigma4) :
    (P.withAggZLo zLo' hsum).communityVoC r = P.communityVoC r := by
  rw [communityVoC_def, communityVoC_def]
  exact Finset.sum_congr rfl fun i _ ↦ P.memberVoC_withAggZLo_eq_of_lt_sigma4 hsum hle hlt

/-- Individual member monotonicity in the aggregate import operating envelope `z̄_𝒩`: whenever
`ā_i ≤ 1ᵀ d_i*(r) - r_i` on the import-binding regime `r_𝒩 ≤ σ_1`, relaxing `z̄_𝒩` (`z̄_𝒩 ≤ z̄_𝒩'`)
weakly increases `memberVoC i r`. -/
theorem memberVoC_mono_aggZHi_of_le {i : ι} {r : ι → ℝ} {zHi' : ℝ}
    (hsum : ∑ j, P.zHi j ≤ zHi') (hle : P.aggZHi ≤ zHi')
    (hz : rTotal r ≤ P.sigma1 → P.aBar i ≤ netCons (P.optMemberCons i r) (r i)) :
    P.memberVoC i r ≤ (P.withAggZHi zHi' hsum).memberVoC i r := by
  by_cases h1 : rTotal r ≤ P.sigma1
  · let P' := P.withAggZHi zHi' hsum
    rw [memberVoC_def, memberVoC_def, P.withAggZHi_benchOptSurplus zHi' hsum]
    refine sub_le_sub_right ?_ _
    have hmax' : P'.memberSurplus P'.oesAwarePolicy r i (P.optMemberCons i r) ≤
        P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) := by
      refine P'.isMaxOn_optMemberCons i r ?_
      rw [P.withAggZHi_memberBox zHi' hsum]
      exact P.optMemberCons_mem_memberBox i r
    refine le_trans ?_ hmax'
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withAggZHi_memberUtility zHi' hsum]
    have ha : P.aBar i ≤ P'.aBar i := by
      rw [P.aBar_def, P'.aBar_def, P.withAggZHi_aggZHi zHi' hsum]
      have hpos : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hpos) _
    have hp_le : P'.optPrice (rTotal r) ≤ P.optPrice (rTotal r) :=
      P.optPrice_withAggZHi_le hsum hle (rTotal r)
    have hp1 : P.optPrice (rTotal r) = P.chiPlus (rTotal r) := P.optPrice_of_le_sigma1 h1
    rw [P.nonVolReward_of_le_sigma1 i h1, ← hp1]
    by_cases h1' : rTotal r ≤ P'.sigma1
    · rw [P'.nonVolReward_of_le_sigma1 i h1', ← P'.optPrice_of_le_sigma1 h1',
        P.withAggZHi_buyRate zHi' hsum]
      have hbuy : P.buyRate ≤ P'.optPrice (rTotal r) := by
        rw [P'.optPrice_of_le_sigma1 h1', ← P.withAggZHi_buyRate zHi' hsum]
        exact P'.buyRate_le_chiPlus _
      have hza := hz h1
      nlinarith
    · have h1gt' : P'.sigma1 < rTotal r := lt_of_not_ge h1'
      have hrew' : P'.nonVolReward i (rTotal r) = 0 := by
        by_cases h4' : P'.sigma4 ≤ rTotal r
        · have h123 : P.sigma1 ≤ P.sigma3 := P.sigma1_le_sigma2.trans P.sigma2_le_sigma3
          have h4 : P.sigma4 ≤ rTotal r := by rwa [← P.withAggZHi_sigma4 zHi' hsum]
          have e1 : rTotal r = P.sigma1 :=
            le_antisymm h1 (h123.trans (P.sigma3_le_sigma4.trans h4))
          have hle_e4 : rTotal r ≤ P'.sigma4 := by
            rw [P.withAggZHi_sigma4 zHi' hsum, e1]
            exact h123.trans P.sigma3_le_sigma4
          have e4 : rTotal r = P'.sigma4 := le_antisymm hle_e4 h4'
          rw [P'.nonVolReward_of_ge_sigma4 i h4', e4, P'.chiMinus_sigma4, sub_self, zero_mul]
        · exact P'.nonVolReward_of_mem_Ioo_14 i h1gt' (lt_of_not_ge h4')
      rw [hrew']
      have hbuy : P.buyRate ≤ P.optPrice (rTotal r) := by
        rw [hp1]; exact P.buyRate_le_chiPlus _
      have hza := hz h1
      have ha0 : 0 ≤ P.aBar i := P.aBar_nonneg i
      have hopt_le_buy : P'.optPrice (rTotal r) ≤ P.buyRate := by
        rw [← P.withAggZHi_buyRate zHi' hsum]
        exact P'.optPrice_le_buyRate_of_gt_sigma1' h1gt'
      nlinarith
  · exact (P.memberVoC_withAggZHi_eq_of_gt_sigma1 hsum hle (lt_of_not_ge h1)).symm.le

/-- Individual member monotonicity in the aggregate export operating envelope `z̲_𝒩`: whenever
`1ᵀ d_i*(r) - r_i ≤ a̲_i` on the export-binding regime `σ_4 ≤ r_𝒩`, relaxing `z̲_𝒩` (`z̲_𝒩' ≤ z̲_𝒩`)
weakly increases `memberVoC i r`. -/
theorem memberVoC_anti_aggZLo_of_le {i : ι} {r : ι → ℝ} {zLo' : ℝ}
    (hsum : zLo' ≤ ∑ j, P.zLo j) (hle : zLo' ≤ P.aggZLo)
    (hz : P.sigma4 ≤ rTotal r → netCons (P.optMemberCons i r) (r i) ≤ P.aUnder i) :
    P.memberVoC i r ≤ (P.withAggZLo zLo' hsum).memberVoC i r := by
  by_cases h4 : P.sigma4 ≤ rTotal r
  · let P' := P.withAggZLo zLo' hsum
    rw [memberVoC_def, memberVoC_def, P.withAggZLo_benchOptSurplus zLo' hsum]
    refine sub_le_sub_right ?_ _
    have hmax' : P'.memberSurplus P'.oesAwarePolicy r i (P.optMemberCons i r) ≤
        P'.memberSurplus P'.oesAwarePolicy r i (P'.optMemberCons i r) := by
      refine P'.isMaxOn_optMemberCons i r ?_
      rw [P.withAggZLo_memberBox zLo' hsum]
      exact P.optMemberCons_mem_memberBox i r
    refine le_trans ?_ hmax'
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P.withAggZLo_memberUtility zLo' hsum]
    by_cases h1 : rTotal r ≤ P.sigma1
    · have h1' : rTotal r ≤ P'.sigma1 := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1
      rw [P.optPrice_of_le_sigma1 h1, P'.optPrice_of_le_sigma1 h1', P.withAggZLo_chiPlus zLo' hsum,
        P.nonVolReward_of_le_sigma1 i h1, P'.nonVolReward_of_le_sigma1 i h1',
        P.withAggZLo_chiPlus zLo' hsum, P.withAggZLo_buyRate zLo' hsum, P.withAggZLo_aBar zLo' hsum]
    · have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
      have h1gt' : P'.sigma1 < rTotal r := by rw [P.withAggZLo_sigma1 zLo' hsum]; exact h1gt
      have ha : P'.aUnder i ≤ P.aUnder i := by
        rw [P'.aUnder_def, P.aUnder_def, P.withAggZLo_aggZLo zLo' hsum]
        have hpos : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hpos) _
      have hp_le : P.optPrice (rTotal r) ≤ P'.optPrice (rTotal r) :=
        P.le_optPrice_withAggZLo hsum hle (rTotal r)
      have hrew := P.nonVolReward_eq_of_gt_sigma1_ge_sigma4 h1gt h4 (i := i)
      have hsell : P.optPrice (rTotal r) ≤ P.sellRate :=
        P.optPrice_le_sellRate_of_gt_sigma1_ge_sigma4 h1gt h4
      have hza := hz h4
      rw [hrew]
      by_cases h4' : P'.sigma4 ≤ rTotal r
      · have hrew' := P'.nonVolReward_eq_of_gt_sigma1_ge_sigma4 h1gt' h4' (i := i)
        have hsell' : P'.optPrice (rTotal r) ≤ P.sellRate := by
          rw [← P.withAggZLo_sellRate zLo' hsum]
          exact P'.optPrice_le_sellRate_of_gt_sigma1_ge_sigma4 h1gt' h4'
        rw [hrew', P.withAggZLo_sellRate zLo' hsum]
        nlinarith
      · have h4lt' : rTotal r < P'.sigma4 := lt_of_not_ge h4'
        have hrew' : P'.nonVolReward i (rTotal r) = 0 :=
          P'.nonVolReward_of_mem_Ioo_14 i h1gt' h4lt'
        have h3' : P'.sigma3 < rTotal r ∨ rTotal r ≤ P'.sigma3 := lt_or_ge _ _
        have hsell_le : P.sellRate ≤ P'.optPrice (rTotal r) := by
          rcases h3' with h3gt' | h3le'
          · rw [P'.optPrice_of_mem_Ioo_34 h3gt' h4lt', P.withAggZLo_sellRate]
          · rw [← P.withAggZLo_sellRate zLo' hsum]
            exact P'.sellRate_le_optPrice_of_le_sigma3' h3le'
        have ha0 : P.aUnder i ≤ 0 := P.aUnder_nonpos i
        rw [hrew']
        nlinarith
  · exact (P.memberVoC_withAggZLo_eq_of_lt_sigma4 hsum hle (lt_of_not_ge h4)).symm.le

end OEMonotonicity

end EnergyCommunity

end Papers.arxiv_2402_17201
