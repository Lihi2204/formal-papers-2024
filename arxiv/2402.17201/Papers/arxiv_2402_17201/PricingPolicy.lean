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

public import Papers.arxiv_2402_17201.CommunityDemand

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# OEs-Aware Community Pricing Policy

Four-threshold volumetric price `π*`, two-threshold non-volumetric reward `A_i*`, monotone dual
prices `χ⁺`, `χ^z`, `χ⁻`, price ordering and monotonicity (Proposition 1), and revenue-adequacy
payment difference under volumetric-only pricing, formalizing Section III-A of
`arXiv:2402.17201v1` (`MktMech.tex`).

## Main declarations

- `EnergyCommunity.chiPlus`, `EnergyCommunity.chiZero`, `EnergyCommunity.chiMinus`: monotone
  dual volumetric prices for import OE, energy balance, and export OE regimes.
- `EnergyCommunity.optPrice`: four-threshold community volumetric pricing policy `π*(r_𝒩)`.
- `EnergyCommunity.aBar`, `EnergyCommunity.aUnder`, `EnergyCommunity.nonVolReward`:
  proportional-allocation OE weights and two-threshold non-volumetric reward `A_i*(r_𝒩)`.
- `EnergyCommunity.oesAwarePolicy`: two-part OEs-aware pricing mechanism `χ*`.
- `EnergyCommunity.priceOrder_by_regime`, `EnergyCommunity.paymentDifference_eq`:
  per-regime Proposition 1 price ordering/monotonicity and volumetric revenue-adequacy identity.

## Source correspondence

- `MktMech.tex` §III-A (`\label{subsec:OEawarePricing}`, `\eqref{eq:TwoPartPricing}`,
  `\eqref{eq:PricingMechanism}`, `\eqref{eq:MonotonicPrices1}`--`\eqref{eq:MonotonicPrices3}`,
  `\eqref{eq:fixedreward}`): `optPrice`, `chiPlus`, `chiZero`, `chiMinus`, `nonVolReward`,
  `oesAwarePolicy`.
- `MktMech.tex:65-69` and `appendixB_v2/PriceOrderLem.tex`:
  `priceOrder_by_regime`, `optPrice_antitone`.
- `MktMech.tex:83-91` (`\eqref{eq:PaymentDifference}`): `paymentDifference_eq`,
  `paymentDifference_nonneg`.
- `appendixB/IndRat.tex:6-9` (`\eqref{eq:ais}`): `aBar`, `aUnder`.

## Formalization Notes

- `MktMech.tex:65-69` (Proposition 1 `\label{corol:PriceOrder}`) states the chain
  `χ^+(r_𝒩) ≥ π^+ ≥ χ^z(r_𝒩) ≥ π^- ≥ χ^-(r_𝒩) ≥ 0` simultaneously at a single `r_𝒩`,
  whereas the defining equations `\eqref{eq:MonotonicPrices1}`--`\eqref{eq:MonotonicPrices3}`
  only place each dual price in its respective interval on its active domain (`r_𝒩 ≤ σ_1`,
  `r_𝒩 ∈ [σ_2, σ_3]`, `r_𝒩 ≥ σ_4`). Both the repaired per-regime statement
  (`priceOrder_by_regime`) and the global clamped extension ordering (`priceOrder_clamped`) are
  proved here; a counterexample for the simultaneous defining equations is in
  `ExamplesAndErrata.lean`.
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set
open scoped Topology

namespace EnergyCommunity

section DualPricesAndMechanism

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Dual price `χ⁺(r_𝒩)` solving `∑ i, 1ᵀ [f_i(1 μ)] = r_𝒩 + z̄_𝒩` on `r_𝒩 ≤ σ_1` (extended
monotonically as a global antitone function on `ℝ`). -/
noncomputable def chiPlus (rN : ℝ) : ℝ :=
  sInf ({μ ∈ Set.Icc P.buyRate P.maxMarg | P.aggDemand μ ≤ rN + P.aggZHi} ∪ {P.maxMarg})

theorem chiPlus_def (rN : ℝ) :
    P.chiPlus rN =
      sInf ({μ ∈ Set.Icc P.buyRate P.maxMarg | P.aggDemand μ ≤ rN + P.aggZHi} ∪ {P.maxMarg}) := by
  unfold chiPlus; rfl

theorem chiPlus_mem_Icc (rN : ℝ) : P.chiPlus rN ∈ Set.Icc P.buyRate P.maxMarg := by
  rw [chiPlus_def]
  have hne : ({μ ∈ Set.Icc P.buyRate P.maxMarg | P.aggDemand μ ≤ rN + P.aggZHi} ∪
      {P.maxMarg}).Nonempty := ⟨P.maxMarg, Or.inr rfl⟩
  have hlo : ∀ μ ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg | P.aggDemand μ ≤ rN + P.aggZHi} ∪
      {P.maxMarg}, P.buyRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  exact ⟨le_csInf hne hlo, csInf_le ⟨P.buyRate, hlo⟩ (Or.inr rfl)⟩

theorem buyRate_le_chiPlus (rN : ℝ) : P.buyRate ≤ P.chiPlus rN :=
  (P.chiPlus_mem_Icc rN).1

theorem chiPlus_nonneg (rN : ℝ) : 0 ≤ P.chiPlus rN :=
  P.buy_nonneg.trans (P.buyRate_le_chiPlus rN)

theorem chiPlus_antitone : Antitone P.chiPlus := by
  intro r₁ r₂ hr
  rw [chiPlus_def, chiPlus_def]
  refine csInf_le_csInf ⟨P.buyRate, fun μ hμ ↦ ?_⟩ ⟨P.maxMarg, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  · rcases hμ with ⟨hI, hle⟩ | hmem
    · exact Or.inl ⟨hI, by linarith⟩
    · exact Or.inr hmem

theorem measurable_chiPlus : Measurable P.chiPlus := P.chiPlus_antitone.measurable

theorem aggDemand_chiPlus_eq {rN : ℝ} (hr1 : rN ≤ P.sigma1) (hfeas : P.aggDLo ≤ rN + P.aggZHi) :
    P.aggDemand (P.chiPlus rN) = rN + P.aggZHi := by
  rw [chiPlus_def]
  have hlo : P.aggDemand P.maxMarg ≤ rN + P.aggZHi := by rwa [P.aggDemand_maxMarg]
  have hhi : rN + P.aggZHi ≤ P.aggDemand P.buyRate := by
    rw [← P.sigma2_def]; rw [P.sigma1_def] at hr1; linarith
  exact (sInf_antitone_solve P.continuous_aggDemand P.aggDemand_antitone
    P.buyRate_le_maxMarg hlo hhi).2

theorem chiPlus_sigma1 : P.chiPlus P.sigma1 = P.buyRate := by
  rw [chiPlus_def]
  have hmem : P.buyRate ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg |
      P.aggDemand μ ≤ P.sigma1 + P.aggZHi} ∪ {P.maxMarg} := by
    refine Or.inl ⟨⟨le_rfl, P.buyRate_le_maxMarg⟩, ?_⟩
    rw [sigma1_def, ← sigma2_def]
    linarith
  have hle : ∀ μ ∈ {μ ∈ Set.Icc P.buyRate P.maxMarg |
      P.aggDemand μ ≤ P.sigma1 + P.aggZHi} ∪ {P.maxMarg}, P.buyRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.buyRate_le_maxMarg
  exact le_antisymm (csInf_le ⟨P.buyRate, hle⟩ hmem) (le_csInf ⟨P.buyRate, hmem⟩ hle)

theorem buyRate_lt_chiPlus {rN : ℝ} (hr1 : rN < P.sigma1) (hfeas : P.aggDLo ≤ rN + P.aggZHi) :
    P.buyRate < P.chiPlus rN := by
  refine lt_of_le_of_ne (P.buyRate_le_chiPlus rN) ?_
  intro heq
  have hdem := P.aggDemand_chiPlus_eq hr1.le hfeas
  rw [← heq, ← P.sigma2_def] at hdem
  rw [P.sigma1_def] at hr1
  linarith

/-- Dual price `χ^z(r_𝒩)` solving `∑ i, 1ᵀ [f_i(1 μ)] = r_𝒩` on `r_𝒩 ∈ [σ_2, σ_3]`. -/
noncomputable def chiZero (rN : ℝ) : ℝ :=
  sInf ({μ ∈ Set.Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪ {P.buyRate})

theorem chiZero_def (rN : ℝ) :
    P.chiZero rN =
      sInf ({μ ∈ Set.Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪ {P.buyRate}) := by
  unfold chiZero; rfl

theorem chiZero_mem_Icc (rN : ℝ) : P.chiZero rN ∈ Set.Icc P.sellRate P.buyRate := by
  rw [chiZero_def]
  have hne : ({μ ∈ Set.Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪
      {P.buyRate}).Nonempty := ⟨P.buyRate, Or.inr rfl⟩
  have hlo : ∀ μ ∈ {μ ∈ Set.Icc P.sellRate P.buyRate | P.aggDemand μ ≤ rN} ∪
      {P.buyRate}, P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  exact ⟨le_csInf hne hlo, csInf_le ⟨P.sellRate, hlo⟩ (Or.inr rfl)⟩

theorem chiZero_nonneg (rN : ℝ) : 0 ≤ P.chiZero rN :=
  P.sell_nonneg.trans (P.chiZero_mem_Icc rN).1

theorem chiZero_antitone : Antitone P.chiZero := by
  intro r₁ r₂ hr
  rw [chiZero_def, chiZero_def]
  refine csInf_le_csInf ⟨P.sellRate, fun μ hμ ↦ ?_⟩ ⟨P.buyRate, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  · rcases hμ with ⟨hI, hle⟩ | hmem
    · exact Or.inl ⟨hI, hle.trans hr⟩
    · exact Or.inr hmem

theorem measurable_chiZero : Measurable P.chiZero := P.chiZero_antitone.measurable

theorem aggDemand_chiZero_eq {rN : ℝ} (hr : rN ∈ Set.Icc P.sigma2 P.sigma3) :
    P.aggDemand (P.chiZero rN) = rN := by
  rw [chiZero_def]
  have hlo : P.aggDemand P.buyRate ≤ rN := by rw [← P.sigma2_def]; exact hr.1
  have hhi : rN ≤ P.aggDemand P.sellRate := by rw [← P.sigma3_def]; exact hr.2
  exact (sInf_antitone_solve P.continuous_aggDemand P.aggDemand_antitone
    P.sell_le_buy hlo hhi).2

theorem chiZero_sigma3 : P.chiZero P.sigma3 = P.sellRate := by
  rw [chiZero_def]
  have hmem : P.sellRate ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      P.aggDemand μ ≤ P.sigma3} ∪ {P.buyRate} := by
    refine Or.inl ⟨⟨le_rfl, P.sell_le_buy⟩, ?_⟩
    rw [sigma3_def]
  have hle : ∀ μ ∈ {μ ∈ Set.Icc P.sellRate P.buyRate |
      P.aggDemand μ ≤ P.sigma3} ∪ {P.buyRate}, P.sellRate ≤ μ := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.1
    · exact P.sell_le_buy
  exact le_antisymm (csInf_le ⟨P.sellRate, hle⟩ hmem) (le_csInf ⟨P.sellRate, hmem⟩ hle)

/-- Dual price `χ⁻(r_𝒩)` solving `∑ i, 1ᵀ [f_i(1 μ)] = r_𝒩 + z̲_𝒩` on `r_𝒩 ≥ σ_4`. -/
noncomputable def chiMinus (rN : ℝ) : ℝ :=
  sSup ({μ ∈ Set.Icc 0 P.sellRate | rN + P.aggZLo ≤ P.aggDemand μ} ∪ {0})

theorem chiMinus_def (rN : ℝ) :
    P.chiMinus rN =
      sSup ({μ ∈ Set.Icc 0 P.sellRate | rN + P.aggZLo ≤ P.aggDemand μ} ∪ {0}) := by
  unfold chiMinus; rfl

theorem chiMinus_mem_Icc (rN : ℝ) : P.chiMinus rN ∈ Set.Icc 0 P.sellRate := by
  rw [chiMinus_def]
  have hne : ({μ ∈ Set.Icc 0 P.sellRate | rN + P.aggZLo ≤ P.aggDemand μ} ∪
      {0}).Nonempty := ⟨0, Or.inr rfl⟩
  have hhi : ∀ μ ∈ {μ ∈ Set.Icc 0 P.sellRate | rN + P.aggZLo ≤ P.aggDemand μ} ∪
      {0}, μ ≤ P.sellRate := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  exact ⟨le_csSup ⟨P.sellRate, hhi⟩ (Or.inr rfl), csSup_le hne hhi⟩

theorem chiMinus_le_sellRate (rN : ℝ) : P.chiMinus rN ≤ P.sellRate :=
  (P.chiMinus_mem_Icc rN).2

theorem chiMinus_nonneg (rN : ℝ) : 0 ≤ P.chiMinus rN :=
  (P.chiMinus_mem_Icc rN).1

theorem chiMinus_antitone : Antitone P.chiMinus := by
  intro r₁ r₂ hr
  rw [chiMinus_def, chiMinus_def]
  refine csSup_le_csSup ⟨P.sellRate, fun μ hμ ↦ ?_⟩ ⟨0, Or.inr rfl⟩ fun μ hμ ↦ ?_
  · rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  · rcases hμ with ⟨hI, hge⟩ | hmem
    · exact Or.inl ⟨hI, by linarith⟩
    · exact Or.inr hmem

theorem measurable_chiMinus : Measurable P.chiMinus := P.chiMinus_antitone.measurable

theorem aggDemand_chiMinus_eq {rN : ℝ} (hr4 : P.sigma4 ≤ rN) (hfeas : rN + P.aggZLo ≤ P.aggDHi) :
    P.aggDemand (P.chiMinus rN) = rN + P.aggZLo := by
  rw [chiMinus_def]
  have hlo : P.aggDemand P.sellRate ≤ rN + P.aggZLo := by
    rw [← P.sigma3_def]; rw [P.sigma4_def] at hr4; linarith
  have hhi : rN + P.aggZLo ≤ P.aggDemand 0 := by
    rwa [P.aggDemand_eq_aggDHi_of_nonpos le_rfl]
  exact (sSup_antitone_solve P.continuous_aggDemand P.aggDemand_antitone
    P.sell_nonneg hlo hhi).2

theorem chiMinus_sigma4 : P.chiMinus P.sigma4 = P.sellRate := by
  rw [chiMinus_def]
  have hmem : P.sellRate ∈ {μ ∈ Set.Icc 0 P.sellRate |
      P.sigma4 + P.aggZLo ≤ P.aggDemand μ} ∪ {0} := by
    refine Or.inl ⟨⟨P.sell_nonneg, le_rfl⟩, ?_⟩
    rw [sigma4_def, ← sigma3_def]
    linarith
  have hhi : ∀ μ ∈ {μ ∈ Set.Icc 0 P.sellRate |
      P.sigma4 + P.aggZLo ≤ P.aggDemand μ} ∪ {0}, μ ≤ P.sellRate := by
    intro μ hμ
    rcases hμ with ⟨hI, _⟩ | rfl
    · exact hI.2
    · exact P.sell_nonneg
  exact le_antisymm (csSup_le ⟨P.sellRate, hmem⟩ hhi) (le_csSup ⟨P.sellRate, hhi⟩ hmem)

theorem chiMinus_lt_sellRate {rN : ℝ} (hr4 : P.sigma4 < rN) (hfeas : rN + P.aggZLo ≤ P.aggDHi) :
    P.chiMinus rN < P.sellRate := by
  refine lt_of_le_of_ne (P.chiMinus_le_sellRate rN) ?_
  intro heq
  have hdem := P.aggDemand_chiMinus_eq hr4.le hfeas
  rw [heq, ← P.sigma3_def] at hdem
  rw [P.sigma4_def] at hr4
  linarith

/-- Four-threshold community volumetric price `π*(r_𝒩)` across the five aggregate renewable
generation regimes. -/
noncomputable def optPrice (rN : ℝ) : ℝ :=
  if rN ≤ P.sigma1 then P.chiPlus rN
  else if rN < P.sigma2 then P.buyRate
  else if rN ≤ P.sigma3 then P.chiZero rN
  else if rN < P.sigma4 then P.sellRate
  else P.chiMinus rN

theorem optPrice_def (rN : ℝ) :
    P.optPrice rN =
      if rN ≤ P.sigma1 then P.chiPlus rN
      else if rN < P.sigma2 then P.buyRate
      else if rN ≤ P.sigma3 then P.chiZero rN
      else if rN < P.sigma4 then P.sellRate
      else P.chiMinus rN := by
  unfold optPrice; rfl

theorem optPrice_of_le_sigma1 {rN : ℝ} (hr : rN ≤ P.sigma1) :
    P.optPrice rN = P.chiPlus rN := by
  rw [optPrice_def, ite_eq_left_iff.mpr fun hn ↦ absurd hr hn]

theorem optPrice_of_mem_Ioo_12 {rN : ℝ} (h1 : P.sigma1 < rN) (h2 : rN < P.sigma2) :
    P.optPrice rN = P.buyRate := by
  rw [optPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]

theorem optPrice_of_mem_Icc_23 {rN : ℝ} (h1 : P.sigma1 < rN) (h2 : P.sigma2 ≤ rN)
    (h3 : rN ≤ P.sigma3) :
    P.optPrice rN = P.chiZero rN := by
  rw [optPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn]

theorem optPrice_of_mem_Icc_23_of_pos {rN : ℝ} (hz : 0 < P.aggZHi)
    (h2 : P.sigma2 ≤ rN) (h3 : rN ≤ P.sigma3) :
    P.optPrice rN = P.chiZero rN :=
  P.optPrice_of_mem_Icc_23 (by rw [sigma1_def]; linarith) h2 h3

theorem optPrice_of_mem_Ioo_34 {rN : ℝ} (h3 : P.sigma3 < rN) (h4 : rN < P.sigma4) :
    P.optPrice rN = P.sellRate := by
  have h1 : P.sigma1 < rN := (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt h3
  have h2 : P.sigma2 ≤ rN := P.sigma2_le_sigma3.trans h3.le
  rw [optPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3),
    ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]

theorem optPrice_of_ge_sigma4_of_gt {rN : ℝ} (h3 : P.sigma3 < rN) (h4 : P.sigma4 ≤ rN) :
    P.optPrice rN = P.chiMinus rN := by
  have h1 : P.sigma1 < rN := (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt h3
  have h2 : P.sigma2 ≤ rN := P.sigma2_le_sigma3.trans h3.le
  rw [optPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h4)]

theorem optPrice_of_ge_sigma4_of_neg {rN : ℝ} (hz : P.aggZLo < 0) (h4 : P.sigma4 ≤ rN) :
    P.optPrice rN = P.chiMinus rN :=
  P.optPrice_of_ge_sigma4_of_gt (by rw [sigma4_def] at h4; linarith) h4

theorem optPrice_eq_sellRate_of_sigma3_eq_sigma4 {rN : ℝ} (h1 : P.sigma1 < rN)
    (h3 : rN = P.sigma3) :
    P.optPrice rN = P.sellRate := by
  rw [P.optPrice_of_mem_Icc_23 h1 (h3 ▸ P.sigma2_le_sigma3) h3.le, h3, P.chiZero_sigma3]

/-- Nonnegativity of `optPrice` on all of `ℝ`. -/
theorem optPrice_nonneg (rN : ℝ) : 0 ≤ P.optPrice rN := by
  rw [optPrice_def]
  split_ifs
  · exact P.chiPlus_nonneg rN
  · exact P.buy_nonneg
  · exact P.chiZero_nonneg rN
  · exact P.sell_nonneg
  · exact P.chiMinus_nonneg rN

private lemma optPrice_le_buyRate_of_gt_sigma1 {rN : ℝ} (h1 : P.sigma1 < rN) :
    P.optPrice rN ≤ P.buyRate := by
  rw [optPrice_def]
  split_ifs
  · linarith
  · exact le_rfl
  · exact (P.chiZero_mem_Icc rN).2
  · exact P.sell_le_buy
  · exact (P.chiMinus_le_sellRate rN).trans P.sell_le_buy

private lemma sellRate_le_optPrice_of_le_sigma3 {rN : ℝ} (h3 : rN ≤ P.sigma3) :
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

private lemma optPrice_le_sellRate_of_gt_sigma3 {rN : ℝ} (h3 : P.sigma3 < rN) :
    P.optPrice rN ≤ P.sellRate := by
  have h1 : P.sigma1 < rN := (P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans_lt h3
  have h2 : P.sigma2 ≤ rN := P.sigma2_le_sigma3.trans h3.le
  rw [optPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3)]
  split_ifs
  · exact le_rfl
  · exact P.chiMinus_le_sellRate rN

/-- Global antitonicity of `r_𝒩 ↦ π*(r_𝒩)` on `ℝ`. -/
theorem optPrice_antitone : Antitone P.optPrice := by
  intro a b hab
  by_cases ha1 : a ≤ P.sigma1
  · by_cases hb1 : b ≤ P.sigma1
    · rw [P.optPrice_of_le_sigma1 ha1, P.optPrice_of_le_sigma1 hb1]
      exact P.chiPlus_antitone hab
    · rw [P.optPrice_of_le_sigma1 ha1]
      exact (P.optPrice_le_buyRate_of_gt_sigma1 (lt_of_not_ge hb1)).trans
        (P.buyRate_le_chiPlus a)
  · have ha1gt : P.sigma1 < a := lt_of_not_ge ha1
    have hb1gt : P.sigma1 < b := ha1gt.trans_le hab
    by_cases ha2 : a < P.sigma2
    · rw [P.optPrice_of_mem_Ioo_12 ha1gt ha2]
      exact P.optPrice_le_buyRate_of_gt_sigma1 hb1gt
    · have ha2ge : P.sigma2 ≤ a := not_lt.mp ha2
      have hb2ge : P.sigma2 ≤ b := ha2ge.trans hab
      by_cases ha3 : a ≤ P.sigma3
      · by_cases hb3 : b ≤ P.sigma3
        · rw [P.optPrice_of_mem_Icc_23 ha1gt ha2ge ha3,
            P.optPrice_of_mem_Icc_23 hb1gt hb2ge hb3]
          exact P.chiZero_antitone hab
        · exact (P.optPrice_le_sellRate_of_gt_sigma3 (lt_of_not_ge hb3)).trans
            (P.sellRate_le_optPrice_of_le_sigma3 ha3)
      · have ha3gt : P.sigma3 < a := lt_of_not_ge ha3
        have hb3gt : P.sigma3 < b := ha3gt.trans_le hab
        by_cases ha4 : a < P.sigma4
        · rw [P.optPrice_of_mem_Ioo_34 ha3gt ha4]
          exact P.optPrice_le_sellRate_of_gt_sigma3 hb3gt
        · have ha4ge : P.sigma4 ≤ a := not_lt.mp ha4
          have hb4ge : P.sigma4 ≤ b := ha4ge.trans hab
          rw [P.optPrice_of_ge_sigma4_of_gt ha3gt ha4ge,
            P.optPrice_of_ge_sigma4_of_gt hb3gt hb4ge]
          exact P.chiMinus_antitone hab

/-- Borel measurability of `r_𝒩 ↦ π*(r_𝒩)`. -/
theorem measurable_optPrice : Measurable P.optPrice :=
  P.optPrice_antitone.measurable

/-- Aggregate demand under `π*(r_𝒩)` in each of the five regimes, including overlapping
boundaries. -/
theorem aggDemand_optPrice_of_le_sigma1 {rN : ℝ} (h1 : rN ≤ P.sigma1)
    (hfeas : P.aggDLo ≤ rN + P.aggZHi) :
    P.aggDemand (P.optPrice rN) = rN + P.aggZHi := by
  rw [P.optPrice_of_le_sigma1 h1]
  exact P.aggDemand_chiPlus_eq h1 hfeas

theorem aggDemand_optPrice_of_mem_Ioo_12 {rN : ℝ} (h1 : P.sigma1 < rN) (h2 : rN < P.sigma2) :
    P.aggDemand (P.optPrice rN) = P.sigma2 := by
  rw [P.optPrice_of_mem_Ioo_12 h1 h2, P.sigma2_def]

theorem aggDemand_optPrice_of_mem_Icc_23 {rN : ℝ} (h2 : P.sigma2 ≤ rN) (h3 : rN ≤ P.sigma3) :
    P.aggDemand (P.optPrice rN) = rN := by
  by_cases h1 : P.sigma1 < rN
  · rw [P.optPrice_of_mem_Icc_23 h1 h2 h3]
    exact P.aggDemand_chiZero_eq ⟨h2, h3⟩
  · have hr1 : rN ≤ P.sigma1 := not_lt.mp h1
    have er1 : rN = P.sigma1 := le_antisymm hr1 (P.sigma1_le_sigma2.trans h2)
    have er2 : rN = P.sigma2 := le_antisymm (hr1.trans P.sigma1_le_sigma2) h2
    rw [P.optPrice_of_le_sigma1 hr1]
    nth_rw 1 [er1]
    rw [P.chiPlus_sigma1, ← P.sigma2_def, ← er2]

theorem aggDemand_optPrice_of_mem_Ioo_34 {rN : ℝ} (h3 : P.sigma3 < rN) (h4 : rN < P.sigma4) :
    P.aggDemand (P.optPrice rN) = P.sigma3 := by
  rw [P.optPrice_of_mem_Ioo_34 h3 h4, P.sigma3_def]

theorem aggDemand_optPrice_of_ge_sigma4 {rN : ℝ} (h4 : P.sigma4 ≤ rN)
    (hfeas : rN + P.aggZLo ≤ P.aggDHi) :
    P.aggDemand (P.optPrice rN) = rN + P.aggZLo := by
  by_cases h3 : P.sigma3 < rN
  · rw [P.optPrice_of_ge_sigma4_of_gt h3 h4]
    exact P.aggDemand_chiMinus_eq h4 hfeas
  · have hr3 : rN ≤ P.sigma3 := not_lt.mp h3
    have er3 : rN = P.sigma3 := le_antisymm hr3 (P.sigma3_le_sigma4.trans h4)
    have er4 : rN = P.sigma4 := le_antisymm (hr3.trans P.sigma3_le_sigma4) h4
    have hzlo0 : P.aggZLo = 0 := by rw [P.sigma4_def] at er4; linarith
    by_cases h1 : P.sigma1 < rN
    · rw [P.optPrice_of_mem_Icc_23 h1 (P.sigma2_le_sigma3.trans er3.ge) hr3]
      nth_rw 1 [er3]
      rw [P.chiZero_sigma3, ← P.sigma3_def, ← er3, hzlo0, add_zero]
    · have hr1 : rN ≤ P.sigma1 := not_lt.mp h1
      have er1 : rN = P.sigma1 :=
        le_antisymm hr1 ((P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans er3.ge)
      have er2 : rN = P.sigma2 :=
        le_antisymm (hr1.trans P.sigma1_le_sigma2) (P.sigma2_le_sigma3.trans er3.ge)
      rw [P.optPrice_of_le_sigma1 hr1]
      nth_rw 1 [er1]
      rw [P.chiPlus_sigma1, ← P.sigma2_def, ← er2, hzlo0, add_zero]

/-- Aggregate net consumption `z_𝒩*(r_𝒩) = aggDemand (optPrice r_𝒩) - r_𝒩` stays in
`[z̲_𝒩, z̄_𝒩]` for every feasible `r_𝒩`. -/
theorem aggDemand_optPrice_sub_mem_Icc {rN : ℝ} (hlo : P.aggDLo ≤ rN + P.aggZHi)
    (hhi : rN + P.aggZLo ≤ P.aggDHi) :
    P.aggDemand (P.optPrice rN) - rN ∈ Set.Icc P.aggZLo P.aggZHi := by
  by_cases h1 : rN ≤ P.sigma1
  · rw [P.aggDemand_optPrice_of_le_sigma1 h1 hlo]
    exact ⟨by linarith [P.aggZLo_nonpos, P.aggZHi_nonneg], by linarith⟩
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    by_cases h2 : rN < P.sigma2
    · rw [P.aggDemand_optPrice_of_mem_Ioo_12 h1gt h2]
      rw [P.sigma1_def] at h1gt
      exact ⟨by linarith [P.aggZLo_nonpos], by linarith⟩
    · have h2ge : P.sigma2 ≤ rN := not_lt.mp h2
      by_cases h3 : rN ≤ P.sigma3
      · rw [P.aggDemand_optPrice_of_mem_Icc_23 h2ge h3, sub_self]
        exact ⟨P.aggZLo_nonpos, P.aggZHi_nonneg⟩
      · have h3gt : P.sigma3 < rN := lt_of_not_ge h3
        by_cases h4 : rN < P.sigma4
        · rw [P.aggDemand_optPrice_of_mem_Ioo_34 h3gt h4]
          rw [P.sigma4_def] at h4
          exact ⟨by linarith, by linarith [P.aggZHi_nonneg]⟩
        · rw [P.aggDemand_optPrice_of_ge_sigma4 (not_lt.mp h4) hhi]
          exact ⟨by linarith, by linarith [P.aggZLo_nonpos, P.aggZHi_nonneg]⟩

/-- Per-regime dynamic price ordering and global antitonicity: on each active renewable regime,
the corresponding shadow price lies in its tariff interval relative to `π⁺`, `π⁻`, and `0`, and
`χ⁺`, `χ^z`, and `χ⁻` are antitone on `ℝ`. -/
theorem priceOrder_by_regime (rN : ℝ) :
    (rN ≤ P.sigma1 → P.buyRate ≤ P.chiPlus rN) ∧
    (rN ∈ Set.Icc P.sigma2 P.sigma3 →
      P.sellRate ≤ P.chiZero rN ∧ P.chiZero rN ≤ P.buyRate) ∧
    (P.sigma4 ≤ rN → 0 ≤ P.chiMinus rN ∧ P.chiMinus rN ≤ P.sellRate) ∧
    Antitone P.chiPlus ∧ Antitone P.chiZero ∧ Antitone P.chiMinus :=
  ⟨fun _ ↦ P.buyRate_le_chiPlus rN,
   fun _ ↦ P.chiZero_mem_Icc rN,
   fun _ ↦ P.chiMinus_mem_Icc rN,
   P.chiPlus_antitone, P.chiZero_antitone, P.chiMinus_antitone⟩

/-- Clamped global ordering `χ⁺(r₁) ≥ π⁺ ≥ χ^z(r₂) ≥ π⁻ ≥ χ⁻(r₃) ≥ 0` valid for arbitrary
real `r₁, r₂, r₃`. -/
theorem priceOrder_clamped (r1 r2 r3 : ℝ) :
    P.chiPlus r1 ≥ P.buyRate ∧ P.buyRate ≥ P.chiZero r2 ∧
      P.chiZero r2 ≥ P.sellRate ∧ P.sellRate ≥ P.chiMinus r3 ∧ P.chiMinus r3 ≥ 0 :=
  ⟨P.buyRate_le_chiPlus r1, (P.chiZero_mem_Icc r2).2,
   (P.chiZero_mem_Icc r2).1, P.chiMinus_le_sellRate r3, P.chiMinus_nonneg r3⟩

/-- Proportional import-OE allocation weight `ā_i = z̄_i + (z̄_𝒩 - ∑ j, z̄_j) / N`. -/
noncomputable def aBar (i : ι) : ℝ :=
  P.zHi i + (P.aggZHi - ∑ j, P.zHi j) / (Fintype.card ι : ℝ)

theorem aBar_def (i : ι) :
    P.aBar i = P.zHi i + (P.aggZHi - ∑ j, P.zHi j) / (Fintype.card ι : ℝ) := by
  unfold aBar; rfl

/-- Proportional export-OE allocation weight `a̲_i = z̲_i + (z̲_𝒩 - ∑ j, z̲_j) / N`. -/
noncomputable def aUnder (i : ι) : ℝ :=
  P.zLo i + (P.aggZLo - ∑ j, P.zLo j) / (Fintype.card ι : ℝ)

theorem aUnder_def (i : ι) :
    P.aUnder i = P.zLo i + (P.aggZLo - ∑ j, P.zLo j) / (Fintype.card ι : ℝ) := by
  unfold aUnder; rfl

theorem zHi_le_aBar (i : ι) : P.zHi i ≤ P.aBar i := by
  rw [aBar_def]
  have h1 : 0 ≤ P.aggZHi - ∑ j, P.zHi j := sub_nonneg.mpr P.sum_zHi_le
  have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  linarith [div_nonneg h1 h2]

theorem aBar_nonneg (i : ι) : 0 ≤ P.aBar i :=
  (P.zHi_nonneg i).trans (P.zHi_le_aBar i)

theorem aUnder_le_zLo (i : ι) : P.aUnder i ≤ P.zLo i := by
  rw [aUnder_def]
  have h1 : P.aggZLo - ∑ j, P.zLo j ≤ 0 := sub_nonpos.mpr P.aggZLo_le_sum
  have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  linarith [div_nonpos_of_nonpos_of_nonneg h1 h2]

theorem aUnder_nonpos (i : ι) : P.aUnder i ≤ 0 :=
  (P.aUnder_le_zLo i).trans (P.zLo_nonpos i)

theorem sum_aBar [Nonempty ι] : ∑ i, P.aBar i = P.aggZHi := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [aBar_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]
  ring

theorem sum_aUnder [Nonempty ι] : ∑ i, P.aUnder i = P.aggZLo := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [aUnder_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN]
  ring

/-- Two-threshold non-volumetric reward `A_i*(r_𝒩)` distributing OE congestion rent across
members. -/
noncomputable def nonVolReward (i : ι) (rN : ℝ) : ℝ :=
  if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * P.aBar i
  else if P.sigma4 ≤ rN then (P.chiMinus rN - P.sellRate) * P.aUnder i
  else 0

theorem nonVolReward_def (i : ι) (rN : ℝ) :
    P.nonVolReward i rN =
      if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * P.aBar i
      else if P.sigma4 ≤ rN then (P.chiMinus rN - P.sellRate) * P.aUnder i
      else 0 := by
  unfold nonVolReward; rfl

theorem nonVolReward_of_le_sigma1 (i : ι) {rN : ℝ} (h1 : rN ≤ P.sigma1) :
    P.nonVolReward i rN = (P.chiPlus rN - P.buyRate) * P.aBar i := by
  rw [nonVolReward_def, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]

theorem nonVolReward_of_mem_Ioo_14 (i : ι) {rN : ℝ} (h1 : P.sigma1 < rN) (h4 : rN < P.sigma4) :
    P.nonVolReward i rN = 0 := by
  rw [nonVolReward_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h4)]

theorem nonVolReward_of_ge_sigma4 (i : ι) {rN : ℝ} (h4 : P.sigma4 ≤ rN) :
    P.nonVolReward i rN = (P.chiMinus rN - P.sellRate) * P.aUnder i := by
  by_cases h1 : rN ≤ P.sigma1
  · have h123 : P.sigma1 ≤ P.sigma3 := P.sigma1_le_sigma2.trans P.sigma2_le_sigma3
    have e1 : rN = P.sigma1 := le_antisymm h1 ((h123.trans P.sigma3_le_sigma4).trans h4)
    have e4 : rN = P.sigma4 := le_antisymm (h1.trans (h123.trans P.sigma3_le_sigma4)) h4
    rw [P.nonVolReward_of_le_sigma1 i h1]
    nth_rw 1 [e1]
    rw [P.chiPlus_sigma1, sub_self, zero_mul]
    nth_rw 1 [e4]
    rw [P.chiMinus_sigma4, sub_self, zero_mul]
  · rw [nonVolReward_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
      ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]

theorem nonVolReward_nonneg (i : ι) (rN : ℝ) : 0 ≤ P.nonVolReward i rN := by
  rw [nonVolReward_def]
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr (P.buyRate_le_chiPlus rN)) (P.aBar_nonneg i)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (P.chiMinus_le_sellRate rN))
      (P.aUnder_nonpos i)
  · exact le_rfl

theorem sum_nonVolReward [Nonempty ι] (rN : ℝ) :
    ∑ i, P.nonVolReward i rN =
      if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * P.aggZHi
      else if P.sigma4 ≤ rN then (P.chiMinus rN - P.sellRate) * P.aggZLo
      else 0 := by
  by_cases h1 : rN ≤ P.sigma1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    calc
      ∑ i, P.nonVolReward i rN = ∑ i, (P.chiPlus rN - P.buyRate) * P.aBar i :=
        Finset.sum_congr rfl fun i _ ↦ P.nonVolReward_of_le_sigma1 i h1
      _ = (P.chiPlus rN - P.buyRate) * ∑ i, P.aBar i := by rw [← Finset.mul_sum]
      _ = (P.chiPlus rN - P.buyRate) * P.aggZHi := by rw [P.sum_aBar]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    by_cases h4 : P.sigma4 ≤ rN
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn]
      calc
        ∑ i, P.nonVolReward i rN = ∑ i, (P.chiMinus rN - P.sellRate) * P.aUnder i :=
          Finset.sum_congr rfl fun i _ ↦ P.nonVolReward_of_ge_sigma4 i h4
        _ = (P.chiMinus rN - P.sellRate) * ∑ i, P.aUnder i := by rw [← Finset.mul_sum]
        _ = (P.chiMinus rN - P.sellRate) * P.aggZLo := by rw [P.sum_aUnder]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4]
      exact Finset.sum_eq_zero fun i _ ↦ P.nonVolReward_of_mem_Ioo_14 i (lt_of_not_ge h1)
        (lt_of_not_ge h4)

theorem measurable_nonVolReward (i : ι) : Measurable (P.nonVolReward i) := by
  have heq : P.nonVolReward i = fun rN ↦
      if rN ≤ P.sigma1 then (P.chiPlus rN - P.buyRate) * P.aBar i
      else if P.sigma4 ≤ rN then (P.chiMinus rN - P.sellRate) * P.aUnder i
      else 0 := funext fun rN ↦ P.nonVolReward_def i rN
  rw [heq]
  refine Measurable.ite (measurableSet_Iic)
    ((P.measurable_chiPlus.sub_const _).mul_const _) ?_
  exact Measurable.ite (measurableSet_Ici)
    ((P.measurable_chiMinus.sub_const _).mul_const _) measurable_const

/-- The OEs-aware two-part pricing policy `χ*` charging uniform rate `π*(r_𝒩)` and crediting
non-volumetric reward `A_i*(r_𝒩)`. -/
noncomputable def oesAwarePolicy : PricingPolicy ι where
  volumetric := fun r _ z ↦ P.optPrice (rTotal r) * z
  nonVolumetric := fun r i ↦ -P.nonVolReward i (rTotal r)

@[simp, grind =]
theorem oesAwarePolicy_volumetric (r : ι → ℝ) (i : ι) (z : ℝ) :
    P.oesAwarePolicy.volumetric r i z = P.optPrice (rTotal r) * z := by
  unfold oesAwarePolicy; rfl

@[simp, grind =]
theorem oesAwarePolicy_nonVolumetric (r : ι → ℝ) (i : ι) :
    P.oesAwarePolicy.nonVolumetric r i = -P.nonVolReward i (rTotal r) := by
  unfold oesAwarePolicy; rfl

@[simp, grind =]
theorem oesAwarePolicy_payment (r : ι → ℝ) (i : ι) (z : ℝ) :
    P.oesAwarePolicy.payment r i z =
      P.optPrice (rTotal r) * z - P.nonVolReward i (rTotal r) := by
  rw [PricingPolicy.payment_def, oesAwarePolicy_volumetric, oesAwarePolicy_nonVolumetric]
  ring

/-- Volumetric payment difference: at the price-responsive demand `d_i(π*(r_𝒩))`, the aggregate
volumetric charge collected from members minus the DSO NEM X settlement equals
`(χ⁺ - π⁺) z̄_𝒩` for `r_𝒩 ≤ σ_1`, `(χ⁻ - π⁻) z̲_𝒩` for `r_𝒩 ≥ σ_4`, and `0` otherwise. -/
theorem paymentDifference_eq {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    let d := fun i ↦ P.memberDemand i (P.optPrice (rTotal r))
    let zN := aggNetCons d r
    (∑ i, P.oesAwarePolicy.volumetric r i (netCons (d i) (r i))) - P.nemPayment zN =
      if rTotal r ≤ P.sigma1 then (P.chiPlus (rTotal r) - P.buyRate) * P.aggZHi
      else if P.sigma4 ≤ rTotal r then (P.chiMinus (rTotal r) - P.sellRate) * P.aggZLo
      else 0 := by
  intro d zN
  have hlo : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hhi : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  have hzN : zN = P.aggDemand (P.optPrice (rTotal r)) - rTotal r := by
    dsimp only [zN, d]
    rw [aggNetCons_eq_sub, aggCons_def, P.aggDemand_def]
  have hvol : ∑ i, P.oesAwarePolicy.volumetric r i (netCons (d i) (r i)) =
      P.optPrice (rTotal r) * zN := by
    simp only [oesAwarePolicy_volumetric, ← Finset.mul_sum, aggNetCons_def, zN]
  rw [hvol, hzN]
  by_cases h1 : rTotal r ≤ P.sigma1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, P.optPrice_of_le_sigma1 h1,
      P.aggDemand_chiPlus_eq h1 hlo]
    have heqz : rTotal r + P.aggZHi - rTotal r = P.aggZHi := by ring
    rw [heqz, P.nemPayment_of_nonneg P.aggZHi_nonneg]
    ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have h1gt : P.sigma1 < rTotal r := lt_of_not_ge h1
    by_cases h2 : rTotal r < P.sigma2
    · have h4 : ¬ P.sigma4 ≤ rTotal r :=
        not_le.mpr (h2.trans_le (P.sigma2_le_sigma3.trans P.sigma3_le_sigma4))
      rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4, P.optPrice_of_mem_Ioo_12 h1gt h2,
        ← P.sigma2_def]
      have hz_nonneg : 0 ≤ P.sigma2 - rTotal r := sub_nonneg.mpr h2.le
      rw [P.nemPayment_of_nonneg hz_nonneg, sub_self]
    · have h2ge : P.sigma2 ≤ rTotal r := not_lt.mp h2
      by_cases h3 : rTotal r ≤ P.sigma3
      · rw [P.aggDemand_optPrice_of_mem_Icc_23 h2ge h3, sub_self, mul_zero, P.nemPayment_zero,
          sub_zero]
        by_cases h4 : P.sigma4 ≤ rTotal r
        · have er4 : rTotal r = P.sigma4 :=
            le_antisymm (h3.trans P.sigma3_le_sigma4) h4
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4 hn, er4, P.chiMinus_sigma4, sub_self,
            zero_mul]
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h4]
      · have h3gt : P.sigma3 < rTotal r := lt_of_not_ge h3
        by_cases h4 : rTotal r < P.sigma4
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h4),
            P.optPrice_of_mem_Ioo_34 h3gt h4, ← P.sigma3_def]
          have hz_nonpos : P.sigma3 - rTotal r ≤ 0 := sub_nonpos.mpr h3gt.le
          rw [P.nemPayment_of_nonpos hz_nonpos, sub_self]
        · have h4ge : P.sigma4 ≤ rTotal r := not_lt.mp h4
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd h4ge hn,
            P.optPrice_of_ge_sigma4_of_gt h3gt h4ge, P.aggDemand_chiMinus_eq h4ge hhi]
          have heqz : rTotal r + P.aggZLo - rTotal r = P.aggZLo := by ring
          rw [heqz, P.nemPayment_of_nonpos P.aggZLo_nonpos]
          ring

/-- Nonnegativity of the operator's volumetric merchandising surplus at the price-responsive
demand profile for every realizable renewable generation `r`. -/
theorem paymentDifference_nonneg {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    let d := fun i ↦ P.memberDemand i (P.optPrice (rTotal r))
    0 ≤ (∑ i, P.oesAwarePolicy.volumetric r i (netCons (d i) (r i))) -
      P.nemPayment (aggNetCons d r) := by
  dsimp only
  rw [P.paymentDifference_eq hr]
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr (P.buyRate_le_chiPlus _)) P.aggZHi_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (P.chiMinus_le_sellRate _))
      P.aggZLo_nonpos
  · exact le_rfl

end DualPricesAndMechanism

end EnergyCommunity

end Papers.arxiv_2402_17201

