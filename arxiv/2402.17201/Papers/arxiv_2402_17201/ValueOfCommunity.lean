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

public import Papers.arxiv_2402_17201.MemberLevelOEs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Value of Community and Strict Complementarity

Value of community (VoC) metrics (`\eqref{eq:VoCdef}`), measurability and integrability of
`benchOptSurplus` and `memberVoC`, and Corollary 1, formalizing
Section IV.A (`VoC.tex:1-29`) and `appendixB_v2/VoCPve.tex` of `arXiv:2402.17201v1`. (Theorem 2
appears in `MemberLevelOEs.lean`, and Proposition 2 comparative statics appear in
`OEMonotonicity.lean`, `BuyRateComparativeStatics.lean`, and `SellRateComparativeStatics.lean`.)

## Main declarations

- `EnergyCommunity.memberVoC`, `EnergyCommunity.communityVoC`,
  `EnergyCommunity.expectedMemberVoC`, `EnergyCommunity.expectedCommunityVoC`: pointwise and
  expected value of community metrics (`\eqref{eq:VoCdef}`).
- `EnergyCommunity.memberVoC_eq_zero_iff`, `EnergyCommunity.memberVoC_pos_iff`,
  `EnergyCommunity.memberVoC_eq_zero_iff_of_strictAntiOn`,
  `EnergyCommunity.memberVoC_pos_iff_of_strictAntiOn`: Corollary 1 (`corol:PositiveVoC`), exact
  price-level and threshold-interval characterizations of zero vs. strictly positive VoC.

## Source correspondence

- `VoC.tex:1-29` (`\eqref{eq:VoCdef}`), `appendixB_v2/VoCPve.tex`.

## Formalization Notes

- `VoC.tex:10-15` (Corollary 1) omits `Δ_1^i ≤ r_i` in (i) and `r_i ≤ Δ_4^i` in (ii) and leaves
  saturated-demand boundary plateaus (`σ_2 = σ_3` where `π*(r_𝒩) = π⁻`) implicit;
  `memberVoC_eq_zero_iff` establishes the exact equivalence on all regimes and boundaries, and
  `memberVoC_eq_zero_iff_of_strictAntiOn` recovers the `[σ_1, σ_2]` / `[σ_3, σ_4]` / `[σ_2, σ_3]`
  threshold-interval form whenever aggregate demand is strictly antitone on `[π⁻, π⁺]`.
-/

public section

namespace Papers.arxiv_2402_17201

open MeasureTheory Set

namespace EnergyCommunity

section ValueOfCommunityDefinitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

/-- Pointwise value of community for member `i` at realization `r`:
`S_i^{χ*}(d_i*(r) | r) - S_i^{NEM*}(r_i)`. -/
noncomputable def memberVoC (i : ι) (r : ι → ℝ) : ℝ :=
  P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) - P.benchOptSurplus i (r i)

theorem memberVoC_def (i : ι) (r : ι → ℝ) :
    P.memberVoC i r =
      P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) - P.benchOptSurplus i (r i) := by
  unfold memberVoC; rfl

/-- Pointwise aggregate value of community `∑ i, VoC_i(r)`. -/
noncomputable def communityVoC (r : ι → ℝ) : ℝ :=
  ∑ i, P.memberVoC i r

theorem communityVoC_def (r : ι → ℝ) : P.communityVoC r = ∑ i, P.memberVoC i r := by
  unfold communityVoC; rfl

/-- Expected value of community for member `i` under renewable process `R` on `(Ω, ℙ)`. -/
noncomputable def expectedMemberVoC {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (i : ι) : ℝ :=
  ∫ ω, P.memberVoC i (R ω) ∂ℙ

theorem expectedMemberVoC_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (i : ι) :
    P.expectedMemberVoC ℙ R i = ∫ ω, P.memberVoC i (R ω) ∂ℙ := by
  unfold expectedMemberVoC; rfl

/-- Expected aggregate value of community `∑ i, expectedMemberVoC ℙ R i`. -/
noncomputable def expectedCommunityVoC {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) : ℝ :=
  ∑ i, P.expectedMemberVoC ℙ R i

theorem expectedCommunityVoC_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) :
    P.expectedCommunityVoC ℙ R = ∑ i, P.expectedMemberVoC ℙ R i := by
  unfold expectedCommunityVoC; rfl

/-- Individual rationality yields pointwise nonnegativity `0 ≤ VoC_i(r)` for every realizable
member generation `r i`. -/
theorem memberVoC_nonneg {i : ι} {r : ι → ℝ} (hr : P.MemberRealizable i (r i)) :
    0 ≤ P.memberVoC i r := by
  rw [memberVoC_def, sub_nonneg, benchOptSurplus_def]
  have hir := P.oesAwarePolicy_isIndividuallyRational r
  rw [isIndividuallyRational_iff] at hir
  exact (hir i).2 _ (P.benchOptCons_isBenchmarkFeasible hr)

theorem communityVoC_nonneg {r : ι → ℝ} (hr : P.CommunityRealizable r) :
    0 ≤ P.communityVoC r := by
  rw [communityVoC_def]
  rw [communityRealizable_iff] at hr
  exact Finset.sum_nonneg fun i _ ↦ P.memberVoC_nonneg (hr i)

private lemma benchPrice_le_buyRate_of_gt_delta1 {i : ι} {r_i : ℝ} (h1 : P.delta1 i < r_i) :
    P.benchPrice i r_i ≤ P.buyRate := by
  rw [benchPrice_def]
  split_ifs
  · linarith
  · exact le_rfl
  · exact (P.benchMuZero_mem_Icc i r_i).2
  · exact P.sell_le_buy
  · exact (P.benchMuMinus_le_sellRate i r_i).trans P.sell_le_buy

private lemma sellRate_le_benchPrice_of_le_delta3 {i : ι} {r_i : ℝ} (h3 : r_i ≤ P.delta3 i) :
    P.sellRate ≤ P.benchPrice i r_i := by
  by_cases h1 : r_i ≤ P.delta1 i
  · rw [P.benchPrice_of_le_delta1 h1]
    exact P.sell_le_buy.trans (P.buyRate_le_benchMuPlus i r_i)
  · have h1gt : P.delta1 i < r_i := lt_of_not_ge h1
    by_cases h2 : r_i < P.delta2 i
    · rw [P.benchPrice_of_mem_Ioo_12 h1gt h2]
      exact P.sell_le_buy
    · rw [P.benchPrice_of_mem_Icc_23 h1gt (not_lt.mp h2) h3]
      exact (P.benchMuZero_mem_Icc i r_i).1

private lemma benchPrice_le_sellRate_of_gt_delta3 {i : ι} {r_i : ℝ} (h3 : P.delta3 i < r_i) :
    P.benchPrice i r_i ≤ P.sellRate := by
  have h1 : P.delta1 i < r_i := ((P.delta1_le_delta2 i).trans (P.delta2_le_delta3 i)).trans_lt h3
  have h2 : P.delta2 i ≤ r_i := (P.delta2_le_delta3 i).trans h3.le
  rw [benchPrice_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_lt.mpr h2),
    ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h3)]
  split_ifs
  · exact le_rfl
  · exact P.benchMuMinus_le_sellRate i r_i

/-- Antitonicity of the benchmark shadow price `r_i ↦ μ^{NEM*}(r_i)` on `ℝ`. -/
theorem benchPrice_antitone (i : ι) : Antitone (P.benchPrice i) := by
  intro a b hab
  by_cases ha1 : a ≤ P.delta1 i
  · by_cases hb1 : b ≤ P.delta1 i
    · rw [P.benchPrice_of_le_delta1 ha1, P.benchPrice_of_le_delta1 hb1]
      exact P.benchMuPlus_antitone i hab
    · rw [P.benchPrice_of_le_delta1 ha1]
      exact (P.benchPrice_le_buyRate_of_gt_delta1 (lt_of_not_ge hb1)).trans
        (P.buyRate_le_benchMuPlus i a)
  · have ha1gt : P.delta1 i < a := lt_of_not_ge ha1
    have hb1gt : P.delta1 i < b := ha1gt.trans_le hab
    by_cases ha2 : a < P.delta2 i
    · rw [P.benchPrice_of_mem_Ioo_12 ha1gt ha2]
      exact P.benchPrice_le_buyRate_of_gt_delta1 hb1gt
    · have ha2ge : P.delta2 i ≤ a := not_lt.mp ha2
      have hb2ge : P.delta2 i ≤ b := ha2ge.trans hab
      by_cases ha3 : a ≤ P.delta3 i
      · by_cases hb3 : b ≤ P.delta3 i
        · rw [P.benchPrice_of_mem_Icc_23 ha1gt ha2ge ha3,
            P.benchPrice_of_mem_Icc_23 hb1gt hb2ge hb3]
          exact P.benchMuZero_antitone i hab
        · exact (P.benchPrice_le_sellRate_of_gt_delta3 (lt_of_not_ge hb3)).trans
            (P.sellRate_le_benchPrice_of_le_delta3 ha3)
      · have ha3gt : P.delta3 i < a := lt_of_not_ge ha3
        have hb3gt : P.delta3 i < b := ha3gt.trans_le hab
        by_cases ha4 : a < P.delta4 i
        · rw [P.benchPrice_of_mem_Ioo_34 ha3gt ha4]
          exact P.benchPrice_le_sellRate_of_gt_delta3 hb3gt
        · have ha4ge : P.delta4 i ≤ a := not_lt.mp ha4
          have hb4ge : P.delta4 i ≤ b := ha4ge.trans hab
          rw [P.benchPrice_of_ge_delta4_of_gt ha3gt ha4ge,
            P.benchPrice_of_ge_delta4_of_gt hb3gt hb4ge]
          exact P.benchMuMinus_antitone i hab

theorem measurable_benchPrice (i : ι) : Measurable (P.benchPrice i) :=
  (P.benchPrice_antitone i).measurable

theorem measurable_benchOptSurplus {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i)) (i : ι) :
    Measurable (fun ω ↦ P.benchOptSurplus i (R ω i)) := by
  have h_price : Measurable (fun ω ↦ P.benchPrice i (R ω i)) :=
    (P.measurable_benchPrice i).comp (hR_meas i)
  have h_coord : ∀ k, Measurable (fun ω ↦ P.benchOptCons i (R ω i) k) := by
    intro k
    have heq : (fun ω ↦ P.benchOptCons i (R ω i) k) =
        fun ω ↦ clampedInv (P.margUtil i k) (P.dLo i k) (P.dHi i k) (P.benchPrice i (R ω i)) :=
      funext fun ω ↦ by rw [benchOptCons_def, memberDemand_apply]
    rw [heq]
    have hcont := continuous_clampedInv (P.dLo_le_dHi i k) (P.modulus_pos i k)
      (P.strongConcaveOn_utility i k) (P.hasDerivAt_utility i k) (P.continuousOn_margUtil i k)
    exact hcont.measurable.comp h_price
  have h_util_k : ∀ k, Measurable (fun ω ↦ P.utility i k (P.benchOptCons i (R ω i) k)) := by
    intro k
    have hcont_proj : Continuous (fun x : ℝ ↦
        P.utility i k (Set.projIcc (P.dLo i k) (P.dHi i k) (P.dLo_le_dHi i k) x)) :=
      (P.continuousOn_utility i k).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun x ↦ (Set.projIcc _ _ (P.dLo_le_dHi i k) x).2
    have heq : (fun ω ↦ P.utility i k (P.benchOptCons i (R ω i) k)) =
        fun ω ↦ P.utility i k (Set.projIcc (P.dLo i k) (P.dHi i k) (P.dLo_le_dHi i k)
          (P.benchOptCons i (R ω i) k)) := by
      ext ω
      have hmem : P.benchOptCons i (R ω i) ∈ P.memberBox i := by
        rw [benchOptCons_def]; exact P.memberDemand_mem_memberBox i _
      rw [mem_memberBox_iff] at hmem
      rw [Set.projIcc_of_mem (P.dLo_le_dHi i k) (hmem k)]
    rw [heq]
    exact hcont_proj.measurable.comp (h_coord k)
  have h_util : Measurable (fun ω ↦ P.memberUtility i (P.benchOptCons i (R ω i))) := by
    have heq : (fun ω ↦ P.memberUtility i (P.benchOptCons i (R ω i))) =
        fun ω ↦ ∑ k, P.utility i k (P.benchOptCons i (R ω i) k) :=
      funext fun ω ↦ memberUtility_def _ _ _
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ h_util_k k
  have h_cons : Measurable (fun ω ↦ totalCons (P.benchOptCons i (R ω i))) := by
    have heq : (fun ω ↦ totalCons (P.benchOptCons i (R ω i))) =
        fun ω ↦ ∑ k, P.benchOptCons i (R ω i) k :=
      funext fun ω ↦ totalCons_def _
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ h_coord k
  have heq : (fun ω ↦ P.benchOptSurplus i (R ω i)) =
      fun ω ↦ P.memberUtility i (P.benchOptCons i (R ω i)) -
        P.nemPayment (totalCons (P.benchOptCons i (R ω i)) - R ω i) := by
    ext ω
    rw [benchOptSurplus_def, benchmarkSurplus_def, netCons_def]
  rw [heq]
  exact h_util.sub (P.continuous_nemPayment.measurable.comp (h_cons.sub (hR_meas i)))

theorem integrable_benchOptSurplus {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ) (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ) (i : ι) :
    Integrable (fun ω ↦ P.benchOptSurplus i (R ω i)) ℙ := by
  let U_bound : ℝ := ∑ k, max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)|
  let C_bound : ℝ := U_bound + P.buyRate * max |P.memberDLo i| |P.memberDHi i|
  have hdom : Integrable (fun ω ↦ C_bound + P.buyRate * ‖R ω i‖) ℙ :=
    (integrable_const C_bound).add ((hR_int i).norm.const_mul P.buyRate)
  refine hdom.mono' (P.measurable_benchOptSurplus R hR_meas i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, benchOptSurplus_def, benchmarkSurplus_def, netCons_def]
  have hU_le : |P.memberUtility i (P.benchOptCons i (R ω i))| ≤ U_bound := by
    rw [memberUtility_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hmem : P.benchOptCons i (R ω i) ∈ P.memberBox i := by
      rw [benchOptCons_def]; exact P.memberDemand_mem_memberBox i _
    rw [mem_memberBox_iff] at hmem
    have h0lo : 0 ≤ P.dLo i k := P.dLo_nonneg i k
    have h0d : 0 ≤ P.benchOptCons i (R ω i) k := h0lo.trans (hmem k).1
    have h0hi : 0 ≤ P.dHi i k := h0d.trans (hmem k).2
    have hloU : P.utility i k (P.dLo i k) ≤ P.utility i k (P.benchOptCons i (R ω i) k) :=
      P.monotoneOn_utility i k h0lo h0d (hmem k).1
    have hhiU : P.utility i k (P.benchOptCons i (R ω i) k) ≤ P.utility i k (P.dHi i k) :=
      P.monotoneOn_utility i k h0d h0hi (hmem k).2
    have hmax1 : |P.utility i k (P.dLo i k)| ≤
        max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)| := le_max_left _ _
    have hmax2 : |P.utility i k (P.dHi i k)| ≤
        max |P.utility i k (P.dLo i k)| |P.utility i k (P.dHi i k)| := le_max_right _ _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (P.utility i k (P.dLo i k))],
      by linarith [le_abs_self (P.utility i k (P.dHi i k))]⟩
  have hC_abs : |totalCons (P.benchOptCons i (R ω i))| ≤ max |P.memberDLo i| |P.memberDHi i| := by
    have hmem : P.benchOptCons i (R ω i) ∈ P.memberBox i := by
      rw [benchOptCons_def]; exact P.memberDemand_mem_memberBox i _
    have hI := P.totalCons_mem_Icc_of_mem_memberBox hmem
    rw [abs_le]
    exact ⟨by linarith [hI.1, neg_abs_le (P.memberDLo i),
        le_max_left |P.memberDLo i| |P.memberDHi i|],
      by linarith [hI.2, le_abs_self (P.memberDHi i),
        le_max_right |P.memberDLo i| |P.memberDHi i|]⟩
  have hnem_le : |P.nemPayment (totalCons (P.benchOptCons i (R ω i)) - R ω i)| ≤
      P.buyRate * (max |P.memberDLo i| |P.memberDHi i| + ‖R ω i‖) := by
    refine (P.abs_nemPayment_le _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ P.buy_nonneg
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hC_abs le_rfl)
  have htri : |P.memberUtility i (P.benchOptCons i (R ω i)) -
        P.nemPayment (totalCons (P.benchOptCons i (R ω i)) - R ω i)| ≤
      |P.memberUtility i (P.benchOptCons i (R ω i))| +
        |P.nemPayment (totalCons (P.benchOptCons i (R ω i)) - R ω i)| := abs_sub _ _
  dsimp only [C_bound]
  nlinarith

theorem measurable_memberVoC {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ι → ℝ)
    (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i)) (i : ι) :
    Measurable (fun ω ↦ P.memberVoC i (R ω)) := by
  have heq : (fun ω ↦ P.memberVoC i (R ω)) =
      fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) -
        P.benchOptSurplus i (R ω i) := funext fun ω ↦ P.memberVoC_def i (R ω)
  rw [heq]
  exact (P.measurable_optMemberSurplus R hR_meas i).sub (P.measurable_benchOptSurplus R hR_meas i)

theorem integrable_memberVoC {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    (R : Ω → ι → ℝ) (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ) (i : ι) :
    Integrable (fun ω ↦ P.memberVoC i (R ω)) ℙ := by
  have heq : (fun ω ↦ P.memberVoC i (R ω)) =
      fun ω ↦ P.memberSurplus P.oesAwarePolicy (R ω) i (P.optMemberCons i (R ω)) -
        P.benchOptSurplus i (R ω i) := funext fun ω ↦ P.memberVoC_def i (R ω)
  rw [heq]
  exact (P.integrable_optMemberSurplus R hR_meas hR_int i).sub
    (P.integrable_benchOptSurplus R hR_meas hR_int i)

theorem expectedMemberVoC_nonneg {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (hR_real : ∀ ω i, P.MemberRealizable i (R ω i)) (i : ι) :
    0 ≤ P.expectedMemberVoC ℙ R i := by
  rw [expectedMemberVoC_def]
  exact integral_nonneg fun ω ↦ P.memberVoC_nonneg (hR_real ω i)

theorem expectedCommunityVoC_nonneg {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (R : Ω → ι → ℝ) (hR_real : ∀ ω, P.CommunityRealizable (R ω)) :
    0 ≤ P.expectedCommunityVoC ℙ R := by
  rw [expectedCommunityVoC_def]
  refine Finset.sum_nonneg fun i _ ↦ P.expectedMemberVoC_nonneg ℙ R (fun ω j ↦ ?_) i
  exact (P.communityRealizable_iff.mp (hR_real ω)) j

theorem expectedCommunityVoC_eq_integral {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsFiniteMeasure ℙ] (R : Ω → ι → ℝ) (hR_meas : ∀ i, Measurable (fun ω ↦ R ω i))
    (hR_int : ∀ i, Integrable (fun ω ↦ R ω i) ℙ) :
    P.expectedCommunityVoC ℙ R = ∫ ω, P.communityVoC (R ω) ∂ℙ := by
  rw [expectedCommunityVoC_def]
  simp only [expectedMemberVoC_def, communityVoC_def]
  exact (integral_finsetSum Finset.univ fun i _ ↦ P.integrable_memberVoC R hR_meas hR_int i).symm

end ValueOfCommunityDefinitions

section CorollaryPositiveVoC

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ)

private lemma zHi_lt_aBar_of_lt (i : ι) (hZHi : ∑ j, P.zHi j < P.aggZHi) :
    P.zHi i < P.aBar i := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨i⟩)
  rw [aBar_def]
  linarith [div_pos (sub_pos.mpr hZHi) hpos]

private lemma aUnder_lt_zLo_of_lt (i : ι) (hZLo : P.aggZLo < ∑ j, P.zLo j) :
    P.aUnder i < P.zLo i := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨i⟩)
  rw [aUnder_def]
  linarith [div_neg_of_neg_of_pos (sub_neg.mpr hZLo) hpos]

private lemma nonVolReward_eq_zero_of_optPrice_eq_buyRate {i : ι} {rN : ℝ}
    (hpi : P.sellRate < P.buyRate) (hp : P.optPrice rN = P.buyRate) :
    P.nonVolReward i rN = 0 := by
  by_cases h1 : rN ≤ P.sigma1
  · rw [P.nonVolReward_of_le_sigma1 i h1]
    rw [P.optPrice_of_le_sigma1 h1] at hp
    rw [hp, sub_self, zero_mul]
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    by_cases h4 : P.sigma4 ≤ rN
    · have hp_le : P.optPrice rN ≤ P.sellRate := by
        by_cases h3 : P.sigma3 < rN
        · rw [P.optPrice_of_ge_sigma4_of_gt h3 h4]
          exact P.chiMinus_le_sellRate rN
        · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans h4)
          rw [P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt er3]
      linarith
    · exact P.nonVolReward_of_mem_Ioo_14 i h1gt (lt_of_not_ge h4)

private lemma nonVolReward_eq_zero_of_optPrice_eq_sellRate {i : ι} {rN : ℝ}
    (hpi : P.sellRate < P.buyRate) (hp : P.optPrice rN = P.sellRate) :
    P.nonVolReward i rN = 0 := by
  by_cases h1 : rN ≤ P.sigma1
  · rw [P.optPrice_of_le_sigma1 h1] at hp
    linarith [P.buyRate_le_chiPlus rN]
  · have h1gt : P.sigma1 < rN := lt_of_not_ge h1
    by_cases h4 : P.sigma4 ≤ rN
    · rw [P.nonVolReward_of_ge_sigma4 i h4]
      by_cases h3 : P.sigma3 < rN
      · rw [P.optPrice_of_ge_sigma4_of_gt h3 h4] at hp
        rw [hp, sub_self, zero_mul]
      · have er4 : rN = P.sigma4 :=
          le_antisymm ((not_lt.mp h3).trans P.sigma3_le_sigma4) h4
        rw [er4, P.chiMinus_sigma4, sub_self, zero_mul]
    · exact P.nonVolReward_of_mem_Ioo_14 i h1gt (lt_of_not_ge h4)

private lemma nonVolReward_eq_zero_of_optPrice_mem_Ioo {i : ι} {rN : ℝ}
    (hp : P.optPrice rN ∈ Set.Ioo P.sellRate P.buyRate) :
    P.nonVolReward i rN = 0 := by
  have h1 : P.sigma1 < rN := by
    by_contra hle
    have h := P.optPrice_of_le_sigma1 (not_lt.mp hle)
    linarith [P.buyRate_le_chiPlus rN, hp.2]
  have h4 : rN < P.sigma4 := by
    by_contra hle
    have h4ge : P.sigma4 ≤ rN := not_lt.mp hle
    by_cases h3 : P.sigma3 < rN
    · have h := P.optPrice_of_ge_sigma4_of_gt h3 h4ge
      linarith [P.chiMinus_le_sellRate rN, hp.1]
    · have er3 : rN = P.sigma3 := le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans h4ge)
      have h := P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1 er3
      linarith [hp.1]
  exact P.nonVolReward_of_mem_Ioo_14 i h1 h4

/-- Exact zero-value characterization of `memberVoC` across all regimes and boundary plateaus:
under `π⁻ < π⁺`, `∑ z̄_j < z̄_𝒩`, `z̲_𝒩 < ∑ z̲_j`, and `CommunityRealizable r`, member `i`'s value
of community vanishes if and only if `(π*(r_𝒩) = π⁺ ∧ r_i ∈ [Δ_1^i, Δ_2^i])`, or
`(π*(r_𝒩) = π⁻ ∧ r_i ∈ [Δ_3^i, Δ_4^i])`, or `(π*(r_𝒩) ∈ (π⁻, π⁺) ∧ 1ᵀ d_i*(r) = r_i)`. -/
theorem memberVoC_eq_zero_iff {i : ι} {r : ι → ℝ} (hpi : P.sellRate < P.buyRate)
    (hZHi : ∑ j, P.zHi j < P.aggZHi) (hZLo : P.aggZLo < ∑ j, P.zLo j)
    (hr : P.CommunityRealizable r) :
    P.memberVoC i r = 0 ↔
      (P.optPrice (rTotal r) = P.buyRate ∧ r i ∈ Set.Icc (P.delta1 i) (P.delta2 i)) ∨
      (P.optPrice (rTotal r) = P.sellRate ∧ r i ∈ Set.Icc (P.delta3 i) (P.delta4 i)) ∨
      (P.optPrice (rTotal r) ∈ Set.Ioo P.sellRate P.buyRate ∧
        totalCons (P.optMemberCons i r) = r i) := by
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hlo : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hhi : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  constructor
  · intro hzero
    have hdb_feas := P.benchOptCons_isBenchmarkFeasible hri
    rw [isBenchmarkFeasible_iff] at hdb_feas
    have hdecomp :=
      P.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack (r := r) hdb_feas.1
    have hvoc_eq : P.memberVoC i r =
        P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) -
          P.benchmarkSurplus i (r i) (P.benchOptCons i (r i)) := by
      rw [memberVoC_def, benchOptSurplus_def]
    have h1 : 0 ≤ P.nemPayment (netCons (P.benchOptCons i (r i)) (r i)) -
        P.effRegimePrice (rTotal r) * netCons (P.benchOptCons i (r i)) (r i) :=
      sub_nonneg.mpr (P.mul_le_nemPayment_of_mem_Icc (P.effRegimePrice_mem_Icc (rTotal r)) _)
    have h2 : 0 ≤ P.oeAllocationSlack i (rTotal r) (netCons (P.benchOptCons i (r i)) (r i)) :=
      P.oeAllocationSlack_nonneg hdb_feas.2
    have h3 : 0 ≤ ∑ k, P.modulus i k / 2 *
        (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hm := (P.modulus_pos i k).le
      positivity
    have h10 : P.nemPayment (netCons (P.benchOptCons i (r i)) (r i)) -
        P.effRegimePrice (rTotal r) * netCons (P.benchOptCons i (r i)) (r i) = 0 := by linarith
    have h20 : P.oeAllocationSlack i (rTotal r) (netCons (P.benchOptCons i (r i)) (r i)) = 0 := by
      linarith
    have h30 : ∑ k, P.modulus i k / 2 *
        (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 = 0 := by linarith
    have hdb_eq : P.benchOptCons i (r i) = P.optMemberCons i r := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ P.modulus i k / 2 *
          (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 := fun k _ ↦ by
        have hm := (P.modulus_pos i k).le; positivity
      ext k
      have hk := le_antisymm
        ((Finset.single_le_sum hnonneg (Finset.mem_univ k)).trans h30.le)
        (hnonneg k (Finset.mem_univ k))
      have hsq : (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 = 0 :=
        (mul_eq_zero.mp hk).resolve_left (half_pos (P.modulus_pos i k)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have h_not_lt1 : ¬ rTotal r < P.sigma1 := by
      intro hlt
      rw [oeAllocationSlack_def, ite_eq_left_iff.mpr fun hn ↦ absurd hlt.le hn] at h20
      have hchi := sub_pos.mpr (P.buyRate_lt_chiPlus hlt hlo)
      have hslack : 0 < P.aBar i - netCons (P.benchOptCons i (r i)) (r i) := by
        linarith [hdb_feas.2.2, P.zHi_lt_aBar_of_lt i hZHi]
      linarith [mul_pos hchi hslack]
    have h_not_gt4 : ¬ P.sigma4 < rTotal r := by
      intro hgt
      have h1gt : P.sigma1 < rTotal r :=
        ((P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans P.sigma3_le_sigma4).trans_lt hgt
      rw [oeAllocationSlack_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt),
        ite_eq_left_iff.mpr fun hn ↦ absurd hgt.le hn] at h20
      have hchi := sub_pos.mpr (P.chiMinus_lt_sellRate hgt hhi)
      have hslack : 0 < netCons (P.benchOptCons i (r i)) (r i) - P.aUnder i := by
        linarith [hdb_feas.2.1, P.aUnder_lt_zLo_of_lt i hZLo]
      linarith [mul_pos hchi hslack]
    have h1ge : P.sigma1 ≤ rTotal r := not_lt.mp h_not_lt1
    have h4le : rTotal r ≤ P.sigma4 := not_lt.mp h_not_gt4
    have heff : P.effRegimePrice (rTotal r) = P.optPrice (rTotal r) := by
      rw [effRegimePrice_def]
      split_ifs with hs1 hs4
      · have er1 : rTotal r = P.sigma1 := le_antisymm hs1 h1ge
        rw [er1, P.optPrice_of_le_sigma1 le_rfl, P.chiPlus_sigma1]
      · have er4 : rTotal r = P.sigma4 := le_antisymm h4le hs4
        have h1lt4 : P.sigma1 < P.sigma4 := by
          have hz_pos : 0 < P.aggZHi :=
            (Finset.sum_nonneg fun j _ ↦ P.zHi_nonneg j).trans_lt hZHi
          rw [P.sigma1_def, P.sigma4_def]
          linarith [P.sigma2_le_sigma3, P.aggZLo_nonpos]
        have h1gt : P.sigma1 < rTotal r := er4 ▸ h1lt4
        by_cases h3 : P.sigma3 < rTotal r
        · rw [P.optPrice_of_ge_sigma4_of_gt h3 hs4, er4, P.chiMinus_sigma4]
        · exact (P.optPrice_eq_sellRate_of_sigma3_eq_sigma4 h1gt
            (le_antisymm (not_lt.mp h3) (P.sigma3_le_sigma4.trans hs4))).symm
      · rfl
    rw [heff] at h10
    have hp_mem := P.effRegimePrice_mem_Icc (rTotal r)
    rw [heff] at hp_mem
    rcases eq_or_lt_of_le hp_mem.2 with hp_buy | hp_lt_buy
    · left
      refine ⟨hp_buy, ⟨?_, ?_⟩⟩
      · by_contra hlt
        have hr1 : r i < P.delta1 i := lt_of_not_ge hlt
        have hc_b := P.totalCons_benchOptCons_of_le_delta1 hr1.le
          ((P.memberRealizable_iff.mp hri).2.1)
        have hc_o : totalCons (P.optMemberCons i r) = P.delta2 i := by
          rw [optMemberCons_def, hp_buy, P.delta2_def]
        rw [hdb_eq, hc_o] at hc_b
        rw [P.delta1_def] at hr1
        linarith
      · by_contra hlt
        have hr2 : P.delta2 i < r i := lt_of_not_ge hlt
        have hc_o : totalCons (P.optMemberCons i r) = P.delta2 i := by
          rw [optMemberCons_def, hp_buy, P.delta2_def]
        by_cases hr3 : r i ≤ P.delta3 i
        · have hc_b := P.totalCons_benchOptCons_of_mem_Icc_23 hr2.le hr3
          rw [hdb_eq, hc_o] at hc_b
          linarith
        · have hr3gt : P.delta3 i < r i := lt_of_not_ge hr3
          by_cases hr4 : r i < P.delta4 i
          · have hc_b : totalCons (P.benchOptCons i (r i)) = P.delta3 i := by
              rw [benchOptCons_def, P.benchPrice_of_mem_Ioo_34 hr3gt hr4, P.delta3_def]
            have hz_neg : netCons (P.benchOptCons i (r i)) (r i) < 0 := by
              rw [netCons_def, hc_b]; linarith
            rw [P.nemPayment_of_neg hz_neg, hp_buy] at h10
            nlinarith
          · have hr4ge : P.delta4 i ≤ r i := not_lt.mp hr4
            have hc_b := P.totalCons_benchOptCons_of_ge_delta4 hr4ge
              ((P.memberRealizable_iff.mp hri).2.2)
            rcases eq_or_lt_of_le (P.zLo_nonpos i) with hz0 | hzneg
            · rw [hdb_eq, hc_o, hz0, add_zero] at hc_b
              linarith [P.delta2_le_delta3 i]
            · have hz_neg : netCons (P.benchOptCons i (r i)) (r i) < 0 := by
                rw [netCons_def, hc_b]; linarith
              rw [P.nemPayment_of_neg hz_neg, hp_buy] at h10
              nlinarith
    · rcases eq_or_lt_of_le hp_mem.1 with hp_sell_eq | hp_gt_sell
      · have hp_sell : P.optPrice (rTotal r) = P.sellRate := hp_sell_eq.symm
        right; left
        refine ⟨hp_sell, ⟨?_, ?_⟩⟩
        · by_contra hlt
          have hr3 : r i < P.delta3 i := lt_of_not_ge hlt
          have hc_o : totalCons (P.optMemberCons i r) = P.delta3 i := by
            rw [optMemberCons_def, hp_sell, P.delta3_def]
          by_cases hr2 : P.delta2 i ≤ r i
          · have hc_b := P.totalCons_benchOptCons_of_mem_Icc_23 hr2 hr3.le
            rw [hdb_eq, hc_o] at hc_b
            linarith
          · have hr2lt : r i < P.delta2 i := lt_of_not_ge hr2
            by_cases hr1 : P.delta1 i < r i
            · have hc_b : totalCons (P.benchOptCons i (r i)) = P.delta2 i := by
                rw [benchOptCons_def, P.benchPrice_of_mem_Ioo_12 hr1 hr2lt, P.delta2_def]
              have hz_pos : 0 < netCons (P.benchOptCons i (r i)) (r i) := by
                rw [netCons_def, hc_b]; linarith
              rw [P.nemPayment_of_nonneg hz_pos.le, hp_sell] at h10
              nlinarith
            · have hr1le : r i ≤ P.delta1 i := not_lt.mp hr1
              have hc_b := P.totalCons_benchOptCons_of_le_delta1 hr1le
                ((P.memberRealizable_iff.mp hri).2.1)
              rcases eq_or_lt_of_le (P.zHi_nonneg i) with hz0 | hzpos
              · rw [hdb_eq, hc_o, ← hz0, add_zero] at hc_b
                linarith [P.delta2_le_delta3 i]
              · have hz_pos : 0 < netCons (P.benchOptCons i (r i)) (r i) := by
                  rw [netCons_def, hc_b]; linarith
                rw [P.nemPayment_of_nonneg hz_pos.le, hp_sell] at h10
                nlinarith
        · by_contra hlt
          have hr4 : P.delta4 i < r i := lt_of_not_ge hlt
          have hc_b := P.totalCons_benchOptCons_of_ge_delta4 hr4.le
            ((P.memberRealizable_iff.mp hri).2.2)
          have hc_o : totalCons (P.optMemberCons i r) = P.delta3 i := by
            rw [optMemberCons_def, hp_sell, P.delta3_def]
          rw [hdb_eq, hc_o] at hc_b
          rw [P.delta4_def] at hr4
          linarith
      · right; right
        refine ⟨⟨hp_gt_sell, hp_lt_buy⟩, ?_⟩
        have hz0 : netCons (P.benchOptCons i (r i)) (r i) = 0 := by
          rcases lt_trichotomy (netCons (P.benchOptCons i (r i)) (r i)) 0 with hneg | hz | hpos
          · rw [P.nemPayment_of_neg hneg] at h10; nlinarith
          · exact hz
          · rw [P.nemPayment_of_nonneg hpos.le] at h10; nlinarith
        rw [← hdb_eq]
        rw [netCons_def] at hz0
        linarith
  · rintro (⟨hp, hr12⟩ | ⟨hp, hr34⟩ | ⟨hp, hc⟩)
    · have hc : totalCons (P.optMemberCons i r) = P.delta2 i := by
        rw [optMemberCons_def, hp, P.delta2_def]
      have hfeas : P.IsBenchmarkFeasible i (r i) (P.optMemberCons i r) := by
        rw [isBenchmarkFeasible_iff]
        refine ⟨P.optMemberCons_mem_memberBox i r, ?_⟩
        rw [netCons_def, hc]
        rw [P.delta1_def] at hr12
        exact ⟨by linarith [P.zLo_nonpos i, hr12.2], by linarith [hr12.1]⟩
      have hmax : P.benchmarkSurplus i (r i) (P.optMemberCons i r) ≤ P.benchOptSurplus i (r i) := by
        rw [benchOptSurplus_def]; exact P.isMaxOn_benchOptCons hri hfeas
      have hrew := P.nonVolReward_eq_zero_of_optPrice_eq_buyRate hpi hp (i := i)
      have hz0 : 0 ≤ netCons (P.optMemberCons i r) (r i) := by
        rw [netCons_def, hc]; exact sub_nonneg.mpr hr12.2
      have heq_sur : P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
          P.benchmarkSurplus i (r i) (P.optMemberCons i r) := by
        rw [memberSurplus_def, oesAwarePolicy_payment, benchmarkSurplus_def, hp, hrew,
          P.nemPayment_of_nonneg hz0, sub_zero]
      exact le_antisymm (by rw [memberVoC_def, heq_sur]; linarith) (P.memberVoC_nonneg hri)
    · have hc : totalCons (P.optMemberCons i r) = P.delta3 i := by
        rw [optMemberCons_def, hp, P.delta3_def]
      have hfeas : P.IsBenchmarkFeasible i (r i) (P.optMemberCons i r) := by
        rw [isBenchmarkFeasible_iff]
        refine ⟨P.optMemberCons_mem_memberBox i r, ?_⟩
        rw [netCons_def, hc]
        rw [P.delta4_def] at hr34
        exact ⟨by linarith [hr34.2], by linarith [P.zHi_nonneg i, hr34.1]⟩
      have hmax : P.benchmarkSurplus i (r i) (P.optMemberCons i r) ≤ P.benchOptSurplus i (r i) := by
        rw [benchOptSurplus_def]; exact P.isMaxOn_benchOptCons hri hfeas
      have hrew := P.nonVolReward_eq_zero_of_optPrice_eq_sellRate hpi hp (i := i)
      have hz0 : netCons (P.optMemberCons i r) (r i) ≤ 0 := by
        rw [netCons_def, hc]; exact sub_nonpos.mpr hr34.1
      have heq_sur : P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
          P.benchmarkSurplus i (r i) (P.optMemberCons i r) := by
        rw [memberSurplus_def, oesAwarePolicy_payment, benchmarkSurplus_def, hp, hrew,
          P.nemPayment_of_nonpos hz0, sub_zero]
      exact le_antisymm (by rw [memberVoC_def, heq_sur]; linarith) (P.memberVoC_nonneg hri)
    · have hnet0 : netCons (P.optMemberCons i r) (r i) = 0 := by
        rw [netCons_def, hc, sub_self]
      have hfeas : P.IsBenchmarkFeasible i (r i) (P.optMemberCons i r) := by
        rw [isBenchmarkFeasible_iff]
        refine ⟨P.optMemberCons_mem_memberBox i r, ?_⟩
        rw [hnet0]
        exact ⟨P.zLo_nonpos i, P.zHi_nonneg i⟩
      have hmax : P.benchmarkSurplus i (r i) (P.optMemberCons i r) ≤ P.benchOptSurplus i (r i) := by
        rw [benchOptSurplus_def]; exact P.isMaxOn_benchOptCons hri hfeas
      have hrew := P.nonVolReward_eq_zero_of_optPrice_mem_Ioo hp (i := i)
      have heq_sur : P.memberSurplus P.oesAwarePolicy r i (P.optMemberCons i r) =
          P.benchmarkSurplus i (r i) (P.optMemberCons i r) := by
        rw [memberSurplus_def, oesAwarePolicy_payment, benchmarkSurplus_def, hnet0, hrew,
          mul_zero, sub_zero, P.nemPayment_zero]
      exact le_antisymm (by rw [memberVoC_def, heq_sur]; linarith) (P.memberVoC_nonneg hri)

/-- Strict positivity characterization of `memberVoC` across all regimes and boundary plateaus:
under `π⁻ < π⁺`, `∑ z̄_j < z̄_𝒩`, `z̲_𝒩 < ∑ z̲_j`, and `CommunityRealizable r`, `0 < memberVoC i r`
holds if and only if none of the three zero-value complementarity regimes holds. -/
theorem memberVoC_pos_iff {i : ι} {r : ι → ℝ} (hpi : P.sellRate < P.buyRate)
    (hZHi : ∑ j, P.zHi j < P.aggZHi) (hZLo : P.aggZLo < ∑ j, P.zLo j)
    (hr : P.CommunityRealizable r) :
    0 < P.memberVoC i r ↔
      ¬ ((P.optPrice (rTotal r) = P.buyRate ∧ r i ∈ Set.Icc (P.delta1 i) (P.delta2 i)) ∨
        (P.optPrice (rTotal r) = P.sellRate ∧ r i ∈ Set.Icc (P.delta3 i) (P.delta4 i)) ∨
        (P.optPrice (rTotal r) ∈ Set.Ioo P.sellRate P.buyRate ∧
          totalCons (P.optMemberCons i r) = r i)) := by
  have hnonneg := P.memberVoC_nonneg ((P.communityRealizable_iff.mp hr) i)
  rw [← P.memberVoC_eq_zero_iff hpi hZHi hZLo hr]
  exact ⟨fun hpos hz ↦ absurd hz hpos.ne', fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne)⟩

/-- Aggregate-threshold interval characterization of `memberVoC = 0` when aggregate community
demand is strictly antitone on `[π⁻, π⁺]`: under `π⁻ < π⁺`, `∑ z̄_j < z̄_𝒩`, `z̲_𝒩 < ∑ z̲_j`,
`StrictAntiOn P.aggDemand (Set.Icc P.sellRate P.buyRate)`, and `CommunityRealizable r`, member
`i`'s value of community vanishes if and only if `(r_𝒩 ∈ [σ_1, σ_2] ∧ r_i ∈ [Δ_1^i, Δ_2^i])`, or
`(r_𝒩 ∈ [σ_3, σ_4] ∧ r_i ∈ [Δ_3^i, Δ_4^i])`, or `(r_𝒩 ∈ [σ_2, σ_3] ∧ 1ᵀ d_i*(r) = r_i)`. -/
theorem memberVoC_eq_zero_iff_of_strictAntiOn {i : ι} {r : ι → ℝ}
    (hpi : P.sellRate < P.buyRate) (hZHi : ∑ j, P.zHi j < P.aggZHi)
    (hZLo : P.aggZLo < ∑ j, P.zLo j)
    (hanti : StrictAntiOn P.aggDemand (Set.Icc P.sellRate P.buyRate))
    (hr : P.CommunityRealizable r) :
    P.memberVoC i r = 0 ↔
      (rTotal r ∈ Set.Icc P.sigma1 P.sigma2 ∧ r i ∈ Set.Icc (P.delta1 i) (P.delta2 i)) ∨
      (rTotal r ∈ Set.Icc P.sigma3 P.sigma4 ∧ r i ∈ Set.Icc (P.delta3 i) (P.delta4 i)) ∨
      (rTotal r ∈ Set.Icc P.sigma2 P.sigma3 ∧ totalCons (P.optMemberCons i r) = r i) := by
  have hz_pos : 0 < P.aggZHi :=
    (Finset.sum_nonneg fun j _ ↦ P.zHi_nonneg j).trans_lt hZHi
  have hz_neg : P.aggZLo < 0 :=
    hZLo.trans_le (Finset.sum_nonpos fun j _ ↦ P.zLo_nonpos j)
  have hs12 : P.sigma1 < P.sigma2 := by rw [P.sigma1_def]; linarith
  have hs23 : P.sigma2 < P.sigma3 := by
    rw [P.sigma2_def, P.sigma3_def]
    exact hanti ⟨le_rfl, P.sell_le_buy⟩ ⟨P.sell_le_buy, le_rfl⟩ hpi
  have hs34 : P.sigma3 < P.sigma4 := by rw [P.sigma4_def]; linarith
  have hlo : P.aggDLo ≤ rTotal r + P.aggZHi := P.aggDLo_le_rTotal_add_aggZHi hr
  have hhi : rTotal r + P.aggZLo ≤ P.aggDHi := P.rTotal_add_aggZLo_le_aggDHi hr
  have hchi_s2 : P.chiZero P.sigma2 = P.buyRate := by
    have hmem := P.chiZero_mem_Icc P.sigma2
    rcases eq_or_lt_of_le hmem.2 with heq | hlt
    · exact heq
    · have hdem := P.aggDemand_chiZero_eq ⟨le_rfl, hs23.le⟩
      have hgt := hanti hmem ⟨P.sell_le_buy, le_rfl⟩ hlt
      rw [← P.sigma2_def] at hgt
      linarith
  have hp_s2 : P.optPrice P.sigma2 = P.buyRate := by
    rw [P.optPrice_of_mem_Icc_23 hs12 le_rfl hs23.le, hchi_s2]
  have hp_s3 : P.optPrice P.sigma3 = P.sellRate := by
    rw [P.optPrice_of_mem_Icc_23 (hs12.trans hs23) hs23.le le_rfl, P.chiZero_sigma3]
  have hbuy_iff : P.optPrice (rTotal r) = P.buyRate ↔ rTotal r ∈ Set.Icc P.sigma1 P.sigma2 := by
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hr1 : rTotal r < P.sigma1 := lt_of_not_ge hlt
        rw [P.optPrice_of_le_sigma1 hr1.le] at hp
        linarith [P.buyRate_lt_chiPlus hr1 hlo]
      · by_contra hgt
        have hr2 : P.sigma2 < rTotal r := lt_of_not_ge hgt
        by_cases hr3 : rTotal r ≤ P.sigma3
        · rw [P.optPrice_of_mem_Icc_23 (hs12.trans hr2) hr2.le hr3] at hp
          have hdem := P.aggDemand_chiZero_eq ⟨hr2.le, hr3⟩
          rw [hp, ← P.sigma2_def] at hdem
          linarith
        · have hr3gt : P.sigma3 < rTotal r := lt_of_not_ge hr3
          by_cases hr4 : rTotal r < P.sigma4
          · rw [P.optPrice_of_mem_Ioo_34 hr3gt hr4] at hp; linarith
          · rw [P.optPrice_of_ge_sigma4_of_gt hr3gt (not_lt.mp hr4)] at hp
            linarith [P.chiMinus_le_sellRate (rTotal r)]
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with heq1 | h1lt
      · rw [← heq1, P.optPrice_of_le_sigma1 le_rfl, P.chiPlus_sigma1]
      · rcases eq_or_lt_of_le h2 with heq2 | h2lt
        · rw [heq2]; exact hp_s2
        · exact P.optPrice_of_mem_Ioo_12 h1lt h2lt
  have hsell_iff : P.optPrice (rTotal r) = P.sellRate ↔ rTotal r ∈ Set.Icc P.sigma3 P.sigma4 := by
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hr3 : rTotal r < P.sigma3 := lt_of_not_ge hlt
        by_cases hr1 : rTotal r ≤ P.sigma1
        · rw [P.optPrice_of_le_sigma1 hr1] at hp
          linarith [P.buyRate_le_chiPlus (rTotal r)]
        · have hr1gt : P.sigma1 < rTotal r := lt_of_not_ge hr1
          by_cases hr2 : rTotal r < P.sigma2
          · rw [P.optPrice_of_mem_Ioo_12 hr1gt hr2] at hp; linarith
          · rw [P.optPrice_of_mem_Icc_23 hr1gt (not_lt.mp hr2) hr3.le] at hp
            have hdem := P.aggDemand_chiZero_eq ⟨not_lt.mp hr2, hr3.le⟩
            rw [hp, ← P.sigma3_def] at hdem
            linarith
      · by_contra hgt
        have hr4 : P.sigma4 < rTotal r := lt_of_not_ge hgt
        rw [P.optPrice_of_ge_sigma4_of_gt (hs34.trans hr4) hr4.le] at hp
        linarith [P.chiMinus_lt_sellRate hr4 hhi]
    · rintro ⟨h3, h4⟩
      rcases eq_or_lt_of_le h3 with heq3 | h3lt
      · rw [← heq3]; exact hp_s3
      · rcases eq_or_lt_of_le h4 with heq4 | h4lt
        · rw [heq4, P.optPrice_of_ge_sigma4_of_gt hs34 le_rfl, P.chiMinus_sigma4]
        · exact P.optPrice_of_mem_Ioo_34 h3lt h4lt
  have hIoo_iff : P.optPrice (rTotal r) ∈ Set.Ioo P.sellRate P.buyRate ↔
      rTotal r ∈ Set.Ioo P.sigma2 P.sigma3 := by
    constructor
    · rintro ⟨hps, hpb⟩
      refine ⟨?_, ?_⟩
      · by_contra hle
        have hr2 : rTotal r ≤ P.sigma2 := not_lt.mp hle
        by_cases hr1 : rTotal r ≤ P.sigma1
        · rw [P.optPrice_of_le_sigma1 hr1] at hpb
          linarith [P.buyRate_le_chiPlus (rTotal r)]
        · have h := hbuy_iff.mpr ⟨(lt_of_not_ge hr1).le, hr2⟩
          linarith
      · by_contra hge
        have hr3 : P.sigma3 ≤ rTotal r := not_lt.mp hge
        by_cases hr4 : rTotal r ≤ P.sigma4
        · have h := hsell_iff.mpr ⟨hr3, hr4⟩
          linarith
        · have hr4gt : P.sigma4 < rTotal r := lt_of_not_ge hr4
          rw [P.optPrice_of_ge_sigma4_of_gt (hs34.trans hr4gt) hr4gt.le] at hps
          linarith [P.chiMinus_le_sellRate (rTotal r)]
    · rintro ⟨h2, h3⟩
      have hp_eq := P.optPrice_of_mem_Icc_23 (hs12.trans h2) h2.le h3.le
      have hmem := P.chiZero_mem_Icc (rTotal r)
      rw [← hp_eq] at hmem
      exact ⟨lt_of_le_of_ne hmem.1 fun hs ↦ by have := (hsell_iff.mp hs.symm).1; linarith,
        lt_of_le_of_ne hmem.2 fun hb ↦ by have := (hbuy_iff.mp hb).2; linarith⟩
  rw [P.memberVoC_eq_zero_iff hpi hZHi hZLo hr, hbuy_iff, hsell_iff, hIoo_iff]
  constructor
  · rintro (h1 | h2 | ⟨h23, hc⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨⟨h23.1.le, h23.2.le⟩, hc⟩)
  · rintro (h1 | h2 | ⟨⟨h2le, h3le⟩, hc⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases eq_or_lt_of_le h2le with heq2 | h2lt
      · left
        have hp_r : P.optPrice (rTotal r) = P.buyRate := heq2 ▸ hp_s2
        have hc_d2 : totalCons (P.optMemberCons i r) = P.delta2 i := by
          rw [optMemberCons_def, hp_r, P.delta2_def]
        refine ⟨⟨heq2 ▸ hs12.le, heq2.symm.le⟩, ?_⟩
        rw [← hc, hc_d2]
        exact ⟨P.delta1_le_delta2 i, le_rfl⟩
      · rcases eq_or_lt_of_le h3le with heq3 | h3lt
        · right; left
          have hp_r : P.optPrice (rTotal r) = P.sellRate := heq3.symm ▸ hp_s3
          have hc_d3 : totalCons (P.optMemberCons i r) = P.delta3 i := by
            rw [optMemberCons_def, hp_r, P.delta3_def]
          refine ⟨⟨heq3.symm.le, heq3.symm ▸ hs34.le⟩, ?_⟩
          rw [← hc, hc_d3]
          exact ⟨le_rfl, P.delta3_le_delta4 i⟩
        · exact Or.inr (Or.inr ⟨⟨h2lt, h3lt⟩, hc⟩)

/-- Aggregate-threshold interval characterization of `0 < memberVoC` when aggregate community
demand is strictly antitone on `[π⁻, π⁺]`. -/
theorem memberVoC_pos_iff_of_strictAntiOn {i : ι} {r : ι → ℝ}
    (hpi : P.sellRate < P.buyRate) (hZHi : ∑ j, P.zHi j < P.aggZHi)
    (hZLo : P.aggZLo < ∑ j, P.zLo j)
    (hanti : StrictAntiOn P.aggDemand (Set.Icc P.sellRate P.buyRate))
    (hr : P.CommunityRealizable r) :
    0 < P.memberVoC i r ↔
      ¬ ((rTotal r ∈ Set.Icc P.sigma1 P.sigma2 ∧ r i ∈ Set.Icc (P.delta1 i) (P.delta2 i)) ∨
        (rTotal r ∈ Set.Icc P.sigma3 P.sigma4 ∧ r i ∈ Set.Icc (P.delta3 i) (P.delta4 i)) ∨
        (rTotal r ∈ Set.Icc P.sigma2 P.sigma3 ∧ totalCons (P.optMemberCons i r) = r i)) := by
  have hnonneg := P.memberVoC_nonneg ((P.communityRealizable_iff.mp hr) i)
  rw [← P.memberVoC_eq_zero_iff_of_strictAntiOn hpi hZHi hZLo hanti hr]
  exact ⟨fun hpos hz ↦ absurd hz hpos.ne', fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne)⟩

/-- Strict positivity of `memberVoC` whenever the aggregate import operating envelope binds
strictly (`r_𝒩 < σ_1`). -/
theorem memberVoC_pos_of_lt_sigma1 {i : ι} {r : ι → ℝ} (hZHi : ∑ j, P.zHi j < P.aggZHi)
    (hr : P.CommunityRealizable r) (h1 : rTotal r < P.sigma1) :
    0 < P.memberVoC i r := by
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hdb_feas := P.benchOptCons_isBenchmarkFeasible hri
  rw [isBenchmarkFeasible_iff] at hdb_feas
  have hdecomp :=
    P.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack (r := r) hdb_feas.1
  have h1t : 0 ≤ P.nemPayment (netCons (P.benchOptCons i (r i)) (r i)) -
      P.effRegimePrice (rTotal r) * netCons (P.benchOptCons i (r i)) (r i) :=
    sub_nonneg.mpr (P.mul_le_nemPayment_of_mem_Icc (P.effRegimePrice_mem_Icc (rTotal r)) _)
  have h3t : 0 ≤ ∑ k, P.modulus i k / 2 *
      (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  have h2t : 0 < P.oeAllocationSlack i (rTotal r) (netCons (P.benchOptCons i (r i)) (r i)) := by
    rw [oeAllocationSlack_def, ite_eq_left_iff.mpr fun hn ↦ absurd h1.le hn]
    exact mul_pos (sub_pos.mpr (P.buyRate_lt_chiPlus h1 (P.aggDLo_le_rTotal_add_aggZHi hr)))
      (by linarith [hdb_feas.2.2, P.zHi_lt_aBar_of_lt i hZHi])
  rw [memberVoC_def, benchOptSurplus_def]
  linarith

/-- Strict positivity of `memberVoC` whenever the aggregate export operating envelope binds
strictly (`σ_4 < r_𝒩`). -/
theorem memberVoC_pos_of_gt_sigma4 {i : ι} {r : ι → ℝ} (hZLo : P.aggZLo < ∑ j, P.zLo j)
    (hr : P.CommunityRealizable r) (h4 : P.sigma4 < rTotal r) :
    0 < P.memberVoC i r := by
  have hri : P.MemberRealizable i (r i) := (P.communityRealizable_iff.mp hr) i
  have hdb_feas := P.benchOptCons_isBenchmarkFeasible hri
  rw [isBenchmarkFeasible_iff] at hdb_feas
  have hdecomp :=
    P.benchmarkSurplus_le_memberSurplus_oesAwarePolicy_with_slack (r := r) hdb_feas.1
  have h1t : 0 ≤ P.nemPayment (netCons (P.benchOptCons i (r i)) (r i)) -
      P.effRegimePrice (rTotal r) * netCons (P.benchOptCons i (r i)) (r i) :=
    sub_nonneg.mpr (P.mul_le_nemPayment_of_mem_Icc (P.effRegimePrice_mem_Icc (rTotal r)) _)
  have h3t : 0 ≤ ∑ k, P.modulus i k / 2 *
      (P.benchOptCons i (r i) k - P.optMemberCons i r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hm := (P.modulus_pos i k).le
    positivity
  have h1gt : P.sigma1 < rTotal r :=
    ((P.sigma1_le_sigma2.trans P.sigma2_le_sigma3).trans P.sigma3_le_sigma4).trans_lt h4
  have h2t : 0 < P.oeAllocationSlack i (rTotal r) (netCons (P.benchOptCons i (r i)) (r i)) := by
    rw [oeAllocationSlack_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy (not_le.mpr h1gt),
      ite_eq_left_iff.mpr fun hn ↦ absurd h4.le hn]
    exact mul_pos (sub_pos.mpr (P.chiMinus_lt_sellRate h4 (P.rTotal_add_aggZLo_le_aggDHi hr)))
      (by linarith [hdb_feas.2.1, P.aUnder_lt_zLo_of_lt i hZLo])
  rw [memberVoC_def, benchOptSurplus_def]
  linarith

end CorollaryPositiveVoC

end EnergyCommunity

end Papers.arxiv_2402_17201
