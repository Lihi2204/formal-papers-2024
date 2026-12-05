module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2409_09558.TradeOff

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Statistical Total Variation, Pure Privacy, and Hockey-Stick Link Functions

This module formalizes the link functions expressing statistical total variation distance and pure
$\epsilon$-differential privacy (max-divergence) in terms of the hypothesis testing trade-off
function $T(P, Q)$, together with the foundational theory of the hockey-stick divergence
$H_\gamma(P, Q)$ under standard Lean axioms. Conjugate duality, approximate
$(\epsilon, \delta)$-differential privacy, $f_{\epsilon, \delta}$, and the Rényi link and
Gaussian–Bernoulli separation live in `Papers.«arxiv-2409.09558».ApproxDPLink` and
`Papers.«arxiv-2409.09558».RenyiSeparation`.

## Main declarations

- `Papers.«arxiv-2409.09558».statTV`, `Papers.«arxiv-2409.09558».statTV_eq_sSup_sub`,
  `Papers.«arxiv-2409.09558».statTV_eq_sSup_abs_sub`,
  `Papers.«arxiv-2409.09558».statTV_eq_one_sub_sInf_add_tradeOff`: statistical total variation and
  unconditional minimax testing identity.
- `Papers.«arxiv-2409.09558».tvDPLink`, `Papers.«arxiv-2409.09558».statTV_eq_add_tvDPLink_tradeOff`,
  `Papers.«arxiv-2409.09558».statTV_eq_tvDPLink_tradeOff_iff`,
  `Papers.«arxiv-2409.09558».exists_smooth_prob_tvDPLink_ne_statTV`: derivative-integral link for
  total variation, singular-mass boundary term, and atomless witness.
- `Papers.«arxiv-2409.09558».leftDerivOne`, `Papers.«arxiv-2409.09558».pureDPLink`,
  `Papers.«arxiv-2409.09558».maxDiv_eq_pureDPLink_tradeOff`,
  `Papers.«arxiv-2409.09558».maxDiv_le_ofReal_iff_le_tradeOff`: left derivative at $1$ and pure
  differential privacy link.
- `Papers.«arxiv-2409.09558».hockeyStickDiv`,
  `Papers.«arxiv-2409.09558».hockeyStickDiv_eq_sSup_sub`,
  `Papers.«arxiv-2409.09558».hockeyStickDiv_eq_sSup_testPower`,
  `Papers.«arxiv-2409.09558».isApproxIndistinguishable_iff_hockeyStickDiv_le`,
  `Papers.«arxiv-2409.09558».lipschitzWith_hockeyStickDiv`: hockey-stick divergence and its
  variational, sublevel, and Lipschitz properties.

## Source correspondence

Corresponds to `arXiv:2409.09558v2` (`ht.tex`):
- `ht.tex:106–108` — `statTV`, `tvDPLink`, `statTV_eq_one_sub_sInf_add_tradeOff`,
  `statTV_eq_add_tvDPLink_tradeOff`, `statTV_eq_tvDPLink_tradeOff_iff`,
  `exists_smooth_prob_tvDPLink_ne_statTV`.
- `ht.tex:112–122` — `leftDerivOne`, `IsTradeOffFun.hasDerivWithinAt_Iio_one`, `pureDPLink`,
  `maxDiv_eq_pureDPLink_tradeOff`, `maxDiv_le_ofReal_iff_le_tradeOff`.
- `ht.tex:124–138` — `hockeyStickDiv`, `hockeyStickDiv_eq_sSup_sub`,
  `hockeyStickDiv_eq_sSup_testPower`, `isApproxIndistinguishable_iff_hockeyStickDiv_le`,
  `lipschitzWith_hockeyStickDiv`.
-/

public section

namespace Papers.arxiv_2409_09558

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Statistical total variation distance and minimax trade-off link -/

section StatisticalTotalVariation

/-- Normalized statistical total variation distance $\mathrm{TV}(P, Q) =
\frac{1}{2}\,\mathrm{tvDist}(P, Q)$, taking values in $[0, 1]$ on probability measures. -/
noncomputable def statTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist P Q

/-- Definitional unfolding of `statTV`. -/
lemma statTV_def {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    statTV P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := by rfl

/-- The statistical total variation distance from any measure to itself is zero. -/
@[simp, grind =]
lemma statTV_self {X : Type*} [MeasurableSpace X] (P : Measure X) : statTV P P = 0 := by
  simp [statTV_def]

/-- Symmetry of statistical total variation distance. -/
lemma statTV_comm {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    statTV P Q = statTV Q P := by
  rw [statTV_def, statTV_def, MeasureTheory.tvDist_comm]

/-- Nonnegativity of `statTV`. -/
lemma statTV_nonneg {X : Type*} [MeasurableSpace X] (P Q : Measure X) : 0 ≤ statTV P Q :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- Conversion expressing `MeasureTheory.tvDist` as twice `statTV`. -/
lemma tvDist_eq_two_mul_statTV {X : Type*} [MeasurableSpace X] (P Q : Measure X) :
    MeasureTheory.tvDist P Q = 2 * statTV P Q := by
  rw [statTV_def]; ring

/-- For probability measures $P$ and $Q$, `statTV P Q` is at most $1$. -/
lemma statTV_le_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : statTV P Q ≤ 1 := by
  have hsum := errorSum_npTest_one_zero_eq_one_sub_half_tvDist P Q
  have hnp := isRandomizedTest_npTest P Q 1 (left_mem_Icc.mpr zero_le_one)
  linarith [hnp.testPower_nonneg P, hnp.testPower_le_one Q, statTV_def P Q]

/-- Every measurable event difference $P(A) - Q(A)$ is bounded above by `statTV P Q`. -/
lemma measureReal_sub_le_statTV {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    P.real A - Q.real A ≤ statTV P Q := by
  have hφ : IsRandomizedTest (Aᶜ.indicator (1 : X → ℝ)) := isRandomizedTest_indicator_one hA.compl
  have hle := errorSum_npTest_one_zero_le P Q hφ
  rw [errorSum_npTest_one_zero_eq_one_sub_half_tvDist, ← statTV_def,
    testPower_indicator_one hA.compl, testPower_indicator_one hA.compl,
    probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hle
  linarith

/-- Every measurable event absolute difference $|P(A) - Q(A)|$ is bounded above by `statTV P Q`. -/
lemma abs_measureReal_sub_le_statTV {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ statTV P Q := by
  refine abs_sub_le_iff.mpr ⟨measureReal_sub_le_statTV P Q hA, ?_⟩
  rw [statTV_comm]; exact measureReal_sub_le_statTV Q P hA

private lemma exists_measurableSet_measureReal_sub_eq_statTV {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ B : Set X, MeasurableSet B ∧ P.real B - Q.real B = statTV P Q := by
  let S : Set X := {x | (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal}
  have hS : MeasurableSet S :=
    measurableSet_lt (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
      (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal
  have hφ_eq : npTest P Q 1 0 = S.indicator 1 := by
    ext x; rw [npTest_apply]
    by_cases hlt : (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal
    · rw [ite_eq_left (by simpa using hlt), indicator_of_mem hlt, Pi.one_apply]
    · rw [ite_eq_right (by simpa using hlt), indicator_of_notMem hlt]
      split_ifs <;> rfl
  have hsum := errorSum_npTest_one_zero_eq_one_sub_half_tvDist P Q
  rw [← statTV_def, hφ_eq, testPower_indicator_one hS, testPower_indicator_one hS] at hsum
  refine ⟨Sᶜ, hS.compl, ?_⟩
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS]; linarith

/-- For probability measures $P, Q$, `statTV P Q` equals $\sup_A (P(A) - Q(A))$ over measurable
events $A$. -/
theorem statTV_eq_sSup_sub {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    statTV P Q = sSup ((fun A ↦ P.real A - Q.real A) '' {A | MeasurableSet A}) := by
  obtain ⟨B, hB, hBeq⟩ := exists_measurableSet_measureReal_sub_eq_statTV P Q
  have hg : IsGreatest ((fun A ↦ P.real A - Q.real A) '' {A | MeasurableSet A}) (statTV P Q) :=
    ⟨⟨B, hB, hBeq⟩, by rintro _ ⟨A, hA, rfl⟩; exact measureReal_sub_le_statTV P Q hA⟩
  exact hg.csSup_eq.symm

/-- For probability measures $P, Q$, `statTV P Q` equals $\sup_A |P(A) - Q(A)|$ over measurable
events $A$. -/
theorem statTV_eq_sSup_abs_sub {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    statTV P Q = sSup ((fun A ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) := by
  obtain ⟨B, hB, hBeq⟩ := exists_measurableSet_measureReal_sub_eq_statTV P Q
  have hg : IsGreatest ((fun A ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}) (statTV P Q) := by
    refine ⟨⟨B, hB, ?_⟩, ?_⟩
    · dsimp only; rw [hBeq, abs_of_nonneg (statTV_nonneg P Q)]
    · rintro _ ⟨A, hA, rfl⟩; exact abs_measureReal_sub_le_statTV P Q hA
  exact hg.csSup_eq.symm

/-- **Unconditional Minimax Trade-Off Formula for Total Variation**: for all probability measures
$P, Q$ on any measurable space, $\mathrm{TV}(P, Q) = 1 - \inf_{x \in [0, 1]} (x + T(P, Q)(x))$. -/
theorem statTV_eq_one_sub_sInf_add_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    statTV P Q = 1 - sInf ((fun x ↦ x + tradeOff P Q x) '' Set.Icc 0 1) := by
  let φStar := npTest P Q 1 0
  have hφStar : IsRandomizedTest φStar :=
    isRandomizedTest_npTest P Q 1 (left_mem_Icc.mpr zero_le_one)
  have hmin : IsLeast ((fun x ↦ x + tradeOff P Q x) '' Set.Icc 0 1) (1 - statTV P Q) := by
    refine ⟨⟨testPower φStar P, hφStar.testPower_mem_Icc P, ?_⟩, ?_⟩
    · dsimp only [φStar]
      rw [tradeOff_npTest P Q zero_le_one (left_mem_Icc.mpr zero_le_one),
        errorSum_npTest_one_zero_eq_one_sub_half_tvDist, ← statTV_def]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨φ, hMP, hP, hQ⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q hx
      have hle := errorSum_npTest_one_zero_le P Q (isMostPowerfulTest_iff.mp hMP).1
      rw [errorSum_npTest_one_zero_eq_one_sub_half_tvDist, ← statTV_def, hP, ← hQ] at hle
      exact hle
  rw [hmin.csInf_eq]; ring

/-- Unconditional minimax trade-off formula for `MeasureTheory.tvDist`. -/
theorem tvDist_eq_two_mul_one_sub_sInf_add_tradeOff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    MeasureTheory.tvDist P Q = 2 * (1 - sInf ((fun x ↦ x + tradeOff P Q x) '' Set.Icc 0 1)) := by
  rw [tvDist_eq_two_mul_statTV, statTV_eq_one_sub_sInf_add_tradeOff]

/-- Dominance of trade-off functions reverses the order of statistical total variation distance. -/
theorem statTV_le_of_tradeOff_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Measure X} {P' Q' : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hle : tradeOff P Q ≤ tradeOff P' Q') :
    statTV P' Q' ≤ statTV P Q := by
  rw [statTV_eq_one_sub_sInf_add_tradeOff, statTV_eq_one_sub_sInf_add_tradeOff]
  have hbdd : BddBelow ((fun x ↦ x + tradeOff P Q x) '' Set.Icc 0 1) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact add_nonneg hx.1 (tradeOff_nonneg P Q x)⟩
  have hne : ((fun x ↦ x + tradeOff P' Q' x) '' Set.Icc 0 1).Nonempty :=
    ⟨0 + tradeOff P' Q' 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine sub_le_sub_left (le_csInf hne ?_) 1
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans (add_le_add le_rfl (hle x))

/-- Characterization of $T(P, Q)(0) = 1$ by absolute continuity $Q \ll P$. -/
theorem tradeOff_zero_eq_one_iff_ac {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tradeOff P Q 0 = 1 ↔ Q ≪ P := by
  refine ⟨fun h1 ↦ Measure.AbsolutelyContinuous.mk fun A hA hPA ↦ ?_, fun hQP ↦ ?_⟩
  · have hφ : IsRandomizedTest (A.indicator (1 : X → ℝ)) := isRandomizedTest_indicator_one hA
    have hP0 : testPower (A.indicator 1) P ≤ 0 := by
      rw [testPower_indicator_one hA, measureReal_def, hPA, ENNReal.toReal_zero]
    have hle := tradeOff_le_one_sub_testPower P Q hφ hP0
    rw [h1, testPower_indicator_one hA] at hle
    exact (measureReal_eq_zero_iff (h := measure_ne_top Q A)).mp
      (le_antisymm (by linarith) measureReal_nonneg)
  · refine le_antisymm (tradeOff_le_one P Q 0) ((le_tradeOff_iff P Q ⟨le_rfl, zero_le_one⟩).mpr ?_)
    intro φ hφ hP0
    have hint0 : ∫ x, φ x ∂P = 0 :=
      le_antisymm (by rwa [← testPower_def]) (integral_nonneg hφ.nonneg)
    have haeQ : φ =ᵐ[Q] 0 :=
      hQP.ae_le ((integral_eq_zero_iff_of_nonneg hφ.nonneg (hφ.integrable P)).mp hint0)
    rw [testPower_def, integral_eq_zero_of_ae haeQ, sub_zero]

/-- Characterization of absolute continuity $P \ll Q$ via strict positivity of $T(P, Q)$ on
$[0, 1)$. -/
theorem ac_iff_tradeOff_pos_on_Ico {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    P ≪ Q ↔ ∀ α ∈ Set.Ico 0 1, 0 < tradeOff P Q α := by
  refine ⟨fun hPQ α hα ↦ ?_, fun hpos ↦ Measure.AbsolutelyContinuous.mk fun A hA hQA ↦ ?_⟩
  · refine lt_of_le_of_ne (tradeOff_nonneg P Q α) fun h0 ↦ ?_
    obtain ⟨φ, hMP, hP, hQ⟩ := exists_isMostPowerfulTest_attains_tradeOff P Q ⟨hα.1, hα.2.le⟩
    have hφ : IsRandomizedTest φ := (isMostPowerfulTest_iff.mp hMP).1
    have h1φ : ∫ x, (1 - φ x) ∂Q = 0 := by
      rw [integral_sub (integrable_const 1) (hφ.integrable Q), integral_const, probReal_univ,
        smul_eq_mul, one_mul, ← testPower_def]
      linarith [h0.symm]
    have haeP : (fun x ↦ 1 - φ x) =ᵐ[P] 0 := hPQ.ae_le <|
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hφ.le_one x))
        ((integrable_const 1).sub (hφ.integrable Q))).mp h1φ
    have h1φP : ∫ x, (1 - φ x) ∂P = 0 := integral_eq_zero_of_ae haeP
    rw [integral_sub (integrable_const 1) (hφ.integrable P), integral_const, probReal_univ,
      smul_eq_mul, one_mul, ← testPower_def, hP] at h1φP
    exact hα.2.ne (by linarith)
  · by_contra hPA
    have hPA_pos : 0 < P.real A := ENNReal.toReal_pos hPA (measure_ne_top P A)
    have hPA_le : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have hφ : IsRandomizedTest (Aᶜ.indicator (1 : X → ℝ)) := isRandomizedTest_indicator_one hA.compl
    have hP_le : testPower (Aᶜ.indicator 1) P ≤ 1 - P.real A := by
      rw [testPower_indicator_one hA.compl, probReal_compl_eq_one_sub hA]
    have hQ_eq : 1 - testPower (Aᶜ.indicator 1) Q = 0 := by
      rw [testPower_indicator_one hA.compl, probReal_compl_eq_one_sub hA, measureReal_def, hQA,
        ENNReal.toReal_zero, sub_sub_cancel]
    exact (hpos (1 - P.real A) ⟨by linarith, by linarith⟩).not_ge
      ((tradeOff_le_one_sub_testPower P Q hφ hP_le).trans_eq hQ_eq)

/-! ### Fundamental theorem of calculus for trade-off functions and `tvDPLink` -/

private lemma isTradeOffFun_lipschitzOnWith {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a : ℝ} (ha0 : 0 < a) :
    LipschitzOnWith (Real.toNNReal (1 / a)) f (Set.Icc a 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · simpa [dist_comm] using this y hy x hx (le_of_not_ge hxy)
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (hf.antitone hxy)),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hx0 : 0 < x := ha0.trans_le hx.1
    have hsl := hf.convexOn.slope_mono_adjacent ⟨le_rfl, zero_le_one⟩
      ⟨hx0.le.trans hlt.le, hy.2⟩ hx0 hlt
    rw [sub_zero] at hsl
    have hlow : -(1 / a) ≤ (f x - f 0) / x := by
      have h1 : -(1 / a) ≤ -(1 / x) := neg_le_neg (one_div_le_one_div_of_le ha0 hx.1)
      have h2 : (-1) / x ≤ (f x - f 0) / x :=
        div_le_div_of_nonneg_right (by linarith [hf.nonneg x, hf.le_one 0]) hx0.le
      linarith [show -(1 / x) = (-1) / x by ring]
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hlow.trans hsl)
    linarith

lemma isTradeOffFun_deriv_nonpos {f : ℝ → ℝ} (hf : IsTradeOffFun f) (x : ℝ) :
    deriv f x ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y ≠ x := hy
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf.antitone hlt.le))
        (sub_neg.mpr hlt).le
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf.antitone hgt.le))
        (sub_pos.mpr hgt).le
  · rw [deriv_zero_of_not_differentiableAt hd]

lemma isTradeOffFun_integrableOn_deriv {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    IntegrableOn (deriv f) (Set.Icc 0 1) volume := by
  have hmono : MonotoneOn (-f) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hf.antitoneOn.neg
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    hmono.intervalIntegrable_deriv
  have heq : deriv (-f) = -deriv f := by ext x; exact deriv.neg
  rw [heq] at hint; simpa using hint.neg

lemma isTradeOffFun_setIntegral_deriv_Ioo {f : ℝ → ℝ} (hf : IsTradeOffFun f)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ x in Set.Ioo a b, deriv f x = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hb_pos : 0 < b := hlt
    have hint_Ioo : IntegrableOn (deriv f) (Set.Ioo 0 b) volume :=
      (isTradeOffFun_integrableOn_deriv hf).mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb1))
    let seq : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
    have hseq_lt : ∀ n, seq n < b := fun n ↦
      div_lt_self hb_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.mul h1
    have hstep : ∀ n, ∫ x in Set.Ioo (seq n) b, deriv f x = f b - f (seq n) := fun n ↦ by
      have hlip := (isTradeOffFun_lipschitzOnWith hf (hseq_pos n)).mono (Icc_subset_Icc_right hb1)
      rw [← uIcc_of_le (hseq_lt n).le] at hlip
      have hftc := hlip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
      rwa [intervalIntegral.integral_of_le (hseq_lt n).le, integral_Ioc_eq_integral_Ioo] at hftc
    have hdom : ∀ n, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 b),
        ‖(Set.Ioo (seq n) b).indicator (deriv f) x‖ ≤ |deriv f x| := fun n ↦
      ae_of_all _ fun x ↦ by by_cases hx : x ∈ Set.Ioo (seq n) b <;> simp [hx]
    have hae_lim : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 b),
        Tendsto (fun n ↦ (Set.Ioo (seq n) b).indicator (deriv f) x) atTop (𝓝 (deriv f x)) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun x hx ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hseq_tendsto).2 x hx.1] with n hn
      have hmem : x ∈ Set.Ioo (seq n) b := ⟨hn, hx.2⟩
      exact (indicator_of_mem hmem (deriv f)).symm
    have hint_lim := tendsto_integral_of_dominated_convergence (fun x ↦ |deriv f x|)
      (fun n ↦ ((measurable_deriv f).indicator measurableSet_Ioo).aestronglyMeasurable)
      hint_Ioo.norm hdom hae_lim
    have hint_eq : ∀ n, ∫ x in Set.Ioo 0 b, (Set.Ioo (seq n) b).indicator (deriv f) x =
        f b - f (seq n) := fun n ↦ by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo_left (hseq_pos n).le), hstep n]
    simp_rw [hint_eq] at hint_lim
    exact tendsto_nhds_unique hint_lim
      (tendsto_const_nhds.sub (hf.continuous.tendsto 0 |>.comp hseq_tendsto))
  · have hlip := (isTradeOffFun_lipschitzOnWith hf ha_pos).mono (Icc_subset_Icc_right hb1)
    rw [← uIcc_of_le hab] at hlip
    have hftc := hlip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc

/-- The total-variation derivative-integral link functional
$d_{\mathrm{TV}}(f) = \frac{1}{2}\int_0^1 |1 + f'(x)|\,dx$. -/
noncomputable def tvDPLink (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Set.Ioo 0 1, |1 + deriv f x|

/-- Definitional unfolding of `tvDPLink`. -/
lemma tvDPLink_def (f : ℝ → ℝ) :
    tvDPLink f = (1 / 2 : ℝ) * ∫ x in Set.Ioo 0 1, |1 + deriv f x| := by rfl

/-- Exact convex-analytic evaluation of `tvDPLink f` for any trade-off function $f$. -/
theorem tvDPLink_eq_of_isTradeOffFun {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tvDPLink f = (f 0 - 1) / 2 + (1 - sInf ((fun x ↦ x + f x) '' Set.Icc 0 1)) := by
  let g : ℝ → ℝ := fun x ↦ x + f x
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_id.add hf.continuousOn
  have hg_conv : ConvexOn ℝ (Set.Icc 0 1) g := (convexOn_id (convex_Icc 0 1)).add hf.convexOn
  obtain ⟨xStar, hxStar, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hg_cont
  have hsInf : sInf (g '' Set.Icc 0 1) = xStar + f xStar :=
    IsLeast.csInf_eq ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  have hint_deriv : IntegrableOn (deriv f) (Set.Ioo 0 1) volume :=
    (isTradeOffFun_integrableOn_deriv hf).mono_set Ioo_subset_Icc_self
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := by simp)
  have hint_abs : IntegrableOn (fun x ↦ |1 + deriv f x|) (Set.Ioo 0 1) volume :=
    (hint_const.add hint_deriv).norm
  have hae_diff : ∀ᵐ x ∂volume, x ∈ Set.Icc 0 1 → DifferentiableAt ℝ f x :=
    hf.convexOn.ae_differentiableAt_of_mem
  have hleft : ∫ x in Set.Ioo 0 xStar, |1 + deriv f x| = f 0 - (xStar + f xStar) := by
    have hcongr : ∫ x in Set.Ioo 0 xStar, |1 + deriv f x| =
        ∫ x in Set.Ioo 0 xStar, (-1 - deriv f x) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hae_diff] with x hx hmem
      have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2.le.trans hxStar.2⟩
      have hdg : HasDerivAt g (1 + deriv f x) x := (hasDerivAt_id x).add (hx hx_icc).hasDerivAt
      have hsl := hg_conv.le_slope_of_hasDerivAt hx_icc hxStar hmem.2 hdg
      have hle0 : slope g x xStar ≤ 0 := by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin hx_icc))
          (sub_pos.mpr hmem.2).le
      rw [abs_of_nonpos (hsl.trans hle0)]; ring
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Ioo 0 xStar) volume :=
      integrableOn_const (hs := by simp)
    have hint2 : IntegrableOn (deriv f) (Set.Ioo 0 xStar) volume :=
      hint_deriv.mono_set (Ioo_subset_Ioo_right hxStar.2)
    rw [hcongr, show (fun x ↦ -1 - deriv f x) = (fun x ↦ (-1 : ℝ) - deriv f x) from rfl,
      integral_sub hint1 hint2, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hxStar.1, smul_eq_mul,
      isTradeOffFun_setIntegral_deriv_Ioo hf le_rfl hxStar.1 hxStar.2]
    ring
  have hright : ∫ x in Set.Ioo xStar 1, |1 + deriv f x| = 1 - (xStar + f xStar) := by
    have hcongr : ∫ x in Set.Ioo xStar 1, |1 + deriv f x| =
        ∫ x in Set.Ioo xStar 1, (1 + deriv f x) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hae_diff] with x hx hmem
      have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxStar.1.trans hmem.1.le, hmem.2.le⟩
      have hdg : HasDerivAt g (1 + deriv f x) x := (hasDerivAt_id x).add (hx hx_icc).hasDerivAt
      have hsl := hg_conv.slope_le_of_hasDerivAt hxStar hx_icc hmem.1 hdg
      have hge0 : 0 ≤ slope g xStar x := by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hmin hx_icc)) (sub_pos.mpr hmem.1).le
      exact abs_of_nonneg (hge0.trans hsl)
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo xStar 1) volume :=
      integrableOn_const (hs := by simp)
    have hint2 : IntegrableOn (deriv f) (Set.Ioo xStar 1) volume :=
      hint_deriv.mono_set (Ioo_subset_Ioo_left hxStar.1)
    rw [hcongr, integral_add hint1 hint2, setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxStar.2), smul_eq_mul, mul_one,
      isTradeOffFun_setIntegral_deriv_Ioo hf hxStar.1 hxStar.2 le_rfl, hf.apply_one]
    ring
  have hsplit : ∫ x in Set.Ioo 0 1, |1 + deriv f x| =
      (∫ x in Set.Ioo 0 xStar, |1 + deriv f x|) + ∫ x in Set.Ioo xStar 1, |1 + deriv f x| := by
    have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 xStar ∪ Set.Ioc xStar 1 :=
      (Ioc_union_Ioc_eq_Ioc hxStar.1 hxStar.2).symm
    have hdisj : Disjoint (Set.Ioc 0 xStar) (Set.Ioc xStar 1) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ hx2.1.not_ge hx1.2
    have hint_ioc : IntegrableOn (fun x ↦ |1 + deriv f x|) (Set.Ioc 0 1) volume :=
      hint_abs.congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [← integral_Ioc_eq_integral_Ioo, hunion,
      setIntegral_union hdisj measurableSet_Ioc (hint_ioc.mono_set (Ioc_subset_Ioc_right hxStar.2))
        (hint_ioc.mono_set (Ioc_subset_Ioc_left hxStar.1)),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  rw [tvDPLink_def, hsplit, hleft, hright, ← hsInf]; ring

/-- **Exact Total Variation Derivative-Integral Identity**: for all probability measures $P, Q$ on
any measurable space,
$\mathrm{TV}(P, Q) = \frac{1 - T(P, Q)(0)}{2} + d_{\mathrm{TV}}(T(P, Q))$. -/
theorem statTV_eq_add_tvDPLink_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    statTV P Q = (1 - tradeOff P Q 0) / 2 + tvDPLink (tradeOff P Q) := by
  rw [tvDPLink_eq_of_isTradeOffFun (isTradeOffFun_tradeOff P Q),
    statTV_eq_one_sub_sInf_add_tradeOff]
  ring

/-- The unadjusted derivative-integral formula $\mathrm{TV}(P, Q) = d_{\mathrm{TV}}(T(P, Q))$ holds
if and only if $Q \ll P$. -/
theorem statTV_eq_tvDPLink_tradeOff_iff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    statTV P Q = tvDPLink (tradeOff P Q) ↔ Q ≪ P := by
  rw [statTV_eq_add_tvDPLink_tradeOff, ← tradeOff_zero_eq_one_iff_ac]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩

/-- Under absolute continuity $Q \ll P$, $\mathrm{TV}(P, Q) = d_{\mathrm{TV}}(T(P, Q))$. -/
theorem statTV_eq_tvDPLink_tradeOff_of_ac {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    statTV P Q = tvDPLink (tradeOff P Q) :=
  (statTV_eq_tvDPLink_tradeOff_iff P Q).mpr hQP

/-- **Atomless Lebesgue-Density Counterexample to Unconditional `tvDPLink` Equality**: for
$P = \mathrm{Unif}(0, 1)$ and $Q = \mathrm{Unif}(2, 3)$ on $\mathbb{R}$, $T(P, Q) = 0$ and
$d_{\mathrm{TV}}(T(P, Q)) = \frac{1}{2}$, whereas $\mathrm{TV}(P, Q) = 1$. -/
theorem exists_smooth_prob_tvDPLink_ne_statTV :
    ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MeasureTheory.NullSingletonClass P ∧ MeasureTheory.NullSingletonClass Q ∧
      P ≪ volume ∧ Q ≪ volume ∧
      tradeOff P Q = 0 ∧ tvDPLink (tradeOff P Q) = 1 / 2 ∧ statTV P Q = 1 ∧
      tvDPLink (tradeOff P Q) ≠ statTV P Q := by
  let P : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let Q : Measure ℝ := volume.restrict (Set.Ioo 2 3)
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hP_atoms : MeasureTheory.NullSingletonClass P :=
    ⟨fun x ↦ by rw [Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null inter_subset_left (measure_singleton x)]⟩
  have hQ_atoms : MeasureTheory.NullSingletonClass Q :=
    ⟨fun x ↦ by rw [Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null inter_subset_left (measure_singleton x)]⟩
  have htrade : tradeOff P Q = 0 := by
    ext α; refine le_antisymm ?_ (tradeOff_nonneg P Q α)
    rw [← tradeOff_unitClamp]
    have hφ : IsRandomizedTest ((Set.Ioo (2 : ℝ) 3).indicator (1 : ℝ → ℝ)) :=
      isRandomizedTest_indicator_one measurableSet_Ioo
    have hdisj : Set.Ioo (2 : ℝ) 3 ∩ Set.Ioo 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h2, -⟩, ⟨-, h1⟩⟩; linarith
    have hP0 : testPower ((Set.Ioo (2 : ℝ) 3).indicator 1) P ≤ unitClamp α := by
      rw [testPower_indicator_one measurableSet_Ioo, measureReal_def,
        Measure.restrict_apply measurableSet_Ioo, hdisj, measure_empty, ENNReal.toReal_zero]
      exact unitClamp_nonneg α
    have hQ1 : 1 - testPower ((Set.Ioo (2 : ℝ) 3).indicator 1) Q = 0 := by
      rw [testPower_indicator_one measurableSet_Ioo, measureReal_def,
        Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]; norm_num
    exact (tradeOff_le_one_sub_testPower P Q hφ hP0).trans_eq hQ1
  have hlink : tvDPLink (tradeOff P Q) = 1 / 2 := by
    rw [htrade, tvDPLink_eq_of_isTradeOffFun isTradeOffFun_zero]
    have hsInf : sInf ((fun x : ℝ ↦ x + (0 : ℝ → ℝ) x) '' Set.Icc 0 1) = 0 :=
      IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
        by rintro _ ⟨x, hx, rfl⟩; simpa using hx.1⟩
    rw [hsInf]; norm_num
  have htv : statTV P Q = 1 := by rw [statTV_eq_add_tvDPLink_tradeOff, hlink, htrade]; norm_num
  exact ⟨P, Q, hP_prob, hQ_prob, hP_atoms, hQ_atoms,
    Measure.restrict_le_self.absolutelyContinuous, Measure.restrict_le_self.absolutelyContinuous,
    htrade, hlink, htv, by rw [hlink, htv]; norm_num⟩

end StatisticalTotalVariation

/-! ### Left derivative at $1$, pure differential privacy link, and max-divergence -/

section PureDifferentialPrivacy

/-- The secant-supremum left derivative $f'(1^-) = \sup_{x \in [0, 1)} \frac{-f(x)}{1 - x}$ of a
function $f$ at $1$. -/
noncomputable def leftDerivOne (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ -f x / (1 - x)) '' Set.Ico 0 1)

/-- Definitional unfolding of `leftDerivOne`. -/
lemma leftDerivOne_def (f : ℝ → ℝ) :
    leftDerivOne f = sSup ((fun x ↦ -f x / (1 - x)) '' Set.Ico 0 1) := by rfl

/-- Every trade-off function $f$ admits a left derivative at $1$ equal to `leftDerivOne f`. -/
theorem IsTradeOffFun.hasDerivWithinAt_Iio_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    HasDerivWithinAt f (leftDerivOne f) (Set.Iio 1) 1 := by
  have hmono : MonotoneOn (slope f 1) (Set.Ico 0 1) := by
    have hm := hf.convexOn.monotoneOn_slope_lt ⟨zero_le_one, le_rfl⟩
    have hset : {y ∈ Set.Icc (0 : ℝ) 1 | y < 1} = Set.Ico 0 1 := by
      ext y; simp only [mem_ofPred_eq, mem_Ico]
      exact ⟨fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.le⟩, h1⟩⟩
    rwa [hset] at hm
  have hsl_eq : Set.EqOn (slope f 1) (fun x ↦ -f x / (1 - x)) (Set.Ico 0 1) := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx1 : x - 1 ≠ 0 := (sub_neg.mpr hx.2).ne
    rw [slope_def_field, hf.apply_one]; field_simp [h1x, hx1]; ring
  have hbdd : BddAbove (slope f 1 '' Set.Ico 0 1) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; rw [hsl_eq hx]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf.nonneg x)) (sub_pos.mpr hx.2).le⟩
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ico 0 1 := Ioo_subset_Ico_self
  have htend_Ioo : Tendsto (slope f 1) (𝓝[<] 1) (𝓝 (sSup (slope f 1 '' Set.Ioo 0 1))) :=
    (hmono.mono hsub).tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr zero_lt_one)
      (hbdd.mono (image_mono hsub))
  have hsup_eq : sSup (slope f 1 '' Set.Ioo 0 1) = sSup (slope f 1 '' Set.Ico 0 1) := by
    refine hmono.csSup_eq_of_subset_of_forall_exists_le hbdd hsub ?_
    rintro y ⟨hy0, hy1⟩; exact ⟨(y + 1) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [mem_Iio, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self]
  rw [leftDerivOne_def, ← hsl_eq.image_eq, ← hsup_eq]; exact htend_Ioo

/-- For any trade-off function $f$, `derivWithin f (Set.Iio 1) 1` equals `leftDerivOne f`. -/
theorem IsTradeOffFun.derivWithin_Iio_one {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    derivWithin f (Set.Iio 1) 1 = leftDerivOne f :=
  hf.hasDerivWithinAt_Iio_one.derivWithin (uniqueDiffWithinAt_Iio 1)

/-- For any trade-off function $f$, `-derivWithin f (Set.Iio 1) 1` equals
$\inf_{x \in [0, 1)} \frac{f(x)}{1 - x}$. -/
theorem IsTradeOffFun.neg_derivWithin_Iio_one_eq_sInf {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    -derivWithin f (Set.Iio 1) 1 = sInf ((fun x ↦ f x / (1 - x)) '' Set.Ico 0 1) := by
  rw [hf.derivWithin_Iio_one, leftDerivOne_def]
  let Spos := (fun x ↦ f x / (1 - x)) '' Set.Ico 0 1
  let Sneg := (fun x ↦ -f x / (1 - x)) '' Set.Ico 0 1
  have hne_pos : Spos.Nonempty := ⟨f 0 / (1 - 0), 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hne_neg : Sneg.Nonempty := ⟨-f 0 / (1 - 0), 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hbdd_pos : BddBelow Spos := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hf.nonneg x) (sub_pos.mpr hx.2).le⟩
  have hbdd_neg : BddAbove Sneg := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf.nonneg x)) (sub_pos.mpr hx.2).le⟩
  refine le_antisymm (le_csInf hne_pos ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hle : -f x / (1 - x) ≤ sSup Sneg := le_csSup hbdd_neg ⟨x, hx, rfl⟩
    dsimp only at hle ⊢; linarith [show -f x / (1 - x) = -(f x / (1 - x)) by ring]
  · have hle : sSup Sneg ≤ -sInf Spos := csSup_le hne_neg fun _ ⟨x, hx, heq⟩ ↦ by
      subst heq
      have hge : sInf Spos ≤ f x / (1 - x) := csInf_le hbdd_pos ⟨x, hx, rfl⟩
      linarith [show -f x / (1 - x) = -(f x / (1 - x)) by ring]
    linarith

/-- For any trade-off function $f$, `derivWithin f (Set.Iio 1) 1` lies in $[-1, 0]$. -/
theorem IsTradeOffFun.derivWithin_Iio_one_mem_Icc {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    derivWithin f (Set.Iio 1) 1 ∈ Set.Icc (-1 : ℝ) 0 := by
  have hneg : -derivWithin f (Set.Iio 1) 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hf.neg_derivWithin_Iio_one_eq_sInf]
    have hne : ((fun x ↦ f x / (1 - x)) '' Set.Ico 0 1).Nonempty :=
      ⟨f 0 / (1 - 0), 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
    have hlb : ∀ z ∈ (fun x ↦ f x / (1 - x)) '' Set.Ico 0 1, 0 ≤ z := by
      rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hf.nonneg x) (sub_pos.mpr hx.2).le
    exact ⟨le_csInf hne hlb,
      (csInf_le ⟨0, hlb⟩ ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩).trans (by simpa using hf.le_one 0)⟩
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- The pure differential privacy link function
$d_\infty(f) = (-\log(-f'(1^-)))^+ \in [0, \infty]$ defined via the left derivative at $1$. -/
noncomputable def pureDPLink (f : ℝ → ℝ) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal (-derivWithin f (Set.Iio 1) 1))).toENNReal

/-- Definitional unfolding of `pureDPLink`. -/
lemma pureDPLink_def (f : ℝ → ℝ) :
    pureDPLink f =
      (-ENNReal.log (ENNReal.ofReal (-derivWithin f (Set.Iio 1) 1))).toENNReal := by rfl

lemma ereal_toENNReal_le_iff {z : EReal} {c : ℝ≥0∞} :
    z.toENNReal ≤ c ↔ z ≤ (c : EReal) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using EReal.toENNReal_le_toENNReal h⟩
  rcases le_total z 0 with hz | hz
  · exact hz.trans (EReal.coe_ennreal_nonneg c)
  · rwa [← EReal.coe_toENNReal hz, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- For any trade-off function $f$ and $\epsilon \ge 0$, $d_\infty(f) \le \epsilon$ if and only if
$e^{-\epsilon}(1 - \alpha) \le f(\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem pureDPLink_le_ofReal_iff {f : ℝ → ℝ} (hf : IsTradeOffFun f) {ε : ℝ} (hε : 0 ≤ ε) :
    pureDPLink f ≤ ENNReal.ofReal ε ↔
      ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - α) ≤ f α := by
  let s : ℝ := -derivWithin f (Set.Iio 1) 1
  have hs_nonneg : 0 ≤ s := by linarith [hf.derivWithin_Iio_one_mem_Icc.2]
  have hcoe : ((ENNReal.ofReal ε : ℝ≥0∞) : EReal) = (ε : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hε]
  have hlog_iff : pureDPLink f ≤ ENNReal.ofReal ε ↔ Real.exp (-ε) ≤ s := by
    rw [pureDPLink_def, ereal_toENNReal_le_iff, hcoe, EReal.neg_le, ← EReal.coe_neg]
    change ((-ε : ℝ) : EReal) ≤ ENNReal.log (ENNReal.ofReal s) ↔ Real.exp (-ε) ≤ s
    rw [← EReal.expOrderIso.le_iff_le, EReal.expOrderIso_apply, EReal.expOrderIso_apply,
      EReal.exp_coe, ENNReal.exp_log, ENNReal.ofReal_le_ofReal_iff hs_nonneg]
  rw [hlog_iff]
  change Real.exp (-ε) ≤ -derivWithin f (Set.Iio 1) 1 ↔ _
  rw [hf.neg_derivWithin_Iio_one_eq_sInf]
  have hne : ((fun x ↦ f x / (1 - x)) '' Set.Ico 0 1).Nonempty :=
    ⟨f 0 / (1 - 0), 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hbdd : BddBelow ((fun x ↦ f x / (1 - x)) '' Set.Ico 0 1) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact div_nonneg (hf.nonneg x) (sub_pos.mpr hx.2).le⟩
  rw [le_csInf_iff hbdd hne]
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · simp [hf.apply_one]
    · exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (h _ ⟨α, ⟨hα.1, hlt⟩, rfl⟩)
  · rintro _ ⟨α, hα, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hα.2)).mpr (h α ⟨hα.1, hα.2.le⟩)

/-- **Pure Differential Privacy Trade-Off Characterization**: for probability measures $P, Q$ and
$\epsilon \ge 0$, $D_\infty(P \Vert Q) \le \epsilon$ if and only if
$e^{-\epsilon}(1 - \alpha) \le T(P, Q)(\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem maxDiv_le_ofReal_iff_le_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.maxDiv P Q ≤ ENNReal.ofReal ε ↔
      ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - α) ≤ tradeOff P Q α := by
  rw [InformationTheory.maxDiv_le_ofReal_iff hε]
  refine ⟨fun hdom α hα ↦ (le_tradeOff_iff P Q hα).mpr fun φ hφ hP ↦ ?_, fun htr ↦ ?_⟩
  · let ψ : X → ℝ := fun x ↦ 1 - φ x
    have hψ : IsRandomizedTest ψ := isRandomizedTest_iff.mpr
      ⟨measurable_const.sub hφ.measurable,
        fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x), sub_le_self 1 (hφ.nonneg x)⟩⟩
    have hfin : (ENNReal.ofReal (Real.exp ε) • Q) univ < ∞ := by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)
    have htop : (∫⁻ x, ENNReal.ofReal (ψ x) ∂(ENNReal.ofReal (Real.exp ε) • Q)) ≠ ∞ := by
      refine (lt_of_le_of_lt ?_ hfin).ne
      exact (lintegral_mono (μ := ENNReal.ofReal (Real.exp ε) • Q)
        fun x ↦ ENNReal.ofReal_le_one.mpr (hψ.le_one x)).trans_eq (by simp)
    have h1 := ENNReal.toReal_mono htop (lintegral_mono' hdom le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal (hψ.integrable P) (ae_of_all _ hψ.nonneg),
      lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hψ.integrable Q) (ae_of_all _ hψ.nonneg),
      ← ENNReal.ofReal_mul (Real.exp_nonneg ε),
      ENNReal.toReal_ofReal (integral_nonneg hψ.nonneg),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg ε) (integral_nonneg hψ.nonneg))] at h1
    have hexpand : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        ∫ x, ψ x ∂μ = 1 - testPower φ μ := fun μ _ ↦ by
      rw [integral_sub (integrable_const 1) (hφ.integrable μ), integral_const, probReal_univ,
        smul_eq_mul, one_mul, ← testPower_def]
    rw [hexpand P, hexpand Q] at h1
    have hmul := mul_le_mul_of_nonneg_left ((sub_le_sub_left hP 1).trans h1) (Real.exp_nonneg (-ε))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  · refine Measure.le_iff.mpr fun A hA ↦ ?_
    have hφ : IsRandomizedTest (Aᶜ.indicator (1 : X → ℝ)) := isRandomizedTest_indicator_one hA.compl
    have hPA_mem : 1 - P.real A ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((measureReal_mono (subset_univ A)).trans_eq probReal_univ),
        sub_le_self 1 measureReal_nonneg⟩
    have hPφ : testPower (Aᶜ.indicator 1) P ≤ 1 - P.real A := by
      rw [testPower_indicator_one hA.compl, probReal_compl_eq_one_sub hA]
    have hlow := (htr (1 - P.real A) hPA_mem).trans (tradeOff_le_one_sub_testPower P Q hφ hPφ)
    rw [testPower_indicator_one hA.compl, probReal_compl_eq_one_sub hA, sub_sub_cancel,
      sub_sub_cancel] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg ε)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have hofReal := ENNReal.ofReal_le_ofReal hmul
    rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal,
      ← smul_eq_mul, ← smul_apply] at hofReal

private lemma ennreal_eq_of_forall_le_ofReal_iff {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 0 ≤ c → (a ≤ ENNReal.ofReal c ↔ b ≤ ENNReal.ofReal c)) : a = b := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne b ∞ with rfl | hb
    · exact le_top
    · exact ((h b.toReal ENNReal.toReal_nonneg).mpr (ENNReal.ofReal_toReal hb).symm.le).trans_eq
        (ENNReal.ofReal_toReal hb)
  · rcases eq_or_ne a ∞ with rfl | ha
    · exact le_top
    · exact ((h a.toReal ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal ha).symm.le).trans_eq
        (ENNReal.ofReal_toReal ha)

/-- **Pure Differential Privacy Link Theorem**: for all probability measures $P, Q$ on any
measurable space, $D_\infty(P \Vert Q) = d_\infty(T(P, Q)) = (-\log(-T(P, Q)'(1^-)))^+$. -/
theorem maxDiv_eq_pureDPLink_tradeOff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    InformationTheory.maxDiv P Q = pureDPLink (tradeOff P Q) :=
  ennreal_eq_of_forall_le_ofReal_iff fun c hc ↦
    (maxDiv_le_ofReal_iff_le_tradeOff P Q (ε := c) hc).trans
      (pureDPLink_le_ofReal_iff (isTradeOffFun_tradeOff P Q) (ε := c) hc).symm

/-- Symmetric pure $(\epsilon, 0)$-indistinguishability of probability measures $P, Q$ is
equivalent to $e^{-\epsilon}(1 - \alpha) \le T(P, Q)(\alpha)$ and
$e^{-\epsilon}(1 - \alpha) \le T(Q, P)(\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem isApproxIndistinguishable_zero_iff_le_tradeOff {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε 0 P Q ↔
      (∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - α) ≤ tradeOff P Q α) ∧
        ∀ α ∈ Set.Icc 0 1, Real.exp (-ε) * (1 - α) ≤ tradeOff Q P α := by
  rw [← maxDiv_le_ofReal_iff_le_tradeOff P Q hε, ← maxDiv_le_ofReal_iff_le_tradeOff Q P hε,
    InformationTheory.maxDiv_le_ofReal_iff hε, InformationTheory.maxDiv_le_ofReal_iff hε,
    InformationTheory.isApproxIndistinguishable_iff_forall]
  refine ⟨fun h ↦ ⟨Measure.le_iff.mpr fun E hE ↦ ?_, Measure.le_iff.mpr fun E hE ↦ ?_⟩,
    fun ⟨h1, h2⟩ E hE ↦ ⟨?_, ?_⟩⟩
  · have h1E := ENNReal.ofReal_le_ofReal (by simpa using (h E hE).1)
    rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at h1E
  · have h2E := ENNReal.ofReal_le_ofReal (by simpa using (h E hE).2)
    rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at h2E
  · have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E))
      (Measure.le_iff.mp h1 E hE)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), Measure.real] using hle
  · have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P E))
      (Measure.le_iff.mp h2 E hE)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), Measure.real] using hle

end PureDifferentialPrivacy

/-! ### Hockey-stick divergence, $D_\infty^\delta$, conjugate duality, and $f_{\epsilon, \delta}$ -/

section ApproximateDifferentialPrivacy

/-- The **hockey-stick divergence** $H_\gamma(P, Q) = \int \max(p - \gamma q, 0)\,d(P + Q)$, defined
for arbitrary measures $P, Q$ via Radon–Nikodym densities with respect to $P + Q$. -/
noncomputable def hockeyStickDiv {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) : ℝ :=
  ∫ x, max ((P.rnDeriv (P + Q) x).toReal - γ * (Q.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q)

/-- Definitional unfolding of `hockeyStickDiv`. -/
lemma hockeyStickDiv_def {X : Type*} [MeasurableSpace X] (γ : ℝ) (P Q : Measure X) :
    hockeyStickDiv γ P Q =
      ∫ x, max ((P.rnDeriv (P + Q) x).toReal - γ * (Q.rnDeriv (P + Q) x).toReal) 0 ∂(P + Q) := by
  rfl

/-- Nonnegativity of `hockeyStickDiv`. -/
lemma hockeyStickDiv_nonneg {X : Type*} [MeasurableSpace X] (γ : ℝ) (P Q : Measure X) :
    0 ≤ hockeyStickDiv γ P Q :=
  integral_nonneg fun _ ↦ le_max_right _ _

private lemma integrable_hockeyStick_integrand {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable
      (fun x ↦ max ((P.rnDeriv (P + Q) x).toReal - γ * (Q.rnDeriv (P + Q) x).toReal) 0)
      (P + Q) :=
  (Measure.integrable_toReal_rnDeriv.sub
    (Measure.integrable_toReal_rnDeriv.const_mul γ)).sup (integrable_const 0)

/-- For a probability measure $P$, finite measure $Q$, and $\gamma \ge 0$,
$H_\gamma(P, Q) \le 1$. -/
lemma hockeyStickDiv_le_one {X : Type*} [MeasurableSpace X] {γ : ℝ} (hγ : 0 ≤ γ)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q ≤ 1 := by
  have hp : ∫ x, (P.rnDeriv (P + Q) x).toReal ∂(P + Q) = 1 := by
    rw [Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Q),
      probReal_univ]
  rw [hockeyStickDiv_def, ← hp]
  refine integral_mono (integrable_hockeyStick_integrand γ P Q)
    Measure.integrable_toReal_rnDeriv fun x ↦ max_le ?_ ENNReal.toReal_nonneg
  linarith [mul_nonneg hγ (ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) x))]

lemma exists_measurableSet_hockeyStickDiv {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (∃ Ω : Set X, MeasurableSet Ω ∧ P.real Ω - γ * Q.real Ω = hockeyStickDiv γ P Q) ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P - γ * testPower φ Q ≤ hockeyStickDiv γ P Q := by
  let p : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let q : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  let ΩStar : Set X := {x | γ * q x ≤ p x}
  have hΩStar : MeasurableSet ΩStar :=
    measurableSet_le (measurable_const.mul (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal)
      (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
  have hpow : ∀ φ, IsRandomizedTest φ →
      testPower φ P - γ * testPower φ Q = ∫ x, φ x * (p x - γ * q x) ∂(P + Q) := fun φ hφ ↦ by
    have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hacQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
    have hP : testPower φ P = ∫ x, φ x * p x ∂(P + Q) := by
      rw [testPower_def, ← integral_toReal_rnDeriv_mul hacP]; congr 1 with x; ring
    have hQ : testPower φ Q = ∫ x, φ x * q x ∂(P + Q) := by
      rw [testPower_def, ← integral_toReal_rnDeriv_mul hacQ]; congr 1 with x; ring
    have hint1 : Integrable (fun x ↦ φ x * p x) (P + Q) :=
      ((integrable_toReal_rnDeriv_mul_iff hacP).mpr (hφ.integrable P)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hint2 : Integrable (fun x ↦ φ x * q x) (P + Q) :=
      ((integrable_toReal_rnDeriv_mul_iff hacQ).mpr (hφ.integrable Q)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hP, hQ, ← integral_const_mul, ← integral_sub hint1 (hint2.const_mul γ)]
    congr 1 with x; ring
  refine ⟨⟨ΩStar, hΩStar, ?_⟩, fun φ hφ ↦ ?_⟩
  · have h1 := hpow (ΩStar.indicator 1) (isRandomizedTest_indicator_one hΩStar)
    rw [testPower_indicator_one hΩStar, testPower_indicator_one hΩStar] at h1
    rw [h1, hockeyStickDiv_def]; congr 1 with x
    by_cases hx : x ∈ ΩStar
    · rw [indicator_of_mem hx, Pi.one_apply, one_mul, max_eq_left (sub_nonneg.mpr hx)]
    · rw [indicator_of_notMem hx, zero_mul, max_eq_right (sub_nonpos.mpr (not_le.mp hx).le)]
  · rw [hpow φ hφ, hockeyStickDiv_def]
    have hm1 := (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
    have hm2 := (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal
    have hint_diff : Integrable (fun x ↦ p x - γ * q x) (P + Q) :=
      Measure.integrable_toReal_rnDeriv.sub (Measure.integrable_toReal_rnDeriv.const_mul γ)
    have hint_lhs : Integrable (fun x ↦ φ x * (p x - γ * q x)) (P + Q) :=
      hint_diff.norm.mono'
        (hφ.measurable.mul (hm1.sub (measurable_const.mul hm2))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg x)]
          exact mul_le_of_le_one_left (abs_nonneg (p x - γ * q x)) (hφ.le_one x))
    refine integral_mono hint_lhs (integrable_hockeyStick_integrand γ P Q) fun x ↦ ?_
    calc
      φ x * (p x - γ * q x) ≤ φ x * max (p x - γ * q x) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hφ.nonneg x)
      _ ≤ 1 * max (p x - γ * q x) 0 :=
        mul_le_mul_of_nonneg_right (hφ.le_one x) (le_max_right _ _)
      _ = max (p x - γ * q x) 0 := one_mul _

/-- Event-supremum representation $H_\gamma(P, Q) = \sup_\Omega (P(\Omega) - \gamma Q(\Omega))$. -/
theorem hockeyStickDiv_eq_sSup_sub {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q =
      sSup ((fun Ω ↦ P.real Ω - γ * Q.real Ω) '' {Ω | MeasurableSet Ω}) := by
  obtain ⟨⟨Ω, hΩ, hΩeq⟩, hbound⟩ := exists_measurableSet_hockeyStickDiv γ P Q
  have hg : IsGreatest ((fun Ω ↦ P.real Ω - γ * Q.real Ω) '' {Ω | MeasurableSet Ω})
      (hockeyStickDiv γ P Q) :=
    ⟨⟨Ω, hΩ, hΩeq⟩, fun _ ⟨A, hA, heq⟩ ↦ heq ▸ by
      simpa [testPower_indicator_one hA] using
        hbound (A.indicator 1) (isRandomizedTest_indicator_one hA)⟩
  exact hg.csSup_eq.symm

/-- Randomized-test variational representation
$H_\gamma(P, Q) = \sup_\varphi (\mathbb{E}_P[\varphi] - \gamma \mathbb{E}_Q[\varphi])$. -/
theorem hockeyStickDiv_eq_sSup_testPower {X : Type*} [MeasurableSpace X]
    (γ : ℝ) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q =
      sSup ((fun φ ↦ testPower φ P - γ * testPower φ Q) '' {φ | IsRandomizedTest φ}) := by
  obtain ⟨⟨Ω, hΩ, hΩeq⟩, hbound⟩ := exists_measurableSet_hockeyStickDiv γ P Q
  have hg : IsGreatest ((fun φ ↦ testPower φ P - γ * testPower φ Q) '' {φ | IsRandomizedTest φ})
      (hockeyStickDiv γ P Q) :=
    ⟨⟨Ω.indicator 1, isRandomizedTest_indicator_one hΩ,
      by simpa [testPower_indicator_one hΩ] using hΩeq⟩,
      by rintro _ ⟨φ, hφ, rfl⟩; exact hbound φ hφ⟩
  exact hg.csSup_eq.symm

/-- At $\gamma = 1$, $H_1(P, Q) = \mathrm{TV}(P, Q)$ for probability measures $P, Q$. -/
@[simp, grind =]
theorem hockeyStickDiv_one_eq_statTV {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    hockeyStickDiv 1 P Q = statTV P Q := by
  rw [hockeyStickDiv_eq_sSup_sub, statTV_eq_sSup_sub]; simp only [one_mul]

/-- Sublevel characterization $H_\gamma(P, Q) \le \delta \leftrightarrow
\forall \Omega,\; P(\Omega) \le \gamma Q(\Omega) + \delta$. -/
theorem hockeyStickDiv_le_iff {X : Type*} [MeasurableSpace X]
    {γ δ : ℝ} (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hockeyStickDiv γ P Q ≤ δ ↔ ∀ Ω, MeasurableSet Ω → P.real Ω ≤ γ * Q.real Ω + δ := by
  obtain ⟨⟨ΩStar, hΩStar, hΩeq⟩, hbound⟩ := exists_measurableSet_hockeyStickDiv γ P Q
  refine ⟨fun h Ω hΩ ↦ ?_, fun h ↦ by linarith [h ΩStar hΩStar]⟩
  have hle : P.real Ω - γ * Q.real Ω ≤ hockeyStickDiv γ P Q := by
    simpa [testPower_indicator_one hΩ] using
      hbound (Ω.indicator 1) (isRandomizedTest_indicator_one hΩ)
  linarith

/-- When $P \ll Q$, $H_\gamma(P, Q) = \int \max((dP/dQ) - \gamma, 0)\,dQ$. -/
theorem hockeyStickDiv_of_ac {X : Type*} [MeasurableSpace X]
    (γ : ℝ) {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    hockeyStickDiv γ P Q = ∫ x, max ((P.rnDeriv Q x).toReal - γ) 0 ∂Q := by
  let ρ := P + Q
  have hQρ : Q ≪ ρ := by
    rw [show ρ = Q + P from add_comm P Q]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hrn : P.rnDeriv ρ =ᵐ[ρ] fun x ↦ P.rnDeriv Q x * Q.rnDeriv ρ x := by
    have hwd := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hQρ
      (Measure.measurable_rnDeriv P Q).aemeasurable
    rwa [Measure.withDensity_rnDeriv_eq P Q hPQ] at hwd
  rw [hockeyStickDiv_def, ← integral_toReal_rnDeriv_mul hQρ]
  refine integral_congr_ae ?_
  filter_upwards [hrn, Measure.rnDeriv_ne_top P ρ] with x hx _
  change max ((P.rnDeriv ρ x).toReal - γ * (Q.rnDeriv ρ x).toReal) 0 =
    (Q.rnDeriv ρ x).toReal * max ((P.rnDeriv Q x).toReal - γ) 0
  rcases eq_or_ne (Q.rnDeriv ρ x) 0 with hQ0 | hQ0
  · have hP0 : P.rnDeriv ρ x = 0 := by rw [hx, hQ0, mul_zero]
    simp [hP0, hQ0]
  · calc max ((P.rnDeriv ρ x).toReal - γ * (Q.rnDeriv ρ x).toReal) 0
        = max (((P.rnDeriv Q x).toReal - γ) * (Q.rnDeriv ρ x).toReal)
            (0 * (Q.rnDeriv ρ x).toReal) := by rw [hx, ENNReal.toReal_mul]; ring_nf
      _ = max ((P.rnDeriv Q x).toReal - γ) 0 * (Q.rnDeriv ρ x).toReal :=
          (max_mul_of_nonneg _ _ ENNReal.toReal_nonneg).symm
      _ = (Q.rnDeriv ρ x).toReal * max ((P.rnDeriv Q x).toReal - γ) 0 := mul_comm _ _

/-- Symmetric $(\epsilon, \delta)$-indistinguishability of finite measures $P, Q$ with
$\delta \ge 0$ is equivalent to $H_{e^\epsilon}(P, Q) \le \delta$ and
$H_{e^\epsilon}(Q, P) \le \delta$. -/
theorem isApproxIndistinguishable_iff_hockeyStickDiv_le {X : Type*} [MeasurableSpace X]
    {ε δ : ℝ} (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    InformationTheory.IsApproxIndistinguishable ε δ P Q ↔
      hockeyStickDiv (Real.exp ε) P Q ≤ δ ∧ hockeyStickDiv (Real.exp ε) Q P ≤ δ := by
  rw [InformationTheory.isApproxIndistinguishable_iff, hockeyStickDiv_le_iff,
    hockeyStickDiv_le_iff]
  simp_rw [InformationTheory.approxIndistinguishableReal_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨fun Ω hΩ ↦ (h Ω hΩ).1, fun Ω hΩ ↦ (h Ω hΩ).2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨measure_ne_top P univ, measure_ne_top Q univ,
      fun Ω hΩ ↦ ⟨h1 Ω hΩ, h2 Ω hΩ⟩⟩⟩

/-- Antitonicity of $\gamma \mapsto H_\gamma(P, Q)$ for finite measures $P, Q$. -/
lemma hockeyStickDiv_antitone {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Antitone (fun γ : ℝ ↦ hockeyStickDiv γ P Q) := fun γ₁ γ₂ hγ ↦ by
  dsimp only
  rw [hockeyStickDiv_def, hockeyStickDiv_def]
  refine integral_mono (integrable_hockeyStick_integrand γ₂ P Q)
    (integrable_hockeyStick_integrand γ₁ P Q) fun x ↦ max_le_max_right 0 ?_
  nlinarith [ENNReal.toReal_nonneg (a := Q.rnDeriv (P + Q) x)]

/-- $1$-Lipschitz continuity of $\gamma \mapsto H_\gamma(P, Q)$ for probability measures $P, Q$. -/
lemma lipschitzWith_hockeyStickDiv {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    LipschitzWith 1 (fun γ : ℝ ↦ hockeyStickDiv γ P Q) := by
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
  wlog hle : γ₁ ≤ γ₂ generalizing γ₁ γ₂
  · simpa [dist_comm] using this γ₂ γ₁ (le_of_not_ge hle)
  have hanti : hockeyStickDiv γ₂ P Q ≤ hockeyStickDiv γ₁ P Q := hockeyStickDiv_antitone P Q hle
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hanti), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
    hockeyStickDiv_def, hockeyStickDiv_def,
    ← integral_sub (integrable_hockeyStick_integrand γ₁ P Q)
      (integrable_hockeyStick_integrand γ₂ P Q)]
  have hQ_ac : Q ≪ P + Q := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hq_int : ∫ x, (γ₂ - γ₁) * (Q.rnDeriv (P + Q) x).toReal ∂(P + Q) = γ₂ - γ₁ := by
    rw [integral_const_mul, Measure.integral_toReal_rnDeriv hQ_ac, probReal_univ, mul_one]
  rw [← hq_int]
  refine integral_mono
    ((integrable_hockeyStick_integrand γ₁ P Q).sub (integrable_hockeyStick_integrand γ₂ P Q))
    (Measure.integrable_toReal_rnDeriv.const_mul (γ₂ - γ₁)) fun x ↦ ?_
  dsimp only
  set p := (P.rnDeriv (P + Q) x).toReal
  set q := (Q.rnDeriv (P + Q) x).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  by_cases h1 : 0 ≤ p - γ₁ * q
  · by_cases h2 : 0 ≤ p - γ₂ * q
    · rw [max_eq_left h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right (le_of_not_ge h2)]; linarith
  · rw [max_eq_right (le_of_not_ge h1), max_eq_right (by nlinarith), sub_zero]
    exact mul_nonneg (sub_nonneg.mpr hle) hq0

end ApproximateDifferentialPrivacy

end Papers.arxiv_2409_09558
