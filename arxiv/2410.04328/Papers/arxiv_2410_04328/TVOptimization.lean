module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v1),
   https://arxiv.org/abs/2410.04328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04328.Basic

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total-Variation-Constrained Entropy Optimization for OD-Stega

Exact water-filling and reverse-water-filling characterization and global entropy optimality and
uniqueness for maximum-entropy distribution adjustment under `tvDistL1 Q P ≤ δ`. Sorted-index
closed forms, Karush–Kuhn–Tucker dual certificates, and Appendix E errata counterexamples are
provided in `Papers.arxiv_2410_04328.TVClosedForm`.

## Main declarations

- **Feasibility and budget**: `IsTVFeasible`, `tvMaxBudget`, `halfTvMaxBudget`,
  `halfTvMaxBudget_eq_sum_low`, `halfTvMaxBudget_eq_sum_high`, `tvMaxBudget_eq_zero_iff`.
- **Support extremes and water-filling**: `minSupportProb`, `maxSupportProb`,
  `lowWaterFillExcess`, `highWaterFillDeficit`, `existsUnique_waterFill_levels`.
- **Optimal distribution and optimality**: `lowWaterFillLevel`, `highWaterFillLevel`,
  `tvOptimalDist`, `tvDistL1_tvOptimalDist`, `isTVFeasible_tvOptimalDist`,
  `pmfShannonEntropyReal_le_tvOptimalDist`, `pmfShannonEntropyReal_eq_tvOptimalDist_iff`,
  `pmfShannonEntropyBase_le_tvOptimalDist`, `pmfShannonEntropyBase_eq_tvOptimalDist_iff`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v1`): Section 3.1–3.2 and Appendix E
(`\label{pf:TV_solution}`, `\label{eq:TV_first_problem1}`–
`\label{eq:TV_second_problem6}`, lines 639–743).

## Formalization Notes

None (see `Papers.arxiv_2410_04328.TVClosedForm` for Appendix E sorted-bracket and KKT errata).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory Set

namespace Papers.arxiv_2410_04328

section TVFeasibilityAndBudget

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for total-variation-constrained distribution adjustment: `Q` is
supported within `P.support` and satisfies `tvDistL1 Q P ≤ δ`. -/
def IsTVFeasible (P : PMF V) (δ : ℝ) (Q : PMF V) : Prop :=
  Q.support ⊆ P.support ∧ tvDistL1 Q P ≤ δ

/-- Definitional unfolding of `IsTVFeasible`. -/
lemma isTVFeasible_def (P : PMF V) (δ : ℝ) (Q : PMF V) :
    IsTVFeasible P δ Q = (Q.support ⊆ P.support ∧ tvDistL1 Q P ≤ δ) := by rfl

/-- Characterization of `IsTVFeasible`. -/
@[simp, grind =]
lemma isTVFeasible_iff (P : PMF V) (δ : ℝ) (Q : PMF V) :
    IsTVFeasible P δ Q ↔ Q.support ⊆ P.support ∧ tvDistL1 Q P ≤ δ := by exact Iff.rfl

/-- The reference distribution `P` itself is TV-feasible for every nonnegative budget `δ`. -/
lemma isTVFeasible_self (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) : IsTVFeasible P δ P :=
  ⟨Set.Subset.rfl, by simp [hδ]⟩

/-- Maximum meaningful $\ell^1$ total-variation budget `tvDistL1 (uniformOnSupport P) P`. -/
def tvMaxBudget (P : PMF V) : ℝ := tvDistL1 (uniformOnSupport P) P

/-- Definitional unfolding of `tvMaxBudget`. -/
lemma tvMaxBudget_def (P : PMF V) : tvMaxBudget P = tvDistL1 (uniformOnSupport P) P := by rfl

/-- Half of `tvMaxBudget P`, representing the one-sided mass transferred upward on low-probability
tokens and downward on high-probability tokens at saturation. -/
def halfTvMaxBudget (P : PMF V) : ℝ := tvMaxBudget P / 2

/-- Definitional unfolding of `halfTvMaxBudget`. -/
lemma halfTvMaxBudget_def (P : PMF V) : halfTvMaxBudget P = tvMaxBudget P / 2 := by rfl

private lemma abs_sub_and_sub_eq_max (a b : ℝ) :
    |a - b| = max 0 (a - b) + max 0 (b - a) ∧ a - b = max 0 (a - b) - max 0 (b - a) := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), max_eq_left (sub_nonpos.mpr hab),
      max_eq_right (sub_nonneg.mpr hab)]; exact ⟨by ring, by ring⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), max_eq_right (sub_nonneg.mpr hba),
      max_eq_left (sub_nonpos.mpr hba)]; exact ⟨by ring, by ring⟩

private lemma half_tvDistL1_eq_sums (Q P : PMF V) :
    tvDistL1 Q P / 2 = ∑ j : V, max 0 ((Q j).toReal - (P j).toReal) ∧
      tvDistL1 Q P / 2 = ∑ j : V, max 0 ((P j).toReal - (Q j).toReal) := by
  have hdiff : (∑ j : V, max 0 ((Q j).toReal - (P j).toReal)) -
      ∑ j : V, max 0 ((P j).toReal - (Q j).toReal) = 0 := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← (abs_sub_and_sub_eq_max _ _).2,
      Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, sub_self]
  have habs : tvDistL1 Q P = (∑ j : V, max 0 ((Q j).toReal - (P j).toReal)) +
      ∑ j : V, max 0 ((P j).toReal - (Q j).toReal) := by
    rw [tvDistL1_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (abs_sub_and_sub_eq_max _ _).1
  exact ⟨by linarith, by linarith⟩

/-- One-sided lower-tail mass deficit of `P` relative to `(supportCard P)⁻¹`. -/
theorem halfTvMaxBudget_eq_sum_low (P : PMF V) :
    halfTvMaxBudget P =
      ∑ j : V, if P j = 0 then 0 else max 0 ((supportCard P : ℝ)⁻¹ - (P j).toReal) := by
  rw [halfTvMaxBudget_def, tvMaxBudget_def, (half_tvDistL1_eq_sums (uniformOnSupport P) P).1]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [uniformOnSupport_apply_toReal]; by_cases hj : P j = 0 <;> simp [hj]

/-- One-sided upper-tail mass excess of `P` above `(supportCard P)⁻¹`. -/
theorem halfTvMaxBudget_eq_sum_high (P : PMF V) :
    halfTvMaxBudget P =
      ∑ j : V, if P j = 0 then 0 else max 0 ((P j).toReal - (supportCard P : ℝ)⁻¹) := by
  rw [halfTvMaxBudget_def, tvMaxBudget_def, (half_tvDistL1_eq_sums (uniformOnSupport P) P).2]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [uniformOnSupport_apply_toReal]; by_cases hj : P j = 0 <;> simp [hj]

/-- `tvMaxBudget P` is always nonnegative. -/
theorem tvMaxBudget_nonneg (P : PMF V) : 0 ≤ tvMaxBudget P :=
  tvDistL1_nonneg (uniformOnSupport P) P

/-- `tvMaxBudget P` is at most `2`. -/
theorem tvMaxBudget_le_two (P : PMF V) : tvMaxBudget P ≤ 2 :=
  tvDistL1_le_two (uniformOnSupport P) P

/-- `tvMaxBudget P = 0` if and only if `P` is already uniform on its support. -/
@[simp, grind =]
theorem tvMaxBudget_eq_zero_iff (P : PMF V) : tvMaxBudget P = 0 ↔ P = uniformOnSupport P := by
  rw [tvMaxBudget_def, tvDistL1_eq_zero_iff, eq_comm]

/-- When `P ≠ uniformOnSupport P`, `0 < tvMaxBudget P`. -/
theorem tvMaxBudget_pos_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) : 0 < tvMaxBudget P :=
  lt_of_le_of_ne (tvMaxBudget_nonneg P) (Ne.symm (mt (tvMaxBudget_eq_zero_iff P).1 hne))

/-- `halfTvMaxBudget P` is always nonnegative. -/
theorem halfTvMaxBudget_nonneg (P : PMF V) : 0 ≤ halfTvMaxBudget P :=
  div_nonneg (tvMaxBudget_nonneg P) two_pos.le

end TVFeasibilityAndBudget

section SupportExtremes

section

variable {V : Type*}

private lemma supportProbSet_nonempty (P : PMF V) :
    {r : ℝ | ∃ j : V, P j ≠ 0 ∧ (P j).toReal = r}.Nonempty := by
  obtain ⟨j₀, hj₀⟩ := P.support_nonempty
  exact ⟨(P j₀).toReal, j₀, (P.mem_support_iff j₀).1 hj₀, rfl⟩

/-- Minimum probability mass among tokens in `P.support`. -/
def minSupportProb (P : PMF V) : ℝ :=
  sInf {r : ℝ | ∃ j : V, P j ≠ 0 ∧ (P j).toReal = r}

/-- Definitional unfolding of `minSupportProb`. -/
lemma minSupportProb_def (P : PMF V) :
    minSupportProb P = sInf {r : ℝ | ∃ j : V, P j ≠ 0 ∧ (P j).toReal = r} := by rfl

/-- Maximum probability mass among tokens in `P.support`. -/
def maxSupportProb (P : PMF V) : ℝ :=
  sSup {r : ℝ | ∃ j : V, P j ≠ 0 ∧ (P j).toReal = r}

/-- Definitional unfolding of `maxSupportProb`. -/
lemma maxSupportProb_def (P : PMF V) :
    maxSupportProb P = sSup {r : ℝ | ∃ j : V, P j ≠ 0 ∧ (P j).toReal = r} := by rfl

/-- Every positive-probability token has mass at least `minSupportProb P`. -/
theorem minSupportProb_le {P : PMF V} {j : V} (hj : P j ≠ 0) :
    minSupportProb P ≤ (P j).toReal :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩ ⟨j, hj, rfl⟩

/-- Lower bound characterization for `minSupportProb P`. -/
theorem le_minSupportProb_iff {P : PMF V} {r : ℝ} :
    r ≤ minSupportProb P ↔ ∀ j : V, P j ≠ 0 → r ≤ (P j).toReal :=
  ⟨fun hr _ hj ↦ hr.trans (minSupportProb_le hj),
    fun h ↦ le_csInf (supportProbSet_nonempty P) fun _ ⟨j, hj, hx⟩ ↦ hx ▸ h j hj⟩

/-- Every positive-probability token has mass at most `maxSupportProb P`. -/
theorem le_maxSupportProb {P : PMF V} {j : V} (hj : P j ≠ 0) :
    (P j).toReal ≤ maxSupportProb P :=
  le_csSup ⟨1, fun _ ⟨k, _, hr⟩ ↦ hr ▸ ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one k)⟩
    ⟨j, hj, rfl⟩

/-- Upper bound characterization for `maxSupportProb P`. -/
theorem maxSupportProb_le_iff {P : PMF V} {r : ℝ} :
    maxSupportProb P ≤ r ↔ ∀ j : V, P j ≠ 0 → (P j).toReal ≤ r :=
  ⟨fun hr _ hj ↦ (le_maxSupportProb hj).trans hr,
    fun h ↦ csSup_le (supportProbSet_nonempty P) fun _ ⟨j, hj, hx⟩ ↦ hx ▸ h j hj⟩

/-- `maxSupportProb P` is at most `1`. -/
theorem maxSupportProb_le_one (P : PMF V) : maxSupportProb P ≤ 1 :=
  maxSupportProb_le_iff.mpr fun j _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one j)

private lemma supportProbImage_nonempty [Fintype V] (P : PMF V)
    [DecidablePred (fun j : V ↦ P j ≠ 0)] :
    ((Finset.univ.filter (fun j : V ↦ P j ≠ 0)).image (fun j ↦ (P j).toReal)).Nonempty := by
  obtain ⟨j₀, hj₀⟩ := P.support_nonempty
  exact ⟨(P j₀).toReal, Finset.mem_image.mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, (P.mem_support_iff j₀).1 hj₀⟩, rfl⟩⟩

/-- `minSupportProb P` is attained at some token in `P.support`. -/
theorem exists_minSupportProb [Finite V] (P : PMF V) :
    ∃ j : V, P j ≠ 0 ∧ (P j).toReal = minSupportProb P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := (Finset.univ.filter (fun j : V ↦ P j ≠ 0)).image (fun j ↦ (P j).toReal)
  obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp (Finset.min'_mem S (supportProbImage_nonempty P))
  have hmem := (Finset.mem_filter.mp hj).2
  exact ⟨j, hmem, le_antisymm (le_minSupportProb_iff.mpr fun k hk ↦ hval ▸ Finset.min'_le S _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))
    (minSupportProb_le hmem)⟩

/-- `maxSupportProb P` is attained at some token in `P.support`. -/
theorem exists_maxSupportProb [Finite V] (P : PMF V) :
    ∃ j : V, P j ≠ 0 ∧ (P j).toReal = maxSupportProb P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := (Finset.univ.filter (fun j : V ↦ P j ≠ 0)).image (fun j ↦ (P j).toReal)
  obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp (Finset.max'_mem S (supportProbImage_nonempty P))
  have hmem := (Finset.mem_filter.mp hj).2
  exact ⟨j, hmem, le_antisymm (le_maxSupportProb hmem) (maxSupportProb_le_iff.mpr fun k hk ↦
    hval ▸ Finset.le_max' S _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)))⟩

/-- `minSupportProb P` is strictly positive. -/
theorem minSupportProb_pos [Finite V] (P : PMF V) : 0 < minSupportProb P := by
  obtain ⟨j, hj, hval⟩ := exists_minSupportProb P
  rw [← hval]; exact ENNReal.toReal_pos hj (P.apply_ne_top j)

/-- `maxSupportProb P` is strictly positive. -/
theorem maxSupportProb_pos [Finite V] (P : PMF V) : 0 < maxSupportProb P := by
  obtain ⟨j, hj, hval⟩ := exists_maxSupportProb P
  rw [← hval]; exact ENNReal.toReal_pos hj (P.apply_ne_top j)

/-- `minSupportProb P ≤ maxSupportProb P`. -/
theorem minSupportProb_le_maxSupportProb [Finite V] (P : PMF V) :
    minSupportProb P ≤ maxSupportProb P := by
  obtain ⟨j, hj, hval⟩ := exists_minSupportProb P; rw [← hval]; exact le_maxSupportProb hj

private lemma sum_filter_support_toReal [Fintype V] (P : PMF V)
    [DecidablePred (fun j : V ↦ P j ≠ 0)] :
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ P j ≠ 0), (P j).toReal = 1 := by
  rw [← PMF.sum_toReal_eq_one P]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
    simp [show P j = 0 by simpa [Finset.mem_filter] using hj]

private lemma card_filter_support_eq [Fintype V] (P : PMF V)
    [DecidablePred (fun j : V ↦ P j ≠ 0)] :
    (Finset.univ.filter (fun j : V ↦ P j ≠ 0)).card = supportCard P := by
  have hcoe : (↑(Finset.univ.filter (fun j : V ↦ P j ≠ 0)) : Set V) = P.support := by
    ext j; simp [PMF.mem_support_iff]
  rw [supportCard_def, ← hcoe, Set.ncard_coe_finset]

/-- `minSupportProb P` is at most `(supportCard P : ℝ)⁻¹`. -/
theorem minSupportProb_le_inv_supportCard [Finite V] (P : PMF V) :
    minSupportProb P ≤ (supportCard P : ℝ)⁻¹ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hle : (supportCard P : ℝ) * minSupportProb P ≤ 1 := by
    rw [← sum_filter_support_toReal P, ← card_filter_support_eq P,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ minSupportProb_le (Finset.mem_filter.mp hj).2
  exact ((le_div_iff₀' (Nat.cast_pos.mpr (supportCard_pos P))).mpr hle).trans_eq (one_div _)

/-- `(supportCard P : ℝ)⁻¹` is at most `maxSupportProb P`. -/
theorem inv_supportCard_le_maxSupportProb [Finite V] (P : PMF V) :
    (supportCard P : ℝ)⁻¹ ≤ maxSupportProb P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hge : 1 ≤ (supportCard P : ℝ) * maxSupportProb P := by
    rw [← sum_filter_support_toReal P, ← card_filter_support_eq P,
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ le_maxSupportProb (Finset.mem_filter.mp hj).2
  exact ((div_le_iff₀' (Nat.cast_pos.mpr (supportCard_pos P))).mpr hge).trans_eq' (one_div _)

end

variable {V : Type*} [Fintype V]

private lemma eq_uniformOnSupport_of_const_bound (P : PMF V)
    (h : (∀ j : V, P j ≠ 0 → (supportCard P : ℝ)⁻¹ ≤ (P j).toReal) ∨
      (∀ j : V, P j ≠ 0 → (P j).toReal ≤ (supportCard P : ℝ)⁻¹)) :
    P = uniformOnSupport P := by
  classical
  let S := Finset.univ.filter (fun j : V ↦ P j ≠ 0)
  have hsum : ∑ j ∈ S, (supportCard P : ℝ)⁻¹ = ∑ j ∈ S, (P j).toReal := by
    rw [Finset.sum_const, card_filter_support_eq, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (supportCard_pos P).ne'), sum_filter_support_toReal]
  have hall : ∀ j ∈ S, (P j).toReal = (supportCard P : ℝ)⁻¹ := by
    rcases h with hle | hge
    · exact fun j hj ↦ ((Finset.sum_eq_sum_iff_of_le fun k hk ↦
        hle k (Finset.mem_filter.mp hk).2).mp hsum j hj).symm
    · exact (Finset.sum_eq_sum_iff_of_le fun k hk ↦
        hge k (Finset.mem_filter.mp hk).2).mp hsum.symm
  ext j; refine (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top j)
    ((uniformOnSupport P).apply_ne_top j)).1 ?_
  rw [uniformOnSupport_apply_toReal]; by_cases hj : P j = 0
  · simp [hj]
  · rw [ite_eq_right hj]; exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- `minSupportProb P = (supportCard P : ℝ)⁻¹` if and only if `P = uniformOnSupport P`. -/
theorem minSupportProb_eq_inv_supportCard_iff (P : PMF V) :
    minSupportProb P = (supportCard P : ℝ)⁻¹ ↔ P = uniformOnSupport P := by
  refine ⟨fun heq ↦ eq_uniformOnSupport_of_const_bound P (Or.inl fun j hj ↦
      heq ▸ minSupportProb_le hj), fun hP ↦ le_antisymm (minSupportProb_le_inv_supportCard P)
    (le_minSupportProb_iff.mpr fun j hj ↦ ?_)⟩
  rw [congrArg (fun R : PMF V ↦ (R j).toReal) hP, uniformOnSupport_apply_toReal, ite_eq_right hj]

/-- When `P ≠ uniformOnSupport P`, `minSupportProb P < (supportCard P : ℝ)⁻¹`. -/
theorem minSupportProb_lt_inv_supportCard_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    minSupportProb P < (supportCard P : ℝ)⁻¹ :=
  lt_of_le_of_ne (minSupportProb_le_inv_supportCard P)
    (mt (minSupportProb_eq_inv_supportCard_iff P).1 hne)

/-- `maxSupportProb P = (supportCard P : ℝ)⁻¹` if and only if `P = uniformOnSupport P`. -/
theorem maxSupportProb_eq_inv_supportCard_iff (P : PMF V) :
    maxSupportProb P = (supportCard P : ℝ)⁻¹ ↔ P = uniformOnSupport P := by
  refine ⟨fun heq ↦ eq_uniformOnSupport_of_const_bound P (Or.inr fun j hj ↦
      heq ▸ le_maxSupportProb hj), fun hP ↦ le_antisymm
    (maxSupportProb_le_iff.mpr fun j hj ↦ ?_) (inv_supportCard_le_maxSupportProb P)⟩
  rw [congrArg (fun R : PMF V ↦ (R j).toReal) hP, uniformOnSupport_apply_toReal, ite_eq_right hj]

/-- When `P ≠ uniformOnSupport P`, `(supportCard P : ℝ)⁻¹ < maxSupportProb P`. -/
theorem inv_supportCard_lt_maxSupportProb_of_ne {P : PMF V} (hne : P ≠ uniformOnSupport P) :
    (supportCard P : ℝ)⁻¹ < maxSupportProb P :=
  lt_of_le_of_ne (inv_supportCard_le_maxSupportProb P)
    (Ne.symm (mt (maxSupportProb_eq_inv_supportCard_iff P).1 hne))

end SupportExtremes

section WaterFilling

variable {V : Type*} [Fintype V]

/-- Lower-tail water-filling excess $\sum_{j \in \mathrm{supp}(P)} \max(0, \ell - P(j))$ as a
function of the lower threshold $\ell \in \mathbb{R}$. -/
def lowWaterFillExcess (P : PMF V) (ℓ : ℝ) : ℝ :=
  ∑ j : V, if P j = 0 then 0 else max 0 (ℓ - (P j).toReal)

/-- Definitional unfolding of `lowWaterFillExcess`. -/
lemma lowWaterFillExcess_def (P : PMF V) (ℓ : ℝ) :
    lowWaterFillExcess P ℓ = ∑ j : V, if P j = 0 then 0 else max 0 (ℓ - (P j).toReal) := by rfl

/-- Upper-tail reverse-water-filling deficit $\sum_{j \in \mathrm{supp}(P)} \max(0, P(j) - h)$ as
a function of the upper threshold $h \in \mathbb{R}$. -/
def highWaterFillDeficit (P : PMF V) (h : ℝ) : ℝ :=
  ∑ j : V, if P j = 0 then 0 else max 0 ((P j).toReal - h)

/-- Definitional unfolding of `highWaterFillDeficit`. -/
lemma highWaterFillDeficit_def (P : PMF V) (h : ℝ) :
    highWaterFillDeficit P h = ∑ j : V, if P j = 0 then 0 else max 0 ((P j).toReal - h) := by rfl

/-- Below `minSupportProb P`, the lower-tail water-filling excess vanishes. -/
theorem lowWaterFillExcess_eq_zero_of_le {P : PMF V} {ℓ : ℝ} (hℓ : ℓ ≤ minSupportProb P) :
    lowWaterFillExcess P ℓ = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by by_cases hj : P j = 0 <;> simp [hj, hℓ.trans, minSupportProb_le]

/-- At `ℓ = minSupportProb P`, `lowWaterFillExcess P ℓ = 0`. -/
theorem lowWaterFillExcess_minSupportProb (P : PMF V) :
    lowWaterFillExcess P (minSupportProb P) = 0 := lowWaterFillExcess_eq_zero_of_le le_rfl

/-- At `ℓ = (supportCard P : ℝ)⁻¹`, `lowWaterFillExcess P ℓ = halfTvMaxBudget P`. -/
theorem lowWaterFillExcess_inv_supportCard (P : PMF V) :
    lowWaterFillExcess P (supportCard P : ℝ)⁻¹ = halfTvMaxBudget P :=
  (halfTvMaxBudget_eq_sum_low P).symm

/-- Above `maxSupportProb P`, the upper-tail reverse-water-filling deficit vanishes. -/
theorem highWaterFillDeficit_eq_zero_of_ge {P : PMF V} {h : ℝ} (hh : maxSupportProb P ≤ h) :
    highWaterFillDeficit P h = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [hj, (le_maxSupportProb _).trans hh]

/-- At `h = maxSupportProb P`, `highWaterFillDeficit P h = 0`. -/
theorem highWaterFillDeficit_maxSupportProb (P : PMF V) :
    highWaterFillDeficit P (maxSupportProb P) = 0 := highWaterFillDeficit_eq_zero_of_ge le_rfl

/-- At `h = (supportCard P : ℝ)⁻¹`, `highWaterFillDeficit P h = halfTvMaxBudget P`. -/
theorem highWaterFillDeficit_inv_supportCard (P : PMF V) :
    highWaterFillDeficit P (supportCard P : ℝ)⁻¹ = halfTvMaxBudget P :=
  (halfTvMaxBudget_eq_sum_high P).symm

private lemma continuous_sum_univ (f : V → ℝ → ℝ) (hf : ∀ j : V, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j : V, f j x) := by
  classical
  suffices ∀ s : Finset V, Continuous (fun x ↦ ∑ j ∈ s, f j x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h := (hf a).add ih; convert h using 2 with x; exact Finset.sum_insert ha

/-- `lowWaterFillExcess P` is continuous on `ℝ`. -/
theorem continuous_lowWaterFillExcess (P : PMF V) : Continuous (lowWaterFillExcess P) :=
  continuous_sum_univ _ fun j ↦ by
    by_cases hj : P j = 0 <;> simp only [hj, ↓reduceIte]
    · exact continuous_const
    · exact continuous_const.max (continuous_id.sub continuous_const)

/-- `highWaterFillDeficit P` is continuous on `ℝ`. -/
theorem continuous_highWaterFillDeficit (P : PMF V) : Continuous (highWaterFillDeficit P) :=
  continuous_sum_univ _ fun j ↦ by
    by_cases hj : P j = 0 <;> simp only [hj, ↓reduceIte]
    · exact continuous_const
    · exact continuous_const.max (continuous_const.sub continuous_id)

/-- `lowWaterFillExcess P` is monotone on `ℝ`. -/
theorem monotone_lowWaterFillExcess (P : PMF V) : Monotone (lowWaterFillExcess P) :=
  fun _ _ hℓ ↦ Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [hj, max_le_max_left 0 (sub_le_sub_right hℓ _)]

/-- `highWaterFillDeficit P` is antitone on `ℝ`. -/
theorem antitone_highWaterFillDeficit (P : PMF V) : Antitone (highWaterFillDeficit P) :=
  fun _ _ hh ↦ Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : P j = 0 <;> simp [hj, max_le_max_left 0 (sub_le_sub_left hh _)]

/-- `lowWaterFillExcess P` is strictly increasing on
`[minSupportProb P, (supportCard P : ℝ)⁻¹]`. -/
theorem strictMonoOn_lowWaterFillExcess (P : PMF V) :
    StrictMonoOn (lowWaterFillExcess P) (Set.Icc (minSupportProb P) (supportCard P : ℝ)⁻¹) := by
  intro ℓ₁ hℓ₁ ℓ₂ _ hlt; obtain ⟨j₀, hj₀, hval₀⟩ := exists_minSupportProb P
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · by_cases hj : P j = 0 <;> simp [hj, max_le_max_left 0 (sub_le_sub_right hlt.le _)]
  · simp only [hj₀, ↓reduceIte]; have h1 : (P j₀).toReal ≤ ℓ₁ := hval₀.symm ▸ hℓ₁.1
    rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr (h1.trans hlt.le))]
    linarith

/-- `highWaterFillDeficit P` is strictly decreasing on
`[(supportCard P : ℝ)⁻¹, maxSupportProb P]`. -/
theorem strictAntiOn_highWaterFillDeficit (P : PMF V) :
    StrictAntiOn (highWaterFillDeficit P) (Set.Icc (supportCard P : ℝ)⁻¹ (maxSupportProb P)) := by
  intro h₁ _ h₂ hh₂ hlt; obtain ⟨j₁, hj₁, hval₁⟩ := exists_maxSupportProb P
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₁, Finset.mem_univ j₁, ?_⟩
  · by_cases hj : P j = 0 <;> simp [hj, max_le_max_left 0 (sub_le_sub_left hlt.le _)]
  · simp only [hj₁, ↓reduceIte]; have h2 : h₂ ≤ (P j₁).toReal := hval₁ ▸ hh₂.2
    rw [max_eq_right (sub_nonneg.mpr h2), max_eq_right (sub_nonneg.mpr (hlt.le.trans h2))]
    linarith

/-- Existence and uniqueness of the lower water-filling threshold `ℓ` for
`0 ≤ δ < tvMaxBudget P`. -/
theorem existsUnique_lowWaterFill_level (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < tvMaxBudget P) :
    ∃! ℓ : ℝ, minSupportProb P ≤ ℓ ∧ ℓ < (supportCard P : ℝ)⁻¹ ∧
      lowWaterFillExcess P ℓ = δ / 2 := by
  obtain ⟨ℓ, hℓIcc, hℓeq⟩ := intermediate_value_Icc
    (minSupportProb_le_inv_supportCard P) (continuous_lowWaterFillExcess P).continuousOn
    (⟨by rw [lowWaterFillExcess_minSupportProb]; linarith,
      by rw [lowWaterFillExcess_inv_supportCard, halfTvMaxBudget_def]; linarith⟩ :
      δ / 2 ∈ Set.Icc _ _)
  exact ⟨ℓ, ⟨hℓIcc.1, lt_of_le_of_ne hℓIcc.2 fun heq ↦ by
      rw [heq, lowWaterFillExcess_inv_supportCard, halfTvMaxBudget_def] at hℓeq; linarith, hℓeq⟩,
    fun ℓ' ⟨h1, h2, h3⟩ ↦
      (strictMonoOn_lowWaterFillExcess P).injOn ⟨h1, h2.le⟩ hℓIcc (h3.trans hℓeq.symm)⟩

/-- Existence and uniqueness of the upper reverse-water-filling threshold `h` for
`0 ≤ δ < tvMaxBudget P`. -/
theorem existsUnique_highWaterFill_level (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < tvMaxBudget P) :
    ∃! h : ℝ, (supportCard P : ℝ)⁻¹ < h ∧ h ≤ maxSupportProb P ∧
      highWaterFillDeficit P h = δ / 2 := by
  obtain ⟨h, hhIcc, hheq⟩ := intermediate_value_Icc
    (inv_supportCard_le_maxSupportProb P) (continuous_highWaterFillDeficit P).neg.continuousOn
    (⟨by simp [highWaterFillDeficit_inv_supportCard, halfTvMaxBudget_def]; linarith,
      by simp [highWaterFillDeficit_maxSupportProb]; linarith⟩ :
      -(δ / 2) ∈ Set.Icc _ _)
  have hheq' : highWaterFillDeficit P h = δ / 2 := by
    change -highWaterFillDeficit P h = -(δ / 2) at hheq; linarith
  exact ⟨h, ⟨lt_of_le_of_ne hhIcc.1 fun heq ↦ by
      rw [← heq, highWaterFillDeficit_inv_supportCard, halfTvMaxBudget_def] at hheq'; linarith,
      hhIcc.2, hheq'⟩, fun h' ⟨h1, h2, h3⟩ ↦
    (strictAntiOn_highWaterFillDeficit P).injOn ⟨h1.le, h2⟩ hhIcc (h3.trans hheq'.symm)⟩

/-- Existence and uniqueness of the coupled water-filling and reverse-water-filling threshold pair
`(ℓ, h)` for `0 ≤ δ < tvMaxBudget P`. -/
theorem existsUnique_waterFill_levels (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < tvMaxBudget P) :
    ∃! p : ℝ × ℝ, minSupportProb P ≤ p.1 ∧ p.1 < (supportCard P : ℝ)⁻¹ ∧
      (supportCard P : ℝ)⁻¹ < p.2 ∧ p.2 ≤ maxSupportProb P ∧
      lowWaterFillExcess P p.1 = δ / 2 ∧ highWaterFillDeficit P p.2 = δ / 2 := by
  obtain ⟨ℓ, hℓ, hℓu⟩ := existsUnique_lowWaterFill_level P hδ0 hδ
  obtain ⟨h, hh, hhu⟩ := existsUnique_highWaterFill_level P hδ0 hδ
  exact ⟨(ℓ, h), ⟨hℓ.1, hℓ.2.1, hh.1, hh.2.1, hℓ.2.2, hh.2.2⟩, fun p hp ↦ Prod.ext
    (hℓu p.1 ⟨hp.1, hp.2.1, hp.2.2.2.2.1⟩) (hhu p.2 ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩)⟩

end WaterFilling

section TVOptimalDistribution

variable {V : Type*} [Fintype V]

/-- Lower water-filling threshold $\ell(P, \delta)$: equals the unique solution to
`lowWaterFillExcess P ℓ = δ / 2` in `[minSupportProb P, (supportCard P : ℝ)⁻¹)` for
`0 ≤ δ < tvMaxBudget P`, saturates at `(supportCard P : ℝ)⁻¹` for `tvMaxBudget P ≤ δ`, and
defaults to `minSupportProb P` for `δ < 0`. -/
def lowWaterFillLevel (P : PMF V) (δ : ℝ) : ℝ :=
  if hδ0 : 0 ≤ δ then
    if hδmax : δ < tvMaxBudget P then
      Classical.choose (existsUnique_lowWaterFill_level P hδ0 hδmax).exists
    else (supportCard P : ℝ)⁻¹
  else minSupportProb P

/-- Definitional unfolding of `lowWaterFillLevel`. -/
lemma lowWaterFillLevel_def (P : PMF V) (δ : ℝ) :
    lowWaterFillLevel P δ = if hδ0 : 0 ≤ δ then if hδmax : δ < tvMaxBudget P then
      Classical.choose (existsUnique_lowWaterFill_level P hδ0 hδmax).exists
      else (supportCard P : ℝ)⁻¹ else minSupportProb P := by rfl

/-- Upper reverse-water-filling threshold $h(P, \delta)$: equals the unique solution to
`highWaterFillDeficit P h = δ / 2` in `((supportCard P : ℝ)⁻¹, maxSupportProb P]` for
`0 ≤ δ < tvMaxBudget P`, saturates at `(supportCard P : ℝ)⁻¹` for `tvMaxBudget P ≤ δ`, and
defaults to `maxSupportProb P` for `δ < 0`. -/
def highWaterFillLevel (P : PMF V) (δ : ℝ) : ℝ :=
  if hδ0 : 0 ≤ δ then
    if hδmax : δ < tvMaxBudget P then
      Classical.choose (existsUnique_highWaterFill_level P hδ0 hδmax).exists
    else (supportCard P : ℝ)⁻¹
  else maxSupportProb P

/-- Definitional unfolding of `highWaterFillLevel`. -/
lemma highWaterFillLevel_def (P : PMF V) (δ : ℝ) :
    highWaterFillLevel P δ = if hδ0 : 0 ≤ δ then if hδmax : δ < tvMaxBudget P then
      Classical.choose (existsUnique_highWaterFill_level P hδ0 hδmax).exists
      else (supportCard P : ℝ)⁻¹ else maxSupportProb P := by rfl

/-- In the interior regime `0 ≤ δ < tvMaxBudget P`, `lowWaterFillLevel P δ` satisfies the
water-filling bounds and excess equation. -/
theorem lowWaterFillLevel_spec_of_lt (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P) :
    minSupportProb P ≤ lowWaterFillLevel P δ ∧ lowWaterFillLevel P δ < (supportCard P : ℝ)⁻¹ ∧
      lowWaterFillExcess P (lowWaterFillLevel P δ) = δ / 2 := by
  rw [lowWaterFillLevel_def, dite_eq_left hδ0, dite_eq_left hδ]
  exact Classical.choose_spec (existsUnique_lowWaterFill_level P hδ0 hδ).exists

/-- In the interior regime `0 ≤ δ < tvMaxBudget P`, `highWaterFillLevel P δ` satisfies the
reverse-water-filling bounds and deficit equation. -/
theorem highWaterFillLevel_spec_of_lt (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P) :
    (supportCard P : ℝ)⁻¹ < highWaterFillLevel P δ ∧ highWaterFillLevel P δ ≤ maxSupportProb P ∧
      highWaterFillDeficit P (highWaterFillLevel P δ) = δ / 2 := by
  rw [highWaterFillLevel_def, dite_eq_left hδ0, dite_eq_left hδ]
  exact Classical.choose_spec (existsUnique_highWaterFill_level P hδ0 hδ).exists

/-- Uniqueness characterization of `lowWaterFillLevel P δ` in the interior regime. -/
theorem lowWaterFillLevel_eq_of_spec (P : PMF V) {δ ℓ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P)
    (h1 : minSupportProb P ≤ ℓ) (h2 : ℓ < (supportCard P : ℝ)⁻¹)
    (h3 : lowWaterFillExcess P ℓ = δ / 2) : lowWaterFillLevel P δ = ℓ :=
  let hs := lowWaterFillLevel_spec_of_lt P hδ0 hδ
  (existsUnique_lowWaterFill_level P hδ0 hδ).unique ⟨hs.1, hs.2.1, hs.2.2⟩ ⟨h1, h2, h3⟩

/-- Uniqueness characterization of `highWaterFillLevel P δ` in the interior regime. -/
theorem highWaterFillLevel_eq_of_spec (P : PMF V) {δ h : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < tvMaxBudget P)
    (h1 : (supportCard P : ℝ)⁻¹ < h) (h2 : h ≤ maxSupportProb P)
    (h3 : highWaterFillDeficit P h = δ / 2) : highWaterFillLevel P δ = h :=
  let hs := highWaterFillLevel_spec_of_lt P hδ0 hδ
  (existsUnique_highWaterFill_level P hδ0 hδ).unique ⟨hs.1, hs.2.1, hs.2.2⟩ ⟨h1, h2, h3⟩

/-- `lowWaterFillLevel P δ` is strictly positive for all `P` and `δ`. -/
theorem lowWaterFillLevel_pos (P : PMF V) (δ : ℝ) : 0 < lowWaterFillLevel P δ := by
  by_cases hδ0 : 0 ≤ δ
  · by_cases hδmax : δ < tvMaxBudget P
    · exact (minSupportProb_pos P).trans_le (lowWaterFillLevel_spec_of_lt P hδ0 hδmax).1
    · rw [lowWaterFillLevel_def, dite_eq_left hδ0, dite_eq_right hδmax]
      exact inv_pos.mpr (Nat.cast_pos.mpr (supportCard_pos P))
  · rw [lowWaterFillLevel_def, dite_eq_right hδ0]; exact minSupportProb_pos P

/-- `highWaterFillLevel P δ` is strictly positive for all `P` and `δ`. -/
theorem highWaterFillLevel_pos (P : PMF V) (δ : ℝ) : 0 < highWaterFillLevel P δ := by
  by_cases hδ0 : 0 ≤ δ
  · by_cases hδmax : δ < tvMaxBudget P
    · exact (inv_pos.mpr (Nat.cast_pos.mpr (supportCard_pos P))).trans
        (highWaterFillLevel_spec_of_lt P hδ0 hδmax).1
    · rw [highWaterFillLevel_def, dite_eq_left hδ0, dite_eq_right hδmax]
      exact inv_pos.mpr (Nat.cast_pos.mpr (supportCard_pos P))
  · rw [highWaterFillLevel_def, dite_eq_right hδ0]; exact maxSupportProb_pos P

/-- `lowWaterFillLevel P δ ≤ highWaterFillLevel P δ` for all `P` and `δ`. -/
theorem lowWaterFillLevel_le_highWaterFillLevel (P : PMF V) (δ : ℝ) :
    lowWaterFillLevel P δ ≤ highWaterFillLevel P δ := by
  by_cases hδ0 : 0 ≤ δ
  · by_cases hδmax : δ < tvMaxBudget P
    · exact (lowWaterFillLevel_spec_of_lt P hδ0 hδmax).2.1.le.trans
        (highWaterFillLevel_spec_of_lt P hδ0 hδmax).1.le
    · rw [lowWaterFillLevel_def, highWaterFillLevel_def, dite_eq_left hδ0, dite_eq_left hδ0,
        dite_eq_right hδmax, dite_eq_right hδmax]
  · rw [lowWaterFillLevel_def, highWaterFillLevel_def, dite_eq_right hδ0, dite_eq_right hδ0]
    exact minSupportProb_le_maxSupportProb P

/-- In the interior regime `0 ≤ δ < tvMaxBudget P`,
`lowWaterFillLevel P δ < highWaterFillLevel P δ`. -/
theorem lowWaterFillLevel_lt_highWaterFillLevel (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < tvMaxBudget P) : lowWaterFillLevel P δ < highWaterFillLevel P δ :=
  (lowWaterFillLevel_spec_of_lt P hδ0 hδ).2.1.trans (highWaterFillLevel_spec_of_lt P hδ0 hδ).1

/-- For `tvMaxBudget P ≤ δ`, `lowWaterFillLevel P δ` collapses to `(supportCard P : ℝ)⁻¹`. -/
theorem lowWaterFillLevel_eq_of_ge (P : PMF V) {δ : ℝ} (hδ : tvMaxBudget P ≤ δ) :
    lowWaterFillLevel P δ = (supportCard P : ℝ)⁻¹ := by
  rw [lowWaterFillLevel_def, dite_eq_left ((tvMaxBudget_nonneg P).trans hδ),
    dite_eq_right (not_lt.mpr hδ)]

/-- For `tvMaxBudget P ≤ δ`, `highWaterFillLevel P δ` collapses to `(supportCard P : ℝ)⁻¹`. -/
theorem highWaterFillLevel_eq_of_ge (P : PMF V) {δ : ℝ} (hδ : tvMaxBudget P ≤ δ) :
    highWaterFillLevel P δ = (supportCard P : ℝ)⁻¹ := by
  rw [highWaterFillLevel_def, dite_eq_left ((tvMaxBudget_nonneg P).trans hδ),
    dite_eq_right (not_lt.mpr hδ)]

private lemma clamp_add_sub_identities {ℓ h x : ℝ} (hℓh : ℓ ≤ h) :
    min h (max ℓ x) = x + max 0 (ℓ - x) - max 0 (x - h) ∧
      |min h (max ℓ x) - x| = max 0 (ℓ - x) + max 0 (x - h) := by
  rcases le_total x ℓ with hxℓ | hℓx
  · rw [max_eq_left hxℓ, min_eq_right hℓh, abs_of_nonneg (sub_nonneg.mpr hxℓ),
      max_eq_right (sub_nonneg.mpr hxℓ), max_eq_left (sub_nonpos.mpr (hxℓ.trans hℓh))]
    exact ⟨by ring, by ring⟩
  · rcases le_total x h with hxh | hhx
    · rw [max_eq_right hℓx, min_eq_right hxh, sub_self, abs_zero,
        max_eq_left (sub_nonpos.mpr hℓx), max_eq_left (sub_nonpos.mpr hxh)]
      exact ⟨by ring, by ring⟩
    · rw [max_eq_right (hℓh.trans hhx), min_eq_left hhx, abs_of_nonpos (sub_nonpos.mpr hhx),
        max_eq_left (sub_nonpos.mpr (hℓh.trans hhx)), max_eq_right (sub_nonneg.mpr hhx)]
      exact ⟨by ring, by ring⟩

/-- Normalization identity ensuring the clamped water-filling distribution sums to `1`. -/
lemma sum_clamp_eq_one_of_lt (P : PMF V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < tvMaxBudget P) :
    ∑ j : V, (if P j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (min (highWaterFillLevel P δ)
        (max (lowWaterFillLevel P δ) (P j).toReal))) = 1 := by
  let ℓ := lowWaterFillLevel P δ; let h := highWaterFillLevel P δ
  have hh0 : 0 ≤ h := (highWaterFillLevel_pos P δ).le
  have hℓh := lowWaterFillLevel_le_highWaterFillLevel P δ
  have hconv : (∑ j : V, if P j = 0 then (0 : ℝ≥0∞) else
      ENNReal.ofReal (min h (max ℓ (P j).toReal))) =
      ENNReal.ofReal (∑ j : V, if P j = 0 then (0 : ℝ) else min h (max ℓ (P j).toReal)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by by_cases hj : P j = 0 <;> simp [hj, hh0]]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : P j = 0 <;> simp [hj]
  have hsum : (∑ j : V, if P j = 0 then (0 : ℝ) else min h (max ℓ (P j).toReal)) = 1 := by
    simp_rw [fun j : V ↦ show (if P j = 0 then (0 : ℝ) else min h (max ℓ (P j).toReal)) =
        (P j).toReal + (if P j = 0 then 0 else max 0 (ℓ - (P j).toReal)) -
          (if P j = 0 then 0 else max 0 ((P j).toReal - h)) by
      by_cases hj : P j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact (clamp_add_sub_identities hℓh).1,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [PMF.sum_toReal_eq_one P, ← lowWaterFillExcess_def, ← highWaterFillDeficit_def,
      (lowWaterFillLevel_spec_of_lt P hδ0 hδmax).2.2,
      (highWaterFillLevel_spec_of_lt P hδ0 hδmax).2.2]; ring
  rw [hconv, hsum, ENNReal.ofReal_one]

/-- Maximum-entropy distribution under $\ell^1$ total-variation budget `δ` relative to `P`:
clamps positive masses to `[lowWaterFillLevel P δ, highWaterFillLevel P δ]` when
`0 ≤ δ < tvMaxBudget P`, saturates to `uniformOnSupport P` when `tvMaxBudget P ≤ δ`, and
returns `P` when `δ < 0`. -/
def tvOptimalDist (P : PMF V) (δ : ℝ) : PMF V :=
  if hδ0 : 0 ≤ δ then
    if hδmax : δ < tvMaxBudget P then
      PMF.ofFintype (fun j ↦ if P j = 0 then 0 else ENNReal.ofReal
        (min (highWaterFillLevel P δ) (max (lowWaterFillLevel P δ) (P j).toReal)))
        (sum_clamp_eq_one_of_lt P hδ0 hδmax)
    else uniformOnSupport P
  else P

/-- Definitional unfolding of `tvOptimalDist`. -/
lemma tvOptimalDist_def (P : PMF V) (δ : ℝ) :
    tvOptimalDist P δ = if hδ0 : 0 ≤ δ then if hδmax : δ < tvMaxBudget P then
      PMF.ofFintype (fun j ↦ if P j = 0 then 0 else ENNReal.ofReal
        (min (highWaterFillLevel P δ) (max (lowWaterFillLevel P δ) (P j).toReal)))
        (sum_clamp_eq_one_of_lt P hδ0 hδmax)
      else uniformOnSupport P else P := by rfl

/-- Unified pointwise real-mass formula for `tvOptimalDist P δ` across all `δ : ℝ`. -/
theorem tvOptimalDist_apply_toReal (P : PMF V) (δ : ℝ) (j : V) :
    (tvOptimalDist P δ j).toReal = if P j = 0 then 0 else
      min (highWaterFillLevel P δ) (max (lowWaterFillLevel P δ) (P j).toReal) := by
  by_cases hj : P j = 0
  · by_cases hδ0 : 0 ≤ δ
    · by_cases hδmax : δ < tvMaxBudget P
      · rw [tvOptimalDist_def, dite_eq_left hδ0, dite_eq_left hδmax]
        change (if P j = 0 then (0 : ℝ≥0∞) else _).toReal = _; simp [hj]
      · rw [tvOptimalDist_def, dite_eq_left hδ0, dite_eq_right hδmax,
          uniformOnSupport_apply_toReal]; simp [hj]
    · rw [tvOptimalDist_def, dite_eq_right hδ0]; simp [hj]
  · simp only [hj, ↓reduceIte]; by_cases hδ0 : 0 ≤ δ
    · by_cases hδmax : δ < tvMaxBudget P
      · rw [tvOptimalDist_def, dite_eq_left hδ0, dite_eq_left hδmax]
        change (if P j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal _).toReal = _
        simp only [hj, ↓reduceIte]; have hℓ0 := lowWaterFillLevel_pos P δ
        exact ENNReal.toReal_ofReal (le_min (hℓ0.le.trans
          (lowWaterFillLevel_le_highWaterFillLevel P δ)) (le_max_of_le_left hℓ0.le))
      · rw [tvOptimalDist_def, dite_eq_left hδ0, dite_eq_right hδmax,
          uniformOnSupport_apply_toReal, ite_eq_right hj,
          lowWaterFillLevel_eq_of_ge P (not_lt.mp hδmax),
          highWaterFillLevel_eq_of_ge P (not_lt.mp hδmax)]
        rcases le_total (supportCard P : ℝ)⁻¹ (P j).toReal with hle | hge
        · rw [max_eq_right hle, min_eq_left hle]
        · rw [max_eq_left hge, min_self]
    · rw [tvOptimalDist_def, dite_eq_right hδ0, lowWaterFillLevel_def, highWaterFillLevel_def,
        dite_eq_right hδ0, dite_eq_right hδ0, max_eq_right (minSupportProb_le hj),
        min_eq_right (le_maxSupportProb hj)]

/-- `tvOptimalDist P δ` preserves the support of `P` for every `δ : ℝ`. -/
@[simp]
theorem support_tvOptimalDist (P : PMF V) (δ : ℝ) : (tvOptimalDist P δ).support = P.support := by
  ext j; rw [PMF.mem_support_iff, PMF.mem_support_iff]
  by_cases hj : P j = 0
  · have hq0 : (tvOptimalDist P δ j).toReal = 0 := by
      rw [tvOptimalDist_apply_toReal, ite_eq_left hj]
    have hq : tvOptimalDist P δ j = 0 := ((ENNReal.toReal_eq_zero_iff
      (tvOptimalDist P δ j)).1 hq0).resolve_right (PMF.apply_ne_top _ j)
    simp [hj, hq]
  · have hℓ0 := lowWaterFillLevel_pos P δ
    have hpos : 0 < (tvOptimalDist P δ j).toReal := by
      rw [tvOptimalDist_apply_toReal, ite_eq_right hj]
      exact lt_min (hℓ0.trans_le (lowWaterFillLevel_le_highWaterFillLevel P δ))
        (lt_max_of_lt_left hℓ0)
    simp [hj, show tvOptimalDist P δ j ≠ 0 from fun h0 ↦ by simp [h0] at hpos]

/-- At zero budget `δ = 0`, `tvOptimalDist P 0 = P`. -/
@[simp]
theorem tvOptimalDist_zero (P : PMF V) : tvOptimalDist P 0 = P := by
  ext j; refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ j) (P.apply_ne_top j)).1 ?_
  rw [tvOptimalDist_apply_toReal]; by_cases hj : P j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]; by_cases hmax : (0 : ℝ) < tvMaxBudget P
    · have hne : P ≠ uniformOnSupport P := mt (tvMaxBudget_eq_zero_iff P).2 hmax.ne'
      rw [lowWaterFillLevel_eq_of_spec P le_rfl hmax le_rfl
          (minSupportProb_lt_inv_supportCard_of_ne hne)
          (by rw [lowWaterFillExcess_minSupportProb]; norm_num),
        highWaterFillLevel_eq_of_spec P le_rfl hmax
          (inv_supportCard_lt_maxSupportProb_of_ne hne) le_rfl
          (by rw [highWaterFillDeficit_maxSupportProb]; norm_num),
        max_eq_right (minSupportProb_le hj), min_eq_right (le_maxSupportProb hj)]
    · have h0 : tvMaxBudget P = 0 := le_antisymm (not_lt.mp hmax) (tvMaxBudget_nonneg P)
      have hu : (P j).toReal = (supportCard P : ℝ)⁻¹ := by
        rw [congrArg (fun R : PMF V ↦ (R j).toReal) ((tvMaxBudget_eq_zero_iff P).1 h0),
          uniformOnSupport_apply_toReal, ite_eq_right hj]
      rw [lowWaterFillLevel_eq_of_ge P h0.le, highWaterFillLevel_eq_of_ge P h0.le,
        hu, max_self, min_self]

/-- For `tvMaxBudget P ≤ δ`, `tvOptimalDist P δ` saturates at `uniformOnSupport P`. -/
theorem tvOptimalDist_eq_uniformOnSupport_of_ge (P : PMF V) {δ : ℝ} (hδ : tvMaxBudget P ≤ δ) :
    tvOptimalDist P δ = uniformOnSupport P := by
  rw [tvOptimalDist_def, dite_eq_left ((tvMaxBudget_nonneg P).trans hδ),
    dite_eq_right (not_lt.mpr hδ)]

/-- Exact $\ell^1$ total-variation distance between `tvOptimalDist P δ` and `P` for `0 ≤ δ`:
`tvDistL1 (tvOptimalDist P δ) P = min δ (tvMaxBudget P)`. -/
theorem tvDistL1_tvOptimalDist (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    tvDistL1 (tvOptimalDist P δ) P = min δ (tvMaxBudget P) := by
  by_cases hδmax : δ < tvMaxBudget P
  · rw [min_eq_left hδmax.le, tvDistL1_def]
    simp_rw [fun j : V ↦ show |(tvOptimalDist P δ j).toReal - (P j).toReal| =
        (if P j = 0 then 0 else max 0 (lowWaterFillLevel P δ - (P j).toReal)) +
          (if P j = 0 then 0 else max 0 ((P j).toReal - highWaterFillLevel P δ)) by
      rw [tvOptimalDist_apply_toReal]; by_cases hj : P j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        exact (clamp_add_sub_identities (lowWaterFillLevel_le_highWaterFillLevel P δ)).2,
      Finset.sum_add_distrib, ← lowWaterFillExcess_def, ← highWaterFillDeficit_def]
    rw [(lowWaterFillLevel_spec_of_lt P hδ hδmax).2.2,
      (highWaterFillLevel_spec_of_lt P hδ hδmax).2.2]; ring
  · have hge := not_lt.mp hδmax
    rw [min_eq_right hge, tvOptimalDist_eq_uniformOnSupport_of_ge P hge, tvMaxBudget_def]

/-- `tvOptimalDist P δ` is TV-feasible for every `0 ≤ δ`. -/
theorem isTVFeasible_tvOptimalDist (P : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsTVFeasible P δ (tvOptimalDist P δ) :=
  ⟨(support_tvOptimalDist P δ).subset, (tvDistL1_tvOptimalDist P hδ).trans_le (min_le_left _ _)⟩

end TVOptimalDistribution

section Optimality

private lemma negMulLog_sub_tangent_eq {q x : ℝ} (hq : 0 < q) :
    -(1 + Real.log q) * (x - q) - (Real.negMulLog x - Real.negMulLog q) =
      q * InformationTheory.klFun (x / q) := by
  rw [InformationTheory.klFun_apply, Real.negMulLog, Real.negMulLog]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp; ring
  · rw [Real.log_div hx0 hq.ne']; have hq_ne := hq.ne'; field_simp; ring

private lemma negMulLog_tangent_bound {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    Real.negMulLog x - Real.negMulLog q ≤ -(1 + Real.log q) * (x - q) := by
  have := negMulLog_sub_tangent_eq (x := x) hq
  have := mul_nonneg hq.le (InformationTheory.klFun_nonneg (div_nonneg hx hq.le)); linarith

private lemma negMulLog_tangent_eq_iff {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    Real.negMulLog x - Real.negMulLog q = -(1 + Real.log q) * (x - q) ↔ x = q := by
  have hid := negMulLog_sub_tangent_eq (x := x) hq
  refine ⟨fun heq ↦ (div_eq_one_iff_eq hq.ne').mp ((InformationTheory.klFun_eq_zero_iff
    (div_nonneg hx hq.le)).mp ((mul_eq_zero.mp (by linarith)).resolve_left hq.ne')),
    fun hEq ↦ by rw [hEq]; simp⟩

private lemma tangent_le_dual_upper {ℓ h p x : ℝ} (hℓ0 : 0 < ℓ) (hℓh : ℓ < h) :
    -(1 + Real.log (min h (max ℓ p))) * (x - min h (max ℓ p)) ≤
      -(1 + (Real.log ℓ + Real.log h) / 2) * (x - min h (max ℓ p)) +
        ((Real.log h - Real.log ℓ) / 2) * (|x - p| - |min h (max ℓ p) - p|) := by
  set q := min h (max ℓ p); set c := (Real.log ℓ + Real.log h) / 2
  set M := (Real.log h - Real.log ℓ) / 2
  have hM : 0 < M := by dsimp only [M]; linarith [Real.log_lt_log hℓ0 hℓh]
  suffices hdual : -(Real.log q - c) * (x - q) ≤ M * (|x - p| - |q - p|) by
    have hsplit : -(1 + Real.log q) * (x - q) = -(1 + c) * (x - q) - (Real.log q - c) * (x - q) :=
      by ring
    linarith
  rcases le_total p ℓ with hpℓ | hℓp
  · have hq : q = ℓ := by dsimp only [q]; rw [max_eq_left hpℓ, min_eq_right hℓh.le]
    have hlog : Real.log q - c = -M := by rw [hq]; dsimp only [c, M]; ring
    have habs : |q - p| = ℓ - p := by rw [hq, abs_of_nonneg (sub_nonneg.mpr hpℓ)]
    have hdiff : x - ℓ ≤ |x - p| - (ℓ - p) := by linarith [le_abs_self (x - p)]
    rw [hlog, habs, hq]; nlinarith
  · rcases le_total h p with hhp | hph
    · have hq : q = h := by dsimp only [q]; rw [max_eq_right (hℓh.le.trans hhp), min_eq_left hhp]
      have hlog : Real.log q - c = M := by rw [hq]; dsimp only [c, M]; ring
      have habs : |q - p| = p - h := by rw [hq, abs_of_nonpos (sub_nonpos.mpr hhp)]; ring
      have hdiff : h - x ≤ |x - p| - (p - h) := by linarith [neg_le_abs (x - p)]
      rw [hlog, habs, hq]; nlinarith
    · have hq : q = p := by dsimp only [q]; rw [max_eq_right hℓp, min_eq_right hph]
      have hlog : |Real.log q - c| ≤ M := by
        rw [hq, abs_le]; have := Real.log_le_log hℓ0 hℓp
        have := Real.log_le_log (hℓ0.trans_le hℓp) hph; dsimp only [c, M]; constructor <;> linarith
      calc -(Real.log q - c) * (x - q) ≤ |-(Real.log q - c) * (x - q)| := le_abs_self _
        _ = |Real.log q - c| * |x - q| := by rw [abs_mul, abs_neg]
        _ ≤ M * |x - q| := mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
        _ = M * (|x - p| - |q - p|) := by rw [hq, sub_self, abs_zero, sub_zero]

private def tvDualGap {V : Type*} [Fintype V] (P Q : PMF V) (δ : ℝ) (j : V) : ℝ :=
  -(1 + (Real.log (lowWaterFillLevel P δ) + Real.log (highWaterFillLevel P δ)) / 2) *
      ((Q j).toReal - (tvOptimalDist P δ j).toReal) +
    ((Real.log (highWaterFillLevel P δ) - Real.log (lowWaterFillLevel P δ)) / 2) *
      (|(Q j).toReal - (P j).toReal| - |(tvOptimalDist P δ j).toReal - (P j).toReal|)

private lemma entropy_sub_tvOptimalDist_bound {V : Type*} [Fintype V] {P Q : PMF V} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ < tvMaxBudget P) (hQ : IsTVFeasible P δ Q) :
    (∀ j : V, Real.negMulLog (Q j).toReal - Real.negMulLog (tvOptimalDist P δ j).toReal ≤
      tvDualGap P Q δ j) ∧ (∑ j : V, tvDualGap P Q δ j) ≤ 0 ∧
      ((∀ j : V, Real.negMulLog (Q j).toReal - Real.negMulLog (tvOptimalDist P δ j).toReal =
        tvDualGap P Q δ j) → Q = tvOptimalDist P δ) := by
  have hℓ0 := lowWaterFillLevel_pos P δ
  have hℓh := lowWaterFillLevel_lt_highWaterFillLevel P hδ hδmax
  have hM : 0 < (Real.log (highWaterFillLevel P δ) - Real.log (lowWaterFillLevel P δ)) / 2 := by
    linarith [Real.log_lt_log hℓ0 hℓh]
  have hpt : ∀ j : V, (Real.negMulLog (Q j).toReal - Real.negMulLog (tvOptimalDist P δ j).toReal ≤
        tvDualGap P Q δ j) ∧ ((Real.negMulLog (Q j).toReal -
          Real.negMulLog (tvOptimalDist P δ j).toReal = tvDualGap P Q δ j) →
          (Q j).toReal = (tvOptimalDist P δ j).toReal) := fun j ↦ by
    by_cases hj : P j = 0
    · have hj_not : j ∉ P.support := (P.apply_eq_zero_iff j).1 hj
      have hQj0 : Q j = 0 := (Q.apply_eq_zero_iff j).2 fun hm ↦ hj_not (hQ.1 hm)
      have hQs0 : tvOptimalDist P δ j = 0 := ((tvOptimalDist P δ).apply_eq_zero_iff j).2
        fun hm ↦ hj_not ((support_tvOptimalDist P δ) ▸ hm)
      simp [tvDualGap, hj, hQj0, hQs0]
    · have hQsj : (tvOptimalDist P δ j).toReal =
          min (highWaterFillLevel P δ) (max (lowWaterFillLevel P δ) (P j).toReal) := by
        rw [tvOptimalDist_apply_toReal, ite_eq_right hj]
      have hQs_pos : 0 < (tvOptimalDist P δ j).toReal := by
        rw [hQsj]; exact lt_min (hℓ0.trans hℓh) (lt_max_of_lt_left hℓ0)
      have htan := negMulLog_tangent_bound hQs_pos (ENNReal.toReal_nonneg (a := Q j))
      have hdual := tangent_le_dual_upper (x := (Q j).toReal) (p := (P j).toReal) hℓ0 hℓh
      dsimp only [tvDualGap]; rw [← hQsj] at hdual
      exact ⟨htan.trans hdual, fun heq ↦ (negMulLog_tangent_eq_iff hQs_pos
        ENNReal.toReal_nonneg).1 (by linarith)⟩
  refine ⟨fun j ↦ (hpt j).1, ?_, fun hall ↦ ?_⟩
  · simp only [tvDualGap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      PMF.sum_toReal_eq_one Q, PMF.sum_toReal_eq_one (tvOptimalDist P δ), sub_self, mul_zero,
      zero_add, ← tvDistL1_def, tvDistL1_tvOptimalDist P hδ, min_eq_left hδmax.le]
    exact mul_nonpos_of_nonneg_of_nonpos hM.le (sub_nonpos.mpr hQ.2)
  · ext j; exact (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top j)
      (PMF.apply_ne_top (tvOptimalDist P δ) j)).1 ((hpt j).2 (hall j))

variable {V : Type*} [Fintype V]

/-- **Global entropy optimality under total-variation constraint**: for any `0 ≤ δ` and any
TV-feasible distribution `Q` (`Q.support ⊆ P.support` and `tvDistL1 Q P ≤ δ`),
`pmfShannonEntropyReal Q ≤ pmfShannonEntropyReal (tvOptimalDist P δ)`. -/
theorem pmfShannonEntropyReal_le_tvOptimalDist {P Q : PMF V} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsTVFeasible P δ Q) : InformationTheory.pmfShannonEntropyReal Q ≤
      InformationTheory.pmfShannonEntropyReal (tvOptimalDist P δ) := by
  by_cases hδmax : δ < tvMaxBudget P
  · obtain ⟨hpt, hsum, _⟩ := entropy_sub_tvOptimalDist_bound hδ hδmax hQ
    have hdiff : InformationTheory.pmfShannonEntropyReal Q -
        InformationTheory.pmfShannonEntropyReal (tvOptimalDist P δ) ≤ 0 := by
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun j _ ↦ hpt j).trans hsum
    linarith
  · rw [tvOptimalDist_eq_uniformOnSupport_of_ge P (not_lt.mp hδmax),
      pmfShannonEntropyReal_uniformOnSupport]
    exact pmfShannonEntropyReal_le_log_supportCard hQ.1

/-- **Uniqueness of the TV-constrained entropy maximizer**: for `0 ≤ δ` and any TV-feasible
distribution `Q`, `pmfShannonEntropyReal Q = pmfShannonEntropyReal (tvOptimalDist P δ)` if and
only if `Q = tvOptimalDist P δ`. -/
theorem pmfShannonEntropyReal_eq_tvOptimalDist_iff {P Q : PMF V} {δ : ℝ} (hδ : 0 ≤ δ)
    (hQ : IsTVFeasible P δ Q) : InformationTheory.pmfShannonEntropyReal Q =
      InformationTheory.pmfShannonEntropyReal (tvOptimalDist P δ) ↔ Q = tvOptimalDist P δ := by
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  by_cases hδmax : δ < tvMaxBudget P
  · obtain ⟨hfg, hsum_g, heq_of⟩ := entropy_sub_tvOptimalDist_bound hδ hδmax hQ
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hfg j
    have hsum_f : (∑ j : V,
        (Real.negMulLog (Q j).toReal - Real.negMulLog (tvOptimalDist P δ j).toReal)) = 0 := by
      rw [Finset.sum_sub_distrib, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
        heq, sub_self]
    have hsum_diff : (∑ j : V, (tvDualGap P Q δ j -
        (Real.negMulLog (Q j).toReal - Real.negMulLog (tvOptimalDist P δ j).toReal))) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      fun j _ ↦ sub_nonneg.mpr (hfg j)).mp hsum_diff
    exact heq_of fun j ↦ (sub_eq_zero.mp (hall j (Finset.mem_univ j))).symm
  · rw [tvOptimalDist_eq_uniformOnSupport_of_ge P (not_lt.mp hδmax)] at heq ⊢
    rw [pmfShannonEntropyReal_uniformOnSupport] at heq
    exact (pmfShannonEntropyReal_eq_log_supportCard_iff hQ.1).1 heq

/-- Base-`b` Shannon entropy optimality of `tvOptimalDist P δ` for any logarithm base `1 < b`. -/
theorem pmfShannonEntropyBase_le_tvOptimalDist {b : ℝ} (hb : 1 < b) {P Q : PMF V} {δ : ℝ}
    (hδ : 0 ≤ δ) (hQ : IsTVFeasible P δ Q) :
    pmfShannonEntropyBase b Q ≤ pmfShannonEntropyBase b (tvOptimalDist P δ) :=
  (pmfShannonEntropyBase_le_iff hb Q (tvOptimalDist P δ)).2
    (pmfShannonEntropyReal_le_tvOptimalDist hδ hQ)

/-- Base-`b` Shannon entropy uniqueness of `tvOptimalDist P δ` for any logarithm base `1 < b`. -/
theorem pmfShannonEntropyBase_eq_tvOptimalDist_iff {b : ℝ} (hb : 1 < b) {P Q : PMF V} {δ : ℝ}
    (hδ : 0 ≤ δ) (hQ : IsTVFeasible P δ Q) :
    pmfShannonEntropyBase b Q = pmfShannonEntropyBase b (tvOptimalDist P δ) ↔
      Q = tvOptimalDist P δ :=
  (pmfShannonEntropyBase_eq_iff hb Q (tvOptimalDist P δ)).trans
    (pmfShannonEntropyReal_eq_tvOptimalDist_iff hδ hQ)

end Optimality

end Papers.arxiv_2410_04328

end
