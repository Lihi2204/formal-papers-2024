module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Saha, Amit Kumar Pal, Soumon Roy,
   "Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions",
   arXiv:2403.17033, https://arxiv.org/abs/2403.17033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Weighted Value Sharing and Nevanlinna Counting Functions

This module formalizes under standard Lean axioms the foundational definitions and basic
identities for Nevanlinna small error quantities, counting multiplicities (CM) and ignoring
multiplicities (IM) value sharing, multiplicity-restricted and weighted Nevanlinna counting
functions, Lahiri's weighted value sharing `(a, k)`, and the auxiliary meromorphic function `H`
used in uniqueness theorems for meromorphic functions on `ℂ`.

## Main declarations

* `Papers.«arxiv-2403.17033».IsSmallQuantity`: Nevanlinna small error quantity `S(r, h)` satisfying
  `S(r) = o(T(r, h))` as `r → ∞` outside a subset of `(0, ∞)` of finite Lebesgue measure.
* `Papers.«arxiv-2403.17033».frequently_notMem_of_volume_lt_top`: every subset of `ℝ` of finite
  Lebesgue measure has arbitrarily large real numbers in its complement.
* `Papers.«arxiv-2403.17033».not_isSmallQuantity_characteristic`,
  `Papers.«arxiv-2403.17033».IsSmallQuantity.of_isBigO_one`,
  `Papers.«arxiv-2403.17033».IsSmallQuantity.congr_characteristic_isBigO_one`,
  `Papers.«arxiv-2403.17033».IsSmallQuantity.exists_forall_of_ge_one`,
  `Papers.«arxiv-2403.17033».IsSmallQuantity.exists_forall_add_of_ge_one`: non-degeneracy, `O(1)`
  inclusion, `O(1)` characteristic invariance, and extension from `[1, ∞)` to `ℝ` for small error
  quantities.
* `Papers.«arxiv-2403.17033».valueDivisor`, `Papers.«arxiv-2403.17033».SharesCM`,
  `Papers.«arxiv-2403.17033».SharesIM`: unified `a`-point multiplicity divisor on `WithTop ℂ` and
  CM / IM value sharing.
* `Papers.«arxiv-2403.17033».simpleDivisor`, `Papers.«arxiv-2403.17033».simpleLogCounting`,
  `Papers.«arxiv-2403.17033».reducedSimpleLogCounting`: simple `a`-point divisor and counting
  functions `N(r, a; f |= 1)` and `N̄(r, a; f |= 1)`.
* `Papers.«arxiv-2403.17033».reducedGeDivisor`, `Papers.«arxiv-2403.17033».reducedLogCountingGe`:
  reduced counting function `N̄(r, a; f |≥ k)` of `a`-points of multiplicity at least `k`.
* `Papers.«arxiv-2403.17033».logCountingWeightTwo`,
  `Papers.«arxiv-2403.17033».maxLogCountingWeightTwo`,
  `Papers.«arxiv-2403.17033».maxCharacteristic`: weight-two counting function `N₂(r, a; f)` and
  pointwise maxima `N₂(r, a)` and `T(r)`.
* `Papers.«arxiv-2403.17033».reducedLargerDivisor`,
  `Papers.«arxiv-2403.17033».reducedLargerLogCounting`,
  `Papers.«arxiv-2403.17033».equalSimpleDivisor`,
  `Papers.«arxiv-2403.17033».equalSimpleLogCounting`,
  `Papers.«arxiv-2403.17033».reducedEqualMultDivisor`,
  `Papers.«arxiv-2403.17033».reducedEqualMultLogCounting`: joint multiplicity-comparison counting
  functions `N̄_L(r, a; f)`, `N_E^{1)}(r, a; f)`, and `N̄_E^{(2}(r, a; f)`.
* `Papers.«arxiv-2403.17033».unequalMultDivisor`,
  `Papers.«arxiv-2403.17033».reducedUnequalLogCounting`: unequal-multiplicity reduced counting
  function `N̄_*(r, a; f, g)`, its symmetry, and its decomposition `N̄_L(r, a; f) + N̄_L(r, a; g)`
  under IM sharing.
* `Papers.«arxiv-2403.17033».weightedPointSet`, `Papers.«arxiv-2403.17033».SharesWithWeight`:
  Lahiri's `k`-weighted point divisor `E_k(a; f)`, weighted sharing `(a, k)`, monotonicity in `k`,
  and multiplicity/counting consequences at weights `0`, `1`, `2`, and `⊤`.
* `Papers.«arxiv-2403.17033».auxH`: Lahiri's auxiliary function
  `H = (f'' / f' - 2 f' / (f - 1)) - (g'' / g' - 2 g' / (g - 1))`, its meromorphy, skew-symmetry,
  and codiscrete congruence.

## Source correspondence

* `main.tex` (`arXiv:2403.17033`):
  - Section 1 (`main.tex:66–68`): `IsSmallQuantity` and small-error algebra.
  - Section 1 (`main.tex:70`): `valueDivisor`, `SharesCM`, `SharesIM`.
  - Section 1, Definition 1.1 (`main.tex:71–73`): `simpleDivisor`, `simpleLogCounting`,
    `reducedSimpleLogCounting`, `reducedSimpleLogCounting_eq_simpleLogCounting`.
  - Section 1, Definition 1.2 (`main.tex:74–76`): `reducedGeDivisor`, `reducedLogCountingGe`,
    `truncatedLogCounting_eq_simple_add_reducedGe_two`.
  - Section 1, Definition 1.3 (`main.tex:77–79, 115, 130`): `logCountingWeightTwo`,
    `maxLogCountingWeightTwo`, `maxCharacteristic`.
  - Section 1, Definition 1.4 (`main.tex:80–83`): `reducedLargerDivisor`,
    `reducedLargerLogCounting`, `equalSimpleDivisor`, `equalSimpleLogCounting`,
    `reducedEqualMultDivisor`, `reducedEqualMultLogCounting`.
  - Section 1, Definition 1.5 (`main.tex:84–87`): `unequalMultDivisor`,
    `reducedUnequalLogCounting`, `reducedUnequalLogCounting_comm`,
    `reducedUnequalLogCounting_eq_add_reducedLargerLogCounting`.
  - Section 1, Definition 1.6 (`main.tex:88–91`): `weightedPointSet`, `SharesWithWeight`,
    `SharesWithWeight.mono`, `logCounting_bound_of_sharesWithWeight_two`.
  - Section 3 (`main.tex:154–155`): `auxH`, `meromorphic_auxH`, `auxH_symm`,
    `auxH_congr_codiscrete`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Nevanlinna Small Error Quantity `S(r, h)` -/

/-- A real-valued function `S : ℝ → ℝ` is a Nevanlinna small error quantity `S(r, h)` with respect
to `h : ℂ → ℂ` if there exists a subset `E ⊆ (0, ∞)` of finite Lebesgue measure such that
`|S r| ≤ ε * T(r, h)` eventually as `r → ∞` outside `E` for every `ε > 0`. -/
def IsSmallQuantity (h : ℂ → ℂ) (S : ℝ → ℝ) : Prop :=
  ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
    ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop,
      r ∉ E → |S r| ≤ ε * ValueDistribution.characteristic h ⊤ r

theorem isSmallQuantity_def (h : ℂ → ℂ) (S : ℝ → ℝ) :
    IsSmallQuantity h S =
      (∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
        ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop,
          r ∉ E → |S r| ≤ ε * ValueDistribution.characteristic h ⊤ r) := by rfl

@[grind =]
theorem isSmallQuantity_iff (h : ℂ → ℂ) (S : ℝ → ℝ) :
    IsSmallQuantity h S ↔
      ∃ E : Set ℝ, E ⊆ Set.Ioi 0 ∧ MeasureTheory.volume E < ⊤ ∧
        ∀ ε > 0, ∀ᶠ r : ℝ in Filter.atTop,
          r ∉ E → |S r| ≤ ε * ValueDistribution.characteristic h ⊤ r := by rfl

/-- The identically zero function is a small error quantity for every `h : ℂ → ℂ`. -/
@[simp]
theorem IsSmallQuantity.zero (h : ℂ → ℂ) : IsSmallQuantity h (fun _ ↦ 0) := by
  exact ⟨∅, empty_subset _, by simp, fun ε hε ↦ (eventually_ge_atTop 1).mono fun _ hr _ ↦ by
    simpa using mul_nonneg hε.le (ValueDistribution.characteristic_nonneg hr)⟩

/-- Small error quantities are closed under negation. -/
theorem IsSmallQuantity.neg {h : ℂ → ℂ} {S : ℝ → ℝ} (hS : IsSmallQuantity h S) :
    IsSmallQuantity h (fun r ↦ -S r) := by
  obtain ⟨E, hE_pos, hE_vol, hS⟩ := hS
  exact ⟨E, hE_pos, hE_vol, fun ε hε ↦ (hS ε hε).mono fun _ hr hrE ↦ by simpa using hr hrE⟩

/-- Small error quantities are closed under pointwise addition. -/
theorem IsSmallQuantity.add {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallQuantity h S₁) (h₂ : IsSmallQuantity h S₂) :
    IsSmallQuantity h (fun r ↦ S₁ r + S₂ r) := by
  obtain ⟨E₁, hE₁_pos, hE₁_vol, hS₁⟩ := h₁
  obtain ⟨E₂, hE₂_pos, hE₂_vol, hS₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, union_subset hE₁_pos hE₂_pos,
    (measure_union_le E₁ E₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hE₁_vol, hE₂_vol⟩),
    fun ε hε ↦ ?_⟩
  filter_upwards [hS₁ (ε / 2) (half_pos hε), hS₂ (ε / 2) (half_pos hε)] with r hr₁ hr₂ hrE
  linarith [abs_add_le (S₁ r) (S₂ r), hr₁ fun h ↦ hrE (Or.inl h), hr₂ fun h ↦ hrE (Or.inr h)]

/-- Small error quantities are closed under pointwise subtraction. -/
theorem IsSmallQuantity.sub {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallQuantity h S₁) (h₂ : IsSmallQuantity h S₂) :
    IsSmallQuantity h (fun r ↦ S₁ r - S₂ r) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Small error quantities are closed under multiplication by real constants. -/
theorem IsSmallQuantity.const_mul {h : ℂ → ℂ} {S : ℝ → ℝ}
    (hS : IsSmallQuantity h S) (c : ℝ) :
    IsSmallQuantity h (fun r ↦ c * S r) := by
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨E, hE_pos, hE_vol, hS⟩ := hS
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨E, hE_pos, hE_vol, fun ε hε ↦
      (hS (ε / |c|) (div_pos hε hc_pos)).mono fun r hr hrE ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hr hrE) hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])

/-- Small error quantities are closed under finite sums. -/
theorem IsSmallQuantity.sum {ι : Type*} {h : ℂ → ℂ} (s : Finset ι) {S : ι → ℝ → ℝ}
    (hS : ∀ i ∈ s, IsSmallQuantity h (S i)) :
    IsSmallQuantity h (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hS a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- Any function eventually dominated in absolute value by a small error quantity is itself a small
error quantity. -/
theorem IsSmallQuantity.of_abs_le {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallQuantity h S₁) (hle : ∀ᶠ r : ℝ in Filter.atTop, |S₂ r| ≤ |S₁ r|) :
    IsSmallQuantity h S₂ := by
  obtain ⟨E, hE_pos, hE_vol, hS₁⟩ := h₁
  refine ⟨E, hE_pos, hE_vol, fun ε hε ↦ ?_⟩
  filter_upwards [hS₁ ε hε, hle] with r hr₁ hrle hrE
  exact hrle.trans (hr₁ hrE)

/-- Small error quantities are closed under taking absolute values. -/
theorem IsSmallQuantity.abs {h : ℂ → ℂ} {S : ℝ → ℝ} (hS : IsSmallQuantity h S) :
    IsSmallQuantity h (fun r ↦ |S r|) :=
  hS.of_abs_le (Eventually.of_forall fun r ↦ by rw [abs_abs])

/-- Small error quantities are closed under pointwise maximum. -/
theorem IsSmallQuantity.max {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallQuantity h S₁) (h₂ : IsSmallQuantity h S₂) :
    IsSmallQuantity h (fun r ↦ Max.max (S₁ r) (S₂ r)) := by
  obtain ⟨E₁, hE₁_pos, hE₁_vol, hS₁⟩ := h₁
  obtain ⟨E₂, hE₂_pos, hE₂_vol, hS₂⟩ := h₂
  refine ⟨E₁ ∪ E₂, union_subset hE₁_pos hE₂_pos,
    (measure_union_le E₁ E₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hE₁_vol, hE₂_vol⟩),
    fun ε hε ↦ ?_⟩
  filter_upwards [hS₁ ε hε, hS₂ ε hε] with r hr₁ hr₂ hrE
  rcases le_total (S₁ r) (S₂ r) with hle | hle
  · rw [max_eq_right hle]; exact hr₂ fun h ↦ hrE (Or.inr h)
  · rw [max_eq_left hle]; exact hr₁ fun h ↦ hrE (Or.inl h)

/-- Small error quantities are invariant under eventual equality at `+∞`. -/
theorem IsSmallQuantity.congr_eventually {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallQuantity h S₁) (heq : S₁ =ᶠ[Filter.atTop] S₂) :
    IsSmallQuantity h S₂ :=
  h₁.of_abs_le (heq.mono fun _ hr ↦ by rw [hr])

/-- Equivalence of `IsSmallQuantity` under eventual equality at `+∞`. -/
theorem isSmallQuantity_congr_eventually {h : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (heq : S₁ =ᶠ[Filter.atTop] S₂) :
    IsSmallQuantity h S₁ ↔ IsSmallQuantity h S₂ :=
  ⟨fun h₁ ↦ h₁.congr_eventually heq, fun h₂ ↦ h₂.congr_eventually heq.symm⟩

/-- Every subset `E ⊆ ℝ` of finite Lebesgue measure omits arbitrarily large real numbers. -/
theorem frequently_notMem_of_volume_lt_top {E : Set ℝ} (hE : MeasureTheory.volume E < ⊤) :
    ∃ᶠ r : ℝ in Filter.atTop, r ∉ E := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hnot
  set L := (MeasureTheory.volume E).toReal + 1
  have hsub : Set.Icc R₀ (R₀ + L) ⊆ E := fun x hx ↦ hR₀ x hx.1
  have hmeas : ENNReal.ofReal L ≤ MeasureTheory.volume E := by
    have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rwa [Real.volume_Icc, add_sub_cancel_left] at hmono
  have hto := ENNReal.toReal_mono hE.ne hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  linarith

/-- For a meromorphic function `h : ℂ → ℂ` that is not codiscretely constant, its Nevanlinna
characteristic `T(r, h)` is not a small error quantity `S(r, h)`. -/
theorem not_isSmallQuantity_characteristic {h : ℂ → ℂ} (hh : Meromorphic h)
    (hh_nc : ¬ ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ¬ IsSmallQuantity h (ValueDistribution.characteristic h ⊤) := by
  rintro ⟨E, _, hE_vol, hS⟩
  have hT_pos : ∀ᶠ r : ℝ in Filter.atTop, 0 < ValueDistribution.characteristic h ⊤ r :=
    (ValueDistribution.tendsto_characteristic_top_atTop hh hh_nc).eventually_gt_atTop 0
  obtain ⟨r, hrE, hr_pos, hr_le⟩ :=
    (frequently_notMem_of_volume_lt_top hE_vol |>.and_eventually
      (hT_pos.and (hS (1 / 2) (by norm_num)))).exists
  have hbound := hr_le hrE
  rw [abs_of_pos hr_pos] at hbound
  linarith

/-- For a meromorphic function `h : ℂ → ℂ` that is not codiscretely constant, any `O(1)` function
at `+∞` is a small error quantity `S(r, h)` (with empty exceptional set). -/
theorem IsSmallQuantity.of_isBigO_one {h : ℂ → ℂ} {S : ℝ → ℝ} (hh : Meromorphic h)
    (hh_nc : ¬ ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hO : S =O[Filter.atTop] (1 : ℝ → ℝ)) :
    IsSmallQuantity h S := by
  obtain ⟨C, hC⟩ := hO.bound
  set M := Max.max C 0
  have hlim := ValueDistribution.tendsto_characteristic_top_atTop hh hh_nc
  refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  filter_upwards [hC, hlim.eventually_ge_atTop (M / ε)] with r hrC hrT _
  have hSr : |S r| ≤ M := by
    have hrC' : |S r| ≤ C := by simpa using hrC
    exact hrC'.trans (le_max_left C 0)
  calc |S r| ≤ M := hSr
    _ = ε * (M / ε) := (mul_div_cancel₀ M hε.ne').symm
    _ ≤ ε * ValueDistribution.characteristic h ⊤ r :=
        mul_le_mul_of_nonneg_left hrT hε.le

/-- For a meromorphic function `h : ℂ → ℂ` that is not codiscretely constant, every constant
function `fun _ ↦ c` is a small error quantity `S(r, h)`. -/
theorem IsSmallQuantity.of_const {h : ℂ → ℂ} (hh : Meromorphic h)
    (hh_nc : ¬ ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c) (c : ℝ) :
    IsSmallQuantity h (fun _ ↦ c) :=
  IsSmallQuantity.of_isBigO_one hh hh_nc
    (Asymptotics.isBigO_iff.mpr ⟨|c|, Eventually.of_forall fun _ ↦ by simp⟩)

private lemma isSmallQuantity_of_characteristic_sub_isBigO_one {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hO : (ValueDistribution.characteristic f ⊤ - ValueDistribution.characteristic g ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ))
    (hS : IsSmallQuantity f S) :
    IsSmallQuantity g S := by
  obtain ⟨C, hC⟩ := hO.bound
  set M := Max.max C 1
  have hlim := ValueDistribution.tendsto_characteristic_top_atTop hg hg_nc
  obtain ⟨E, hE_pos, hE_vol, hSf⟩ := hS
  refine ⟨E, hE_pos, hE_vol, fun ε hε ↦ ?_⟩
  filter_upwards [hSf (ε / 2) (half_pos hε), hC, hlim.eventually_ge_atTop M] with r hrS hrC hrT hrE
  have hdiff : ValueDistribution.characteristic f ⊤ r - ValueDistribution.characteristic g ⊤ r
      ≤ M := by
    have h1 : |ValueDistribution.characteristic f ⊤ r - ValueDistribution.characteristic g ⊤ r|
        ≤ C := by simpa using hrC
    exact (le_abs_self _).trans (h1.trans (le_max_left C 1))
  have hTf_le : ValueDistribution.characteristic f ⊤ r ≤
      2 * ValueDistribution.characteristic g ⊤ r := by linarith
  calc |S r| ≤ (ε / 2) * ValueDistribution.characteristic f ⊤ r := hrS hrE
    _ ≤ (ε / 2) * (2 * ValueDistribution.characteristic g ⊤ r) :=
        mul_le_mul_of_nonneg_left hTf_le (half_pos hε).le
    _ = ε * ValueDistribution.characteristic g ⊤ r := by ring

/-- If `f` and `g` are meromorphic functions on `ℂ` that are not codiscretely constant and whose
Nevanlinna characteristics differ by `O(1)`, then `IsSmallQuantity f S ↔ IsSmallQuantity g S`. -/
theorem IsSmallQuantity.congr_characteristic_isBigO_one {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ c)
    (hO : (ValueDistribution.characteristic f ⊤ - ValueDistribution.characteristic g ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ)) :
    IsSmallQuantity f S ↔ IsSmallQuantity g S := by
  refine ⟨isSmallQuantity_of_characteristic_sub_isBigO_one hg hg_nc hO, ?_⟩
  have hO' : (ValueDistribution.characteristic g ⊤ - ValueDistribution.characteristic f ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    exact Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun r hr ↦ by simpa [abs_sub_comm] using hr⟩
  exact isSmallQuantity_of_characteristic_sub_isBigO_one hf hf_nc hO'

/-- An inequality `L r ≤ R r + S₀ r` holding eventually at `+∞` with a small error quantity `S₀`
extends to an inequality `L r ≤ R r + S r` for all `r : ℝ` with a small error quantity `S`. -/
theorem IsSmallQuantity.exists_forall_of_eventually {h : ℂ → ℂ} {S₀ L R : ℝ → ℝ}
    (hS₀ : IsSmallQuantity h S₀) (hle : ∀ᶠ r : ℝ in Filter.atTop, L r ≤ R r + S₀ r) :
    ∃ S : ℝ → ℝ, IsSmallQuantity h S ∧ ∀ r : ℝ, L r ≤ R r + S r := by
  classical
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hle
  refine ⟨fun r ↦ if R₀ ≤ r then S₀ r else L r - R r, ?_, fun r ↦ ?_⟩
  · refine hS₀.congr_eventually ?_
    filter_upwards [eventually_ge_atTop R₀] with r hr
    simp [hr]
  · dsimp only
    split_ifs with hr
    · exact hR₀ r hr
    · linarith

/-- An inequality `L r ≤ R r + S₀ r` holding for all `1 ≤ r` with a small error quantity `S₀`
extends to an inequality `L r ≤ R r + S r` for all `r : ℝ` with a small error quantity `S`. -/
theorem IsSmallQuantity.exists_forall_of_ge_one {h : ℂ → ℂ} {S₀ L R : ℝ → ℝ}
    (hS₀ : IsSmallQuantity h S₀) (hle : ∀ r : ℝ, 1 ≤ r → L r ≤ R r + S₀ r) :
    ∃ S : ℝ → ℝ, IsSmallQuantity h S ∧ ∀ r : ℝ, L r ≤ R r + S r :=
  hS₀.exists_forall_of_eventually ((eventually_ge_atTop 1).mono hle)

/-- A two-error inequality `L r ≤ R r + Sf₀ r + Sg₀ r` holding eventually at `+∞` extends to all
`r : ℝ` while preserving `IsSmallQuantity f Sf` and `IsSmallQuantity g Sg`. -/
theorem IsSmallQuantity.exists_forall_add_of_eventually {f g : ℂ → ℂ} {Sf₀ Sg₀ L R : ℝ → ℝ}
    (hSf₀ : IsSmallQuantity f Sf₀) (hSg₀ : IsSmallQuantity g Sg₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop, L r ≤ R r + Sf₀ r + Sg₀ r) :
    ∃ Sf Sg : ℝ → ℝ,
      IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧ ∀ r : ℝ, L r ≤ R r + Sf r + Sg r := by
  classical
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hle
  refine ⟨fun r ↦ if R₀ ≤ r then Sf₀ r else L r - R r,
    fun r ↦ if R₀ ≤ r then Sg₀ r else 0, ?_, ?_, fun r ↦ ?_⟩
  · refine hSf₀.congr_eventually ?_
    filter_upwards [eventually_ge_atTop R₀] with r hr
    simp [hr]
  · refine hSg₀.congr_eventually ?_
    filter_upwards [eventually_ge_atTop R₀] with r hr
    simp [hr]
  · dsimp only
    split_ifs with hr
    · exact hR₀ r hr
    · linarith

/-- A two-error inequality `L r ≤ R r + Sf₀ r + Sg₀ r` holding for all `1 ≤ r` extends to all
`r : ℝ` while preserving `IsSmallQuantity f Sf` and `IsSmallQuantity g Sg`. -/
theorem IsSmallQuantity.exists_forall_add_of_ge_one {f g : ℂ → ℂ} {Sf₀ Sg₀ L R : ℝ → ℝ}
    (hSf₀ : IsSmallQuantity f Sf₀) (hSg₀ : IsSmallQuantity g Sg₀)
    (hle : ∀ r : ℝ, 1 ≤ r → L r ≤ R r + Sf₀ r + Sg₀ r) :
    ∃ Sf Sg : ℝ → ℝ,
      IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧ ∀ r : ℝ, L r ≤ R r + Sf r + Sg r :=
  IsSmallQuantity.exists_forall_add_of_eventually hSf₀ hSg₀ ((eventually_ge_atTop 1).mono hle)

/-! ### Section 2: Value Divisor and CM / IM Value Sharing -/

/-- Nonnegative locally finitely supported `a`-point multiplicity divisor of `f : ℂ → ℂ` for an
extended value `a : WithTop ℂ`: the pole divisor `(divisor f univ)⁻` when `a = ⊤`, and the zero
divisor `(divisor (f · - a₀) univ)⁺` when `a = (a₀ : ℂ)`. -/
noncomputable def valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  a.recTopCoe (MeromorphicOn.divisor f Set.univ)⁻
    fun a₀ ↦ (MeromorphicOn.divisor (f · - a₀) Set.univ)⁺

theorem valueDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    valueDivisor f a =
      a.recTopCoe (MeromorphicOn.divisor f Set.univ)⁻
        fun a₀ ↦ (MeromorphicOn.divisor (f · - a₀) Set.univ)⁺ := by rfl

@[simp, grind =]
theorem valueDivisor_top (f : ℂ → ℂ) :
    valueDivisor f ⊤ = (MeromorphicOn.divisor f Set.univ)⁻ := by rfl

@[simp, grind =]
theorem valueDivisor_coe (f : ℂ → ℂ) (a₀ : ℂ) :
    valueDivisor f (a₀ : WithTop ℂ) = (MeromorphicOn.divisor (f · - a₀) Set.univ)⁺ := by rfl

@[simp, grind =]
theorem valueDivisor_zero (f : ℂ → ℂ) :
    valueDivisor f 0 = (MeromorphicOn.divisor f Set.univ)⁺ := by
  simpa using valueDivisor_coe f 0

/-- Every `a`-point multiplicity divisor is nonnegative. -/
theorem valueDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ valueDivisor f a := by
  cases a <;> simp [negPart_nonneg, posPart_nonneg]

/-- Pointwise nonnegativity `0 ≤ valueDivisor f a z` at every `z : ℂ`. -/
theorem valueDivisor_apply_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    0 ≤ valueDivisor f a z := by
  simpa using valueDivisor_nonneg f a z

/-- The zero-divisor of `f⁻¹` equals the pole-divisor of `f`. -/
@[grind =]
theorem valueDivisor_inv_zero (f : ℂ → ℂ) :
    valueDivisor f⁻¹ 0 = valueDivisor f ⊤ := by
  ext z
  simp [valueDivisor_zero, valueDivisor_top, MeromorphicOn.divisor_inv, posPart_neg]

/-- The pole-divisor of `f⁻¹` equals the zero-divisor of `f`. -/
@[grind =]
theorem valueDivisor_inv_top (f : ℂ → ℂ) :
    valueDivisor f⁻¹ ⊤ = valueDivisor f 0 := by
  ext z
  simp [valueDivisor_zero, valueDivisor_top, MeromorphicOn.divisor_inv, negPart_neg]

/-- If `f` and `g` agree away from a discrete subset of `ℂ`, their `a`-point divisors coincide. -/
theorem valueDivisor_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) :
    valueDivisor f a = valueDivisor g a := by
  cases a with
  | top =>
    simp only [valueDivisor_top]
    congr 1
    exact MeromorphicOn.divisor_congr_codiscreteWithin (hfg.mono <| by simp) isOpen_univ
  | coe a₀ =>
    simp only [valueDivisor_coe]
    congr 1
    exact MeromorphicOn.divisor_congr_codiscreteWithin
      (hfg.mono fun _ hz ↦ by simp [hz]) isOpen_univ

@[simp, grind =]
theorem logCounting_valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).logCounting = ValueDistribution.logCounting f a := by
  cases a <;> rfl

@[simp, grind =]
theorem logCounting_truncate₁_valueDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).truncate₁.logCounting = ValueDistribution.truncatedLogCounting f a := by
  cases a <;> rfl

/-- Two functions `f, g : ℂ → ℂ` share `a : WithTop ℂ` counting multiplicities (CM) if their
`a`-point multiplicity divisors coincide everywhere on `ℂ`. -/
def SharesCM (f g : ℂ → ℂ) (a : WithTop ℂ) : Prop :=
  valueDivisor f a = valueDivisor g a

/-- Two functions `f, g : ℂ → ℂ` share `a : WithTop ℂ` ignoring multiplicities (IM) if their
`a`-point multiplicity divisors have the same support on `ℂ`. -/
def SharesIM (f g : ℂ → ℂ) (a : WithTop ℂ) : Prop :=
  (valueDivisor f a).support = (valueDivisor g a).support

theorem sharesCM_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesCM f g a = (valueDivisor f a = valueDivisor g a) := by rfl

@[grind =]
theorem sharesCM_iff {f g : ℂ → ℂ} {a : WithTop ℂ} :
    SharesCM f g a ↔ ∀ z : ℂ, valueDivisor f a z = valueDivisor g a z := by
  exact DFunLike.ext_iff

theorem sharesIM_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesIM f g a = ((valueDivisor f a).support = (valueDivisor g a).support) := by rfl

@[grind =]
theorem sharesIM_iff {f g : ℂ → ℂ} {a : WithTop ℂ} :
    SharesIM f g a ↔ ∀ z : ℂ, valueDivisor f a z ≠ 0 ↔ valueDivisor g a z ≠ 0 := by
  simp [SharesIM, Set.ext_iff, Function.mem_support]

@[simp]
theorem SharesCM.refl (f : ℂ → ℂ) (a : WithTop ℂ) : SharesCM f f a := by rfl

@[symm]
theorem SharesCM.symm {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesCM f g a) :
    SharesCM g f a := by exact Eq.symm h

theorem SharesCM.trans {f g h : ℂ → ℂ} {a : WithTop ℂ}
    (h₁ : SharesCM f g a) (h₂ : SharesCM g h a) :
    SharesCM f h a := by exact Eq.trans h₁ h₂

@[simp]
theorem SharesIM.refl (f : ℂ → ℂ) (a : WithTop ℂ) : SharesIM f f a := by rfl

@[symm]
theorem SharesIM.symm {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesIM f g a) :
    SharesIM g f a := by exact Eq.symm h

theorem SharesIM.trans {f g h : ℂ → ℂ} {a : WithTop ℂ}
    (h₁ : SharesIM f g a) (h₂ : SharesIM g h a) :
    SharesIM f h a := by exact Eq.trans h₁ h₂

/-- Sharing a value `a` counting multiplicities implies sharing `a` ignoring multiplicities. -/
theorem SharesCM.sharesIM {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesCM f g a) :
    SharesIM f g a := by
  exact congrArg Function.locallyFinsuppWithin.support h

/-- Under IM value sharing, `valueDivisor f a z = 0 ↔ valueDivisor g a z = 0` at every `z : ℂ`. -/
theorem SharesIM.eq_zero_iff {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesIM f g a) (z : ℂ) :
    valueDivisor f a z = 0 ↔ valueDivisor g a z = 0 :=
  not_iff_not.mp (sharesIM_iff.mp h z)

/-- Under IM value sharing, `0 < valueDivisor f a z ↔ 0 < valueDivisor g a z` at every `z : ℂ`. -/
theorem SharesIM.pos_iff {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesIM f g a) (z : ℂ) :
    0 < valueDivisor f a z ↔ 0 < valueDivisor g a z := by
  have hf0 := valueDivisor_apply_nonneg f a z
  have hg0 := valueDivisor_apply_nonneg g a z
  have hz := h.eq_zero_iff z
  omega

/-- Under IM value sharing, the truncated `a`-point divisors of `f` and `g` coincide. -/
theorem SharesIM.truncate₁_eq {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesIM f g a) :
    (valueDivisor f a).truncate₁ = (valueDivisor g a).truncate₁ := by
  ext z
  have hf0 := valueDivisor_apply_nonneg f a z
  have hg0 := valueDivisor_apply_nonneg g a z
  have hz := h.eq_zero_iff z
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  omega

/-- Under CM value sharing, `N(r, a; f) = N(r, a; g)`. -/
theorem SharesCM.logCounting_eq {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesCM f g a) :
    ValueDistribution.logCounting f a = ValueDistribution.logCounting g a := by
  rw [← logCounting_valueDivisor, ← logCounting_valueDivisor g, h]

/-- Under IM value sharing, `N̄(r, a; f) = N̄(r, a; g)`. -/
theorem SharesIM.truncatedLogCounting_eq {f g : ℂ → ℂ} {a : WithTop ℂ} (h : SharesIM f g a) :
    ValueDistribution.truncatedLogCounting f a = ValueDistribution.truncatedLogCounting g a := by
  rw [← logCounting_truncate₁_valueDivisor, ← logCounting_truncate₁_valueDivisor g, h.truncate₁_eq]

@[simp, grind =]
theorem sharesCM_top_iff_inv_zero (f g : ℂ → ℂ) :
    SharesCM f g ⊤ ↔ SharesCM f⁻¹ g⁻¹ 0 := by
  rw [sharesCM_def, sharesCM_def, valueDivisor_inv_zero, valueDivisor_inv_zero]

@[simp, grind =]
theorem sharesIM_top_iff_inv_zero (f g : ℂ → ℂ) :
    SharesIM f g ⊤ ↔ SharesIM f⁻¹ g⁻¹ 0 := by
  rw [sharesIM_def, sharesIM_def, valueDivisor_inv_zero, valueDivisor_inv_zero]

/-- CM value sharing is invariant under codiscrete modifications of `f` and `g`. -/
theorem SharesCM.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a : WithTop ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (h : SharesCM f₁ g₁ a) :
    SharesCM f₂ g₂ a := by
  rwa [sharesCM_def, ← valueDivisor_congr_codiscrete hf, ← valueDivisor_congr_codiscrete hg]

/-- IM value sharing is invariant under codiscrete modifications of `f` and `g`. -/
theorem SharesIM.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a : WithTop ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (h : SharesIM f₁ g₁ a) :
    SharesIM f₂ g₂ a := by
  rwa [sharesIM_def, ← valueDivisor_congr_codiscrete hf, ← valueDivisor_congr_codiscrete hg]

/-! ### Section 3: Multiplicity-Restricted and Joint Counting Functions -/

/-- Divisor of simple `a`-points of `f`, assigning `1` where `valueDivisor f a z = 1` and `0`
elsewhere. -/
noncomputable def simpleDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valueDivisor f a).mapRange (fun m ↦ if m = 1 then 1 else 0) (by simp)

theorem simpleDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    simpleDivisor f a =
      (valueDivisor f a).mapRange (fun m ↦ if m = 1 then 1 else 0) (by simp) := by rfl

@[simp, grind =]
theorem simpleDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    simpleDivisor f a z = if valueDivisor f a z = 1 then 1 else 0 := by rfl

/-- `simpleDivisor f a` is nonnegative. -/
theorem simpleDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) : 0 ≤ simpleDivisor f a :=
  fun z ↦ by change 0 ≤ simpleDivisor f a z; simp only [simpleDivisor_apply]; split_ifs <;> omega

/-- Truncating `simpleDivisor f a` at `1` leaves it unchanged. -/
theorem truncate₁_simpleDivisor (f : ℂ → ℂ) (a : WithTop ℂ) :
    (simpleDivisor f a).truncate₁ = simpleDivisor f a := by
  ext z
  simp only [Function.locallyFinsuppWithin.truncate_apply, simpleDivisor_apply]
  split_ifs <;> simp

/-- Logarithmic counting function `N(r, a; f |= 1)` of simple `a`-points of `f`. -/
noncomputable def simpleLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (simpleDivisor f a).logCounting

theorem simpleLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    simpleLogCounting f a = (simpleDivisor f a).logCounting := by rfl

@[grind =]
theorem simpleLogCounting_apply (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    simpleLogCounting f a r = (simpleDivisor f a).logCounting r := by rfl

@[simp, grind =]
theorem simpleLogCounting_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) :
    simpleLogCounting f a 0 = 0 := by
  simp [simpleLogCounting_def]

/-- For `1 ≤ r`, `simpleLogCounting f a r` is nonnegative. -/
theorem simpleLogCounting_nonneg {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ simpleLogCounting f a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (simpleDivisor_nonneg f a) hr

/-- Reduced logarithmic counting function `N̄(r, a; f |= 1)` of simple `a`-points of `f`. -/
noncomputable def reducedSimpleLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (simpleDivisor f a).truncate₁.logCounting

theorem reducedSimpleLogCounting_def (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedSimpleLogCounting f a = (simpleDivisor f a).truncate₁.logCounting := by rfl

@[simp, grind =]
theorem reducedSimpleLogCounting_eq_simpleLogCounting (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedSimpleLogCounting f a = simpleLogCounting f a := by
  rw [reducedSimpleLogCounting_def, truncate₁_simpleDivisor, simpleLogCounting_def]

/-- Reduced divisor of `a`-points of `f` of positive multiplicity at least `k`, assigning `1`
where `0 < valueDivisor f a z` and `(k : ℤ) ≤ valueDivisor f a z`, and `0` elsewhere. -/
noncomputable def reducedGeDivisor (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    Function.locallyFinsupp ℂ ℤ :=
  (valueDivisor f a).mapRange (fun m ↦ if 0 < m ∧ (k : ℤ) ≤ m then 1 else 0) (by simp)

theorem reducedGeDivisor_def (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    reducedGeDivisor f a k =
      (valueDivisor f a).mapRange (fun m ↦ if 0 < m ∧ (k : ℤ) ≤ m then 1 else 0) (by simp) := by
  rfl

@[simp, grind =]
theorem reducedGeDivisor_apply (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (z : ℂ) :
    reducedGeDivisor f a k z =
      if 0 < valueDivisor f a z ∧ (k : ℤ) ≤ valueDivisor f a z then 1 else 0 := by rfl

/-- `reducedGeDivisor f a k` is nonnegative. -/
theorem reducedGeDivisor_nonneg (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    0 ≤ reducedGeDivisor f a k :=
  fun z ↦ by
    change 0 ≤ reducedGeDivisor f a k z
    simp only [reducedGeDivisor_apply]
    split_ifs <;> omega

/-- At threshold `k = 1`, `reducedGeDivisor f a 1` coincides with `(valueDivisor f a).truncate₁`. -/
theorem reducedGeDivisor_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedGeDivisor f a 1 = (valueDivisor f a).truncate₁ := by
  ext z
  have h0 := valueDivisor_apply_nonneg f a z
  simp only [reducedGeDivisor_apply, Nat.cast_one, Function.locallyFinsuppWithin.truncate_apply]
  omega

/-- Reduced logarithmic counting function `N̄(r, a; f |≥ k)` of `a`-points of `f` of positive
multiplicity at least `k`. -/
noncomputable def reducedLogCountingGe (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) : ℝ → ℝ :=
  (reducedGeDivisor f a k).logCounting

theorem reducedLogCountingGe_def (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    reducedLogCountingGe f a k = (reducedGeDivisor f a k).logCounting := by rfl

@[grind =]
theorem reducedLogCountingGe_apply (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) (r : ℝ) :
    reducedLogCountingGe f a k r = (reducedGeDivisor f a k).logCounting r := by rfl

@[simp, grind =]
theorem reducedLogCountingGe_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ) :
    reducedLogCountingGe f a k 0 = 0 := by
  simp [reducedLogCountingGe_def]

/-- For `1 ≤ r`, `reducedLogCountingGe f a k r` is nonnegative. -/
theorem reducedLogCountingGe_nonneg {f : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedLogCountingGe f a k r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (reducedGeDivisor_nonneg f a k) hr

@[simp, grind =]
theorem reducedLogCountingGe_one (f : ℂ → ℂ) (a : WithTop ℂ) :
    reducedLogCountingGe f a 1 = ValueDistribution.truncatedLogCounting f a := by
  rw [reducedLogCountingGe_def, reducedGeDivisor_one, logCounting_truncate₁_valueDivisor]

/-- Decomposition of the truncated `a`-point divisor into simple and multiple `a`-points. -/
theorem truncate₁_valueDivisor_eq_simple_add_reducedGe_two (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).truncate₁ = simpleDivisor f a + reducedGeDivisor f a 2 := by
  ext z
  have h0 := valueDivisor_apply_nonneg f a z
  simp only [Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply, simpleDivisor_apply, reducedGeDivisor_apply, Nat.cast_ofNat]
  omega

/-- Decomposition `N̄(r, a; f) = N(r, a; f |= 1) + N̄(r, a; f |≥ 2)` of the truncated counting
function into simple and multiple `a`-points. -/
theorem truncatedLogCounting_eq_simple_add_reducedGe_two
    (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    ValueDistribution.truncatedLogCounting f a r =
      simpleLogCounting f a r + reducedLogCountingGe f a 2 r := by
  rw [← logCounting_truncate₁_valueDivisor, truncate₁_valueDivisor_eq_simple_add_reducedGe_two,
    map_add, simpleLogCounting_def, reducedLogCountingGe_def]
  rfl

/-- Lower bound `N(r, a; f |= 1) + k * N̄(r, a; f |≥ k) ≤ N(r, a; f)` for `2 ≤ k` and `1 ≤ r`. -/
theorem simple_add_mul_reducedGe_le_logCounting {f : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ} {r : ℝ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) :
    simpleLogCounting f a r + (k : ℝ) * reducedLogCountingGe f a k r ≤
      ValueDistribution.logCounting f a r := by
  have hdiv : simpleDivisor f a + k • reducedGeDivisor f a k ≤ valueDivisor f a := fun z ↦ by
    have h0 := valueDivisor_apply_nonneg f a z
    change simpleDivisor f a z + k • reducedGeDivisor f a k z ≤ valueDivisor f a z
    simp only [simpleDivisor_apply, reducedGeDivisor_apply]
    split_ifs <;> simp only [smul_zero, nsmul_eq_mul, mul_one] <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simpa [map_add, map_nsmul, nsmul_eq_mul, simpleLogCounting_def, reducedLogCountingGe_def]
    using hle

/-- If `f` and `g` agree codiscretely, `simpleLogCounting f a = simpleLogCounting g a`. -/
theorem simpleLogCounting_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) :
    simpleLogCounting f a = simpleLogCounting g a := by
  simp only [simpleLogCounting_def, simpleDivisor_def, valueDivisor_congr_codiscrete hfg]

/-- If `f` and `g` agree codiscretely, `reducedLogCountingGe f a k = reducedLogCountingGe g a k`. -/
theorem reducedLogCountingGe_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) (k : ℕ) :
    reducedLogCountingGe f a k = reducedLogCountingGe g a k := by
  simp only [reducedLogCountingGe_def, reducedGeDivisor_def, valueDivisor_congr_codiscrete hfg]

/-- Weighted logarithmic counting function `N₂(r, a; f) = N̄(r, a; f) + N̄(r, a; f |≥ 2)`, counting
simple `a`-points once and multiple `a`-points twice. -/
noncomputable def logCountingWeightTwo (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  ValueDistribution.truncatedLogCounting f a r + reducedLogCountingGe f a 2 r

theorem logCountingWeightTwo_def (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    logCountingWeightTwo f a r =
      ValueDistribution.truncatedLogCounting f a r + reducedLogCountingGe f a 2 r := by rfl

@[simp, grind =]
theorem logCountingWeightTwo_eval_zero (f : ℂ → ℂ) (a : WithTop ℂ) :
    logCountingWeightTwo f a 0 = 0 := by
  simp [logCountingWeightTwo_def]

/-- Truncating `valueDivisor f a` at `2` equals `(valueDivisor f a).truncate₁ +
reducedGeDivisor f a 2`. -/
theorem truncate_two_valueDivisor_eq (f : ℂ → ℂ) (a : WithTop ℂ) :
    (valueDivisor f a).truncate 2 (by norm_num) =
      (valueDivisor f a).truncate₁ + reducedGeDivisor f a 2 := by
  ext z
  have h0 := valueDivisor_apply_nonneg f a z
  simp only [Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply, reducedGeDivisor_apply, Nat.cast_ofNat]
  omega

/-- Representation of `N₂(r, a; f)` as the logarithmic counting function of `valueDivisor f a`
truncated at multiplicity `2`. -/
theorem logCountingWeightTwo_eq_truncate_two (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    logCountingWeightTwo f a r = ((valueDivisor f a).truncate 2 (by norm_num)).logCounting r := by
  rw [truncate_two_valueDivisor_eq, map_add, Pi.add_apply, logCounting_truncate₁_valueDivisor,
    logCountingWeightTwo_def, reducedLogCountingGe_def]

/-- Decomposition `N₂(r, a; f) = N(r, a; f |= 1) + 2 N̄(r, a; f |≥ 2)`. -/
theorem logCountingWeightTwo_eq_simple_add_two_mul_reducedGe_two
    (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    logCountingWeightTwo f a r = simpleLogCounting f a r + 2 * reducedLogCountingGe f a 2 r := by
  rw [logCountingWeightTwo_def, truncatedLogCounting_eq_simple_add_reducedGe_two]
  ring

/-- For `1 ≤ r`, `N̄(r, a; f) ≤ N₂(r, a; f)`. -/
theorem truncatedLogCounting_le_logCountingWeightTwo {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ}
    (hr : 1 ≤ r) :
    ValueDistribution.truncatedLogCounting f a r ≤ logCountingWeightTwo f a r := by
  linarith [logCountingWeightTwo_def f a r, reducedLogCountingGe_nonneg (f := f) (a := a) (k := 2)
    hr]

/-- For `1 ≤ r`, `N₂(r, a; f) ≤ N(r, a; f)`. -/
theorem logCountingWeightTwo_le_logCounting {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    logCountingWeightTwo f a r ≤ ValueDistribution.logCounting f a r := by
  rw [logCountingWeightTwo_eq_truncate_two, ← logCounting_valueDivisor]
  exact Function.locallyFinsuppWithin.logCounting_le
    ((valueDivisor f a).truncate_le 2 (by norm_num)) hr

/-- For `1 ≤ r`, `N₂(r, a; f) ≤ 2 N̄(r, a; f)`. -/
theorem logCountingWeightTwo_le_two_mul_truncatedLogCounting {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ}
    (hr : 1 ≤ r) :
    logCountingWeightTwo f a r ≤ 2 * ValueDistribution.truncatedLogCounting f a r := by
  have hdiv : reducedGeDivisor f a 2 ≤ (valueDivisor f a).truncate₁ := fun z ↦ by
    have h0 := valueDivisor_apply_nonneg f a z
    simp only [reducedGeDivisor_apply, Nat.cast_ofNat, Function.locallyFinsuppWithin.truncate_apply]
    omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  rw [logCounting_truncate₁_valueDivisor] at hle
  linarith [logCountingWeightTwo_def f a r, reducedLogCountingGe_apply f a 2 r]

/-- For `1 ≤ r`, `N₂(r, a; f)` is nonnegative. -/
theorem logCountingWeightTwo_nonneg {f : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ logCountingWeightTwo f a r :=
  (ValueDistribution.truncatedLogCounting_nonneg hr).trans
    (truncatedLogCounting_le_logCountingWeightTwo hr)

/-- Codiscrete congruence for `logCountingWeightTwo`. -/
theorem logCountingWeightTwo_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) :
    logCountingWeightTwo f a = logCountingWeightTwo g a := by
  ext r
  rw [logCountingWeightTwo_eq_truncate_two, logCountingWeightTwo_eq_truncate_two,
    valueDivisor_congr_codiscrete hfg]

@[simp, grind =]
theorem logCountingWeightTwo_inv_zero (f : ℂ → ℂ) :
    logCountingWeightTwo f⁻¹ 0 = logCountingWeightTwo f ⊤ := by
  ext r
  rw [logCountingWeightTwo_eq_truncate_two, logCountingWeightTwo_eq_truncate_two,
    valueDivisor_inv_zero]

@[simp, grind =]
theorem logCountingWeightTwo_inv_top (f : ℂ → ℂ) :
    logCountingWeightTwo f⁻¹ ⊤ = logCountingWeightTwo f 0 := by
  ext r
  rw [logCountingWeightTwo_eq_truncate_two, logCountingWeightTwo_eq_truncate_two,
    valueDivisor_inv_top]

/-- Pointwise maximum `N₂(r, a) = max (N₂(r, a; f)) (N₂(r, a; g))` of the weight-two counting
functions of `f` and `g`. -/
noncomputable def maxLogCountingWeightTwo (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  fun r ↦ max (logCountingWeightTwo f a r) (logCountingWeightTwo g a r)

theorem maxLogCountingWeightTwo_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    maxLogCountingWeightTwo f g a =
      fun r ↦ max (logCountingWeightTwo f a r) (logCountingWeightTwo g a r) := by rfl

@[simp, grind =]
theorem maxLogCountingWeightTwo_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    maxLogCountingWeightTwo f g a r =
      max (logCountingWeightTwo f a r) (logCountingWeightTwo g a r) := by rfl

/-- Pointwise maximum `T(r) = max (T(r, f)) (T(r, g))` of the Nevanlinna characteristic functions
of `f` and `g`. -/
noncomputable def maxCharacteristic (f g : ℂ → ℂ) : ℝ → ℝ :=
  fun r ↦ max (ValueDistribution.characteristic f ⊤ r) (ValueDistribution.characteristic g ⊤ r)

theorem maxCharacteristic_def (f g : ℂ → ℂ) :
    maxCharacteristic f g =
      fun r ↦ max (ValueDistribution.characteristic f ⊤ r)
        (ValueDistribution.characteristic g ⊤ r) := by rfl

@[simp, grind =]
theorem maxCharacteristic_apply (f g : ℂ → ℂ) (r : ℝ) :
    maxCharacteristic f g r =
      max (ValueDistribution.characteristic f ⊤ r) (ValueDistribution.characteristic g ⊤ r) := by
  rfl

private def zipDivisor (φ : ℤ → ℤ → ℤ) (hφ : φ 0 0 = 0)
    (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) : Function.locallyFinsupp ℂ ℤ where
  toFun z := φ (D₁ z) (D₂ z)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t₁, ht₁_mem, ht₁_fin⟩ := D₁.supportLocallyFiniteWithinDomain z hz
    obtain ⟨t₂, ht₂_mem, ht₂_fin⟩ := D₂.supportLocallyFiniteWithinDomain z hz
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁_mem ht₂_mem, (ht₁_fin.union ht₂_fin).subset ?_⟩
    rintro w ⟨⟨hw₁, hw₂⟩, hw_supp⟩
    rw [Function.mem_support] at hw_supp
    by_cases h1 : D₁ w = 0
    · by_cases h2 : D₂ w = 0
      · exact absurd (by rw [h1, h2, hφ]) hw_supp
      · exact Or.inr ⟨hw₂, h2⟩
    · exact Or.inl ⟨hw₁, h1⟩

@[simp]
private lemma zipDivisor_apply (φ : ℤ → ℤ → ℤ) (hφ : φ 0 0 = 0)
    (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    zipDivisor φ hφ D₁ D₂ z = φ (D₁ z) (D₂ z) := rfl

/-- Reduced divisor of common `a`-points of `f` and `g` at which `f` has strictly larger
multiplicity than `g`. -/
noncomputable def reducedLargerDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  zipDivisor (fun p q ↦ if 0 < p ∧ 0 < q ∧ q < p then 1 else 0) (by simp)
    (valueDivisor f a) (valueDivisor g a)

theorem reducedLargerDivisor_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    (reducedLargerDivisor f g a : ℂ → ℤ) = fun z ↦
      if 0 < valueDivisor f a z ∧ 0 < valueDivisor g a z ∧
          valueDivisor g a z < valueDivisor f a z
        then 1 else 0 := by rfl

@[simp, grind =]
theorem reducedLargerDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    reducedLargerDivisor f g a z =
      if 0 < valueDivisor f a z ∧ 0 < valueDivisor g a z ∧
          valueDivisor g a z < valueDivisor f a z
        then 1 else 0 := by rfl

/-- `reducedLargerDivisor f g a` is nonnegative. -/
theorem reducedLargerDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ reducedLargerDivisor f g a :=
  fun z ↦ by
    change 0 ≤ reducedLargerDivisor f g a z
    simp only [reducedLargerDivisor_apply]
    split_ifs <;> omega

/-- Reduced logarithmic counting function `N̄_L(r, a; f)` of common `a`-points of `f` and `g` where
`f` has strictly larger multiplicity than `g`. -/
noncomputable def reducedLargerLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (reducedLargerDivisor f g a).logCounting

theorem reducedLargerLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedLargerLogCounting f g a = (reducedLargerDivisor f g a).logCounting := by rfl

@[grind =]
theorem reducedLargerLogCounting_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedLargerLogCounting f g a r = (reducedLargerDivisor f g a).logCounting r := by rfl

@[simp, grind =]
theorem reducedLargerLogCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedLargerLogCounting f g a 0 = 0 := by
  simp [reducedLargerLogCounting_def]

/-- For `1 ≤ r`, `N̄_L(r, a; f)` is nonnegative. -/
theorem reducedLargerLogCounting_nonneg {f g : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedLargerLogCounting f g a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (reducedLargerDivisor_nonneg f g a) hr

/-- Divisor of common simple `a`-points of `f` and `g` (`p = q = 1`). -/
noncomputable def equalSimpleDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  zipDivisor (fun p q ↦ if p = 1 ∧ q = 1 then 1 else 0) (by simp)
    (valueDivisor f a) (valueDivisor g a)

theorem equalSimpleDivisor_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    (equalSimpleDivisor f g a : ℂ → ℤ) =
      fun z ↦ if valueDivisor f a z = 1 ∧ valueDivisor g a z = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem equalSimpleDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    equalSimpleDivisor f g a z =
      if valueDivisor f a z = 1 ∧ valueDivisor g a z = 1 then 1 else 0 := by rfl

/-- `equalSimpleDivisor f g a` is symmetric in `f` and `g`. -/
theorem equalSimpleDivisor_comm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    equalSimpleDivisor f g a = equalSimpleDivisor g f a := by
  ext z; simp only [equalSimpleDivisor_apply]; grind

/-- `equalSimpleDivisor f g a` is nonnegative. -/
theorem equalSimpleDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ equalSimpleDivisor f g a :=
  fun z ↦ by
    change 0 ≤ equalSimpleDivisor f g a z
    simp only [equalSimpleDivisor_apply]
    split_ifs <;> omega

/-- Counting function `N_E^{1)}(r, a; f)` of common simple `a`-points of `f` and `g`. -/
noncomputable def equalSimpleLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (equalSimpleDivisor f g a).logCounting

theorem equalSimpleLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    equalSimpleLogCounting f g a = (equalSimpleDivisor f g a).logCounting := by rfl

@[grind =]
theorem equalSimpleLogCounting_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    equalSimpleLogCounting f g a r = (equalSimpleDivisor f g a).logCounting r := by rfl

@[simp, grind =]
theorem equalSimpleLogCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) :
    equalSimpleLogCounting f g a 0 = 0 := by
  simp [equalSimpleLogCounting_def]

/-- `N_E^{1)}(r, a; f)` is symmetric in `f` and `g`. -/
theorem equalSimpleLogCounting_comm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    equalSimpleLogCounting f g a r = equalSimpleLogCounting g f a r := by
  rw [equalSimpleLogCounting_def, equalSimpleDivisor_comm, ← equalSimpleLogCounting_def]

/-- For `1 ≤ r`, `N_E^{1)}(r, a; f)` is nonnegative. -/
theorem equalSimpleLogCounting_nonneg {f g : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ equalSimpleLogCounting f g a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (equalSimpleDivisor_nonneg f g a) hr

/-- Reduced divisor of common multiple `a`-points of `f` and `g` of equal multiplicity `p = q ≥ 2`.
-/
noncomputable def reducedEqualMultDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  zipDivisor (fun p q ↦ if p = q ∧ 2 ≤ p then 1 else 0) (by simp)
    (valueDivisor f a) (valueDivisor g a)

theorem reducedEqualMultDivisor_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    (reducedEqualMultDivisor f g a : ℂ → ℤ) = fun z ↦
      if valueDivisor f a z = valueDivisor g a z ∧ 2 ≤ valueDivisor f a z then 1 else 0 := by rfl

@[simp, grind =]
theorem reducedEqualMultDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    reducedEqualMultDivisor f g a z =
      if valueDivisor f a z = valueDivisor g a z ∧ 2 ≤ valueDivisor f a z then 1 else 0 := by rfl

/-- `reducedEqualMultDivisor f g a` is symmetric in `f` and `g`. -/
theorem reducedEqualMultDivisor_comm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedEqualMultDivisor f g a = reducedEqualMultDivisor g f a := by
  ext z; simp only [reducedEqualMultDivisor_apply]; grind

/-- `reducedEqualMultDivisor f g a` is nonnegative. -/
theorem reducedEqualMultDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ reducedEqualMultDivisor f g a :=
  fun z ↦ by
    change 0 ≤ reducedEqualMultDivisor f g a z
    simp only [reducedEqualMultDivisor_apply]
    split_ifs <;> omega

/-- Reduced logarithmic counting function `N̄_E^{(2}(r, a; f)` of common `a`-points of `f` and `g`
with equal multiplicity `p = q ≥ 2`. -/
noncomputable def reducedEqualMultLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (reducedEqualMultDivisor f g a).logCounting

theorem reducedEqualMultLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedEqualMultLogCounting f g a = (reducedEqualMultDivisor f g a).logCounting := by rfl

@[grind =]
theorem reducedEqualMultLogCounting_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedEqualMultLogCounting f g a r = (reducedEqualMultDivisor f g a).logCounting r := by rfl

@[simp, grind =]
theorem reducedEqualMultLogCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedEqualMultLogCounting f g a 0 = 0 := by
  simp [reducedEqualMultLogCounting_def]

/-- `N̄_E^{(2}(r, a; f)` is symmetric in `f` and `g`. -/
theorem reducedEqualMultLogCounting_comm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedEqualMultLogCounting f g a r = reducedEqualMultLogCounting g f a r := by
  rw [reducedEqualMultLogCounting_def, reducedEqualMultDivisor_comm,
    ← reducedEqualMultLogCounting_def]

/-- For `1 ≤ r`, `N̄_E^{(2}(r, a; f)` is nonnegative. -/
theorem reducedEqualMultLogCounting_nonneg {f g : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedEqualMultLogCounting f g a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (reducedEqualMultDivisor_nonneg f g a) hr

/-- Reduced divisor of points where the `a`-point multiplicities of `f` and `g` differ, counting
each such point with weight `1`. -/
noncomputable def unequalMultDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  zipDivisor (fun p q ↦ if p ≠ q then 1 else 0) (by simp)
    (valueDivisor f a) (valueDivisor g a)

theorem unequalMultDivisor_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    (unequalMultDivisor f g a : ℂ → ℤ) =
      fun z ↦ if valueDivisor f a z ≠ valueDivisor g a z then 1 else 0 := by rfl

@[simp, grind =]
theorem unequalMultDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    unequalMultDivisor f g a z = if valueDivisor f a z ≠ valueDivisor g a z then 1 else 0 := by rfl

/-- `unequalMultDivisor f g a` is symmetric in `f` and `g`. -/
theorem unequalMultDivisor_comm (f g : ℂ → ℂ) (a : WithTop ℂ) :
    unequalMultDivisor f g a = unequalMultDivisor g f a := by
  ext z; simp only [unequalMultDivisor_apply, ne_comm]

/-- `unequalMultDivisor f g a` is nonnegative. -/
theorem unequalMultDivisor_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) :
    0 ≤ unequalMultDivisor f g a :=
  fun z ↦ by
    change 0 ≤ unequalMultDivisor f g a z
    simp only [unequalMultDivisor_apply]
    split_ifs <;> omega

/-- Under IM sharing of `a`, `unequalMultDivisor f g a` decomposes as
`reducedLargerDivisor f g a + reducedLargerDivisor g f a`. -/
theorem unequalMultDivisor_eq_add_reducedLargerDivisor {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM f g a) :
    unequalMultDivisor f g a = reducedLargerDivisor f g a + reducedLargerDivisor g f a := by
  ext z
  have hf0 := valueDivisor_apply_nonneg f a z
  have hg0 := valueDivisor_apply_nonneg g a z
  have hpos := h.pos_iff z
  simp only [unequalMultDivisor_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    reducedLargerDivisor_apply]
  omega

/-- Reduced logarithmic counting function `N̄_*(r, a; f, g)` of `a`-points where the multiplicities
of `f` and `g` differ. -/
noncomputable def reducedUnequalLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) : ℝ → ℝ :=
  (unequalMultDivisor f g a).logCounting

theorem reducedUnequalLogCounting_def (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedUnequalLogCounting f g a = (unequalMultDivisor f g a).logCounting := by rfl

@[grind =]
theorem reducedUnequalLogCounting_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedUnequalLogCounting f g a r = (unequalMultDivisor f g a).logCounting r := by rfl

@[simp, grind =]
theorem reducedUnequalLogCounting_eval_zero (f g : ℂ → ℂ) (a : WithTop ℂ) :
    reducedUnequalLogCounting f g a 0 = 0 := by
  simp [reducedUnequalLogCounting_def]

/-- For `1 ≤ r`, `N̄_*(r, a; f, g)` is nonnegative. -/
theorem reducedUnequalLogCounting_nonneg {f g : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedUnequalLogCounting f g a r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (unequalMultDivisor_nonneg f g a) hr

/-- Symmetry `N̄_*(r, a; f, g) = N̄_*(r, a; g, f)`. -/
theorem reducedUnequalLogCounting_comm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedUnequalLogCounting f g a r = reducedUnequalLogCounting g f a r := by
  rw [reducedUnequalLogCounting_def, unequalMultDivisor_comm, ← reducedUnequalLogCounting_def]

/-- Under IM sharing of `a`, `N̄_*(r, a; f, g) = N̄_L(r, a; f) + N̄_L(r, a; g)`. -/
theorem reducedUnequalLogCounting_eq_add_reducedLargerLogCounting {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM f g a) (r : ℝ) :
    reducedUnequalLogCounting f g a r =
      reducedLargerLogCounting f g a r + reducedLargerLogCounting g f a r := by
  rw [reducedUnequalLogCounting_def, unequalMultDivisor_eq_add_reducedLargerDivisor h, map_add,
    reducedLargerLogCounting_def, reducedLargerLogCounting_def]
  rfl

/-- Under IM sharing of `a`, the truncated counting function partitions into equal simple, equal
multiple, and unequal multiplicity contributions:
`N̄(r, a; f) = N_E^{1)}(r, a; f) + N̄_E^{(2}(r, a; f) + N̄_L(r, a; f) + N̄_L(r, a; g)`. -/
theorem truncatedLogCounting_eq_equalSimple_add_equalMult_add_larger {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM f g a) (r : ℝ) :
    ValueDistribution.truncatedLogCounting f a r =
      equalSimpleLogCounting f g a r + reducedEqualMultLogCounting f g a r +
        reducedLargerLogCounting f g a r + reducedLargerLogCounting g f a r := by
  have hdiv : (valueDivisor f a).truncate₁ =
      equalSimpleDivisor f g a + reducedEqualMultDivisor f g a +
        reducedLargerDivisor f g a + reducedLargerDivisor g f a := by
    ext z
    have hf0 := valueDivisor_apply_nonneg f a z
    have hg0 := valueDivisor_apply_nonneg g a z
    have hpos := h.pos_iff z
    simp only [Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.coe_add,
      Pi.add_apply, equalSimpleDivisor_apply, reducedEqualMultDivisor_apply,
      reducedLargerDivisor_apply]
    omega
  rw [← logCounting_truncate₁_valueDivisor, hdiv]
  simp [map_add, equalSimpleLogCounting_def, reducedEqualMultLogCounting_def,
    reducedLargerLogCounting_def]

/-! ### Section 4: Lahiri's Weighted Value Sharing `(a, k)` -/

/-- Lahiri's `k`-weighted `a`-point multiplicity divisor `E_k(a; f)`: an `a`-point of positive
multiplicity `n` is counted `n` times when `n ≤ k` and `k + 1` times when `n > k` (and `n` times
for all `n > 0` when `k = ⊤`). -/
noncomputable def weightedPointSet (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    Function.locallyFinsupp ℂ ℕ :=
  (valueDivisor f a).mapRange
    (fun m ↦
      let n := m.toNat
      if n = 0 then 0
      else match k with
        | ⊤ => n
        | (k₀ : ℕ) => if n ≤ k₀ then n else k₀ + 1)
    (by simp)

theorem weightedPointSet_def (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    weightedPointSet f a k =
      (valueDivisor f a).mapRange
        (fun m ↦
          let n := m.toNat
          if n = 0 then 0
          else match k with
            | ⊤ => n
            | (k₀ : ℕ) => if n ≤ k₀ then n else k₀ + 1)
        (by simp) := by rfl

@[simp, grind =]
theorem weightedPointSet_apply (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) (z : ℂ) :
    weightedPointSet f a k z =
      let n := (valueDivisor f a z).toNat
      if n = 0 then 0
      else match k with
        | ⊤ => n
        | (k₀ : ℕ) => if n ≤ k₀ then n else k₀ + 1 := by rfl

/-- Two functions `f, g : ℂ → ℂ` share `a : WithTop ℂ` with weight `k : ℕ∞`, written `(a, k)`, if
`E_k(a; f) = E_k(a; g)`. -/
def SharesWithWeight (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) : Prop :=
  weightedPointSet f a k = weightedPointSet g a k

theorem sharesWithWeight_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesWithWeight f g a k = (weightedPointSet f a k = weightedPointSet g a k) := by rfl

@[grind =]
theorem sharesWithWeight_iff {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} :
    SharesWithWeight f g a k ↔ ∀ z : ℂ, weightedPointSet f a k z = weightedPointSet g a k z := by
  exact DFunLike.ext_iff

@[simp]
theorem SharesWithWeight.refl (f : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesWithWeight f f a k := by rfl

@[symm]
theorem SharesWithWeight.symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesWithWeight f g a k) :
    SharesWithWeight g f a k := by exact Eq.symm h

theorem SharesWithWeight.trans {f g h : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h₁ : SharesWithWeight f g a k) (h₂ : SharesWithWeight g h a k) :
    SharesWithWeight f h a k := by exact Eq.trans h₁ h₂

/-- Weighted sharing is invariant under codiscrete modifications of `f` and `g`. -/
theorem SharesWithWeight.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂)
    (h : SharesWithWeight f₁ g₁ a k) :
    SharesWithWeight f₂ g₂ a k := by
  rwa [sharesWithWeight_def, weightedPointSet_def, weightedPointSet_def,
    ← valueDivisor_congr_codiscrete hf, ← valueDivisor_congr_codiscrete hg]

@[simp, grind =]
theorem sharesWithWeight_top_iff (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesWithWeight f g a ⊤ ↔ SharesCM f g a := by
  rw [sharesWithWeight_iff, sharesCM_iff]
  refine forall_congr' fun z ↦ ?_
  rw [weightedPointSet_apply, weightedPointSet_apply]
  dsimp only
  lift valueDivisor f a z to ℕ using valueDivisor_apply_nonneg f a z with nf
  lift valueDivisor g a z to ℕ using valueDivisor_apply_nonneg g a z with ng
  simp only [Int.toNat_natCast, Nat.cast_inj]
  cases nf <;> cases ng <;> rfl

@[simp, grind =]
theorem sharesWithWeight_zero_iff (f g : ℂ → ℂ) (a : WithTop ℂ) :
    SharesWithWeight f g a 0 ↔ SharesIM f g a := by
  rw [sharesWithWeight_iff, sharesIM_iff]
  refine forall_congr' fun z ↦ ?_
  change weightedPointSet f a (0 : ℕ) z = weightedPointSet g a (0 : ℕ) z ↔ _
  rw [weightedPointSet_apply, weightedPointSet_apply]
  dsimp only
  lift valueDivisor f a z to ℕ using valueDivisor_apply_nonneg f a z with nf
  lift valueDivisor g a z to ℕ using valueDivisor_apply_nonneg g a z with ng
  simp only [Int.toNat_natCast, ne_eq, Nat.cast_eq_zero]
  cases nf <;> cases ng <;> simp

/-- Sharing `(a, k₂)` implies sharing `(a, k₁)` whenever `k₁ ≤ k₂`. -/
theorem SharesWithWeight.mono {f g : ℂ → ℂ} {a : WithTop ℂ} {k₁ k₂ : ℕ∞}
    (hle : k₁ ≤ k₂) (h : SharesWithWeight f g a k₂) :
    SharesWithWeight f g a k₁ := by
  cases k₂ with
  | top =>
    have hcm : SharesCM f g a := (sharesWithWeight_top_iff f g a).mp h
    rw [sharesWithWeight_iff]
    intro z
    rw [weightedPointSet_apply, weightedPointSet_apply, sharesCM_iff.mp hcm z]
  | coe m₂ =>
    cases k₁ with
    | top => exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top m₂)
    | coe m₁ =>
      have hm : m₁ ≤ m₂ := ENat.natCast_le_natCast.mp hle
      rw [sharesWithWeight_iff] at h ⊢
      intro z
      have hz := h z
      rw [weightedPointSet_apply, weightedPointSet_apply] at hz ⊢
      dsimp only at hz ⊢
      split_ifs at hz ⊢ <;> omega

/-- Sharing `a` CM implies sharing `(a, k)` for every weight `k : ℕ∞`. -/
theorem SharesCM.sharesWithWeight {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesCM f g a) (k : ℕ∞) :
    SharesWithWeight f g a k :=
  ((sharesWithWeight_top_iff f g a).mpr h).mono le_top

/-- Sharing `(a, k)` for any weight `k : ℕ∞` implies sharing `a` IM. -/
theorem SharesWithWeight.sharesIM {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesWithWeight f g a k) :
    SharesIM f g a :=
  (sharesWithWeight_zero_iff f g a).mp (h.mono (zero_le : 0 ≤ k))

/-- Pointwise dichotomy for finite-weight sharing `(a, k)`: at every `z : ℂ`, either `f` and `g`
have equal `a`-point multiplicity at `z`, or both have `a`-point multiplicity at least `k + 1`. -/
theorem sharesWithWeight_coe_dichotomy {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ}
    (h : SharesWithWeight f g a k) (z : ℂ) :
    valueDivisor f a z = valueDivisor g a z ∨
      ((k + 1 : ℤ) ≤ valueDivisor f a z ∧ (k + 1 : ℤ) ≤ valueDivisor g a z) := by
  have hz : weightedPointSet f a (k : ℕ) z = weightedPointSet g a (k : ℕ) z :=
    DFunLike.congr_fun h z
  have hf0 := valueDivisor_apply_nonneg f a z
  have hg0 := valueDivisor_apply_nonneg g a z
  rw [weightedPointSet_apply, weightedPointSet_apply] at hz
  dsimp only at hz
  split_ifs at hz <;> omega

/-- Under `(a, 1)` weighted sharing, `f` and `g` have the same simple `a`-points. -/
theorem valueDivisor_eq_one_iff_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) (z : ℂ) :
    valueDivisor f a z = 1 ↔ valueDivisor g a z = 1 := by
  rcases sharesWithWeight_coe_dichotomy (k := 1) h z with heq | ⟨hf, hg⟩ <;> omega

/-- Under `(a, 1)` weighted sharing, `simpleDivisor f a = simpleDivisor g a`. -/
theorem simpleDivisor_eq_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) :
    simpleDivisor f a = simpleDivisor g a := by
  ext z
  simp only [simpleDivisor_apply, valueDivisor_eq_one_iff_of_sharesWithWeight_one h z]

/-- Under `(a, 1)` weighted sharing, `N(r, a; f |= 1) = N(r, a; g |= 1)`. -/
theorem simpleLogCounting_eq_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) :
    simpleLogCounting f a = simpleLogCounting g a := by
  rw [simpleLogCounting_def, simpleDivisor_eq_of_sharesWithWeight_one h, ← simpleLogCounting_def]

/-- Under `(a, 1)` weighted sharing, `reducedGeDivisor f a 2 = reducedGeDivisor g a 2`. -/
theorem reducedGeDivisor_two_eq_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) :
    reducedGeDivisor f a 2 = reducedGeDivisor g a 2 := by
  ext z
  simp only [reducedGeDivisor_apply, Nat.cast_ofNat]
  rcases sharesWithWeight_coe_dichotomy (k := 1) h z with heq | ⟨hf, hg⟩ <;> omega

/-- Under `(a, 1)` weighted sharing, `N̄(r, a; f |≥ 2) = N̄(r, a; g |≥ 2)`. -/
theorem reducedLogCountingGe_two_eq_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) :
    reducedLogCountingGe f a 2 = reducedLogCountingGe g a 2 := by
  rw [reducedLogCountingGe_def, reducedGeDivisor_two_eq_of_sharesWithWeight_one h,
    ← reducedLogCountingGe_def]

/-- Under `(a, 1)` weighted sharing, `N₂(r, a; f) = N₂(r, a; g)`. -/
theorem logCountingWeightTwo_eq_of_sharesWithWeight_one {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 1) :
    logCountingWeightTwo f a = logCountingWeightTwo g a := by
  ext r
  rw [logCountingWeightTwo_def, logCountingWeightTwo_def, h.sharesIM.truncatedLogCounting_eq,
    reducedLogCountingGe_two_eq_of_sharesWithWeight_one h]

/-- Under `(a, 2)` weighted sharing, `f` has a double `a`-point at `z` if and only if `g` has a
double `a`-point at `z`. -/
theorem valueDivisor_eq_two_iff_of_sharesWithWeight_two {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 2) (z : ℂ) :
    valueDivisor f a z = 2 ↔ valueDivisor g a z = 2 := by
  rcases sharesWithWeight_coe_dichotomy (k := 2) h z with heq | ⟨hf, hg⟩ <;> omega

/-- Under `(a, 2)` weighted sharing, any point `z` where the `a`-point multiplicities of `f` and
`g` differ must be an `a`-point of multiplicity at least `3` for both `f` and `g`. -/
theorem three_le_of_ne_of_sharesWithWeight_two {f g : ℂ → ℂ} {a : WithTop ℂ} {z : ℂ}
    (h : SharesWithWeight f g a 2) (hne : valueDivisor f a z ≠ valueDivisor g a z) :
    3 ≤ valueDivisor f a z ∧ 3 ≤ valueDivisor g a z := by
  rcases sharesWithWeight_coe_dichotomy (k := 2) h z with heq | hge
  · exact absurd heq hne
  · exact hge

/-- Under `(a, 2)` weighted sharing, the sum of `(valueDivisor g a).truncate₁`,
`reducedGeDivisor g a 2`, and `unequalMultDivisor f g a` is bounded above by `valueDivisor g a`. -/
theorem divisor_bound_of_sharesWithWeight_two {f g : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesWithWeight f g a 2) :
    (valueDivisor g a).truncate₁ + reducedGeDivisor g a 2 + unequalMultDivisor f g a ≤
      valueDivisor g a := by
  intro z
  have hg0 := valueDivisor_apply_nonneg g a z
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, reducedGeDivisor_apply, Nat.cast_ofNat,
    unequalMultDivisor_apply]
  by_cases hne : valueDivisor f a z = valueDivisor g a z
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd hne h']
    omega
  · have ⟨_, h3⟩ := three_le_of_ne_of_sharesWithWeight_two h hne
    omega

/-- Under `(a, 2)` weighted sharing and `1 ≤ r`,
`N̄(r, a; g) + N̄(r, a; g |≥ 2) + N̄_*(r, a; f, g) ≤ N(r, a; g)`. -/
theorem logCounting_bound_of_sharesWithWeight_two {f g : ℂ → ℂ} {a : WithTop ℂ} {r : ℝ}
    (h : SharesWithWeight f g a 2) (hr : 1 ≤ r) :
    ValueDistribution.truncatedLogCounting g a r + reducedLogCountingGe g a 2 r +
      reducedUnequalLogCounting f g a r ≤ ValueDistribution.logCounting g a r := by
  have hle := Function.locallyFinsuppWithin.logCounting_le (divisor_bound_of_sharesWithWeight_two h)
    hr
  simpa [map_add, reducedLogCountingGe_def, reducedUnequalLogCounting_def] using hle

/-! ### Section 5: Lahiri's Auxiliary Function `H` -/

/-- Lahiri's auxiliary meromorphic function
`H(z) = (f''(z) / f'(z) - 2 f'(z) / (f(z) - 1)) - (g''(z) / g'(z) - 2 g'(z) / (g(z) - 1))`. -/
noncomputable def auxH (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (deriv f) z / deriv f z - 2 * deriv f z / (f z - 1)) -
    (deriv (deriv g) z / deriv g z - 2 * deriv g z / (g z - 1))

theorem auxH_def (f g : ℂ → ℂ) :
    auxH f g = fun z ↦
      (deriv (deriv f) z / deriv f z - 2 * deriv f z / (f z - 1)) -
        (deriv (deriv g) z / deriv g z - 2 * deriv g z / (g z - 1)) := by rfl

@[simp, grind =]
theorem auxH_apply (f g : ℂ → ℂ) (z : ℂ) :
    auxH f g z =
      (deriv (deriv f) z / deriv f z - 2 * deriv f z / (f z - 1)) -
        (deriv (deriv g) z / deriv g z - 2 * deriv g z / (g z - 1)) := by rfl

/-- If `f` and `g` are meromorphic on `ℂ`, then `auxH f g` is meromorphic on `ℂ`. -/
@[fun_prop]
theorem meromorphic_auxH {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    Meromorphic (auxH f g) := by
  rw [auxH_def]
  fun_prop

/-- Skew-symmetry `H(g, f) = -H(f, g)`. -/
theorem auxH_symm (f g : ℂ → ℂ) (z : ℂ) :
    auxH g f z = -auxH f g z := by
  simp only [auxH_apply]
  ring

private lemma auxH_congr_nhdsNE {f₁ f₂ g₁ g₂ : ℂ → ℂ} {z : ℂ}
    (hf : f₁ =ᶠ[𝓝[≠] z] f₂) (hg : g₁ =ᶠ[𝓝[≠] z] g₂) :
    auxH f₁ g₁ =ᶠ[𝓝[≠] z] auxH f₂ g₂ := by
  have hdf : deriv f₁ =ᶠ[𝓝[≠] z] deriv f₂ := hf.nhdsNE_deriv
  have hddf : deriv (deriv f₁) =ᶠ[𝓝[≠] z] deriv (deriv f₂) := hdf.nhdsNE_deriv
  have hdg : deriv g₁ =ᶠ[𝓝[≠] z] deriv g₂ := hg.nhdsNE_deriv
  have hddg : deriv (deriv g₁) =ᶠ[𝓝[≠] z] deriv (deriv g₂) := hdg.nhdsNE_deriv
  filter_upwards [hf, hdf, hddf, hg, hdg, hddg] with w hfw hdfw hddfw hgw hdgw hddgw
  simp only [auxH_apply, hfw, hdfw, hddfw, hgw, hdgw, hddgw]

/-- If `f₁ =ᶠ[codiscrete ℂ] f₂` and `g₁ =ᶠ[codiscrete ℂ] g₂`, then
`auxH f₁ g₁ =ᶠ[codiscrete ℂ] auxH f₂ g₂`. -/
theorem auxH_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) :
    auxH f₁ g₁ =ᶠ[codiscrete ℂ] auxH f₂ g₂ := by
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at hf hg ⊢
  exact fun z ↦ auxH_congr_nhdsNE (hf z) (hg z)

end Papers.arxiv_2403_17033
