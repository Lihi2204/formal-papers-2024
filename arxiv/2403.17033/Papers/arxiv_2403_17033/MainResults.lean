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

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Papers.arxiv_2403_17033.Defs

import Papers.arxiv_2403_17033.Lemmas
import Papers.arxiv_2403_17033.LogDerivSmall
import Papers.arxiv_2403_17033.MoebiusSharing

/-!
# Weighted Value Sharing and Uniqueness of Meromorphic Functions

This module formalizes under standard Lean axioms the uniqueness and value-distribution theorems
for non-constant meromorphic functions `f, g : ℂ → ℂ` sharing the value `1` with weight `2` (or
counting multiplicities), together with normal-form (`MeromorphicNFOn`) and entire-function
(`Differentiable ℂ`) specializations:

1. **Zero and single additional target uniqueness**: when `f` and `g` share `(1, 2)` (and as a
   corollary when `f` and `g` share `1` CM), either their Nevanlinna characteristics are bounded by
   the weight-two counting functions at `0` and `∞` up to small error quantities, `f` and `g` agree
   codiscretely, or `f * g = 1` codiscretely; with one additional target `a ∉ {0, 1}`, `2 * T(r)` is
   bounded by the weight-two counting functions at `∞, 0, a` up to small errors unless `(f, g)`
   satisfies one of six explicit Möbius functional relations.
2. **Two additional target classification**: when `f` and `g` share `(1, 2)` and `a, b ∈ ℂ` satisfy
   `a ≠ 0`, `a ≠ 1`, `b ≠ a`, `b ≠ 0`, `b ≠ 1`, either `3 * T(r)` is bounded by the weight-two
   counting functions at `∞, 0, a, b` up to small error quantities, or `(f, g)` satisfies one of
   twenty explicit rational/affine functional relations on `Filter.codiscrete ℂ`.
3. **Normal-form and entire specializations**: for meromorphic functions in normal form on `ℂ`,
   codiscrete equality upgrades to literal pointwise equality `f = g`; for entire functions on `ℂ`,
   the pole counting terms `N₂(r, ∞; f)` and `N₂(r, ∞; g)` vanish identically and all polynomial
   functional relations upgrade to everywhere pointwise identities on `ℂ`.

## Main declarations

* `Papers.«arxiv-2403.17033».theorem_B`: weight-two `(1, 2)` uniqueness theorem with counting
  functions at `0` and `∞`.
* `Papers.«arxiv-2403.17033».theorem_A`: CM `1`-sharing uniqueness theorem deduced from `theorem_B`.
* `Papers.«arxiv-2403.17033».theorem_C`: weight-two `(1, 2)` uniqueness theorem with one additional
  complex target `a ∉ {0, 1}`.
* `Papers.«arxiv-2403.17033».theorem_2_1`: main `(1, 2)` weighted-sharing classification theorem
  with two distinct complex targets `a, b ∉ {0, 1}` (21 outcomes).
* `Papers.«arxiv-2403.17033».theorem_2_1_sharesCM`: CM `1`-sharing corollary of `theorem_2_1`.
* `Papers.«arxiv-2403.17033».eq_of_meromorphicNFOn_eventuallyEq_codiscrete`,
  `Papers.«arxiv-2403.17033».meromorphicNFOn_eventuallyEq_codiscrete_iff`: equivalence between
  codiscrete equality and pointwise equality for functions in meromorphic normal form on `ℂ`.
* `Papers.«arxiv-2403.17033».theorem_B_meromorphicNF`,
  `Papers.«arxiv-2403.17033».theorem_A_meromorphicNF`,
  `Papers.«arxiv-2403.17033».theorem_C_meromorphicNF`,
  `Papers.«arxiv-2403.17033».theorem_2_1_meromorphicNF`: specializations on `MeromorphicNFOn` with
  pointwise non-constancy and literal equality `f = g`.
* `Papers.«arxiv-2403.17033».valueDivisor_top_eq_zero_of_differentiable`,
  `Papers.«arxiv-2403.17033».logCountingWeightTwo_top_eq_zero_of_differentiable`,
  `Papers.«arxiv-2403.17033».theorem_B_entire`,
  `Papers.«arxiv-2403.17033».theorem_C_entire`,
  `Papers.«arxiv-2403.17033».theorem_2_1_entire`: specializations to non-constant entire functions
  on `ℂ`.

## Source correspondence

* `main.tex` (`arXiv:2403.17033v1`):
  - Section 1, Theorem A (`main.tex:93–100`): `theorem_A`, `theorem_A_meromorphicNF`.
  - Section 1, Theorem B (`main.tex:102–109`): `theorem_B`, `theorem_B_meromorphicNF`,
    `theorem_B_entire`.
  - Section 1, Theorem C (`main.tex:111–123`): `theorem_C`, `theorem_C_meromorphicNF`,
    `theorem_C_entire`.
  - Section 2, Theorem 2.1 (`main.tex:126–152`) and Section 4 (`main.tex:199–458`): `theorem_2_1`,
    `theorem_2_1_sharesCM`, `theorem_2_1_meromorphicNF`, `theorem_2_1_entire`.
-/

public section

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Real Set Topology

namespace Papers.arxiv_2403_17033

/-! ### Section 1: Nevanlinna Second Fundamental Theorem Reductions Under Möbius Relations -/

private lemma maxCharacteristic_mul_bound_of_isBigO
    {h₁ h₂ : ℂ → ℂ} {R S₁ : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hh₂ : Meromorphic h₂) (hh₂_nc : ¬ ∃ c : ℂ, h₂ =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hO : (ValueDistribution.characteristic h₁ ⊤ - ValueDistribution.characteristic h₂ ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ))
    (hS₁ : IsSmallQuantity h₁ S₁)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      m * ValueDistribution.characteristic h₁ ⊤ r ≤ R r + S₁ r) :
    ∃ Sh₁ Sh₂ : ℝ → ℝ, IsSmallQuantity h₁ Sh₁ ∧ IsSmallQuantity h₂ Sh₂ ∧
      ∀ r : ℝ, m * maxCharacteristic h₁ h₂ r ≤ R r + Sh₁ r + Sh₂ r := by
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hO
  let K : ℝ := max (m * M) 0
  refine IsSmallQuantity.exists_forall_add_of_eventually hS₁
    (IsSmallQuantity.of_const hh₂ hh₂_nc K) ?_
  filter_upwards [hle, hM] with r hr_le hr_O
  have hdiff : |ValueDistribution.characteristic h₁ ⊤ r -
      ValueDistribution.characteristic h₂ ⊤ r| ≤ M := by simpa using hr_O
  have hh₂_le : ValueDistribution.characteristic h₂ ⊤ r ≤
      ValueDistribution.characteristic h₁ ⊤ r + M := by
    linarith [neg_abs_le (ValueDistribution.characteristic h₁ ⊤ r -
      ValueDistribution.characteristic h₂ ⊤ r)]
  have hm_le : m * ValueDistribution.characteristic h₂ ⊤ r ≤
      m * ValueDistribution.characteristic h₁ ⊤ r + m * M := by nlinarith
  have hmM_le : m * M ≤ K := le_max_left _ _
  have h0_le : 0 ≤ K := le_max_right _ _
  rw [maxCharacteristic_apply]
  rcases le_total (ValueDistribution.characteristic h₁ ⊤ r)
      (ValueDistribution.characteristic h₂ ⊤ r) with h₁₂ | h₂₁
  · rw [max_eq_right h₁₂]; linarith
  · rw [max_eq_left h₂₁]; linarith

private lemma maxCharacteristic_mul_bound_of_moebius_f
    {f g : ℂ → ℂ} {R Sf₀ : ℝ → ℝ} {A B C D : ℂ} {m : ℝ} (hm : 0 ≤ m)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hSf₀ : IsSmallQuantity f Sf₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      m * ValueDistribution.characteristic f ⊤ r ≤ R r + Sf₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, m * maxCharacteristic f g r ≤ R r + Sf r + Sg r :=
  maxCharacteristic_mul_bound_of_isBigO hm hg hg_nc
    (isBigO_characteristic_sub_of_moebius hg hΔ hfg) hSf₀ hle

private lemma maxCharacteristic_mul_bound_of_moebius_g
    {f g : ℂ → ℂ} {R Sg₀ : ℝ → ℝ} {A B C D : ℂ} {m : ℝ} (hm : 0 ≤ m)
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hSg₀ : IsSmallQuantity g Sg₀)
    (hle : ∀ᶠ r : ℝ in Filter.atTop,
      m * ValueDistribution.characteristic g ⊤ r ≤ R r + Sg₀ r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, m * maxCharacteristic f g r ≤ R r + Sf r + Sg r := by
  have hO : (ValueDistribution.characteristic g ⊤ - ValueDistribution.characteristic f ⊤)
      =O[Filter.atTop] (1 : ℝ → ℝ) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_characteristic_sub_of_moebius hg hΔ hfg)
    exact Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun r hr ↦ by simpa [abs_sub_comm] using hr⟩
  obtain ⟨Sg, Sf, hSg, hSf, hbound⟩ :=
    maxCharacteristic_mul_bound_of_isBigO hm hf hf_nc hO hSg₀ hle
  refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_⟩
  have hr := hbound r
  rw [maxCharacteristic_apply, max_comm, ← maxCharacteristic_apply] at hr
  linarith

private lemma truncated_le_sum_top_zero {h₁ h₂ : ℂ → ℂ} {w : WithTop ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hw : valueDivisor h₁ w = 0 ∨ valueDivisor h₁ w = valueDivisor h₂ ⊤ ∨
      valueDivisor h₁ w = valueDivisor h₂ 0) :
    ValueDistribution.truncatedLogCounting h₁ w r ≤
      ValueDistribution.truncatedLogCounting h₂ ⊤ r +
        ValueDistribution.truncatedLogCounting h₂ 0 r := by
  have ht := ValueDistribution.truncatedLogCounting_nonneg (f := h₂) (a := ⊤) hr
  have hz := ValueDistribution.truncatedLogCounting_nonneg (f := h₂) (a := 0) hr
  rw [← logCounting_truncate₁_valueDivisor]
  rcases hw with hw0 | hwt | hwz
  · rw [hw0]; simp; linarith
  · rw [hwt, logCounting_truncate₁_valueDivisor]; linarith
  · rw [hwz, logCounting_truncate₁_valueDivisor]; linarith

private lemma sft_general_three {h : ℂ → ℂ} (hh : Meromorphic h)
    (hh_nc : ¬ ∃ c : ℂ, h =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    {a w : ℂ} (ha0 : a ≠ 0) (hw0 : w ≠ 0) (hwa : w ≠ a) :
    ∃ S₀ : ℝ → ℝ, IsSmallQuantity h S₀ ∧
      ∀ r : ℝ, 2 * ValueDistribution.characteristic h ⊤ r ≤
        ValueDistribution.truncatedLogCounting h ⊤ r +
          ValueDistribution.truncatedLogCounting h 0 r +
          ValueDistribution.truncatedLogCounting h (a : WithTop ℂ) r +
          ValueDistribution.truncatedLogCounting h (w : WithTop ℂ) r + S₀ r := by
  let s : Finset ℂ := {0, a, w}
  obtain ⟨S₀, hS₀, hsft⟩ := second_fundamental_theorem_finset hh hh_nc s
  have h0_not : (0 : ℂ) ∉ ({a, w} : Finset ℂ) := by simp [ha0.symm, hw0.symm]
  have ha_not : a ∉ ({w} : Finset ℂ) := by simp [hwa.symm]
  have hcard : (s.card : ℝ) - 1 = 2 := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem ha_not,
      Finset.card_singleton]
    norm_num
  refine ⟨S₀, hS₀, fun r ↦ ?_⟩
  have hb := hsft r
  have hsum : (∑ c ∈ s, ValueDistribution.truncatedLogCounting h (c : WithTop ℂ) r) =
      ValueDistribution.truncatedLogCounting h 0 r +
        ValueDistribution.truncatedLogCounting h (a : WithTop ℂ) r +
        ValueDistribution.truncatedLogCounting h (w : WithTop ℂ) r := by
    dsimp only [s]
    rw [Finset.sum_insert h0_not, Finset.sum_insert ha_not, Finset.sum_singleton, WithTop.coe_zero]
    ring
  rw [hcard, hsum] at hb
  linarith

private lemma theoB_case_i_of_second_f {f g : ℂ → ℂ} {A B C D w : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hw0 : w ≠ 0)
    (hw : valueDivisor f (w : WithTop ℂ) = 0 ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g ⊤ ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g 0) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) := by
  let s : Finset ℂ := {0, w}
  obtain ⟨S₀, hS₀, hsft⟩ := second_fundamental_theorem_finset hf hf_nc s
  have hcard : (s.card : ℝ) - 1 = 1 := by
    dsimp only [s]; rw [Finset.card_pair hw0.symm]; norm_num
  have hmax : ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 1 * maxCharacteristic f g r ≤
        (logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r) + Sf r + Sg r := by
    refine maxCharacteristic_mul_bound_of_moebius_f zero_le_one hg hg_nc hΔ hfg hS₀ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hb := hsft r
    rw [hcard, Finset.sum_pair hw0.symm, WithTop.coe_zero] at hb
    linarith [truncated_le_sum_top_zero hr hw,
      truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := 0) hr,
      truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := 0) hr,
      truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := ⊤) hr,
      truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := ⊤) hr]
  obtain ⟨Sf, Sg, hSf, hSg, hbound⟩ := hmax
  refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_, fun r ↦ ?_⟩
  · have hr := hbound r; rw [one_mul, maxCharacteristic_apply] at hr
    linarith [le_max_left (ValueDistribution.characteristic f ⊤ r)
      (ValueDistribution.characteristic g ⊤ r)]
  · have hr := hbound r; rw [one_mul, maxCharacteristic_apply] at hr
    linarith [le_max_right (ValueDistribution.characteristic f ⊤ r)
      (ValueDistribution.characteristic g ⊤ r)]

private lemma theoC_case_i_of_fourth_f {f g : ℂ → ℂ} {A B C D a w : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (ha0 : a ≠ 0) (hw0 : w ≠ 0) (hwa : w ≠ a)
    (hw : valueDivisor f (w : WithTop ℂ) = 0 ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g ⊤ ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g 0) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨S₀, hS₀, hsft⟩ := sft_general_three hf hf_nc ha0 hw0 hwa
  refine maxCharacteristic_mul_bound_of_moebius_f (by norm_num) hg hg_nc hΔ hfg hS₀ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have ha_le : ValueDistribution.truncatedLogCounting f (a : WithTop ℂ) r ≤
      maxLogCountingWeightTwo f g (a : WithTop ℂ) r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr).trans (le_max_left _ _)
  linarith [hsft r, truncated_le_sum_top_zero hr hw,
    truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := 0) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := 0) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := ⊤) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := ⊤) hr]

private lemma theoC_case_i_of_fourth_g {f g : ℂ → ℂ} {A B C D a u : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (ha0 : a ≠ 0) (hu0 : u ≠ 0) (hua : u ≠ a)
    (hu : valueDivisor g (u : WithTop ℂ) = 0 ∨
      valueDivisor g (u : WithTop ℂ) = valueDivisor f ⊤ ∨
      valueDivisor g (u : WithTop ℂ) = valueDivisor f 0) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨S₀, hS₀, hsft⟩ := sft_general_three hg hg_nc ha0 hu0 hua
  refine maxCharacteristic_mul_bound_of_moebius_g (by norm_num) hf hf_nc hg hΔ hfg hS₀ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have ha_le : ValueDistribution.truncatedLogCounting g (a : WithTop ℂ) r ≤
      maxLogCountingWeightTwo f g (a : WithTop ℂ) r := by
    rw [maxLogCountingWeightTwo_apply]
    exact (truncatedLogCounting_le_logCountingWeightTwo hr).trans (le_max_right _ _)
  linarith [hsft r, truncated_le_sum_top_zero hr hu,
    truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := 0) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := 0) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := f) (a := ⊤) hr,
    truncatedLogCounting_le_logCountingWeightTwo (f := g) (a := ⊤) hr]

private lemma theo21_case_i_of_fifth_f {f g : ℂ → ℂ} {A B C D a b w : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hw0 : w ≠ 0) (hwa : w ≠ a) (hwb : w ≠ b)
    (hw : valueDivisor f (w : WithTop ℂ) = 0 ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g ⊤ ∨
      valueDivisor f (w : WithTop ℂ) = valueDivisor g 0) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨S₀, hS₀, hsft⟩ :=
    second_fundamental_theorem_general_four hf hf_nc ha0 hb0 hba hw0 hwa hwb
  exact case_i_of_fifth_value_f hg hg_nc hΔ hfg hw hS₀ (Eventually.of_forall hsft)

private lemma theo21_case_i_of_fifth_g {f g : ℂ → ℂ} {A B C D a b u : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hba : b ≠ a)
    (hu0 : u ≠ 0) (hua : u ≠ a) (hub : u ≠ b)
    (hu : valueDivisor g (u : WithTop ℂ) = 0 ∨
      valueDivisor g (u : WithTop ℂ) = valueDivisor f ⊤ ∨
      valueDivisor g (u : WithTop ℂ) = valueDivisor f 0) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨S₀, hS₀, hsft⟩ :=
    second_fundamental_theorem_general_four hg hg_nc ha0 hb0 hba hu0 hua hub
  exact case_i_of_fifth_value_g hf hf_nc hg hΔ hfg hu hS₀ (Eventually.of_forall hsft)

/-! ### Section 2: Codiscrete Algebraic Identities for Möbius Transformations -/

private lemma moebius_mul_eq_codiscrete {f g : ℂ → ℂ} {A B C D : ℂ}
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (C * g z + D) = A * g z + B := by
  filter_upwards [hfg, hden] with z hfz hdz
  exact (eq_div_iff hdz).mp hfz

private lemma moebius_rel_subcase_1211 {f g : ℂ → ℂ} {A B C D u : ℂ}
    (hC : C ≠ 0) (hAC : A / C = u) (hD : D = 0) (hABCD : A + B = C + D)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (u - f z) = u - 1 := by
  have hA : A = u * C := (div_eq_iff hC).mp hAC
  have hB : B = (1 - u) * C := by
    rw [hA, hD] at hABCD
    linear_combination hABCD
  filter_upwards [moebius_mul_eq_codiscrete hden hfg] with z hmul
  rw [hA, hB, hD, add_zero] at hmul
  have hzero : C * (g z * (u - f z) - (u - 1)) = 0 := by linear_combination -hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hC)

private lemma moebius_rel_subcase_1212 {f g : ℂ → ℂ} {A B C D u : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hC : C ≠ 0) (hAC : A / C = u) (hB : B = 0) (hABCD : A + B = C + D)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, u / f z + (1 - u) / g z = 1 := by
  have hA : A = u * C := (div_eq_iff hC).mp hAC
  have hD : D = (u - 1) * C := by
    rw [hA, hB] at hABCD
    linear_combination -hABCD
  filter_upwards [moebius_mul_eq_codiscrete hden hfg,
    eventually_ne_const_codiscrete hf hf_nc 0,
    eventually_ne_const_codiscrete hg hg_nc 0] with z hmul hfz hgz
  rw [hA, hB, hD, add_zero] at hmul
  have hzero : C * (f z * g z + (u - 1) * f z - u * g z) = 0 := by linear_combination hmul
  have hrel : f z * g z + (u - 1) * f z - u * g z = 0 := (mul_eq_zero.mp hzero).resolve_left hC
  field_simp [hfz, hgz]
  linear_combination -hrel

private lemma moebius_rel_one_div_add_eq_two {f g : ℂ → ℂ} {A B C D u : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hC : C ≠ 0) (hAC : A / C = u) (hB : B = 0) (hABCD : A + B = C + D) (hu : 1 - u = u)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2 := by
  have hu_half : 2 * u = 1 := by linear_combination -hu
  filter_upwards [moebius_rel_subcase_1212 hf hf_nc hg hg_nc hC hAC hB hABCD hden hfg,
    eventually_ne_const_codiscrete hf hf_nc 0,
    eventually_ne_const_codiscrete hg hg_nc 0] with z hz hfz hgz
  rw [hu] at hz
  field_simp [hfz, hgz] at hz ⊢
  linear_combination 2 * hz - hu_half * (g z + f z)

private lemma moebius_rel_subcase_122 {f g : ℂ → ℂ} {A B C D u v q : ℂ}
    (hv1 : v ≠ 1) (hC : C ≠ 0) (hD : D ≠ 0) (hAC : A / C = u) (hBD : B / D = v)
    (hABCD : A + B = C + D) (hq_def : q = (u - 1) / (v - 1))
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - u) * (g z - q) = q * (u - v) := by
  have hv1' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hA : A = u * C := (div_eq_iff hC).mp hAC
  have hB : B = v * D := (div_eq_iff hD).mp hBD
  have hq : q * (v - 1) = u - 1 := by rw [hq_def]; exact div_mul_cancel₀ (u - 1) hv1'
  have hABCD' : u * C + v * D = C + D := by rwa [hA, hB] at hABCD
  have hlin : (v - 1) * (D + q * C) = 0 := by linear_combination hABCD' + C * hq
  have hd0 : D + q * C = 0 := (mul_eq_zero.mp hlin).resolve_left hv1'
  have hDC : D = -q * C := by linear_combination hd0
  filter_upwards [moebius_mul_eq_codiscrete hden hfg] with z hmul
  rw [hA, hB, hDC] at hmul
  have hzero : C * ((f z - u) * (g z - q) - q * (u - v)) = 0 := by linear_combination hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hC)

private lemma moebius_rel_mul_one {f g : ℂ → ℂ} {A B C D : ℂ}
    (hA : A = 0) (hC : C ≠ 0) (hD : D = 0) (hABCD : A + B = C + D)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1 := by
  have hB : B = C := by simpa [hA, hD] using hABCD
  filter_upwards [moebius_mul_eq_codiscrete hden hfg] with z hmul
  rw [hA, hB, hD] at hmul
  have hzero : C * (f z * g z - 1) = 0 := by linear_combination hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hC)

private lemma moebius_rel_subcase_21 {f g : ℂ → ℂ} {A B C D u q : ℂ}
    (hu1 : u ≠ 1) (hA : A = 0) (hD : D ≠ 0) (hBD : B / D = u) (hABCD : A + B = C + D)
    (hq_def : q = 1 / (1 - u))
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (q - g z) = q * u := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hB : B = u * D := (div_eq_iff hD).mp hBD
  have hC : C = (u - 1) * D := by
    rw [hA, hB] at hABCD
    linear_combination -hABCD
  have hq : (1 - u) * q = 1 := by rw [hq_def]; exact mul_one_div_cancel h1u
  filter_upwards [moebius_mul_eq_codiscrete hden hfg] with z hmul
  rw [hA, hB, hC] at hmul
  have hzero : D * (f z * ((u - 1) * g z + 1) - u) = 0 := by linear_combination hmul
  have hrel : f z * ((u - 1) * g z + 1) - u = 0 := (mul_eq_zero.mp hzero).resolve_left hD
  have hq_rel : (1 - u) * (f z * (q - g z) - q * u) = 0 := by
    linear_combination hrel + (f z - u) * hq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq_rel).resolve_left h1u)

private lemma moebius_rel_eq {f g : ℂ → ℂ} {A B C D : ℂ}
    (hB : B = 0) (hC : C = 0) (hD : D ≠ 0) (hABCD : A + B = C + D)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    f =ᶠ[Filter.codiscrete ℂ] g := by
  have hA : A = D := by simpa [hB, hC] using hABCD
  refine hfg.mono fun z hfz ↦ ?_
  rw [hfz, hA, hB, hC]
  field_simp [hD]
  ring

private lemma moebius_rel_subcase_22 {f g : ℂ → ℂ} {A B C D u q : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hC : C = 0) (hD : D ≠ 0) (hBD : B / D = u)
    (hABCD : A + B = C + D) (hq_def : q = u / (u - 1))
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / u + g z / q = 1 := by
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hq0 : q ≠ 0 := by rw [hq_def]; exact div_ne_zero hu0 hu1'
  have hB : B = u * D := (div_eq_iff hD).mp hBD
  have hA : A = (1 - u) * D := by
    rw [hB, hC] at hABCD
    linear_combination hABCD
  have hq : q * (u - 1) = u := by rw [hq_def]; exact div_mul_cancel₀ u hu1'
  filter_upwards [moebius_mul_eq_codiscrete hden hfg] with z hmul
  rw [hA, hB, hC] at hmul
  have hzero : D * (f z - (1 - u) * g z - u) = 0 := by linear_combination hmul
  have hrel : f z - (1 - u) * g z - u = 0 := (mul_eq_zero.mp hzero).resolve_left hD
  field_simp [hu0, hq0]
  linear_combination q * hrel - g z * hq

private lemma moebius_rel_add_eq_two {f g : ℂ → ℂ} {A B C D u : ℂ}
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hC : C = 0) (hD : D ≠ 0) (hBD : B / D = u)
    (hABCD : A + B = C + D) (hu : u / (u - 1) = u)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D)) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2 := by
  have hu2 : u = 2 := by
    have hm : u * (u - 1) = u := by
      have hmul := congrArg (· * (u - 1)) hu
      rwa [div_mul_cancel₀ u (sub_ne_zero.mpr hu1), eq_comm] at hmul
    have h0 : u * (u - 2) = 0 := by linear_combination hm
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp h0).resolve_left hu0)
  refine (moebius_rel_subcase_22 hu0 hu1 hC hD hBD hABCD hu.symm hden hfg).mono fun z hz ↦ ?_
  rw [hu2] at hz; linear_combination 2 * hz

/-! ### Section 3: Uniqueness Theorems with Zero and One Additional Target -/

/-- For any two non-constant meromorphic functions `f, g : ℂ → ℂ` sharing `(1, 2)`, either both
`T(r, f)` and `T(r, g)` are bounded by `N₂(r, 0; f) + N₂(r, 0; g) + N₂(r, ∞; f) + N₂(r, ∞; g)`
up to small error quantities, `f` and `g` agree codiscretely, or `f * g = 1` codiscretely. -/
theorem theorem_B {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r)) ∨
    (f =ᶠ[Filter.codiscrete ℂ] g) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) := by
  by_cases hH : auxH f g =ᶠ[Filter.codiscrete ℂ] 0
  · obtain ⟨A, B, C, D, hΔ, hden, hfg⟩ := exists_moebius_of_auxH_eq_zero hf hf_nc hg hg_nc hH
    by_cases hCA : C ≠ 0 ∧ A ≠ 0
    · exact Or.inl (theoB_case_i_of_second_f hf hf_nc hg hg_nc hΔ hfg
        (div_ne_zero hCA.2 hCA.1)
        (Or.inr (Or.inl (valueDivisor_div_of_moebius hg hg_nc hΔ hCA.1 hfg))))
    · rcases valueDivisor_one_eq_zero_or_add_eq_of_moebius hshare.sharesIM hg hg_nc hΔ hfg with
        hev1 | ⟨_, hABCD, _⟩
      · exact Or.inl (theoB_case_i_of_second_f hf hf_nc hg hg_nc hΔ hfg one_ne_zero
          (Or.inl (by simpa using hev1)))
      · by_cases hC : C = 0
        · have hD : D ≠ 0 := fun hD0 ↦ hΔ (by simp [hC, hD0])
          by_cases hB : B = 0
          · exact Or.inr (Or.inl (moebius_rel_eq hB hC hD hABCD hfg))
          · exact Or.inl (theoB_case_i_of_second_f hf hf_nc hg hg_nc hΔ hfg (div_ne_zero hB hD)
              (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg))))
        · have hA : A = 0 := by tauto
          by_cases hD : D = 0
          · exact Or.inr (Or.inr (moebius_rel_mul_one hA hC hD hABCD hden hfg))
          · have hB : B ≠ 0 := fun hB0 ↦ hΔ (by simp [hA, hB0])
            exact Or.inl (theoB_case_i_of_second_f hf hf_nc hg hg_nc hΔ hfg (div_ne_zero hB hD)
              (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg))))
  · exact Or.inl (bound_of_auxH_not_zero_theoB hf hf_nc hg hg_nc hshare hH)

/-- For any two non-constant meromorphic functions `f, g : ℂ → ℂ` sharing `1` counting
multiplicities, either both `T(r, f)` and `T(r, g)` are bounded by
`N₂(r, 0; f) + N₂(r, 0; g) + N₂(r, ∞; f) + N₂(r, ∞; g)` up to small error quantities, `f` and `g`
agree codiscretely, or `f * g = 1` codiscretely. -/
theorem theorem_A {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesCM f g 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r)) ∨
    (f =ᶠ[Filter.codiscrete ℂ] g) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) :=
  theorem_B hf hf_nc hg hg_nc (hshare.sharesWithWeight 2)

private lemma neg_div_A_of_C_zero {A B C D u : ℂ}
    (hu1 : u ≠ 1) (hC : C = 0) (hD : D ≠ 0) (hBD : B / D = u) (hABCD : A + B = C + D) :
    -B / A = u / (u - 1) := by
  have hBd : B = u * D := (div_eq_iff hD).mp hBD
  have hAd : A = (1 - u) * D := by
    rw [hBd, hC] at hABCD
    linear_combination hABCD
  rw [hBd, hAd]
  field_simp [hD, sub_ne_zero.mpr hu1, sub_ne_zero.mpr hu1.symm]
  ring

private lemma neg_div_C_of_A_zero {A B C D u : ℂ}
    (hu1 : u ≠ 1) (hA : A = 0) (hD : D ≠ 0) (hBD : B / D = u) (hABCD : A + B = C + D) :
    -D / C = 1 / (1 - u) := by
  have hBd : B = u * D := (div_eq_iff hD).mp hBD
  have hCd : C = (u - 1) * D := by
    rw [hA, hBd] at hABCD
    linear_combination -hABCD
  rw [hCd]
  field_simp [hD, sub_ne_zero.mpr hu1, sub_ne_zero.mpr hu1.symm]
  ring

private lemma neg_div_A_of_D_zero {A B C D u : ℂ}
    (hu0 : u ≠ 0) (hC : C ≠ 0) (hAC : A / C = u) (hD : D = 0) (hABCD : A + B = C + D) :
    -B / A = (u - 1) / u := by
  have hAc : A = u * C := (div_eq_iff hC).mp hAC
  have hBc : B = (1 - u) * C := by
    rw [hAc, hD] at hABCD
    linear_combination hABCD
  rw [hAc, hBc]
  field_simp [hC, hu0]
  ring

private lemma neg_div_C_of_B_zero {A B C D u : ℂ}
    (hC : C ≠ 0) (hAC : A / C = u) (hB : B = 0) (hABCD : A + B = C + D) :
    -D / C = 1 - u := by
  have hAc : A = u * C := (div_eq_iff hC).mp hAC
  have hDc : D = (u - 1) * C := by
    rw [hAc, hB] at hABCD
    linear_combination -hABCD
  rw [hDc]
  field_simp [hC]
  ring

/-- For any two non-constant meromorphic functions `f, g : ℂ → ℂ` sharing `(1, 2)` and any complex
number `a` with `a ≠ 0` and `a ≠ 1`, either `2 * T(r)` is bounded by the weight-two counting
functions at `∞, 0, a` up to small error quantities, or `(f, g)` satisfies one of the six codiscrete
relations `f = g`, `f * g = 1`, `1 / f + 1 / g = 2`, `f + g = 2`, `g * (a - f) = a ^ 2`, or
`f * (a - g) = a ^ 2`. -/
theorem theorem_C {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2)
    {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r) ∨
    (f =ᶠ[Filter.codiscrete ℂ] g) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a ^ 2) := by
  by_cases hH : auxH f g =ᶠ[Filter.codiscrete ℂ] 0; swap
  · exact Or.inl (bound_of_auxH_not_zero_theoC hf hf_nc hg hg_nc hshare hH ha0 ha1)
  obtain ⟨A, B, C, D, hΔ, hden, hfg⟩ := exists_moebius_of_auxH_eq_zero hf hf_nc hg hg_nc hH
  by_cases hCAa : C ≠ 0 ∧ A ≠ 0 ∧ A / C ≠ a
  · exact Or.inl (theoC_case_i_of_fourth_f hf hf_nc hg hg_nc hΔ hfg ha0
      (div_ne_zero hCAa.2.1 hCAa.1) hCAa.2.2
      (Or.inr (Or.inl (valueDivisor_div_of_moebius hg hg_nc hΔ hCAa.1 hfg))))
  rcases valueDivisor_one_eq_zero_or_add_eq_of_moebius hshare.sharesIM hg hg_nc hΔ hfg with
    hev1 | ⟨_, hABCD, _⟩
  · exact Or.inl (theoC_case_i_of_fourth_f hf hf_nc hg hg_nc hΔ hfg ha0
      one_ne_zero ha1.symm (Or.inl (by simpa using hev1)))
  by_cases hC : C = 0
  · have hD : D ≠ 0 := fun hD0 ↦ hΔ (by simp [hC, hD0])
    have hA : A ≠ 0 := fun hA0 ↦ hΔ (by simp [hA0, hC])
    by_cases hB : B = 0
    · (iterate 1 right); left; exact moebius_rel_eq hB hC hD hABCD hfg
    by_cases hBDa : B / D = a
    · let q : ℂ := a / (a - 1)
      have hq0 : q ≠ 0 := div_ne_zero ha0 (sub_ne_zero.mpr ha1)
      have hBA : -B / A = q := neg_div_A_of_C_zero ha1 hC hD hBDa hABCD
      by_cases hqa : q = a
      · (iterate 4 right); left
        exact moebius_rel_add_eq_two ha0 ha1 hC hD hBDa hABCD hqa hden hfg
      · left; refine theoC_case_i_of_fourth_g hf hf_nc hg hg_nc hΔ hfg ha0 hq0 hqa ?_
        exact Or.inr (Or.inr (hBA ▸ (valueDivisor_zero_of_moebius_ne_zero hg hg_nc hΔ hA hfg).symm))
    · left; exact theoC_case_i_of_fourth_f hf hf_nc hg hg_nc hΔ hfg ha0
        (div_ne_zero hB hD) hBDa
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))
  by_cases hA : A = 0
  · by_cases hD : D = 0
    · (iterate 2 right); left; exact moebius_rel_mul_one hA hC hD hABCD hden hfg
    have hB : B ≠ 0 := fun hB0 ↦ hΔ (by simp [hA, hB0])
    by_cases hBDa : B / D = a
    · let q : ℂ := 1 / (1 - a)
      have hq0 : q ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr ha1.symm)
      have hDC : -D / C = q := neg_div_C_of_A_zero ha1 hA hD hBDa hABCD
      by_cases hqa : q = a
      · (iterate 6 right)
        exact (moebius_rel_subcase_21 ha1 hA hD hBDa hABCD hqa.symm hden hfg).mono fun _ hz ↦ by
          linear_combination hz
      · left; refine theoC_case_i_of_fourth_g hf hf_nc hg hg_nc hΔ hfg ha0 hq0 hqa ?_
        exact Or.inr (Or.inl (hDC ▸ (valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg).symm))
    · left; exact theoC_case_i_of_fourth_f hf hf_nc hg hg_nc hΔ hfg ha0
        (div_ne_zero hB hD) hBDa
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))
  · have hAC : A / C = a := by tauto
    by_cases hD : D = 0
    · let q : ℂ := (a - 1) / a
      have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha1) ha0
      have hBA : -B / A = q := neg_div_A_of_D_zero ha0 hC hAC hD hABCD
      by_cases hqa : q = a
      · (iterate 5 right); left
        have ha_sq : a - 1 = a ^ 2 := by
          have hm := congrArg (· * a) hqa; dsimp only [q] at hm
          rw [div_mul_cancel₀ (a - 1) ha0] at hm; linear_combination hm
        exact (moebius_rel_subcase_1211 hC hAC hD hABCD hden hfg).mono fun _ hz ↦ ha_sq ▸ hz
      · left; refine theoC_case_i_of_fourth_g hf hf_nc hg hg_nc hΔ hfg ha0 hq0 hqa ?_
        exact Or.inr (Or.inr (hBA ▸ (valueDivisor_zero_of_moebius_ne_zero hg hg_nc hΔ hA hfg).symm))
    by_cases hB : B = 0
    · let q : ℂ := 1 - a
      have hq0 : q ≠ 0 := sub_ne_zero.mpr ha1.symm
      have hDC : -D / C = q := neg_div_C_of_B_zero hC hAC hB hABCD
      by_cases hqa : q = a
      · (iterate 3 right); left
        exact moebius_rel_one_div_add_eq_two hf hf_nc hg hg_nc hC hAC hB hABCD hqa hden hfg
      · left; refine theoC_case_i_of_fourth_g hf hf_nc hg hg_nc hΔ hfg ha0 hq0 hqa ?_
        exact Or.inr (Or.inl (hDC ▸ (valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg).symm))
    · have hBDa : B / D ≠ a := by
        intro heq
        have hAc : A = a * C := (div_eq_iff hC).mp hAC
        have hBd : B = a * D := (div_eq_iff hD).mp heq
        exact hΔ (by rw [hAc, hBd]; ring)
      left; exact theoC_case_i_of_fourth_f hf hf_nc hg hg_nc hΔ hfg ha0
        (div_ne_zero hB hD) hBDa
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))

/-! ### Section 4: Main Two-Target Uniqueness Theorem -/

private lemma moebius_subcase_div_eq {f g : ℂ → ℂ} {A B C D u v : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hvu : v ≠ u)
    (hC : C ≠ 0) (hAC : A / C = u) (hABCD : A + B = C + D) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (u : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (v : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (u - f z) = u ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (u - f z) = u * v) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, u / f z + v / g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - u) * (g z - u) = u * (u - v)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - u) * (g z - v) = v * (u - v)) := by
  have hAc : A = u * C := (div_eq_iff hC).mp hAC
  have hA : A ≠ 0 := hAc.symm ▸ mul_ne_zero hu0 hC
  by_cases hD : D = 0
  · let q : ℂ := (u - 1) / u
    have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hu1) hu0
    have hBA : -B / A = q := neg_div_A_of_D_zero hu0 hC hAC hD hABCD
    by_cases hqu : q = u
    · (iterate 1 right); left
      have hu_sq : u - 1 = u ^ 2 := by
        have hm := congrArg (· * u) hqu; dsimp only [q] at hm
        rw [div_mul_cancel₀ (u - 1) hu0] at hm; linear_combination hm
      exact (moebius_rel_subcase_1211 hC hAC hD hABCD hden hfg).mono fun _ hz ↦ hu_sq ▸ hz
    by_cases hqv : q = v
    · (iterate 2 right); left
      have huv : u - 1 = u * v := by
        have hm := congrArg (· * u) hqv; dsimp only [q] at hm
        rw [div_mul_cancel₀ (u - 1) hu0] at hm; linear_combination hm
      exact (moebius_rel_subcase_1211 hC hAC hD hABCD hden hfg).mono fun _ hz ↦ huv ▸ hz
    · left; refine theo21_case_i_of_fifth_g hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu hq0 hqu hqv ?_
      exact Or.inr (Or.inr (hBA ▸ (valueDivisor_zero_of_moebius_ne_zero hg hg_nc hΔ hA hfg).symm))
  by_cases hB : B = 0
  · let q : ℂ := 1 - u
    have hq0 : q ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hDC : -D / C = q := neg_div_C_of_B_zero hC hAC hB hABCD
    by_cases hqu : q = u
    · (iterate 3 right); left
      exact moebius_rel_one_div_add_eq_two hf hf_nc hg hg_nc hC hAC hB hABCD hqu hden hfg
    by_cases hqv : q = v
    · (iterate 4 right); left
      have h1u : 1 - u = v := hqv
      simpa [h1u] using moebius_rel_subcase_1212 hf hf_nc hg hg_nc hC hAC hB hABCD hden hfg
    · left; refine theo21_case_i_of_fifth_g hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu hq0 hqu hqv ?_
      exact Or.inr (Or.inl (hDC ▸ (valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg).symm))
  · have hBDu : B / D ≠ u := by
      intro heq
      have hBd : B = u * D := (div_eq_iff hD).mp heq
      exact hΔ (by rw [hAc, hBd]; ring)
    by_cases hBDv : B / D = v
    · let q : ℂ := (u - 1) / (v - 1)
      have hq0 : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hu1) (sub_ne_zero.mpr hv1)
      have hDC : -D / C = q := by
        have hBd : B = v * D := (div_eq_iff hD).mp hBDv
        have hABCD' : u * C + v * D = C + D := by rwa [hAc, hBd] at hABCD
        have hlin : (v - 1) * D = -(u - 1) * C := by linear_combination hABCD'
        have hDeq : D = -(u - 1) * C / (v - 1) :=
          (eq_div_iff (sub_ne_zero.mpr hv1)).mpr (by linear_combination hlin)
        rw [hDeq]; dsimp only [q]; field_simp [hC, sub_ne_zero.mpr hv1]
      by_cases hqu : q = u
      · (iterate 5 right); left
        exact moebius_rel_subcase_122 hv1 hC hD hAC hBDv hABCD hqu.symm hden hfg
      by_cases hqv : q = v
      · (iterate 6 right)
        exact moebius_rel_subcase_122 hv1 hC hD hAC hBDv hABCD hqv.symm hden hfg
      · left; refine theo21_case_i_of_fifth_g hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu hq0 hqu hqv ?_
        exact Or.inr (Or.inl (hDC ▸ (valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg).symm))
    · left; exact theo21_case_i_of_fifth_f hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu
        (div_ne_zero hB hD) hBDu hBDv
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))

private lemma swap_case_i_targets {f g : ℂ → ℂ} {a b : ℂ}
    (h : ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r) :
    ∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r := by
  obtain ⟨Sf, Sg, hSf, hSg, hbound⟩ := h
  exact ⟨Sf, Sg, hSf, hSg, fun r ↦ by linarith [hbound r]⟩

private lemma moebius_subcase_A_zero_div_eq {f g : ℂ → ℂ} {A B C D u v : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hv0 : v ≠ 0) (hvu : v ≠ u)
    (hA : A = 0) (hC : C ≠ 0) (hD : D ≠ 0) (hBD : B / D = u) (hABCD : A + B = C + D) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (u : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (v : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (u - g z) = u ^ 2) ∨
    ((v = 1 / (1 - u)) ∧ ∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (v - g z) = v * u) := by
  let q : ℂ := 1 / (1 - u)
  have hq0 : q ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hu1.symm)
  have hDC : -D / C = q := neg_div_C_of_A_zero hu1 hA hD hBD hABCD
  by_cases hqu : q = u
  · right; left
    exact (moebius_rel_subcase_21 hu1 hA hD hBD hABCD hqu.symm hden hfg).mono fun _ hz ↦ by
      linear_combination hz
  by_cases hqv : q = v
  · right; right
    exact ⟨hqv.symm, moebius_rel_subcase_21 hu1 hA hD hBD hABCD hqv.symm hden hfg⟩
  · left; refine theo21_case_i_of_fifth_g hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu hq0 hqu hqv ?_
    exact Or.inr (Or.inl (hDC ▸ (valueDivisor_top_of_moebius_ne_zero hg hg_nc hΔ hC hfg).symm))

private lemma moebius_subcase_C_zero_div_eq {f g : ℂ → ℂ} {A B C D u v : ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hΔ : A * D - B * C ≠ 0)
    (hden : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, C * g z + D ≠ 0)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] fun z ↦ (A * g z + B) / (C * g z + D))
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hv0 : v ≠ 0) (hvu : v ≠ u)
    (hA : A ≠ 0) (hC : C = 0) (hD : D ≠ 0) (hBD : B / D = u) (hABCD : A + B = C + D) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (u : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (v : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / u + g z / v = 1) := by
  let q : ℂ := u / (u - 1)
  have hq0 : q ≠ 0 := div_ne_zero hu0 (sub_ne_zero.mpr hu1)
  have hBA : -B / A = q := neg_div_A_of_C_zero hu1 hC hD hBD hABCD
  by_cases hqu : q = u
  · right; left
    exact moebius_rel_add_eq_two hu0 hu1 hC hD hBD hABCD hqu hden hfg
  by_cases hqv : q = v
  · right; right
    exact moebius_rel_subcase_22 hu0 hu1 hC hD hBD hABCD hqv.symm hden hfg
  · left; refine theo21_case_i_of_fifth_g hf hf_nc hg hg_nc hΔ hfg hu0 hv0 hvu hq0 hqu hqv ?_
    exact Or.inr (Or.inr (hBA ▸ (valueDivisor_zero_of_moebius_ne_zero hg hg_nc hΔ hA hfg).symm))

/-- **Main uniqueness classification under `(1, 2)` weighted sharing and two additional targets.**
Let `f, g : ℂ → ℂ` be two non-constant meromorphic functions sharing `(1, 2)`, and let `a, b : ℂ`
satisfy `a ≠ 0`, `a ≠ 1`, `b ≠ a`, `b ≠ 0`, and `b ≠ 1`. Then either `3 * maxCharacteristic f g r`
is bounded by the weight-two counting functions at `∞, 0, a, b` up to small error quantities, or
`(f, g)` satisfies one of twenty explicit codiscrete functional relations. -/
theorem theorem_2_1 {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesWithWeight f g 1 2)
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hba : b ≠ a) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / f z + b / g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - a) = a * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - b) = b * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / g z + b / f z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - a) = a * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - b) = b * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b - 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / a + g z / b = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / b + g z / a = 1) ∨
    (f =ᶠ[Filter.codiscrete ℂ] g) := by
  by_cases hH : auxH f g =ᶠ[Filter.codiscrete ℂ] 0; swap
  · exact Or.inl (bound_of_auxH_not_zero hf hf_nc hg hg_nc hshare hH ha0 ha1 hb0 hb1 hba)
  obtain ⟨A, B, C, D, hΔ, hden, hfg⟩ := exists_moebius_of_auxH_eq_zero hf hf_nc hg hg_nc hH
  by_cases hsub11 : C ≠ 0 ∧ A ≠ 0 ∧ A / C ≠ a ∧ A / C ≠ b
  · exact Or.inl (theo21_case_i_of_fifth_f hf hf_nc hg hg_nc hΔ hfg ha0 hb0 hba
      (div_ne_zero hsub11.2.1 hsub11.1) hsub11.2.2.1 hsub11.2.2.2
      (Or.inr (Or.inl (valueDivisor_div_of_moebius hg hg_nc hΔ hsub11.1 hfg))))
  rcases valueDivisor_one_eq_zero_or_add_eq_of_moebius hshare.sharesIM hg hg_nc hΔ hfg with
    hev1 | ⟨_, hABCD, _⟩
  · exact Or.inl (theo21_case_i_of_fifth_f hf hf_nc hg hg_nc hΔ hfg ha0 hb0 hba
      one_ne_zero ha1.symm hb1.symm (Or.inl (by simpa using hev1)))
  by_cases hC : C = 0
  · have hD : D ≠ 0 := fun hD0 ↦ hΔ (by simp [hC, hD0])
    have hA : A ≠ 0 := fun hA0 ↦ hΔ (by simp [hA0, hC])
    by_cases hB : B = 0
    · (iterate 20 right); exact moebius_rel_eq hB hC hD hABCD hfg
    by_cases hBDa : B / D = a
    · rcases moebius_subcase_C_zero_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        ha0 ha1 hb0 hba hA hC hD hBDa hABCD with h1 | h18 | h19
      · left; exact h1
      · (iterate 17 right); left; exact h18
      · (iterate 18 right); left; exact h19
    by_cases hBDb : B / D = b
    · rcases moebius_subcase_C_zero_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        hb0 hb1 ha0 hba.symm hA hC hD hBDb hABCD with h1 | h18 | h20
      · left; exact swap_case_i_targets h1
      · (iterate 17 right); left; exact h18
      · (iterate 19 right); left; exact h20
    · left; exact theo21_case_i_of_fifth_f hf hf_nc hg hg_nc hΔ hfg ha0 hb0 hba
        (div_ne_zero hB hD) hBDa hBDb
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))
  by_cases hA : A = 0
  · by_cases hD : D = 0
    · (iterate 16 right); left; exact moebius_rel_mul_one hA hC hD hABCD hden hfg
    have hB : B ≠ 0 := fun hB0 ↦ hΔ (by simp [hA, hB0])
    by_cases hBDb : B / D = b
    · rcases moebius_subcase_A_zero_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        hb0 hb1 ha0 hba.symm hA hC hD hBDb hABCD with h1 | h14 | ⟨_, h13⟩
      · left; exact swap_case_i_targets h1
      · (iterate 13 right); left; exact h14
      · (iterate 12 right); left; exact h13
    by_cases hBDa : B / D = a
    · rcases moebius_subcase_A_zero_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        ha0 ha1 hb0 hba hA hC hD hBDa hABCD with h1 | h15 | ⟨hb_eq, h16⟩
      · left; exact h1
      · (iterate 14 right); left; exact h15
      · (iterate 15 right); left
        have hba_eq : b * a = b - 1 := by
          have hm := (eq_div_iff (sub_ne_zero.mpr ha1.symm)).mp hb_eq
          linear_combination -hm
        exact h16.mono fun _ hz ↦ hba_eq ▸ hz
    · left; exact theo21_case_i_of_fifth_f hf hf_nc hg hg_nc hΔ hfg ha0 hb0 hba
        (div_ne_zero hB hD) hBDa hBDb
        (Or.inr (Or.inr (valueDivisor_div_const_of_moebius hg hg_nc hΔ hD hfg)))
  · have hAC_ab : A / C = a ∨ A / C = b := by tauto
    rcases hAC_ab with hACa | hACb
    · rcases moebius_subcase_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        ha0 ha1 hb0 hb1 hba hC hACa hABCD with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · left; exact h1
      · (iterate 1 right); left; exact h2
      · (iterate 2 right); left; exact h3
      · (iterate 3 right); left; exact h4
      · (iterate 4 right); left; exact h5
      · (iterate 5 right); left; exact h6
      · (iterate 6 right); left; exact h7
    · rcases moebius_subcase_div_eq hf hf_nc hg hg_nc hΔ hden hfg
        hb0 hb1 ha0 ha1 hba.symm hC hACb hABCD with h1 | h9 | h8 | h4 | h10 | h12 | h11
      · left; exact swap_case_i_targets h1
      · (iterate 8 right); left; exact h9
      · (iterate 7 right); left; exact h8.mono fun _ hz ↦ by linear_combination hz
      · (iterate 3 right); left; exact h4
      · (iterate 9 right); left; exact h10.mono fun _ hz ↦ by linear_combination hz
      · (iterate 11 right); left; exact h12
      · (iterate 10 right); left; exact h11

/-- Two-target uniqueness classification for non-constant meromorphic functions `f, g : ℂ → ℂ`
sharing `1` counting multiplicities (`SharesCM f g 1`) with distinct complex targets
`a, b ∉ {0, 1}`. -/
theorem theorem_2_1_sharesCM {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hf_nc : ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hg : Meromorphic g) (hg_nc : ¬ ∃ c : ℂ, g =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c)
    (hshare : SharesCM f g 1)
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hba : b ≠ a) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / f z + b / g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - a) = a * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - b) = b * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / g z + b / f z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - a) = a * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - b) = b * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b - 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / a + g z / b = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / b + g z / a = 1) ∨
    (f =ᶠ[Filter.codiscrete ℂ] g) :=
  theorem_2_1 hf hf_nc hg hg_nc (hshare.sharesWithWeight 2) ha0 ha1 hba hb0 hb1

/-! ### Section 5: Normal-Form (`MeromorphicNFOn`) and Entire-Function Specializations -/

/-- Two functions in meromorphic normal form on `ℂ` that agree on `Filter.codiscrete ℂ` are
literally equal everywhere on `ℂ`. -/
theorem eq_of_meromorphicNFOn_eventuallyEq_codiscrete {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hg : MeromorphicNFOn g Set.univ)
    (hfg : f =ᶠ[Filter.codiscrete ℂ] g) :
    f = g := by
  ext z
  have hz : f =ᶠ[𝓝[≠] z] g := mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z
  exact (((hf (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hg (Set.mem_univ z))).mp hz).eq_of_nhds

/-- For functions in meromorphic normal form on `ℂ`, codiscrete equality is equivalent to literal
pointwise equality. -/
theorem meromorphicNFOn_eventuallyEq_codiscrete_iff {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hg : MeromorphicNFOn g Set.univ) :
    (f =ᶠ[Filter.codiscrete ℂ] g) ↔ f = g :=
  ⟨eq_of_meromorphicNFOn_eventuallyEq_codiscrete hf hg, fun h ↦ h ▸ EventuallyEq.rfl⟩

private lemma meromorphic_of_meromorphicNFOn {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) :
    Meromorphic f :=
  fun z ↦ hf.meromorphicOn z (Set.mem_univ z)

private lemma not_exists_const_codiscrete_of_meromorphicNFOn {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) :
    ¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  obtain ⟨z₁, z₂, hne⟩ := hf_nc
  have heq := eq_of_meromorphicNFOn_eventuallyEq_codiscrete hf
    analyticOnNhd_const.meromorphicNFOn hc
  exact hne (by rw [congrFun heq z₁, congrFun heq z₂])

/-- For any two non-constant functions `f, g : ℂ → ℂ` in meromorphic normal form on `ℂ` sharing
`(1, 2)`, either both `T(r, f)` and `T(r, g)` are bounded by the weight-two counting functions at
`0` and `∞` up to small error quantities, `f = g` everywhere on `ℂ`, or `f * g = 1` codiscretely. -/
theorem theorem_B_meromorphicNF {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : MeromorphicNFOn g Set.univ) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r)) ∨
    f = g ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) := by
  rcases theorem_B (meromorphic_of_meromorphicNFOn hf)
      (not_exists_const_codiscrete_of_meromorphicNFOn hf hf_nc)
      (meromorphic_of_meromorphicNFOn hg)
      (not_exists_const_codiscrete_of_meromorphicNFOn hg hg_nc) hshare with
    h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (eq_of_meromorphicNFOn_eventuallyEq_codiscrete hf hg h2))
  · exact Or.inr (Or.inr h3)

/-- For any two non-constant functions `f, g : ℂ → ℂ` in meromorphic normal form on `ℂ` sharing `1`
counting multiplicities, either both `T(r, f)` and `T(r, g)` are bounded by the weight-two counting
functions at `0` and `∞` up to small error quantities, `f = g`, or `f * g = 1` codiscretely. -/
theorem theorem_A_meromorphicNF {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : MeromorphicNFOn g Set.univ) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesCM f g 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r + Sf r + Sg r)) ∨
    f = g ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) :=
  theorem_B_meromorphicNF hf hf_nc hg hg_nc (hshare.sharesWithWeight 2)

/-- Single-target `(1, 2)` weighted-sharing classification for non-constant functions in meromorphic
normal form on `ℂ`, with literal pointwise equality `f = g`. -/
theorem theorem_C_meromorphicNF {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : MeromorphicNFOn g Set.univ) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2)
    {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r) ∨
    f = g ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a ^ 2) := by
  rcases theorem_C (meromorphic_of_meromorphicNFOn hf)
      (not_exists_const_codiscrete_of_meromorphicNFOn hf hf_nc)
      (meromorphic_of_meromorphicNFOn hg)
      (not_exists_const_codiscrete_of_meromorphicNFOn hg hg_nc) hshare ha0 ha1 with
    h1 | h2 | hrest
  · exact Or.inl h1
  · exact Or.inr (Or.inl (eq_of_meromorphicNFOn_eventuallyEq_codiscrete hf hg h2))
  · exact Or.inr (Or.inr hrest)

/-- Two-target `(1, 2)` weighted-sharing classification for non-constant functions in meromorphic
normal form on `ℂ`, upgrading the final codiscrete equivalence to true pointwise equality `f = g`.
-/
theorem theorem_2_1_meromorphicNF {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : MeromorphicNFOn g Set.univ) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2)
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hba : b ≠ a) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f ⊤ r + logCountingWeightTwo g ⊤ r +
          logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (a - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / f z + b / g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - a) = a * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - a) * (g z - b) = b * (a - b)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, g z * (b - f z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / g z + b / f z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - a) = a * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, (f z - b) * (g z - b) = b * (b - a)) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (a - g z) = a ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * (b - g z) = b - 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z + g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / a + g z / b = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, f z / b + g z / a = 1) ∨
    f = g := by
  have hmain := theorem_2_1 (meromorphic_of_meromorphicNFOn hf)
    (not_exists_const_codiscrete_of_meromorphicNFOn hf hf_nc)
    (meromorphic_of_meromorphicNFOn hg)
    (not_exists_const_codiscrete_of_meromorphicNFOn hg hg_nc)
    hshare ha0 ha1 hba hb0 hb1
  rwa [meromorphicNFOn_eventuallyEq_codiscrete_iff hf hg] at hmain

private lemma meromorphicNFOn_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MeromorphicNFOn f Set.univ :=
  AnalyticOnNhd.meromorphicNFOn fun z _ ↦ hf.analyticAt z

/-- Every entire function `f : ℂ → ℂ` has identically zero pole divisor `valueDivisor f ⊤ = 0`. -/
theorem valueDivisor_top_eq_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    valueDivisor f ⊤ = 0 := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hnn : 0 ≤ MeromorphicOn.divisor f Set.univ :=
    (meromorphicNFOn_of_differentiable hf).divisor_nonneg_iff_analyticOnNhd.mpr han
  rw [valueDivisor_top]
  ext z
  have hz : 0 ≤ MeromorphicOn.divisor f Set.univ z := hnn z
  change max (-(MeromorphicOn.divisor f Set.univ z)) 0 = 0
  omega

/-- Every entire function `f : ℂ → ℂ` has identically zero weight-two pole counting function
`logCountingWeightTwo f ⊤ = 0`. -/
theorem logCountingWeightTwo_top_eq_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    logCountingWeightTwo f ⊤ = 0 := by
  ext r
  rw [logCountingWeightTwo_eq_truncate_two, valueDivisor_top_eq_zero_of_differentiable hf]
  simp

private lemma forall_eq_of_differentiable_codiscrete {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hFG : ∀ᶠ z : ℂ in Filter.codiscrete ℂ, F z = G z) :
    ∀ z : ℂ, F z = G z :=
  congrFun (eq_of_meromorphicNFOn_eventuallyEq_codiscrete
    (meromorphicNFOn_of_differentiable hF) (meromorphicNFOn_of_differentiable hG) hFG)

/-- For any two non-constant entire functions `f, g : ℂ → ℂ` sharing `(1, 2)`, either both
`T(r, f)` and `T(r, g)` are bounded by `N₂(r, 0; f) + N₂(r, 0; g)` up to small error quantities,
`f = g`, or `f z * g z = 1` for every `z : ℂ`. -/
theorem theorem_B_entire {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      (∀ r : ℝ, ValueDistribution.characteristic f ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r + Sf r + Sg r) ∧
      (∀ r : ℝ, ValueDistribution.characteristic g ⊤ r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r + Sf r + Sg r)) ∨
    f = g ∨
    (∀ z : ℂ, f z * g z = 1) := by
  rcases theorem_B_meromorphicNF (meromorphicNFOn_of_differentiable hf) hf_nc
      (meromorphicNFOn_of_differentiable hg) hg_nc hshare with
    ⟨Sf, Sg, hSf, hSg, hbf, hbg⟩ | heq | hmul
  · left
    refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_, fun r ↦ ?_⟩
    · have hr := hbf r
      rw [logCountingWeightTwo_top_eq_zero_of_differentiable hf,
        logCountingWeightTwo_top_eq_zero_of_differentiable hg] at hr
      simpa using hr
    · have hr := hbg r
      rw [logCountingWeightTwo_top_eq_zero_of_differentiable hf,
        logCountingWeightTwo_top_eq_zero_of_differentiable hg] at hr
      simpa using hr
  · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) hmul))

/-- Single-target `(1, 2)` weighted-sharing classification for non-constant entire functions
`f, g : ℂ → ℂ` and `a ∉ {0, 1}`, eliminating pole counting terms and upgrading polynomial
functional relations to everywhere identities on `ℂ`. -/
theorem theorem_C_entire {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2)
    {a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 2 * maxCharacteristic f g r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r + Sf r + Sg r) ∨
    f = g ∨
    (∀ z : ℂ, f z * g z = 1) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ z : ℂ, f z + g z = 2) ∨
    (∀ z : ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ z : ℂ, f z * (a - g z) = a ^ 2) := by
  rcases theorem_C_meromorphicNF (meromorphicNFOn_of_differentiable hf) hf_nc
      (meromorphicNFOn_of_differentiable hg) hg_nc hshare ha0 ha1 with
    ⟨Sf, Sg, hSf, hSg, hb⟩ | h2 | h3 | h4 | h5 | h6 | h7
  · left
    refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_⟩
    have hr := hb r
    rw [logCountingWeightTwo_top_eq_zero_of_differentiable hf,
      logCountingWeightTwo_top_eq_zero_of_differentiable hg] at hr
    simpa using hr
  · (iterate 1 right); left; exact h2
  · (iterate 2 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h3
  · (iterate 3 right); left; exact h4
  · (iterate 4 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h5
  · (iterate 5 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h6
  · (iterate 6 right)
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h7

/-- Two-target `(1, 2)` weighted-sharing classification for non-constant entire functions
`f, g : ℂ → ℂ` and distinct complex targets `a, b ∉ {0, 1}`, eliminating the pole counting
functions and upgrading all polynomial functional relations and `f = g` to everywhere pointwise
identities on `ℂ`. -/
theorem theorem_2_1_entire {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂)
    (hshare : SharesWithWeight f g 1 2)
    {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hba : b ≠ a) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    (∃ Sf Sg : ℝ → ℝ, IsSmallQuantity f Sf ∧ IsSmallQuantity g Sg ∧
      ∀ r : ℝ, 3 * maxCharacteristic f g r ≤
        logCountingWeightTwo f 0 r + logCountingWeightTwo g 0 r +
          maxLogCountingWeightTwo f g (a : WithTop ℂ) r +
          maxLogCountingWeightTwo f g (b : WithTop ℂ) r + Sf r + Sg r) ∨
    (∀ z : ℂ, g z * (a - f z) = a ^ 2) ∨
    (∀ z : ℂ, g z * (a - f z) = a * b) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, 1 / f z + 1 / g z = 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / f z + b / g z = 1) ∨
    (∀ z : ℂ, (f z - a) * (g z - a) = a * (a - b)) ∨
    (∀ z : ℂ, (f z - a) * (g z - b) = b * (a - b)) ∨
    (∀ z : ℂ, g z * (b - f z) = a * b) ∨
    (∀ z : ℂ, g z * (b - f z) = b ^ 2) ∨
    (∀ᶠ z : ℂ in Filter.codiscrete ℂ, a / g z + b / f z = 1) ∨
    (∀ z : ℂ, (f z - b) * (g z - a) = a * (b - a)) ∨
    (∀ z : ℂ, (f z - b) * (g z - b) = b * (b - a)) ∨
    (∀ z : ℂ, f z * (a - g z) = a * b) ∨
    (∀ z : ℂ, f z * (b - g z) = b ^ 2) ∨
    (∀ z : ℂ, f z * (a - g z) = a ^ 2) ∨
    (∀ z : ℂ, f z * (b - g z) = b - 1) ∨
    (∀ z : ℂ, f z * g z = 1) ∨
    (∀ z : ℂ, f z + g z = 2) ∨
    (∀ z : ℂ, f z / a + g z / b = 1) ∨
    (∀ z : ℂ, f z / b + g z / a = 1) ∨
    f = g := by
  rcases theorem_2_1_meromorphicNF (meromorphicNFOn_of_differentiable hf) hf_nc
      (meromorphicNFOn_of_differentiable hg) hg_nc hshare ha0 ha1 hba hb0 hb1 with
    ⟨Sf, Sg, hSf, hSg, hb⟩ | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 |
      h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21
  · left
    refine ⟨Sf, Sg, hSf, hSg, fun r ↦ ?_⟩
    have hr := hb r
    rw [logCountingWeightTwo_top_eq_zero_of_differentiable hf,
      logCountingWeightTwo_top_eq_zero_of_differentiable hg] at hr
    simpa using hr
  · (iterate 1 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h2
  · (iterate 2 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h3
  · (iterate 3 right); left; exact h4
  · (iterate 4 right); left; exact h5
  · (iterate 5 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h6
  · (iterate 6 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h7
  · (iterate 7 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h8
  · (iterate 8 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h9
  · (iterate 9 right); left; exact h10
  · (iterate 10 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h11
  · (iterate 11 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h12
  · (iterate 12 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h13
  · (iterate 13 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h14
  · (iterate 14 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h15
  · (iterate 15 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h16
  · (iterate 16 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h17
  · (iterate 17 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h18
  · (iterate 18 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h19
  · (iterate 19 right); left
    exact forall_eq_of_differentiable_codiscrete (by fun_prop) (by fun_prop) h20
  · (iterate 20 right); exact h21

end Papers.arxiv_2403_17033
