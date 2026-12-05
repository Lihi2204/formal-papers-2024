module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bounded Variation, Jordan Decomposition, and BV-Norm Convergence

This module develops the bounded-variation infrastructure, parameterized Heaviside functions,
Jordan decomposition, and bounded-variation norm convergence on closed real intervals `[a, b]` for
David Cruz-Uribe, OFS and Jacob Glidewell, *The Ross-Darboux-Stieltjes Integral*
(`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.heavisideFun`: parameterized Heaviside step function `H_c(x)`.
* `Papers.arxiv_2405_18341.variationFun`, `Papers.arxiv_2405_18341.posVariationFun`,
  `Papers.arxiv_2405_18341.negVariationFun`: cumulative, positive, and negative variations on
  `[a, b]`, Jordan decomposition, and Jordan excess minimality
  (`Papers.arxiv_2405_18341.exists_monotoneOn_jordan_excess`).
* `Papers.arxiv_2405_18341.bvSupNorm`, `Papers.arxiv_2405_18341.bvNorm`,
  `Papers.arxiv_2405_18341.TendstoBVNorm`: bounded-variation norm and convergence, including
  continuity of `posVariationFun` and `negVariationFun`.

## Source correspondence

* Section 2, Definition 2.3: `BoundedVariationOn` and `eVariationOn`.
* Section 3, Example 3.5: `heavisideFun` and shifted `BV` properties.
* Section 4, Definition 4.13 and Lemma 4.14: `variationFun`, `posVariationFun`, `negVariationFun`,
  `jordan_decomposition_eq`, and `exists_monotoneOn_jordan_excess`.
* Section 6, Definition 6.2: `bvSupNorm`, `bvNorm`, `TendstoBVNorm`,
  `TendstoBVNorm.posVariationFun`, and `TendstoBVNorm.negVariationFun`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Parameterized Heaviside function -/

/-- The parameterized Heaviside step function `H_c(x)`, equal to `0` for `x < 0`, `c` at `x = 0`,
and `1` for `0 < x`. -/
def heavisideFun (c x : ℝ) : ℝ :=
  if x < 0 then 0 else if x = 0 then c else 1

theorem heavisideFun_def (c x : ℝ) :
    heavisideFun c x = if x < 0 then 0 else if x = 0 then c else 1 := rfl

@[simp, grind =]
theorem heavisideFun_of_neg {c x : ℝ} (hx : x < 0) : heavisideFun c x = 0 := by
  simp [heavisideFun, hx]

@[simp, grind =]
theorem heavisideFun_zero (c : ℝ) : heavisideFun c 0 = c := by simp [heavisideFun]

@[simp, grind =]
theorem heavisideFun_of_pos {c x : ℝ} (hx : 0 < x) : heavisideFun c x = 1 := by
  simp [heavisideFun, hx.not_gt, hx.ne']

/-- The parameterized Heaviside function `H_c` is monotone on `ℝ` whenever `0 ≤ c ≤ 1`. -/
theorem monotone_heavisideFun {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Monotone (heavisideFun c) := by
  intro x y hxy
  simp only [heavisideFun]
  split_ifs <;> grind

private lemma heavisideFun_eq_comb (c t : ℝ) :
    heavisideFun c t = (1 - c) * heavisideFun 0 t + c * heavisideFun 1 t := by
  simp only [heavisideFun]; split_ifs <;> ring

private lemma abs_heavisideFun_le (c t : ℝ) : |heavisideFun c t| ≤ max 1 |c| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht <;> simp [*, zero_le_one]

private lemma lipschitzWith_const_mul (c : ℝ) :
    LipschitzWith (Real.toNNReal |c|) (fun y : ℝ ↦ c * y) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq, ← mul_sub, abs_mul]

private lemma boundedVariationOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hf : BoundedVariationOn f s) : BoundedVariationOn (fun x ↦ c * f x) s :=
  (lipschitzWith_const_mul c).comp_boundedVariationOn hf

/-- Any shifted Heaviside function `x ↦ H_c(x - x₀)` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_heavisideFun_sub (c x₀ a b : ℝ) :
    BoundedVariationOn (fun x ↦ heavisideFun c (x - x₀)) (Set.Icc a b) := by
  have h0 : BoundedVariationOn (fun x ↦ heavisideFun 0 (x - x₀)) (Set.Icc a b) :=
    MonotoneOn.boundedVariationOn
      (fun x _ y _ hxy ↦ monotone_heavisideFun le_rfl zero_le_one (sub_le_sub_right hxy x₀))
      (fun x _ ↦ abs_heavisideFun_le 0 (x - x₀))
  have h1 : BoundedVariationOn (fun x ↦ heavisideFun 1 (x - x₀)) (Set.Icc a b) :=
    MonotoneOn.boundedVariationOn
      (fun x _ y _ hxy ↦ monotone_heavisideFun zero_le_one le_rfl (sub_le_sub_right hxy x₀))
      (fun x _ ↦ abs_heavisideFun_le 1 (x - x₀))
  exact ((boundedVariationOn_const_mul (1 - c) h0).add
    (boundedVariationOn_const_mul c h1)).congr fun x _ ↦ (heavisideFun_eq_comb c (x - x₀)).symm

/-- The image of `[a, b]` under any shifted Heaviside function `x ↦ H_c(x - x₀)` is bounded. -/
theorem isBounded_image_heavisideFun_sub (c x₀ a b : ℝ) :
    Bornology.IsBounded ((fun x ↦ heavisideFun c (x - x₀)) '' Set.Icc a b) := by
  refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max 1 |c|).subset ?_
  rintro _ ⟨x, _, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using abs_heavisideFun_le c (x - x₀)

/-! ### Variation functions and Jordan decomposition -/

/-- The cumulative variation function `Vα(x) = V(α, [a, x])` of `α` on `[a, b]` starting at `a`. -/
def variationFun (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  variationOnFromTo α (Set.Icc a b) a x

/-- The positive variation function `Pα(x) = (Vα(x) + α(x) - α(a)) / 2` on `[a, b]`. -/
def posVariationFun (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  (variationFun a b α x + α x - α a) / 2

/-- The negative variation function `Nα(x) = (Vα(x) - α(x) + α(a)) / 2` on `[a, b]`. -/
def negVariationFun (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  (variationFun a b α x - α x + α a) / 2

theorem variationFun_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    variationFun a b α x = variationOnFromTo α (Set.Icc a b) a x := rfl

theorem posVariationFun_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    posVariationFun a b α x = (variationFun a b α x + α x - α a) / 2 := rfl

theorem negVariationFun_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    negVariationFun a b α x = (variationFun a b α x - α x + α a) / 2 := rfl

@[simp, grind =]
theorem variationFun_left (a b : ℝ) (α : ℝ → ℝ) : variationFun a b α a = 0 :=
  variationOnFromTo.self α (Set.Icc a b) a

@[simp, grind =]
theorem posVariationFun_left (a b : ℝ) (α : ℝ → ℝ) : posVariationFun a b α a = 0 := by
  simp [posVariationFun]

@[simp, grind =]
theorem negVariationFun_left (a b : ℝ) (α : ℝ → ℝ) : negVariationFun a b α a = 0 := by
  simp [negVariationFun]

/-- At `x ∈ [a, b]`, `variationFun a b α x` equals the real total variation on `[a, x]`. -/
theorem variationFun_eq_toReal_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) (α : ℝ → ℝ) :
    variationFun a b α x = (eVariationOn α (Set.Icc a x)).toReal := by
  rw [variationFun, variationOnFromTo.eq_of_le _ _ hx.1,
    Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hx.2)]

/-- At `b` (`a ≤ b`), `variationFun a b α b` equals `(eVariationOn α (Set.Icc a b)).toReal`. -/
theorem variationFun_right {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) :
    variationFun a b α b = (eVariationOn α (Set.Icc a b)).toReal :=
  variationFun_eq_toReal_of_mem_Icc (Set.right_mem_Icc.mpr hab) α

/-- The positive and negative variation functions sum to the cumulative variation function. -/
theorem posVariationFun_add_negVariationFun (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    posVariationFun a b α x + negVariationFun a b α x = variationFun a b α x := by
  simp only [posVariationFun, negVariationFun]; ring

/-- Canonical Jordan decomposition `α(x) = Pα(x) - Nα(x) + α(a)`. -/
theorem jordan_decomposition_eq (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    α x = posVariationFun a b α x - negVariationFun a b α x + α a := by
  simp only [posVariationFun, negVariationFun]; ring

/-- For `α ∈ BV[a, b]` (`a ≤ b`), `variationFun a b α` is monotone on `[a, b]`. -/
theorem monotoneOn_variationFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    MonotoneOn (variationFun a b α) (Set.Icc a b) :=
  variationOnFromTo.monotoneOn hα.locallyBoundedVariationOn (Set.left_mem_Icc.mpr hab)

/-- For `α ∈ BV[a, b]` (`a ≤ b`), `posVariationFun a b α` is monotone on `[a, b]`. -/
theorem monotoneOn_posVariationFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    MonotoneOn (posVariationFun a b α) (Set.Icc a b) := fun x hx y hy hxy ↦ by
  have h := variationOnFromTo.add_self_monotoneOn hα.locallyBoundedVariationOn
    (Set.left_mem_Icc.mpr hab) hx hy hxy
  simp only [Pi.add_apply] at h
  simp only [posVariationFun, variationFun]; linarith

/-- For `α ∈ BV[a, b]` (`a ≤ b`), `negVariationFun a b α` is monotone on `[a, b]`. -/
theorem monotoneOn_negVariationFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    MonotoneOn (negVariationFun a b α) (Set.Icc a b) := fun x hx y hy hxy ↦ by
  have h := variationOnFromTo.sub_self_monotoneOn hα.locallyBoundedVariationOn
    (Set.left_mem_Icc.mpr hab) hx hy hxy
  simp only [Pi.sub_apply] at h
  simp only [negVariationFun, variationFun]; linarith

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) : BoundedVariationOn f (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hf.boundedVariationOn (C := max |f a| |f b|) fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
    · exact ((neg_le_neg (le_max_left |f a| |f b|)).trans (neg_abs_le (f a))).trans
        (hf (Set.left_mem_Icc.mpr hab) hx hx.1)
    · exact (hf hx (Set.right_mem_Icc.mpr hab) hx.2).trans
        ((le_abs_self (f b)).trans (le_max_right _ _))
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

/-- `variationFun a b α` has bounded variation on `[a, b]` whenever `α` does. -/
theorem boundedVariationOn_variationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (variationFun a b α) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact boundedVariationOn_of_monotoneOn_Icc (monotoneOn_variationFun hab hα)
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

/-- `posVariationFun a b α` has bounded variation on `[a, b]` whenever `α` does. -/
theorem boundedVariationOn_posVariationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (posVariationFun a b α) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact boundedVariationOn_of_monotoneOn_Icc (monotoneOn_posVariationFun hab hα)
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

/-- `negVariationFun a b α` has bounded variation on `[a, b]` whenever `α` does. -/
theorem boundedVariationOn_negVariationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (negVariationFun a b α) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact boundedVariationOn_of_monotoneOn_Icc (monotoneOn_negVariationFun hab hα)
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)

/-- For `α` monotone on `[a, b]` and `x ∈ [a, b]`, `variationFun a b α x = α x - α a`. -/
theorem variationFun_eq_sub_of_monotoneOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    variationFun a b α x = α x - α a := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  rw [variationFun, variationOnFromTo.eq_of_le _ _ hx.1, hα.eVariationOn_eq ha hx,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hα ha hx hx.1))]

/-- For `α` monotone on `[a, b]` and `x ∈ [a, b]`, `posVariationFun a b α x = α x - α a`. -/
theorem posVariationFun_eq_sub_of_monotoneOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    posVariationFun a b α x = α x - α a := by
  rw [posVariationFun, variationFun_eq_sub_of_monotoneOn hα hx]; ring

/-- For `α` monotone on `[a, b]` and `x ∈ [a, b]`, `negVariationFun a b α x = 0`. -/
theorem negVariationFun_eq_zero_of_monotoneOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    negVariationFun a b α x = 0 := by
  rw [negVariationFun, variationFun_eq_sub_of_monotoneOn hα hx]; ring

/-- For `α ∈ BV[a, b]`, `variationFun a b α` is continuous within `[a, b]` at `x ∈ [a, b]` iff `α`
is. -/
theorem continuousWithinAt_variationFun_iff {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousWithinAt (variationFun a b α) (Set.Icc a b) x ↔
      ContinuousWithinAt α (Set.Icc a b) x :=
  hα.continuousWithinAt_variationOnFromTo_iff ⟨le_rfl, hx.1.trans hx.2⟩ hx

/-- Continuity of `α` within `[a, b]` at `x ∈ [a, b]` is preserved by `posVariationFun`. -/
theorem continuousWithinAt_posVariationFun_of_continuousWithinAt {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hc : ContinuousWithinAt α (Set.Icc a b) x) :
    ContinuousWithinAt (posVariationFun a b α) (Set.Icc a b) x :=
  ((((continuousWithinAt_variationFun_iff hα hx).mpr hc).add hc).sub
    continuousWithinAt_const).div_const 2

/-- Continuity of `α` within `[a, b]` at `x ∈ [a, b]` is preserved by `negVariationFun`. -/
theorem continuousWithinAt_negVariationFun_of_continuousWithinAt {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hc : ContinuousWithinAt α (Set.Icc a b) x) :
    ContinuousWithinAt (negVariationFun a b α) (Set.Icc a b) x :=
  ((((continuousWithinAt_variationFun_iff hα hx).mpr hc).sub hc).add
    continuousWithinAt_const).div_const 2

/-- Continuity of `α` on `[a, b]` is preserved by `variationFun`. -/
theorem continuousOn_variationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hc : ContinuousOn α (Set.Icc a b)) :
    ContinuousOn (variationFun a b α) (Set.Icc a b) :=
  fun x hx ↦ (continuousWithinAt_variationFun_iff hα hx).mpr (hc x hx)

/-- Continuity of `α` on `[a, b]` is preserved by `posVariationFun`. -/
theorem continuousOn_posVariationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hc : ContinuousOn α (Set.Icc a b)) :
    ContinuousOn (posVariationFun a b α) (Set.Icc a b) :=
  fun x hx ↦ continuousWithinAt_posVariationFun_of_continuousWithinAt hα hx (hc x hx)

/-- Continuity of `α` on `[a, b]` is preserved by `negVariationFun`. -/
theorem continuousOn_negVariationFun {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hc : ContinuousOn α (Set.Icc a b)) :
    ContinuousOn (negVariationFun a b α) (Set.Icc a b) :=
  fun x hx ↦ continuousWithinAt_negVariationFun_of_continuousWithinAt hα hx (hc x hx)

/-- On `[a, m]` (`m ∈ [a, b]`), `variationFun a m α` agrees with `variationFun a b α`. -/
theorem variationFun_subinterval_left {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a m) (α : ℝ → ℝ) :
    variationFun a m α x = variationFun a b α x := by
  rw [variationFun_eq_toReal_of_mem_Icc hx α,
    variationFun_eq_toReal_of_mem_Icc ⟨hx.1, hx.2.trans hm.2⟩ α]

/-- On `[a, m]` (`m ∈ [a, b]`), `posVariationFun a m α` agrees with `posVariationFun a b α`. -/
theorem posVariationFun_subinterval_left {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a m) (α : ℝ → ℝ) :
    posVariationFun a m α x = posVariationFun a b α x := by
  simp only [posVariationFun, variationFun_subinterval_left hm hx α]

/-- On `[a, m]` (`m ∈ [a, b]`), `negVariationFun a m α` agrees with `negVariationFun a b α`. -/
theorem negVariationFun_subinterval_left {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a m) (α : ℝ → ℝ) :
    negVariationFun a m α x = negVariationFun a b α x := by
  simp only [negVariationFun, variationFun_subinterval_left hm hx α]

private lemma variationFun_sub_eq_toReal {a b x y : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    variationFun a b α y - variationFun a b α x = (eVariationOn α (Set.Icc x y)).toReal := by
  rw [variationFun, variationFun,
    variationOnFromTo.sub_right hα.locallyBoundedVariationOn ⟨le_rfl, hx.1.trans hx.2⟩ hy hx,
    variationOnFromTo.eq_of_le _ _ hxy,
    Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc hx.1 hy.2)]

/-- On `[m, b]` (`m ∈ [a, b]`), `variationFun m b α x = variationFun a b α x - variationFun a b α m`
when `α ∈ BV[a, b]`. -/
theorem variationFun_subinterval_right {a b m x : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hm : m ∈ Set.Icc a b) (hx : x ∈ Set.Icc m b) :
    variationFun m b α x = variationFun a b α x - variationFun a b α m := by
  rw [variationFun_eq_toReal_of_mem_Icc hx α,
    variationFun_sub_eq_toReal hα hm ⟨hm.1.trans hx.1, hx.2⟩ hx.1]

/-- On `[m, b]` (`m ∈ [a, b]`),
`posVariationFun m b α x = posVariationFun a b α x - posVariationFun a b α m`. -/
theorem posVariationFun_subinterval_right {a b m x : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hm : m ∈ Set.Icc a b) (hx : x ∈ Set.Icc m b) :
    posVariationFun m b α x = posVariationFun a b α x - posVariationFun a b α m := by
  simp only [posVariationFun, variationFun_subinterval_right hα hm hx]; ring

/-- On `[m, b]` (`m ∈ [a, b]`),
`negVariationFun m b α x = negVariationFun a b α x - negVariationFun a b α m`. -/
theorem negVariationFun_subinterval_right {a b m x : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hm : m ∈ Set.Icc a b) (hx : x ∈ Set.Icc m b) :
    negVariationFun m b α x = negVariationFun a b α x - negVariationFun a b α m := by
  simp only [negVariationFun, variationFun_subinterval_right hα hm hx]; ring

/-- Minimality of the canonical Jordan decomposition: if `α = α₁ - α₂` on `[a, b]` with `α₁, α₂`
monotone on `[a, b]`, there exists `β` monotone on `[a, b]` such that
`α₁ x - α₁ a = Pα(x) + β(x)` and `α₂ x - α₂ a = Nα(x) + β(x)` on `[a, b]`. -/
theorem exists_monotoneOn_jordan_excess {a b : ℝ} (hab : a ≤ b) {α α₁ α₂ : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b))
    (hα₁ : MonotoneOn α₁ (Set.Icc a b)) (hα₂ : MonotoneOn α₂ (Set.Icc a b))
    (hdecomp : ∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) :
    ∃ β : ℝ → ℝ, MonotoneOn β (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, α₁ x - α₁ a = posVariationFun a b α x + β x) ∧
      (∀ x ∈ Set.Icc a b, α₂ x - α₂ a = negVariationFun a b α x + β x) := by
  refine ⟨fun x ↦ (α₁ x - α₁ a) - posVariationFun a b α x, ?_, fun _ _ ↦ by ring, fun x hx ↦ ?_⟩
  · intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    have h1 : eVariationOn α₁ (Set.Icc x y) = ENNReal.ofReal (α₁ y - α₁ x) := by
      simpa using (hα₁.mono hsub).eVariationOn_eq (Set.left_mem_Icc.mpr hxy)
        (Set.right_mem_Icc.mpr hxy)
    have h2 : eVariationOn α₂ (Set.Icc x y) = ENNReal.ofReal (α₂ y - α₂ x) := by
      simpa using (hα₂.mono hsub).eVariationOn_eq (Set.left_mem_Icc.mpr hxy)
        (Set.right_mem_Icc.mpr hxy)
    have hnn : 0 ≤ (α₁ y - α₁ x) + (α₂ y - α₂ x) :=
      add_nonneg (sub_nonneg.mpr (hα₁ hx hy hxy)) (sub_nonneg.mpr (hα₂ hx hy hxy))
    have hvar_enn : eVariationOn α (Set.Icc x y) ≤
        ENNReal.ofReal ((α₁ y - α₁ x) + (α₂ y - α₂ x)) := by
      rw [eVariationOn.congr (fun z hz ↦ hdecomp z (hsub hz))]
      exact eVariationOn.sub_le.trans_eq (by
        rw [h1, h2, ENNReal.ofReal_add (sub_nonneg.mpr (hα₁ hx hy hxy))
          (sub_nonneg.mpr (hα₂ hx hy hxy))])
    have hvar : variationFun a b α y - variationFun a b α x ≤ (α₁ y - α₁ x) + (α₂ y - α₂ x) := by
      rw [variationFun_sub_eq_toReal hα hx hy hxy]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_enn).trans_eq
        (ENNReal.toReal_ofReal hnn)
    have hdx := hdecomp x hx; have hdy := hdecomp y hy
    simp only [posVariationFun]; linarith
  · have ha := hdecomp a (Set.left_mem_Icc.mpr hab)
    have hdx := hdecomp x hx; have hj := jordan_decomposition_eq a b α x
    linarith

/-! ### Bounded-variation norm and convergence -/

/-- The supremum seminorm `sup_{x ∈ [a, b]} |α(x)|` of `α` on `[a, b]`. -/
def bvSupNorm (a b : ℝ) (α : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |α x|) '' Set.Icc a b)

/-- The bounded-variation norm `‖α‖_{BV} = sup_{x ∈ [a, b]} |α(x)| + V(α, [a, b])` on `[a, b]`. -/
def bvNorm (a b : ℝ) (α : ℝ → ℝ) : ℝ :=
  bvSupNorm a b α + (eVariationOn α (Set.Icc a b)).toReal

/-- Convergence of a sequence `αseq` to `α` in the bounded-variation norm on `[a, b]`. -/
def TendstoBVNorm (a b : ℝ) (αseq : ℕ → ℝ → ℝ) (α : ℝ → ℝ) : Prop :=
  BoundedVariationOn α (Set.Icc a b) ∧
    Filter.Tendsto (fun k ↦ bvNorm a b (αseq k - α)) Filter.atTop (nhds 0)

theorem bvSupNorm_def (a b : ℝ) (α : ℝ → ℝ) :
    bvSupNorm a b α = sSup ((fun x ↦ |α x|) '' Set.Icc a b) := rfl

theorem bvNorm_def (a b : ℝ) (α : ℝ → ℝ) :
    bvNorm a b α = bvSupNorm a b α + (eVariationOn α (Set.Icc a b)).toReal := rfl

theorem tendstoBVNorm_def (a b : ℝ) (αseq : ℕ → ℝ → ℝ) (α : ℝ → ℝ) :
    TendstoBVNorm a b αseq α ↔ BoundedVariationOn α (Set.Icc a b) ∧
      Filter.Tendsto (fun k ↦ bvNorm a b (αseq k - α)) Filter.atTop (nhds 0) := Iff.rfl

private lemma bddAbove_abs_image_of_boundedVariationOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BddAbove ((fun x ↦ |α x|) '' Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine ⟨|α a| + (eVariationOn α (Set.Icc a b)).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hd : |α x - α a| ≤ (eVariationOn α (Set.Icc a b)).toReal := by
      simpa [Real.dist_eq] using hα.dist_le hx (Set.left_mem_Icc.mpr hab)
    have htri : |α x| ≤ |α a| + |α x - α a| := by simpa using abs_add_le (α a) (α x - α a)
    linarith
  · simp [Set.Icc_eq_empty hba.not_ge]

/-- Every function of bounded variation on `[a, b]` has a bounded image on `[a, b]`. -/
theorem isBounded_image_of_boundedVariationOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    Bornology.IsBounded (α '' Set.Icc a b) := by
  obtain ⟨C, hC⟩ := bddAbove_abs_image_of_boundedVariationOn hα
  refine Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨x, hx, rfl⟩

/-- Pointwise bound `|α x| ≤ bvSupNorm a b α` for `α ∈ BV[a, b]` and `x ∈ [a, b]`. -/
theorem abs_le_bvSupNorm {a b : ℝ} {α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |α x| ≤ bvSupNorm a b α :=
  le_csSup (bddAbove_abs_image_of_boundedVariationOn hα) ⟨x, hx, rfl⟩

/-- Upper bound criterion for `bvSupNorm a b α` when `a ≤ b`. -/
theorem bvSupNorm_le_of_forall_le {a b C : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, |α x| ≤ C) : bvSupNorm a b α ≤ C := by
  refine csSup_le ⟨|α a|, a, Set.left_mem_Icc.mpr hab, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Nonnegativity of `bvSupNorm a b α` when `a ≤ b`. -/
theorem bvSupNorm_nonneg {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) : 0 ≤ bvSupNorm a b α := by
  by_cases hbdd : BddAbove ((fun x ↦ |α x|) '' Set.Icc a b)
  · exact (abs_nonneg (α a)).trans (le_csSup hbdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  · simp [bvSupNorm, Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of `bvNorm a b α` when `a ≤ b`. -/
theorem bvNorm_nonneg {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) : 0 ≤ bvNorm a b α :=
  add_nonneg (bvSupNorm_nonneg hab α) ENNReal.toReal_nonneg

/-- The supremum seminorm is bounded by the bounded-variation norm. -/
theorem bvSupNorm_le_bvNorm (a b : ℝ) (α : ℝ → ℝ) : bvSupNorm a b α ≤ bvNorm a b α :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- For `a ≤ b`, `(eVariationOn α (Set.Icc a b)).toReal ≤ bvNorm a b α`. -/
theorem toReal_eVariationOn_le_bvNorm {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) :
    (eVariationOn α (Set.Icc a b)).toReal ≤ bvNorm a b α :=
  le_add_of_nonneg_left (bvSupNorm_nonneg hab α)

/-- Congruence of `bvSupNorm` for functions agreeing on `[a, b]`. -/
theorem bvSupNorm_congr {a b : ℝ} {α β : ℝ → ℝ} (h : Set.EqOn α β (Set.Icc a b)) :
    bvSupNorm a b α = bvSupNorm a b β :=
  congrArg sSup (Set.image_congr fun x hx ↦ by simp [h hx])

/-- Congruence of `bvNorm` for functions agreeing on `[a, b]`. -/
theorem bvNorm_congr {a b : ℝ} {α β : ℝ → ℝ} (h : Set.EqOn α β (Set.Icc a b)) :
    bvNorm a b α = bvNorm a b β := by
  rw [bvNorm, bvNorm, bvSupNorm_congr h, eVariationOn.congr h]

@[simp]
theorem bvSupNorm_neg (a b : ℝ) (α : ℝ → ℝ) : bvSupNorm a b (-α) = bvSupNorm a b α := by
  simp [bvSupNorm]

@[simp]
theorem bvNorm_neg (a b : ℝ) (α : ℝ → ℝ) : bvNorm a b (-α) = bvNorm a b α := by simp [bvNorm]

/-- Symmetry `bvNorm a b (α - β) = bvNorm a b (β - α)`. -/
theorem bvNorm_sub_comm (a b : ℝ) (α β : ℝ → ℝ) : bvNorm a b (α - β) = bvNorm a b (β - α) := by
  rw [← neg_sub β α, bvNorm_neg]

private lemma abs_toReal_eVariationOn_sub_le {s : Set ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α s) (hβ : BoundedVariationOn β s) :
    |(eVariationOn α s).toReal - (eVariationOn β s).toReal| ≤
      (eVariationOn (α - β) s).toReal := by
  have hαβ : BoundedVariationOn (α - β) s := hα.sub hβ
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 : eVariationOn α s ≤ eVariationOn (α - β) s + eVariationOn β s := by
      have heq : α = (α - β) + β := by ext x; simp
      simpa [← heq] using eVariationOn.add_le (f := α - β) (g := β) (s := s)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hαβ, hβ⟩) h1
    rw [ENNReal.toReal_add hαβ hβ] at h2; linarith
  · have h1 : eVariationOn β s ≤ eVariationOn α s + eVariationOn (α - β) s := by
      have heq : β = α - (α - β) := by ext x; simp
      simpa [← heq] using eVariationOn.sub_le (f := α) (g := α - β) (s := s)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hα, hαβ⟩) h1
    rw [ENNReal.toReal_add hα hαβ] at h2; linarith

private lemma eVariationOn_variationFun_sub_le_ennreal {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    eVariationOn (variationFun a b α - variationFun a b β) (Set.Icc a b) ≤
      eVariationOn (α - β) (Set.Icc a b) := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist ((variationFun a b α - variationFun a b β) (u (i + 1)))
        ((variationFun a b α - variationFun a b β) (u i))
      ≤ ∑ i ∈ Finset.range n, eVariationOn (α - β) (Set.Icc (u i) (u (i + 1))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hsub : Set.Icc (u i) (u (i + 1)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (hus i).1 (hus (i + 1)).2
        have hαi := variationFun_sub_eq_toReal hα (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
        have hβi := variationFun_sub_eq_toReal hβ (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
        have hdiff : (variationFun a b α - variationFun a b β) (u (i + 1)) -
            (variationFun a b α - variationFun a b β) (u i) =
            (eVariationOn α (Set.Icc (u i) (u (i + 1)))).toReal -
            (eVariationOn β (Set.Icc (u i) (u (i + 1)))).toReal := by
          simp only [Pi.sub_apply]; linarith
        rw [edist_dist, Real.dist_eq, hdiff, ← ENNReal.ofReal_toReal ((hα.sub hβ).mono hsub)]
        exact ENNReal.ofReal_le_ofReal
          (abs_toReal_eVariationOn_sub_le (hα.mono hsub) (hβ.mono hsub))
    _ = eVariationOn (α - β) (Set.Icc (u 0) (u n)) := eVariationOn.sum' (α - β) hu
    _ ≤ eVariationOn (α - β) (Set.Icc a b) :=
        eVariationOn.mono (α - β) (Set.Icc_subset_Icc (hus 0).1 (hus n).2)

/-- Contraction of total variation: on `[a, b]`, the total variation of `Vα - Vβ` is at most the
total variation of `α - β`. -/
theorem eVariationOn_variationFun_sub_le {a b : ℝ} {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) :
    (eVariationOn (variationFun a b α - variationFun a b β) (Set.Icc a b)).toReal ≤
      (eVariationOn (α - β) (Set.Icc a b)).toReal :=
  ENNReal.toReal_mono (hα.sub hβ) (eVariationOn_variationFun_sub_le_ennreal hα hβ)

private lemma bvNorm_half_var_combo_le {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ} (s : ℝ)
    (hs : |s| = 1) (hα : BoundedVariationOn α (Set.Icc a b))
    (hβ : BoundedVariationOn β (Set.Icc a b)) :
    bvNorm a b (fun x ↦ ((variationFun a b α x - variationFun a b β x) +
      s * ((α - β) x - (α - β) a)) / 2) ≤ 2 * bvNorm a b (α - β) := by
  let d := α - β
  let g := variationFun a b α - variationFun a b β
  have hd : BoundedVariationOn d (Set.Icc a b) := hα.sub hβ
  have hg : BoundedVariationOn g (Set.Icc a b) :=
    ne_top_of_le_ne_top hd (eVariationOn_variationFun_sub_le_ennreal hα hβ)
  have hsup : bvSupNorm a b (fun x ↦ (g x + s * (d x - d a)) / 2) ≤ bvNorm a b d := by
    refine bvSupNorm_le_of_forall_le hab fun x hx ↦ ?_
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hgx : |g x| ≤ (eVariationOn d (Set.Icc a b)).toReal := by
      simp only [g, Pi.sub_apply, variationFun_eq_toReal_of_mem_Icc hx α,
        variationFun_eq_toReal_of_mem_Icc hx β]
      exact (abs_toReal_eVariationOn_sub_le (hα.mono hsub) (hβ.mono hsub)).trans
        (ENNReal.toReal_mono hd (eVariationOn.mono d hsub))
    have hdx := abs_le_bvSupNorm hd hx
    have hda := abs_le_bvSupNorm hd (Set.left_mem_Icc.mpr hab)
    have hsd : |s * (d x - d a)| ≤ 2 * bvSupNorm a b d := by
      rw [abs_mul, hs, one_mul]; exact (abs_sub (d x) (d a)).trans (by linarith)
    have htri := abs_add_le (g x) (s * (d x - d a))
    have hvar_nn : 0 ≤ (eVariationOn d (Set.Icc a b)).toReal := ENNReal.toReal_nonneg
    rw [abs_div, Nat.abs_ofNat]; simp only [bvNorm]; linarith
  have hsd_var : eVariationOn (fun x ↦ s * d x) (Set.Icc a b) ≤ eVariationOn d (Set.Icc a b) := by
    have hlip : LipschitzWith 1 (fun y : ℝ ↦ s * y) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq, ← mul_sub, abs_mul, hs]
    simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
      hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ d (Set.Icc a b))
  have hdiv : ∀ f : ℝ → ℝ, eVariationOn (fun x ↦ f x / 2) (Set.Icc a b) ≤
      (2⁻¹ : ℝ≥0) * eVariationOn f (Set.Icc a b) := fun f ↦ by
    have hlip : LipschitzWith (2⁻¹ : ℝ≥0) (fun y : ℝ ↦ y / 2) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_ofNat, NNReal.coe_inv,
          NNReal.coe_ofNat, div_eq_inv_mul]
    exact hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ f _)
  have hvar_enn : eVariationOn (fun x ↦ (g x + s * (d x - d a)) / 2) (Set.Icc a b) ≤
      (2⁻¹ : ℝ≥0) * (eVariationOn g (Set.Icc a b) + eVariationOn d (Set.Icc a b)) := by
    refine (hdiv _).trans ?_; gcongr
    have hsubc : eVariationOn (fun x ↦ (g + fun y ↦ s * d y) x - s * d a) (Set.Icc a b) =
        eVariationOn (g + fun y ↦ s * d y) (Set.Icc a b) :=
      eVariationOn.comp_eq_of_edist_eq (f := g + fun y ↦ s * d y) (g := fun y ↦ y - s * d a)
        (fun x _ y _ ↦ by simp [edist_dist])
    have heq : (fun x ↦ g x + s * (d x - d a)) = fun x ↦ (g + fun y ↦ s * d y) x - s * d a := by
      ext x; simp [mul_sub, add_sub_assoc]
    rw [heq, hsubc]
    exact eVariationOn.add_le.trans (add_le_add le_rfl hsd_var)
  have hvar : (eVariationOn (fun x ↦ (g x + s * (d x - d a)) / 2) (Set.Icc a b)).toReal ≤
      bvNorm a b d := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hg, hd⟩)) hvar_enn
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat,
      ENNReal.toReal_add hg hd] at h1
    have h2 := eVariationOn_variationFun_sub_le hα hβ
    have h3 := toReal_eVariationOn_le_bvNorm hab d
    linarith
  simp only [g, d, Pi.sub_apply] at hsup hvar ⊢; rw [bvNorm]; linarith

/-- Convergence in `bvNorm` on `[a, b]` (`a ≤ b`) is preserved by `posVariationFun`. -/
theorem TendstoBVNorm.posVariationFun {a b : ℝ} (hab : a ≤ b) {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hseq : ∀ k, BoundedVariationOn (αseq k) (Set.Icc a b)) (h : TendstoBVNorm a b αseq α) :
    TendstoBVNorm a b (fun k ↦ Papers.arxiv_2405_18341.posVariationFun a b (αseq k))
      (Papers.arxiv_2405_18341.posVariationFun a b α) := by
  refine ⟨boundedVariationOn_posVariationFun h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.2.const_mul 2) (fun k ↦ bvNorm_nonneg hab _) fun k ↦ ?_⟩
  have heq : Papers.arxiv_2405_18341.posVariationFun a b (αseq k) -
      Papers.arxiv_2405_18341.posVariationFun a b α =
      fun x ↦ ((variationFun a b (αseq k) x - variationFun a b α x) +
        1 * ((αseq k - α) x - (αseq k - α) a)) / 2 := by
    ext x
    simp only [Pi.sub_apply, Papers.arxiv_2405_18341.posVariationFun]
    ring
  rw [heq]; exact bvNorm_half_var_combo_le hab 1 (by simp) (hseq k) h.1

/-- Convergence in `bvNorm` on `[a, b]` (`a ≤ b`) is preserved by `negVariationFun`. -/
theorem TendstoBVNorm.negVariationFun {a b : ℝ} (hab : a ≤ b) {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hseq : ∀ k, BoundedVariationOn (αseq k) (Set.Icc a b)) (h : TendstoBVNorm a b αseq α) :
    TendstoBVNorm a b (fun k ↦ Papers.arxiv_2405_18341.negVariationFun a b (αseq k))
      (Papers.arxiv_2405_18341.negVariationFun a b α) := by
  refine ⟨boundedVariationOn_negVariationFun h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.2.const_mul 2) (fun k ↦ bvNorm_nonneg hab _) fun k ↦ ?_⟩
  have heq : Papers.arxiv_2405_18341.negVariationFun a b (αseq k) -
      Papers.arxiv_2405_18341.negVariationFun a b α =
      fun x ↦ ((variationFun a b (αseq k) x - variationFun a b α x) +
        (-1) * ((αseq k - α) x - (αseq k - α) a)) / 2 := by
    ext x
    simp only [Pi.sub_apply, Papers.arxiv_2405_18341.negVariationFun]
    ring
  rw [heq]; exact bvNorm_half_var_combo_le hab (-1) (by simp) (hseq k) h.1


end Papers.arxiv_2405_18341
