module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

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

public import Papers.arxiv_2405_18341.BoundedVariation
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Endpoint-Normalized One-Sided Limits and Alpha-Lengths

This module constructs constant endpoint extensions `iccExtendFun`, endpoint-normalized one-sided
limits `leftLimIcc` and `rightLimIcc`, shifted Heaviside one-sided limits, and classical and Ross
`α`-lengths on intervals and singletons in `[a, b]` for David Cruz-Uribe, OFS and Jacob Glidewell,
*The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.iccExtendFun`, `Papers.arxiv_2405_18341.leftLimIcc`,
  `Papers.arxiv_2405_18341.rightLimIcc`: constant endpoint extension and one-sided limits
  satisfying `α(a-) = α(a)` and `α(b+) = α(b)`.
* `Papers.arxiv_2405_18341.classicalAlphaLength`, `Papers.arxiv_2405_18341.alphaLengthIoo`,
  `Papers.arxiv_2405_18341.alphaLengthIcc`, `Papers.arxiv_2405_18341.alphaLengthSingleton`,
  `Papers.arxiv_2405_18341.alphaLengthIoc`, `Papers.arxiv_2405_18341.alphaLengthIco`:
  classical and Ross `α`-lengths of subintervals and singletons in `[a, b]`.

## Source correspondence

* Section 2, Definition 2.5: `classicalAlphaLength`.
* Section 3, Definition 3.1 and Remark 3.2: `iccExtendFun`,
  `leftLimIcc`, `rightLimIcc`, `alphaLengthIoo`, `alphaLengthIcc`, `alphaLengthSingleton`,
  `alphaLengthIoc`, `alphaLengthIco`.
* Section 3, Example 3.3: one-sided limits of shifted Heaviside functions.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

private lemma boundedVariationOn_const_mul {s : Set ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hf : BoundedVariationOn f s) : BoundedVariationOn (fun x ↦ c * f x) s :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |c|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hf

/-! ### Endpoint-normalized extension and one-sided limits -/

/-- Constant extension of `α` outside `[a, b]`, equal to `α a` left of `a` and `α b` right of `b`.
-/
def iccExtendFun (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then α a else if b < x then α b else α x

theorem iccExtendFun_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    iccExtendFun a b α x = if x < a then α a else if b < x then α b else α x := rfl

@[simp, grind =]
theorem iccExtendFun_of_lt_left {a b : ℝ} (α : ℝ → ℝ) {x : ℝ} (hx : x < a) :
    iccExtendFun a b α x = α a := by simp [iccExtendFun, hx]

@[simp, grind =]
theorem iccExtendFun_of_gt_right {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) {x : ℝ} (hx : b < x) :
    iccExtendFun a b α x = α b := by
  simp [iccExtendFun, not_lt.mpr (hab.trans hx.le), hx]

@[simp, grind =]
theorem iccExtendFun_of_mem_Icc {a b : ℝ} (α : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iccExtendFun a b α x = α x := by simp [iccExtendFun, not_lt.mpr hx.1, not_lt.mpr hx.2]

/-- For `a ≤ b`, `iccExtendFun a b α` agrees with `Set.IccExtend hab (α ∘ Subtype.val)`. -/
theorem iccExtendFun_eq_IccExtend {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) :
    iccExtendFun a b α = Set.IccExtend hab (α ∘ Subtype.val) := by
  ext x
  rcases lt_or_ge x a with hxa | hax
  · rw [iccExtendFun_of_lt_left α hxa, Set.IccExtend_of_le_left hab _ hxa.le]; rfl
  · rcases le_or_gt x b with hxb | hbx
    · rw [iccExtendFun_of_mem_Icc α ⟨hax, hxb⟩, Set.IccExtend_of_mem hab _ ⟨hax, hxb⟩]; rfl
    · rw [iccExtendFun_of_gt_right hab α hbx, Set.IccExtend_of_right_le hab _ hbx.le]; rfl

/-- Congruence of `iccExtendFun` on `[a, b]` when `a ≤ b`. -/
theorem iccExtendFun_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) : iccExtendFun a b α = iccExtendFun a b β := by
  rw [iccExtendFun_eq_IccExtend hab α, iccExtendFun_eq_IccExtend hab β]
  ext x; exact h (Set.projIcc a b hab x).2

/-- If `α ∈ BV[a, b]` (`a ≤ b`), then `iccExtendFun a b α` has bounded variation on `ℝ`. -/
theorem boundedVariationOn_iccExtendFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (iccExtendFun a b α) Set.univ := by
  rw [iccExtendFun_eq_IccExtend hab α]; exact hα.IccExtend hab

/-- If `α` is monotone on `[a, b]` (`a ≤ b`), then `iccExtendFun a b α` is monotone on `ℝ`. -/
theorem monotone_iccExtendFun {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : Monotone (iccExtendFun a b α) := by
  rw [iccExtendFun_eq_IccExtend hab α]; exact Monotone.IccExtend hab (fun x y hxy ↦ hα x.2 y.2 hxy)

/-- Endpoint-normalized left-hand limit `α(x-)` on `[a, b]`, satisfying `α(a-) = α(a)`. -/
def leftLimIcc (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.leftLim (iccExtendFun a b α) x

/-- Endpoint-normalized right-hand limit `α(x+)` on `[a, b]`, satisfying `α(b+) = α(b)`. -/
def rightLimIcc (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.rightLim (iccExtendFun a b α) x

theorem leftLimIcc_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    leftLimIcc a b α x = Function.leftLim (iccExtendFun a b α) x := rfl

theorem rightLimIcc_def (a b : ℝ) (α : ℝ → ℝ) (x : ℝ) :
    rightLimIcc a b α x = Function.rightLim (iccExtendFun a b α) x := rfl

@[simp, grind =]
theorem leftLimIcc_left {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) : leftLimIcc a b α a = α a := by
  rw [leftLimIcc, iccExtendFun_eq_IccExtend hab α]
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < a)
  exact (Set.IccExtend_of_le_left hab (α ∘ Subtype.val) hy.le).symm

@[simp, grind =]
theorem rightLimIcc_right {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) : rightLimIcc a b α b = α b := by
  rw [rightLimIcc, iccExtendFun_eq_IccExtend hab α]
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
  exact (Set.IccExtend_of_right_le hab (α ∘ Subtype.val) hy.le).symm

@[simp]
theorem leftLimIcc_const (a b c x : ℝ) : leftLimIcc a b (fun _ ↦ c) x = c := by
  have hc : iccExtendFun a b (fun _ ↦ c) = fun _ ↦ c := by ext y; simp [iccExtendFun]
  rw [leftLimIcc, hc]; exact continuousWithinAt_const.leftLim_eq

@[simp]
theorem rightLimIcc_const (a b c x : ℝ) : rightLimIcc a b (fun _ ↦ c) x = c := by
  have hc : iccExtendFun a b (fun _ ↦ c) = fun _ ↦ c := by ext y; simp [iccExtendFun]
  rw [rightLimIcc, hc]; exact continuousWithinAt_const.rightLim_eq

/-- Congruence of `leftLimIcc` for functions agreeing on `[a, b]` (`a ≤ b`). -/
theorem leftLimIcc_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) (x : ℝ) : leftLimIcc a b α x = leftLimIcc a b β x := by
  rw [leftLimIcc, leftLimIcc, iccExtendFun_congr hab h]

/-- Congruence of `rightLimIcc` for functions agreeing on `[a, b]` (`a ≤ b`). -/
theorem rightLimIcc_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) (x : ℝ) : rightLimIcc a b α x = rightLimIcc a b β x := by
  rw [rightLimIcc, rightLimIcc, iccExtendFun_congr hab h]

private lemma iccExtendFun_eventuallyEq_nhdsLT {a b : ℝ} (α : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioc a b) : iccExtendFun a b α =ᶠ[nhdsWithin x (Set.Iio x)] α := by
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact iccExtendFun_of_mem_Icc α ⟨hy.1.le, hy.2.le.trans hx.2⟩

private lemma iccExtendFun_eventuallyEq_nhdsGT {a b : ℝ} (α : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico a b) : iccExtendFun a b α =ᶠ[nhdsWithin x (Set.Ioi x)] α := by
  filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
  exact iccExtendFun_of_mem_Icc α ⟨hx.1.trans hy.1.le, hy.2.le⟩

/-- For `α ∈ BV[a, b]` (`a ≤ b`), `iccExtendFun a b α` tends to `leftLimIcc a b α x` on `< x`. -/
theorem tendsto_iccExtendFun_leftLimIcc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (x : ℝ) :
    Filter.Tendsto (iccExtendFun a b α) (nhdsWithin x (Set.Iio x)) (nhds (leftLimIcc a b α x)) :=
  (boundedVariationOn_iccExtendFun hab hα).tendsto_leftLim x

/-- For `α ∈ BV[a, b]` (`a ≤ b`), `iccExtendFun a b α` tends to `rightLimIcc a b α x` on `> x`. -/
theorem tendsto_iccExtendFun_rightLimIcc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (x : ℝ) :
    Filter.Tendsto (iccExtendFun a b α) (nhdsWithin x (Set.Ioi x)) (nhds (rightLimIcc a b α x)) :=
  (boundedVariationOn_iccExtendFun hab hα).tendsto_rightLim x

/-- For `α ∈ BV[a, b]` and `x ∈ (a, b]`, `α` tends to `leftLimIcc a b α x` along `< x`. -/
theorem tendsto_nhdsLT_leftLimIcc_of_mem_Ioc {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    Filter.Tendsto α (nhdsWithin x (Set.Iio x)) (nhds (leftLimIcc a b α x)) :=
  (tendsto_iccExtendFun_leftLimIcc (hx.1.le.trans hx.2) hα x).congr'
    (iccExtendFun_eventuallyEq_nhdsLT α hx)

/-- For `α ∈ BV[a, b]` and `x ∈ (a, b]`, `α` tends to `leftLimIcc a b α x` along `[a, x)`. -/
theorem tendsto_leftLimIcc_of_mem_Ioc {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    Filter.Tendsto α (nhdsWithin x (Set.Ico a x)) (nhds (leftLimIcc a b α x)) :=
  (tendsto_nhdsLT_leftLimIcc_of_mem_Ioc hα hx).mono_left (nhdsWithin_mono x Set.Ico_subset_Iio_self)

/-- For `α ∈ BV[a, b]` and `x ∈ [a, b)`, `α` tends to `rightLimIcc a b α x` along `> x`. -/
theorem tendsto_nhdsGT_rightLimIcc_of_mem_Ico {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    Filter.Tendsto α (nhdsWithin x (Set.Ioi x)) (nhds (rightLimIcc a b α x)) :=
  (tendsto_iccExtendFun_rightLimIcc (hx.1.trans hx.2.le) hα x).congr'
    (iccExtendFun_eventuallyEq_nhdsGT α hx)

/-- For `α ∈ BV[a, b]` and `x ∈ [a, b)`, `α` tends to `rightLimIcc a b α x` along `(x, b]`. -/
theorem tendsto_rightLimIcc_of_mem_Ico {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ico a b) :
    Filter.Tendsto α (nhdsWithin x (Set.Ioc x b)) (nhds (rightLimIcc a b α x)) :=
  (tendsto_nhdsGT_rightLimIcc_of_mem_Ico hα hx).mono_left
    (nhdsWithin_mono x Set.Ioc_subset_Ioi_self)

/-- Evaluation of `leftLimIcc a b α x` at `x ∈ (a, b]` from a left-hand limit on `[a, x)`. -/
theorem leftLimIcc_eq_of_tendsto_Ico {a b l : ℝ} {α : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioc a b) (h : Filter.Tendsto α (nhdsWithin x (Set.Ico a x)) (nhds l)) :
    leftLimIcc a b α x = l := by
  have hnhds : nhdsWithin x (Set.Ico a x) = nhdsWithin x (Set.Iio x) := by
    rw [← Set.Ici_inter_Iio, nhdsWithin_inter_of_mem]
    exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hx.1)
  rw [hnhds] at h
  exact leftLim_eq_of_tendsto (h.congr' (iccExtendFun_eventuallyEq_nhdsLT α hx).symm)

/-- Evaluation of `rightLimIcc a b α x` at `x ∈ [a, b)` from a right-hand limit on `(x, b]`. -/
theorem rightLimIcc_eq_of_tendsto_Ioc {a b l : ℝ} {α : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ico a b) (h : Filter.Tendsto α (nhdsWithin x (Set.Ioc x b)) (nhds l)) :
    rightLimIcc a b α x = l := by
  have hnhds : nhdsWithin x (Set.Ioc x b) = nhdsWithin x (Set.Ioi x) := by
    rw [← Set.Ioi_inter_Iic, inter_comm, nhdsWithin_inter_of_mem]
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx.2)
  rw [hnhds] at h
  exact rightLim_eq_of_tendsto (h.congr' (iccExtendFun_eventuallyEq_nhdsGT α hx).symm)

/-- Additivity of `leftLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem leftLimIcc_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (x : ℝ) :
    leftLimIcc a b (α + β) x = leftLimIcc a b α x + leftLimIcc a b β x := by
  have hext : iccExtendFun a b (α + β) = iccExtendFun a b α + iccExtendFun a b β := by
    ext y; simp only [iccExtendFun, Pi.add_apply]; split_ifs <;> rfl
  rw [leftLimIcc, hext]
  exact leftLim_eq_of_tendsto
    ((tendsto_iccExtendFun_leftLimIcc hab hα x).add (tendsto_iccExtendFun_leftLimIcc hab hβ x))

/-- Additivity of `rightLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem rightLimIcc_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (x : ℝ) :
    rightLimIcc a b (α + β) x = rightLimIcc a b α x + rightLimIcc a b β x := by
  have hext : iccExtendFun a b (α + β) = iccExtendFun a b α + iccExtendFun a b β := by
    ext y; simp only [iccExtendFun, Pi.add_apply]; split_ifs <;> rfl
  rw [rightLimIcc, hext]
  exact rightLim_eq_of_tendsto
    ((tendsto_iccExtendFun_rightLimIcc hab hα x).add (tendsto_iccExtendFun_rightLimIcc hab hβ x))

/-- Scalar linearity of `leftLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem leftLimIcc_const_mul {a b : ℝ} (hab : a ≤ b) (c : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (x : ℝ) :
    leftLimIcc a b (fun y ↦ c * α y) x = c * leftLimIcc a b α x := by
  have hext : iccExtendFun a b (fun y ↦ c * α y) = fun y ↦ c * iccExtendFun a b α y := by
    ext y; simp only [iccExtendFun]; split_ifs <;> rfl
  rw [leftLimIcc, hext]
  exact leftLim_eq_of_tendsto ((tendsto_iccExtendFun_leftLimIcc hab hα x).const_mul c)

/-- Scalar linearity of `rightLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem rightLimIcc_const_mul {a b : ℝ} (hab : a ≤ b) (c : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (x : ℝ) :
    rightLimIcc a b (fun y ↦ c * α y) x = c * rightLimIcc a b α x := by
  have hext : iccExtendFun a b (fun y ↦ c * α y) = fun y ↦ c * iccExtendFun a b α y := by
    ext y; simp only [iccExtendFun]; split_ifs <;> rfl
  rw [rightLimIcc, hext]
  exact rightLim_eq_of_tendsto ((tendsto_iccExtendFun_rightLimIcc hab hα x).const_mul c)

/-- Subtraction linearity of `leftLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem leftLimIcc_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (x : ℝ) :
    leftLimIcc a b (α - β) x = leftLimIcc a b α x - leftLimIcc a b β x := by
  have heq : α - β = α + fun y ↦ (-1 : ℝ) * β y := by ext y; simp [sub_eq_add_neg]
  rw [heq, leftLimIcc_add hab hα (boundedVariationOn_const_mul (-1) hβ) x,
    leftLimIcc_const_mul hab (-1) hβ x]; ring

/-- Subtraction linearity of `rightLimIcc` on `BV[a, b]` (`a ≤ b`). -/
theorem rightLimIcc_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (x : ℝ) :
    rightLimIcc a b (α - β) x = rightLimIcc a b α x - rightLimIcc a b β x := by
  have heq : α - β = α + fun y ↦ (-1 : ℝ) * β y := by ext y; simp [sub_eq_add_neg]
  rw [heq, rightLimIcc_add hab hα (boundedVariationOn_const_mul (-1) hβ) x,
    rightLimIcc_const_mul hab (-1) hβ x]; ring

/-- For `α` monotone on `[a, b]` and `x ∈ [a, b]`, `leftLimIcc a b α x ≤ α x`. -/
theorem leftLimIcc_le_self {a b : ℝ} {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : leftLimIcc a b α x ≤ α x := by
  simpa [leftLimIcc, iccExtendFun_of_mem_Icc α hx] using
    (monotone_iccExtendFun (hx.1.trans hx.2) hα).leftLim_le (le_refl x)

/-- For `α` monotone on `[a, b]` and `x ∈ [a, b]`, `α x ≤ rightLimIcc a b α x`. -/
theorem self_le_rightLimIcc {a b : ℝ} {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : α x ≤ rightLimIcc a b α x := by
  simpa [rightLimIcc, iccExtendFun_of_mem_Icc α hx] using
    (monotone_iccExtendFun (hx.1.trans hx.2) hα).le_rightLim (le_refl x)

/-- For `α` monotone on `[a, b]` (`a ≤ b`), `leftLimIcc a b α x ≤ rightLimIcc a b α x`. -/
theorem leftLimIcc_le_rightLimIcc {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (x : ℝ) : leftLimIcc a b α x ≤ rightLimIcc a b α x :=
  (monotone_iccExtendFun hab hα).leftLim_le_rightLim le_rfl

/-- For `α` monotone on `[a, b]` and `x, y ∈ [a, b]` with `x < y`,
`rightLimIcc a b α x ≤ leftLimIcc a b α y`. -/
theorem rightLimIcc_le_leftLimIcc_of_lt {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y) :
    rightLimIcc a b α x ≤ leftLimIcc a b α y :=
  (monotone_iccExtendFun (hx.1.trans (hxy.le.trans hy.2)) hα).rightLim_le_leftLim hxy

/-- A function `α ∈ BV[a, b]` is continuous within `[a, b]` at `x ∈ [a, b]` iff both
endpoint-normalized one-sided limits at `x` equal `α x`. -/
theorem continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousWithinAt α (Set.Icc a b) x ↔
      leftLimIcc a b α x = α x ∧ rightLimIcc a b α x = α x := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hbv : BoundedVariationOn (iccExtendFun a b α) Set.univ :=
    boundedVariationOn_iccExtendFun hab hα
  have hcont_iff : ContinuousWithinAt α (Set.Icc a b) x ↔ ContinuousAt (iccExtendFun a b α) x := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ hc.continuousWithinAt.congr
      (fun y hy ↦ (iccExtendFun_of_mem_Icc α hy).symm) (iccExtendFun_of_mem_Icc α hx).symm⟩
    rw [← continuousWithinAt_univ, iccExtendFun_eq_IccExtend hab α]
    exact hc.comp_of_eq (continuous_subtype_val.comp continuous_projIcc).continuousWithinAt
      (fun y _ ↦ (Set.projIcc a b hab y).2) (by simp [Set.projIcc_of_mem hab hx])
  rw [hcont_iff, ← iccExtendFun_of_mem_Icc α hx, leftLimIcc, rightLimIcc]
  refine ⟨fun hc ↦ ⟨hc.continuousWithinAt.leftLim_eq, hc.continuousWithinAt.rightLim_eq⟩, ?_⟩
  rintro ⟨hl, hr⟩
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨by simpa [ContinuousWithinAt, hl] using hbv.tendsto_leftLim x,
     by simpa [ContinuousWithinAt, hr] using hbv.tendsto_rightLim x⟩

private lemma leftLim_congr_nhdsLT {f g : ℝ → ℝ} {x : ℝ}
    (hfg : f =ᶠ[nhdsWithin x (Set.Iio x)] g) (hx : f x = g x) :
    Function.leftLim f x = Function.leftLim g x := by
  by_cases h : ∃ y, Filter.Tendsto f (nhdsWithin x (Set.Iio x)) (nhds y)
  · obtain ⟨y, hy⟩ := h
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto (hy.congr' hfg)]
  · have hg : ¬ ∃ y, Filter.Tendsto g (nhdsWithin x (Set.Iio x)) (nhds y) :=
      fun ⟨y, hy⟩ ↦ h ⟨y, hy.congr' hfg.symm⟩
    rw [leftLim_eq_of_not_tendsto f h, leftLim_eq_of_not_tendsto g hg, hx]

private lemma rightLim_congr_nhdsGT {f g : ℝ → ℝ} {x : ℝ}
    (hfg : f =ᶠ[nhdsWithin x (Set.Ioi x)] g) (hx : f x = g x) :
    Function.rightLim f x = Function.rightLim g x := by
  by_cases h : ∃ y, Filter.Tendsto f (nhdsWithin x (Set.Ioi x)) (nhds y)
  · obtain ⟨y, hy⟩ := h
    rw [rightLim_eq_of_tendsto hy, rightLim_eq_of_tendsto (hy.congr' hfg)]
  · have hg : ¬ ∃ y, Filter.Tendsto g (nhdsWithin x (Set.Ioi x)) (nhds y) :=
      fun ⟨y, hy⟩ ↦ h ⟨y, hy.congr' hfg.symm⟩
    rw [rightLim_eq_of_not_tendsto f h, rightLim_eq_of_not_tendsto g hg, hx]

/-- Restriction of `leftLimIcc` to `[a, m]` at `x ∈ [a, m]` (`m ∈ [a, b]`). -/
theorem leftLimIcc_subinterval_left {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a m) (α : ℝ → ℝ) : leftLimIcc a m α x = leftLimIcc a b α x := by
  refine leftLim_congr_nhdsLT ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    simp [iccExtendFun, not_lt.mpr (hy.le.trans hx.2), not_lt.mpr ((hy.le.trans hx.2).trans hm.2)]
  · rw [iccExtendFun_of_mem_Icc α hx, iccExtendFun_of_mem_Icc α ⟨hx.1, hx.2.trans hm.2⟩]

/-- Restriction of `rightLimIcc` to `[a, m]` at `x ∈ [a, m)` (`m ∈ [a, b]`). -/
theorem rightLimIcc_subinterval_left_of_lt {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Ico a m) (α : ℝ → ℝ) : rightLimIcc a m α x = rightLimIcc a b α x := by
  refine rightLim_congr_nhdsGT ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [iccExtendFun_of_mem_Icc α ⟨hx.1.trans hy.1.le, hy.2.le⟩,
      iccExtendFun_of_mem_Icc α ⟨hx.1.trans hy.1.le, hy.2.le.trans hm.2⟩]
  · rw [iccExtendFun_of_mem_Icc α ⟨hx.1, hx.2.le⟩,
      iccExtendFun_of_mem_Icc α ⟨hx.1, hx.2.le.trans hm.2⟩]

/-- Restriction of `rightLimIcc` to `[m, b]` at `x ∈ [m, b]` (`m ∈ [a, b]`). -/
theorem rightLimIcc_subinterval_right {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc m b) (α : ℝ → ℝ) : rightLimIcc m b α x = rightLimIcc a b α x := by
  refine rightLim_congr_nhdsGT ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp [iccExtendFun, not_lt.mpr (hx.1.trans hy.le), not_lt.mpr ((hm.1.trans hx.1).trans hy.le)]
  · rw [iccExtendFun_of_mem_Icc α hx, iccExtendFun_of_mem_Icc α ⟨hm.1.trans hx.1, hx.2⟩]

/-- Restriction of `leftLimIcc` to `[m, b]` at `x ∈ (m, b]` (`m ∈ [a, b]`). -/
theorem leftLimIcc_subinterval_right_of_gt {a b m x : ℝ} (hm : m ∈ Set.Icc a b)
    (hx : x ∈ Set.Ioc m b) (α : ℝ → ℝ) : leftLimIcc m b α x = leftLimIcc a b α x := by
  refine leftLim_congr_nhdsLT ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    rw [iccExtendFun_of_mem_Icc α ⟨hy.1.le, hy.2.le.trans hx.2⟩,
      iccExtendFun_of_mem_Icc α ⟨hm.1.trans hy.1.le, hy.2.le.trans hx.2⟩]
  · rw [iccExtendFun_of_mem_Icc α ⟨hx.1.le, hx.2⟩,
      iccExtendFun_of_mem_Icc α ⟨hm.1.trans hx.1.le, hx.2⟩]

/-- Left continuity of `α ∈ BV[a, b]` within `[a, x]` at `x ∈ [a, b]` holds iff
`leftLimIcc a b α x = α x`. -/
theorem continuousWithinAt_Icc_left_iff_leftLimIcc {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousWithinAt α (Set.Icc a x) x ↔ leftLimIcc a b α x = α x := by
  rw [continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc
    (hα.mono (Set.Icc_subset_Icc_right hx.2)) ⟨hx.1, le_rfl⟩,
    leftLimIcc_subinterval_left hx ⟨hx.1, le_rfl⟩ α, rightLimIcc_right hx.1 α, and_iff_left rfl]

/-- Right continuity of `α ∈ BV[a, b]` within `[x, b]` at `x ∈ [a, b]` holds iff
`rightLimIcc a b α x = α x`. -/
theorem continuousWithinAt_Icc_right_iff_rightLimIcc {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousWithinAt α (Set.Icc x b) x ↔ rightLimIcc a b α x = α x := by
  rw [continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc
    (hα.mono (Set.Icc_subset_Icc_left hx.1)) ⟨le_rfl, hx.2⟩,
    rightLimIcc_subinterval_right hx ⟨le_rfl, hx.2⟩ α, leftLimIcc_left hx.2 α, and_iff_right rfl]

/-! ### One-sided limits of shifted Heaviside functions -/

/-- Away from `x₀`, `y ↦ heavisideFun c (y - x₀)` is continuous at `x`. -/
theorem continuousAt_heavisideFun_sub_of_ne {c x₀ x : ℝ} (hne : x ≠ x₀) :
    ContinuousAt (fun y ↦ heavisideFun c (y - x₀)) x := by
  rcases hne.lt_or_gt with hlt | hgt
  · refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y (hy : y < x₀)
    exact (heavisideFun_of_neg (sub_neg.mpr hy)).symm
  · refine continuousAt_const (y := (1 : ℝ)).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : x₀ < y)
    exact (heavisideFun_of_pos (sub_pos.mpr hy)).symm

/-- Away from `x₀`, `leftLimIcc` of `y ↦ heavisideFun c (y - x₀)` at `x ∈ [a, b]` equals its value.
-/
theorem leftLimIcc_heavisideFun_sub_of_ne {a b c x₀ x : ℝ} (hx : x ∈ Set.Icc a b) (hne : x ≠ x₀) :
    leftLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x = heavisideFun c (x - x₀) :=
  ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc
    (boundedVariationOn_heavisideFun_sub c x₀ a b) hx).mp
    (continuousAt_heavisideFun_sub_of_ne hne).continuousWithinAt).1

/-- Away from `x₀`, `rightLimIcc` of `y ↦ heavisideFun c (y - x₀)` at `x ∈ [a, b]` equals its value.
-/
theorem rightLimIcc_heavisideFun_sub_of_ne {a b c x₀ x : ℝ} (hx : x ∈ Set.Icc a b) (hne : x ≠ x₀) :
    rightLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x = heavisideFun c (x - x₀) :=
  ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc
    (boundedVariationOn_heavisideFun_sub c x₀ a b) hx).mp
    (continuousAt_heavisideFun_sub_of_ne hne).continuousWithinAt).2

/-- At `x₀ ∈ (a, b]`, `leftLimIcc` of `y ↦ heavisideFun c (y - x₀)` is `0`. -/
theorem leftLimIcc_heavisideFun_sub_self_of_mem_Ioc {a b c x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioc a b) :
    leftLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x₀ = 0 := by
  refine leftLimIcc_eq_of_tendsto_Ico hx₀ (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (heavisideFun_of_neg (sub_neg.mpr hy.2)).symm

/-- At `x₀ ∈ [a, b)`, `rightLimIcc` of `y ↦ heavisideFun c (y - x₀)` is `1`. -/
theorem rightLimIcc_heavisideFun_sub_self_of_mem_Ico {a b c x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico a b) :
    rightLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x₀ = 1 := by
  refine rightLimIcc_eq_of_tendsto_Ioc hx₀ (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (heavisideFun_of_pos (sub_pos.mpr hy.1)).symm

/-- At an interior jump `x₀ ∈ (a, b)`, `leftLimIcc` of `y ↦ heavisideFun c (y - x₀)` is `0`. -/
theorem leftLimIcc_heavisideFun_sub_self_of_mem_Ioo {a b c x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    leftLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x₀ = 0 :=
  leftLimIcc_heavisideFun_sub_self_of_mem_Ioc ⟨hx₀.1, hx₀.2.le⟩

/-- At an interior jump `x₀ ∈ (a, b)`, `rightLimIcc` of `y ↦ heavisideFun c (y - x₀)` is `1`. -/
theorem rightLimIcc_heavisideFun_sub_self_of_mem_Ioo {a b c x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) :
    rightLimIcc a b (fun y ↦ heavisideFun c (y - x₀)) x₀ = 1 :=
  rightLimIcc_heavisideFun_sub_self_of_mem_Ico ⟨hx₀.1.le, hx₀.2⟩

/-- At the left endpoint `a` (`a ≤ b`), `leftLimIcc` of `y ↦ heavisideFun c (y - a)` is `c`. -/
theorem leftLimIcc_heavisideFun_sub_left {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    leftLimIcc a b (fun y ↦ heavisideFun c (y - a)) a = c := by simp [hab]

/-- At the left endpoint `a` (`a < b`), `rightLimIcc` of `y ↦ heavisideFun c (y - a)` is `1`. -/
theorem rightLimIcc_heavisideFun_sub_left {a b : ℝ} (hab : a < b) (c : ℝ) :
    rightLimIcc a b (fun y ↦ heavisideFun c (y - a)) a = 1 :=
  rightLimIcc_heavisideFun_sub_self_of_mem_Ico ⟨le_rfl, hab⟩

/-- At the right endpoint `b` (`a < b`), `leftLimIcc` of `y ↦ heavisideFun c (y - b)` is `0`. -/
theorem leftLimIcc_heavisideFun_sub_right {a b : ℝ} (hab : a < b) (c : ℝ) :
    leftLimIcc a b (fun y ↦ heavisideFun c (y - b)) b = 0 :=
  leftLimIcc_heavisideFun_sub_self_of_mem_Ioc ⟨hab, le_rfl⟩

/-- At the right endpoint `b` (`a ≤ b`), `rightLimIcc` of `y ↦ heavisideFun c (y - b)` is `c`. -/
theorem rightLimIcc_heavisideFun_sub_right {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    rightLimIcc a b (fun y ↦ heavisideFun c (y - b)) b = c := by simp [hab]

/-! ### Classical and Ross alpha-lengths -/

/-- Classical `α`-length `α((c, d)) = α(d) - α(c)` of an open interval `(c, d)`. -/
def classicalAlphaLength (α : ℝ → ℝ) (c d : ℝ) : ℝ := α d - α c

/-- Ross `α`-length `μ_α((c, d)) = α(d-) - α(c+)` of an open subinterval `(c, d) ⊆ [a, b]`. -/
def alphaLengthIoo (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) : ℝ := leftLimIcc a b α d - rightLimIcc a b α c

/-- Ross `α`-length `μ_α([c, d]) = α(d+) - α(c-)` of a closed subinterval `[c, d] ⊆ [a, b]`. -/
def alphaLengthIcc (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) : ℝ := rightLimIcc a b α d - leftLimIcc a b α c

/-- Ross `α`-length `μ_α({c}) = α(c+) - α(c-)` of a singleton `{c} ⊆ [a, b]`. -/
def alphaLengthSingleton (a b : ℝ) (α : ℝ → ℝ) (c : ℝ) : ℝ :=
  rightLimIcc a b α c - leftLimIcc a b α c

/-- Ross `α`-length `μ_α((c, d]) = α(d+) - α(c+)` of a half-open subinterval `(c, d] ⊆ [a, b]`. -/
def alphaLengthIoc (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) : ℝ := rightLimIcc a b α d - rightLimIcc a b α c

/-- Ross `α`-length `μ_α([c, d)) = α(d-) - α(c-)` of a half-open subinterval `[c, d) ⊆ [a, b]`. -/
def alphaLengthIco (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) : ℝ := leftLimIcc a b α d - leftLimIcc a b α c

theorem classicalAlphaLength_def (α : ℝ → ℝ) (c d : ℝ) : classicalAlphaLength α c d = α d - α c :=
  rfl

theorem alphaLengthIoo_def (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) :
    alphaLengthIoo a b α c d = leftLimIcc a b α d - rightLimIcc a b α c := rfl

theorem alphaLengthIcc_def (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) :
    alphaLengthIcc a b α c d = rightLimIcc a b α d - leftLimIcc a b α c := rfl

theorem alphaLengthSingleton_def (a b : ℝ) (α : ℝ → ℝ) (c : ℝ) :
    alphaLengthSingleton a b α c = rightLimIcc a b α c - leftLimIcc a b α c := rfl

theorem alphaLengthIoc_def (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) :
    alphaLengthIoc a b α c d = rightLimIcc a b α d - rightLimIcc a b α c := rfl

theorem alphaLengthIco_def (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) :
    alphaLengthIco a b α c d = leftLimIcc a b α d - leftLimIcc a b α c := rfl

@[simp, grind =]
theorem alphaLengthIcc_endpoints {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℝ) :
    alphaLengthIcc a b α a b = α b - α a := by simp [alphaLengthIcc, hab]

@[simp]
theorem alphaLengthIoo_const (a b r c d : ℝ) : alphaLengthIoo a b (fun _ ↦ r) c d = 0 := by
  simp [alphaLengthIoo]

@[simp]
theorem alphaLengthIcc_const (a b r c d : ℝ) : alphaLengthIcc a b (fun _ ↦ r) c d = 0 := by
  simp [alphaLengthIcc]

@[simp]
theorem alphaLengthSingleton_const (a b r c : ℝ) : alphaLengthSingleton a b (fun _ ↦ r) c = 0 := by
  simp [alphaLengthSingleton]

@[simp]
theorem alphaLengthIoc_const (a b r c d : ℝ) : alphaLengthIoc a b (fun _ ↦ r) c d = 0 := by
  simp [alphaLengthIoc]

@[simp]
theorem alphaLengthIco_const (a b r c d : ℝ) : alphaLengthIco a b (fun _ ↦ r) c d = 0 := by
  simp [alphaLengthIco]

/-- Congruence of `alphaLengthIoo` on `[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoo_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoo a b α c d = alphaLengthIoo a b β c d := by
  rw [alphaLengthIoo, alphaLengthIoo, leftLimIcc_congr hab h, rightLimIcc_congr hab h]

/-- Congruence of `alphaLengthSingleton` on `[a, b]` (`a ≤ b`). -/
theorem alphaLengthSingleton_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) (c : ℝ) :
    alphaLengthSingleton a b α c = alphaLengthSingleton a b β c := by
  rw [alphaLengthSingleton, alphaLengthSingleton, rightLimIcc_congr hab h, leftLimIcc_congr hab h]

/-- Congruence of `alphaLengthIcc` on `[a, b]` (`a ≤ b`). -/
theorem alphaLengthIcc_congr {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (h : Set.EqOn α β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIcc a b α c d = alphaLengthIcc a b β c d := by
  rw [alphaLengthIcc, alphaLengthIcc, rightLimIcc_congr hab h, leftLimIcc_congr hab h]

/-- Splitting `(c, e) = (c, d) ∪ {d} ∪ (d, e)` for Ross `α`-lengths. -/
theorem alphaLengthIoo_split (a b : ℝ) (α : ℝ → ℝ) (c d e : ℝ) :
    alphaLengthIoo a b α c d + alphaLengthSingleton a b α d + alphaLengthIoo a b α d e =
      alphaLengthIoo a b α c e := by simp only [alphaLengthIoo, alphaLengthSingleton]; ring

/-- Decomposition `[c, d] = {c} ∪ (c, d) ∪ {d}` for Ross `α`-lengths. -/
theorem alphaLengthIcc_decomp (a b : ℝ) (α : ℝ → ℝ) (c d : ℝ) :
    alphaLengthSingleton a b α c + alphaLengthIoo a b α c d + alphaLengthSingleton a b α d =
      alphaLengthIcc a b α c d := by
  simp only [alphaLengthSingleton, alphaLengthIoo, alphaLengthIcc]; ring

/-- Decomposition `(c, d) = (c, c'] ∪ (c', d') ∪ [d', d)` for Ross `α`-lengths. -/
theorem alphaLengthIoc_add_Ioo_add_Ico (a b : ℝ) (α : ℝ → ℝ) (c c' d' d : ℝ) :
    alphaLengthIoc a b α c c' + alphaLengthIoo a b α c' d' + alphaLengthIco a b α d' d =
      alphaLengthIoo a b α c d := by
  simp only [alphaLengthIoc, alphaLengthIoo, alphaLengthIco]; ring

/-- For `α` monotone on `[a, b]` (`a ≤ b`), singleton `α`-lengths are nonnegative. -/
theorem alphaLengthSingleton_nonneg {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (c : ℝ) : 0 ≤ alphaLengthSingleton a b α c :=
  sub_nonneg.mpr (leftLimIcc_le_rightLimIcc hab hα c)

/-- For `α` monotone on `[a, b]` and `c, d ∈ [a, b]` with `c < d`, `0 ≤ alphaLengthIoo a b α c d`.
-/
theorem alphaLengthIoo_nonneg {a b : ℝ} {α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b))
    {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) (hcd : c < d) :
    0 ≤ alphaLengthIoo a b α c d :=
  sub_nonneg.mpr (rightLimIcc_le_leftLimIcc_of_lt hα hc hd hcd)

/-- For `α` monotone on `[a, b]` (`a ≤ b`) and `c ≤ d`, `0 ≤ alphaLengthIcc a b α c d`. -/
theorem alphaLengthIcc_nonneg {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) : 0 ≤ alphaLengthIcc a b α c d :=
  sub_nonneg.mpr ((monotone_iccExtendFun hab hα).leftLim_le_rightLim hcd)

/-- For `α` monotone on `[a, b]` (`a ≤ b`) and `c ≤ d`, `0 ≤ alphaLengthIoc a b α c d`. -/
theorem alphaLengthIoc_nonneg {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) : 0 ≤ alphaLengthIoc a b α c d :=
  sub_nonneg.mpr ((monotone_iccExtendFun hab hα).rightLim hcd)

/-- For `α` monotone on `[a, b]` (`a ≤ b`) and `c ≤ d`, `0 ≤ alphaLengthIco a b α c d`. -/
theorem alphaLengthIco_nonneg {a b : ℝ} (hab : a ≤ b) {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) {c d : ℝ} (hcd : c ≤ d) : 0 ≤ alphaLengthIco a b α c d :=
  sub_nonneg.mpr ((monotone_iccExtendFun hab hα).leftLim hcd)

/-- At `c ∈ [a, b]` where `α ∈ BV[a, b]` is continuous within `[a, b]`, `μ_α({c}) = 0`. -/
theorem alphaLengthSingleton_eq_zero_of_continuousWithinAt {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) {c : ℝ} (hc : c ∈ Set.Icc a b)
    (hcont : ContinuousWithinAt α (Set.Icc a b) c) : alphaLengthSingleton a b α c = 0 := by
  obtain ⟨hl, hr⟩ := (continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hc).mp hcont
  rw [alphaLengthSingleton, hl, hr, sub_self]

/-- When `α ∈ BV[a, b]` is continuous on `[a, b]`, `alphaLengthIoo a b α c d = α d - α c` for
`c, d ∈ [a, b]`. -/
theorem alphaLengthIoo_eq_classicalAlphaLength_of_continuousOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hcont : ContinuousOn α (Set.Icc a b))
    {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    alphaLengthIoo a b α c d = classicalAlphaLength α c d := by
  have hrc := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hc).mp (hcont c hc)).2
  have hld := ((continuousWithinAt_Icc_iff_leftLimIcc_and_rightLimIcc hα hd).mp (hcont d hd)).1
  rw [alphaLengthIoo, classicalAlphaLength, hld, hrc]

/-- Additivity of `alphaLengthIoo` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoo_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoo a b (α + β) c d = alphaLengthIoo a b α c d + alphaLengthIoo a b β c d := by
  simp only [alphaLengthIoo, leftLimIcc_add hab hα hβ, rightLimIcc_add hab hα hβ]; ring

/-- Subtraction linearity of `alphaLengthIoo` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoo_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoo a b (α - β) c d = alphaLengthIoo a b α c d - alphaLengthIoo a b β c d := by
  simp only [alphaLengthIoo, leftLimIcc_sub hab hα hβ, rightLimIcc_sub hab hα hβ]; ring

/-- Scalar linearity of `alphaLengthIoo` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoo_const_mul {a b : ℝ} (hab : a ≤ b) (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoo a b (fun x ↦ r * α x) c d = r * alphaLengthIoo a b α c d := by
  simp only [alphaLengthIoo, leftLimIcc_const_mul hab r hα, rightLimIcc_const_mul hab r hα]; ring

/-- Additivity of `alphaLengthSingleton` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthSingleton_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c : ℝ) :
    alphaLengthSingleton a b (α + β) c =
      alphaLengthSingleton a b α c + alphaLengthSingleton a b β c := by
  simp only [alphaLengthSingleton, rightLimIcc_add hab hα hβ, leftLimIcc_add hab hα hβ]; ring

/-- Subtraction linearity of `alphaLengthSingleton` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthSingleton_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c : ℝ) :
    alphaLengthSingleton a b (α - β) c =
      alphaLengthSingleton a b α c - alphaLengthSingleton a b β c := by
  simp only [alphaLengthSingleton, rightLimIcc_sub hab hα hβ, leftLimIcc_sub hab hα hβ]; ring

/-- Scalar linearity of `alphaLengthSingleton` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthSingleton_const_mul {a b : ℝ} (hab : a ≤ b) (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c : ℝ) :
    alphaLengthSingleton a b (fun x ↦ r * α x) c = r * alphaLengthSingleton a b α c := by
  simp only [alphaLengthSingleton, rightLimIcc_const_mul hab r hα, leftLimIcc_const_mul hab r hα]
  ring

/-- Additivity of `alphaLengthIcc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIcc_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIcc a b (α + β) c d = alphaLengthIcc a b α c d + alphaLengthIcc a b β c d := by
  simp only [alphaLengthIcc, rightLimIcc_add hab hα hβ, leftLimIcc_add hab hα hβ]; ring

/-- Subtraction linearity of `alphaLengthIcc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIcc_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIcc a b (α - β) c d = alphaLengthIcc a b α c d - alphaLengthIcc a b β c d := by
  simp only [alphaLengthIcc, rightLimIcc_sub hab hα hβ, leftLimIcc_sub hab hα hβ]; ring

/-- Scalar linearity of `alphaLengthIcc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIcc_const_mul {a b : ℝ} (hab : a ≤ b) (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIcc a b (fun x ↦ r * α x) c d = r * alphaLengthIcc a b α c d := by
  simp only [alphaLengthIcc, rightLimIcc_const_mul hab r hα, leftLimIcc_const_mul hab r hα]; ring

/-- Additivity of `alphaLengthIoc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoc_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoc a b (α + β) c d = alphaLengthIoc a b α c d + alphaLengthIoc a b β c d := by
  simp only [alphaLengthIoc, rightLimIcc_add hab hα hβ]; ring

/-- Subtraction linearity of `alphaLengthIoc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoc_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoc a b (α - β) c d = alphaLengthIoc a b α c d - alphaLengthIoc a b β c d := by
  simp only [alphaLengthIoc, rightLimIcc_sub hab hα hβ]; ring

/-- Scalar linearity of `alphaLengthIoc` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIoc_const_mul {a b : ℝ} (hab : a ≤ b) (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIoc a b (fun x ↦ r * α x) c d = r * alphaLengthIoc a b α c d := by
  simp only [alphaLengthIoc, rightLimIcc_const_mul hab r hα]; ring

/-- Additivity of `alphaLengthIco` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIco_add {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIco a b (α + β) c d = alphaLengthIco a b α c d + alphaLengthIco a b β c d := by
  simp only [alphaLengthIco, leftLimIcc_add hab hα hβ]; ring

/-- Subtraction linearity of `alphaLengthIco` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIco_sub {a b : ℝ} (hab : a ≤ b) {α β : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hβ : BoundedVariationOn β (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIco a b (α - β) c d = alphaLengthIco a b α c d - alphaLengthIco a b β c d := by
  simp only [alphaLengthIco, leftLimIcc_sub hab hα hβ]; ring

/-- Scalar linearity of `alphaLengthIco` in `α ∈ BV[a, b]` (`a ≤ b`). -/
theorem alphaLengthIco_const_mul {a b : ℝ} (hab : a ≤ b) (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (c d : ℝ) :
    alphaLengthIco a b (fun x ↦ r * α x) c d = r * alphaLengthIco a b α c d := by
  simp only [alphaLengthIco, leftLimIcc_const_mul hab r hα]; ring


end Papers.arxiv_2405_18341
