module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Checkerboard
public import PaperLib.Probability.Copula.Symmetry
public import PaperLib.Probability.Permuton.Basic
public import Papers.arxiv_2408_14446.Discrete

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Real

/-!
# Normalized Height Space, Permuton Homeomorphism, and Restricted Height Sets

This module develops in Lean with standard axioms the normalized height function carrier and its
topological and discrete-to-continuous bridges:

1. **Normalized height space `HeightFun` (`𝔉`)**: clamped `1`-Lipschitz rectangularly submodular
   height functions on `[0, 1]²`, explicit equivalences `HeightFun.equivCopula` and
   `HeightFun.equivPermuton`, rectangle and corner mass identities, uniform `MetricSpace`,
   `CompactSpace HeightFun`, and the homeomorphism `HeightFun.homeomorphPermuton : HeightFun ≃ₜ
   Permuton`.
2. **Empirical height functions and restricted height sets**: `permHeightFun σ`,
   `restrictedHeightSet x y I` (`𝔉^{x,y,I}`), compactness, nonemptiness from `IsNonDegenerate`
   via `blockMeasure`, and the bridge `permHeightFun_mem_restrictedHeightSet_iff`.

## Main declarations

* `Papers.arxiv_2408_14446.HeightFun`, `Papers.arxiv_2408_14446.HeightFun.equivCopula`,
  `Papers.arxiv_2408_14446.HeightFun.equivPermuton`,
  `Papers.arxiv_2408_14446.HeightFun.homeomorphPermuton`: normalized height space and topological
  identification with permutons.
* `Papers.arxiv_2408_14446.permHeightFun`, `Papers.arxiv_2408_14446.restrictedHeightSet`,
  `Papers.arxiv_2408_14446.blockMeasure`,
  `Papers.arxiv_2408_14446.nonempty_restrictedHeightSet_of_isNonDegenerate`,
  `Papers.arxiv_2408_14446.permHeightFun_mem_restrictedHeightSet_iff`: empirical height functions
  and restricted height space.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{Proposition_Height_to_Permuton}` and `\label{Section_asymptotic_regime}`–
  `\label{Definition_non_degenerate}`: `HeightFun`, `HeightFun.homeomorphPermuton`,
  `permHeightFun`, `restrictedHeightSet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Normalized Height Space `HeightFun` and Permuton Homeomorphism -/

/-- The class `𝔉` (`HeightFun`) of normalized height functions `h : ℝ → ℝ → ℝ`, canonically clamped
outside `[0, 1] × [0, 1]`, `1`-Lipschitz in both variables (`|h(x₁, y₁) - h(x₂, y₂)| ≤ |x₁ - x₂| +
|y₁ - y₂|`), rectangularly submodular (`h(x₁, y₁) + h(x₂, y₂) - h(x₁, y₂) - h(x₂, y₁) ≤ 0`), and
satisfying the boundary conditions `h(x, 0) = 0`, `h(x, 1) = 1 - x`, `h(0, y) = y`, `h(1, y) = 0`
for `x, y ∈ [0, 1]`. -/
@[ext]
structure HeightFun where
  /-- Underlying clamped two-variable height function on `ℝ × ℝ`. -/
  toFun : ℝ → ℝ → ℝ
  /-- Canonical clamping outside `[0, 1] × [0, 1]`. -/
  clamp_eq : ∀ x y : ℝ,
    toFun x y = toFun (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)
  /-- Joint `ℓ¹` `1`-Lipschitz bound (`1`-Lipschitz in each variable). -/
  abs_sub_le_add : ∀ x₁ x₂ y₁ y₂ : ℝ, |toFun x₁ y₁ - toFun x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂|
  /-- Rectangular submodularity on `[0, 1]²`. -/
  rect_submod : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 →
    toFun x₁ y₁ + toFun x₂ y₂ - toFun x₁ y₂ - toFun x₂ y₁ ≤ 0
  /-- Bottom boundary condition `h(x, 0) = 0` for `x ∈ [0, 1]`. -/
  zero_right : ∀ x ∈ Set.Icc (0 : ℝ) 1, toFun x 0 = 0
  /-- Top boundary condition `h(x, 1) = 1 - x` for `x ∈ [0, 1]`. -/
  one_right : ∀ x ∈ Set.Icc (0 : ℝ) 1, toFun x 1 = 1 - x
  /-- Left boundary condition `h(0, y) = y` for `y ∈ [0, 1]`. -/
  zero_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, toFun 0 y = y
  /-- Right boundary condition `h(1, y) = 0` for `y ∈ [0, 1]`. -/
  one_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, toFun 1 y = 0

namespace HeightFun

/-- Function coercion of `HeightFun` to `ℝ → ℝ → ℝ`. -/
instance instCoeFun : CoeFun HeightFun (fun _ ↦ ℝ → ℝ → ℝ) := ⟨HeightFun.toFun⟩

/-- Two height functions agree iff they agree on `Set.Icc 0 1 × Set.Icc 0 1`. -/
theorem ext_on_Icc {h₁ h₂ : HeightFun}
    (heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, h₁ x y = h₂ x y) :
    h₁ = h₂ := by
  ext x y
  rw [h₁.clamp_eq x y, h₂.clamp_eq x y]
  exact heq _ (Set.projIcc 0 1 zero_le_one x).2 _ (Set.projIcc 0 1 zero_le_one y).2

/-- Constructor building a `HeightFun` from a function defined on `[0, 1] × [0, 1]` by clamping to
`[0, 1]²`. -/
def ofOnSquare (f : ℝ → ℝ → ℝ)
    (hlip : ∀ x₁ ∈ Set.Icc (0 : ℝ) 1, ∀ x₂ ∈ Set.Icc (0 : ℝ) 1,
      ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, ∀ y₂ ∈ Set.Icc (0 : ℝ) 1,
      |f x₁ y₁ - f x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂|)
    (hsub : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 →
      f x₁ y₁ + f x₂ y₂ - f x₁ y₂ - f x₂ y₁ ≤ 0)
    (hzr : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x 0 = 0)
    (hor : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x 1 = 1 - x)
    (hzl : ∀ y ∈ Set.Icc (0 : ℝ) 1, f 0 y = y)
    (hol : ∀ y ∈ Set.Icc (0 : ℝ) 1, f 1 y = 0) : HeightFun where
  toFun x y := f (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)
  clamp_eq x y := by simp
  abs_sub_le_add x₁ x₂ y₁ y₂ := by
    refine (hlip _ (Set.projIcc 0 1 zero_le_one x₁).2 _ (Set.projIcc 0 1 zero_le_one x₂).2
      _ (Set.projIcc 0 1 zero_le_one y₁).2 _ (Set.projIcc 0 1 zero_le_one y₂).2).trans ?_
    exact add_le_add (Set.abs_projIcc_sub_projIcc zero_le_one)
      (Set.abs_projIcc_sub_projIcc zero_le_one)
  rect_submod x₁ x₂ y₁ y₂ hx0 hx12 hx1 hy0 hy12 hy1 := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx12.trans hx1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hx0.trans hx12, hx1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hy0, hy12.trans hy1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hy0.trans hy12, hy1⟩]
    exact hsub hx0 hx12 hx1 hy0 hy12 hy1
  zero_right x hx := by
    rw [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_left]; exact hzr x hx
  one_right x hx := by
    rw [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_right]; exact hor x hx
  zero_left y hy := by
    rw [Set.projIcc_left, Set.projIcc_of_mem zero_le_one hy]; exact hzl y hy
  one_left y hy := by
    rw [Set.projIcc_right, Set.projIcc_of_mem zero_le_one hy]; exact hol y hy

@[simp, grind =]
theorem ofOnSquare_apply_of_mem (f : ℝ → ℝ → ℝ) (hlip hsub hzr hor hzl hol)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ofOnSquare f hlip hsub hzr hor hzl hol x y = f x y := by
  change f (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y) = f x y
  rw [Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy]

@[simp]
theorem apply_zero_right (h : HeightFun) (x : ℝ) : h x 0 = 0 := by
  rw [h.clamp_eq x 0, Set.projIcc_left]
  exact h.zero_right _ (Set.projIcc 0 1 zero_le_one x).2

@[simp]
theorem apply_one_left (h : HeightFun) (y : ℝ) : h 1 y = 0 := by
  rw [h.clamp_eq 1 y, Set.projIcc_right]
  exact h.one_left _ (Set.projIcc 0 1 zero_le_one y).2

/-- `1`-Lipschitz continuity of `h` in its first coordinate. -/
theorem lipschitz_fst (h : HeightFun) (y : ℝ) : LipschitzWith 1 (fun x ↦ h x y) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa [Real.dist_eq] using h.abs_sub_le_add x₁ x₂ y y

/-- `1`-Lipschitz continuity of `h` in its second coordinate. -/
theorem lipschitz_snd (h : HeightFun) (x : ℝ) : LipschitzWith 1 (fun y ↦ h x y) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [Real.dist_eq] using h.abs_sub_le_add x x y₁ y₂

/-- Joint continuity of `(x, y) ↦ h x y` on `ℝ × ℝ`. -/
theorem continuous_uncurry (h : HeightFun) : Continuous (Function.uncurry h) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε / 2 := by simpa [Real.dist_eq] using hq.1
  have h2 : |q.2 - p.2| < ε / 2 := by simpa [Real.dist_eq] using hq.2
  exact (h.abs_sub_le_add q.1 p.1 q.2 p.2).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Each `h : HeightFun` is weakly decreasing in `x` (`Antitone (fun x ↦ h x y)`). -/
theorem antitone_fst (h : HeightFun) (y : ℝ) : Antitone (fun x ↦ h x y) := by
  intro x₁ x₂ hx
  change h x₂ y ≤ h x₁ y
  rw [h.clamp_eq x₁ y, h.clamp_eq x₂ y]
  let u₁ := Set.projIcc 0 1 zero_le_one x₁
  let u₂ := Set.projIcc 0 1 zero_le_one x₂
  let v := Set.projIcc 0 1 zero_le_one y
  have hu : (u₁ : ℝ) ≤ u₂ := Set.monotone_projIcc zero_le_one hx
  have hrect := h.rect_submod u₁.2.1 hu u₂.2.2 le_rfl v.2.1 v.2.2
  rw [h.apply_zero_right, h.apply_zero_right] at hrect
  linarith

/-- Each `h : HeightFun` is weakly increasing in `y` (`Monotone (fun y ↦ h x y)`). -/
theorem monotone_snd (h : HeightFun) (x : ℝ) : Monotone (fun y ↦ h x y) := by
  intro y₁ y₂ hy
  change h x y₁ ≤ h x y₂
  rw [h.clamp_eq x y₁, h.clamp_eq x y₂]
  let u := Set.projIcc 0 1 zero_le_one x
  let v₁ := Set.projIcc 0 1 zero_le_one y₁
  let v₂ := Set.projIcc 0 1 zero_le_one y₂
  have hv : (v₁ : ℝ) ≤ v₂ := Set.monotone_projIcc zero_le_one hy
  have hrect := h.rect_submod u.2.1 u.2.2 le_rfl v₁.2.1 hv v₂.2.2
  rw [h.apply_one_left, h.apply_one_left] at hrect
  linarith

/-- Every value `h x y` of a normalized height function lies in `[0, 1]`. -/
theorem mem_Icc_zero_one (h : HeightFun) (x y : ℝ) : h x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [h.clamp_eq x y]
  let u := Set.projIcc 0 1 zero_le_one x
  let v := Set.projIcc 0 1 zero_le_one y
  refine ⟨?_, ?_⟩
  · have h0 : h u 0 = 0 := h.apply_zero_right u
    calc (0 : ℝ) = h u 0 := h0.symm
      _ ≤ h u v := h.monotone_snd u v.2.1
  · calc h u v ≤ h 0 v := h.antitone_fst v u.2.1
      _ = v := h.zero_left v v.2
      _ ≤ 1 := v.2.2

/-- Conversion from a normalized height function `h : HeightFun` to a bivariate `Copula`. -/
def toCopula (h : HeightFun) : Copula :=
  Copula.ofIsCopula (fun u v ↦ (v : ℝ) - h u v) (by
    rw [isCopula_iff]
    refine ⟨fun u ↦ by simp,
      fun v ↦ by
        have h0 : h 0 v = v := h.zero_left v v.2
        rw [Icc.coe_zero, h0]; ring,
      fun u ↦ by rw [Icc.coe_one, h.one_right u u.2]; ring,
      fun v ↦ by simp,
      fun u₁ u₂ v₁ v₂ hu hv ↦ by
        have hsub := h.rect_submod u₁.2.1 hu u₂.2.2 v₁.2.1 hv v₂.2.2
        linarith⟩)

@[simp, grind =]
theorem toCopula_apply (h : HeightFun) (u v : unitInterval) :
    h.toCopula u v = (v : ℝ) - h u v :=
  Copula.ofIsCopula_apply _ _ u v

/-- Conversion from a bivariate `Copula` to a normalized height function `HeightFun`. -/
def ofCopula (C : Copula) : HeightFun where
  toFun x y := (Set.projIcc 0 1 zero_le_one y : ℝ) - C.cdf x y
  clamp_eq x y := by simp [Copula.cdf_def]
  abs_sub_le_add x₁ x₂ y₁ y₂ := by
    let u₁ := Set.projIcc 0 1 zero_le_one x₁
    let u₂ := Set.projIcc 0 1 zero_le_one x₂
    let v₁ := Set.projIcc 0 1 zero_le_one y₁
    let v₂ := Set.projIcc 0 1 zero_le_one y₂
    rw [C.cdf_def, C.cdf_def]
    have hx_lip : |C u₂ v₂ - C u₁ v₂| ≤ |x₁ - x₂| := by
      rw [abs_sub_comm x₁ x₂]
      exact (C.abs_sub_left u₁ u₂ v₂).trans (Set.abs_projIcc_sub_projIcc zero_le_one)
    have hy_lip : |((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂)| ≤ |y₁ - y₂| := by
      have hv_sub : |(v₁ : ℝ) - v₂| ≤ |y₁ - y₂| := Set.abs_projIcc_sub_projIcc zero_le_one
      rcases le_total v₁ v₂ with hv | hv
      · have hmono : C u₁ v₁ ≤ C u₁ v₂ := C.mono_right u₁ hv
        have hinc : C u₁ v₂ - C u₁ v₁ ≤ (v₂ : ℝ) - (v₁ : ℝ) := by
          have hr := C.rectVol_nonneg (unitInterval.le_one' (t := u₁)) hv
          rw [Copula.rectVol_def, C.one_left, C.one_left] at hr; linarith
        have habs : |((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂)| =
            ((v₂ : ℝ) - (v₁ : ℝ)) - (C u₁ v₂ - C u₁ v₁) := by
          rw [show ((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂) =
            -(((v₂ : ℝ) - (v₁ : ℝ)) - (C u₁ v₂ - C u₁ v₁)) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
        have hv_abs : |(v₁ : ℝ) - (v₂ : ℝ)| = (v₂ : ℝ) - (v₁ : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]
        linarith
      · have hmono : C u₁ v₂ ≤ C u₁ v₁ := C.mono_right u₁ hv
        have hinc : C u₁ v₁ - C u₁ v₂ ≤ (v₁ : ℝ) - (v₂ : ℝ) := by
          have hr := C.rectVol_nonneg (unitInterval.le_one' (t := u₁)) hv
          rw [Copula.rectVol_def, C.one_left, C.one_left] at hr; linarith
        have habs : |((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂)| =
            ((v₁ : ℝ) - (v₂ : ℝ)) - (C u₁ v₁ - C u₁ v₂) := by
          rw [show ((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂) =
            ((v₁ : ℝ) - (v₂ : ℝ)) - (C u₁ v₁ - C u₁ v₂) by ring, abs_of_nonneg (by linarith)]
        have hv_abs : |(v₁ : ℝ) - (v₂ : ℝ)| = (v₁ : ℝ) - (v₂ : ℝ) :=
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))
        linarith
    calc |((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₂ v₂)|
        = |(((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂)) + (C u₂ v₂ - C u₁ v₂)| := by ring_nf
      _ ≤ |((v₁ : ℝ) - C u₁ v₁) - ((v₂ : ℝ) - C u₁ v₂)| + |C u₂ v₂ - C u₁ v₂| := abs_add_le _ _
      _ ≤ |x₁ - x₂| + |y₁ - y₂| := by linarith
  rect_submod x₁ x₂ y₁ y₂ hx0 hx12 hx1 hy0 hy12 hy1 := by
    simp only [Copula.cdf_def,
      Set.projIcc_of_mem zero_le_one ⟨hx0, hx12.trans hx1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hx0.trans hx12, hx1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hy0, hy12.trans hy1⟩,
      Set.projIcc_of_mem zero_le_one ⟨hy0.trans hy12, hy1⟩]
    have hr := C.rectVol_nonneg
      (Subtype.mk_le_mk.mpr hx12 : (⟨x₁, hx0, hx12.trans hx1⟩ : unitInterval) ≤
        ⟨x₂, hx0.trans hx12, hx1⟩)
      (Subtype.mk_le_mk.mpr hy12 : (⟨y₁, hy0, hy12.trans hy1⟩ : unitInterval) ≤
        ⟨y₂, hy0.trans hy12, hy1⟩)
    rw [Copula.rectVol_def] at hr; linarith
  zero_right x _ := by simp [Copula.cdf_def]
  one_right x hx := by simp [Copula.cdf_def, Set.projIcc_of_mem zero_le_one hx]
  zero_left y hy := by simp [Copula.cdf_def, Set.projIcc_of_mem zero_le_one hy]
  one_left y _ := by simp [Copula.cdf_def]

@[simp, grind =]
theorem ofCopula_apply (C : Copula) (x y : ℝ) :
    ofCopula C x y = (Set.projIcc 0 1 zero_le_one y : ℝ) - C.cdf x y := rfl

/-- Exact equivalence `HeightFun ≃ Copula` given by `C(u, v) = v - h(u, v)` and
`h(x, y) = projIcc y - C.cdf x y`. -/
def equivCopula : HeightFun ≃ Copula where
  toFun := toCopula
  invFun := ofCopula
  left_inv h := by
    refine ext_on_Icc fun x hx y hy ↦ ?_
    rw [ofCopula_apply, Copula.cdf_of_mem_Icc _ hx hy, toCopula_apply,
      Set.projIcc_of_mem zero_le_one hy]
    ring
  right_inv C := by
    ext u v
    rw [toCopula_apply, ofCopula_apply, Set.projIcc_val, Copula.cdf_coe]
    ring

@[simp, grind =]
theorem equivCopula_apply (h : HeightFun) (u v : unitInterval) :
    equivCopula h u v = (v : ℝ) - h u v :=
  toCopula_apply h u v

@[simp, grind =]
theorem equivCopula_symm_apply (C : Copula) (x y : ℝ) :
    equivCopula.symm C x y = (Set.projIcc 0 1 zero_le_one y : ℝ) - C.cdf x y := rfl

/-- Exact equivalence `HeightFun ≃ Permuton` composing `equivCopula` with `Permuton.ofCopula`. -/
def equivPermuton : HeightFun ≃ Permuton :=
  equivCopula.trans Permuton.ofCopula

/-- Definitional unfolding of `HeightFun.equivPermuton`. -/
theorem equivPermuton_def : equivPermuton = equivCopula.trans Permuton.ofCopula := rfl

/-- Associated permuton `μ_h` of a normalized height function `h : HeightFun`. -/
def toPermuton (h : HeightFun) : Permuton :=
  equivPermuton h

@[grind =]
theorem toPermuton_eq_equivPermuton (h : HeightFun) : h.toPermuton = equivPermuton h := rfl

@[simp]
theorem equivPermuton_symm_toPermuton (h : HeightFun) : equivPermuton.symm h.toPermuton = h :=
  equivPermuton.symm_apply_apply h

@[simp]
theorem toPermuton_equivPermuton_symm (μ : Permuton) : (equivPermuton.symm μ).toPermuton = μ :=
  equivPermuton.apply_symm_apply μ

private lemma measure_singleton_fst_eq_zero (μ : Permuton) (a : ℝ) :
    μ.toMeasure ({a} ×ˢ Set.univ) = 0 := by
  have hpre : Prod.fst ⁻¹' ({a} : Set ℝ) = ({a} ×ˢ Set.univ : Set (ℝ × ℝ)) := by ext ⟨x, y⟩; simp
  rw [← hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton a)]
  have hfst : μ.toMeasure.map Prod.fst {a} = μ.toMeasure.fst {a} := rfl
  rw [hfst, μ.fst_toMeasure, measure_singleton]

private lemma measure_singleton_snd_eq_zero (μ : Permuton) (b : ℝ) :
    μ.toMeasure (Set.univ ×ˢ {b}) = 0 := by
  have hpre : Prod.snd ⁻¹' ({b} : Set ℝ) = (Set.univ ×ˢ {b} : Set (ℝ × ℝ)) := by ext ⟨x, y⟩; simp
  rw [← hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton b)]
  have hsnd : μ.toMeasure.map Prod.snd {b} = μ.toMeasure.snd {b} := rfl
  rw [hsnd, μ.snd_toMeasure, measure_singleton]

/-- Under any permuton, `[x₁, x₂] × [y₁, y₂]` and `(x₁, x₂] × (y₁, y₂]` have equal real measure
(since coordinate marginals are atomless). -/
theorem measureReal_Icc_prod_Icc_eq_Ioc (μ : Permuton) (x₁ x₂ y₁ y₂ : ℝ) :
    μ.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
      μ.toMeasure.real (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) := by
  have hsub : Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂ ⊆ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hdiff_sub : (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) \ (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) ⊆
      ({x₁} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y₁}) := by
    intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨hab, hnot⟩ := hp
    obtain ⟨ha, hb⟩ := Set.mem_prod.mp hab
    simp only [Set.mem_Icc] at ha hb
    simp only [Set.mem_prod, Set.mem_Ioc, not_and] at hnot
    rcases eq_or_lt_of_le ha.1 with rfl | ha1'
    · exact Or.inl ⟨rfl, trivial⟩
    · rcases eq_or_lt_of_le hb.1 with rfl | hb1'
      · exact Or.inr ⟨trivial, rfl⟩
      · exact absurd hb.2 (hnot (And.intro ha1' ha.2) hb1')
  have hnull : μ.toMeasure
      ((Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) \ (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂)) = 0 :=
    measure_mono_null hdiff_sub (measure_union_null (measure_singleton_fst_eq_zero μ x₁)
      (measure_singleton_snd_eq_zero μ y₁))
  have hm1 : MeasurableSet (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hm2 : MeasurableSet (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hunion : (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) ∪
      ((Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) \ (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂)) =
      Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ :=
    Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂)
      ((Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) \ (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
  have hmeas_eq : μ.toMeasure (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
      μ.toMeasure (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) := by
    rw [← hunion, measure_union hdisj (hm1.diff hm2), hnull, add_zero]
  simp only [measureReal_def, hmeas_eq]

/-- Bivariate CDF of `h.toPermuton.toMeasure` on `[0, 1]²`: `F_{μ_h}(x, y) = y - h(x, y)`. -/
theorem jointCdf_toPermuton (h : HeightFun) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    jointCdf h.toPermuton.toMeasure x y = y - h x y := by
  change jointCdf (Permuton.ofCopula (equivCopula h)).toMeasure x y = y - h x y
  rw [Permuton.ofCopula_apply_toMeasure, Copula.jointCdf_measure,
    Copula.cdf_of_mem_Icc _ hx hy, equivCopula_apply]

/-- Rectangle mass formula for any `h : HeightFun` and `0 ≤ x₁ ≤ x₂ ≤ 1`, `0 ≤ y₁ ≤ y₂ ≤ 1`:
`μ_h([x₁, x₂] × [y₁, y₂]) = -(h x₁ y₁ + h x₂ y₂ - h x₁ y₂ - h x₂ y₁)`. -/
theorem measureReal_rect_toPermuton (h : HeightFun) {x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx1 : x₂ ≤ 1)
    (hy0 : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy1 : y₂ ≤ 1) :
    h.toPermuton.toMeasure.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =
      -(h x₁ y₁ + h x₂ y₂ - h x₁ y₂ - h x₂ y₁) := by
  rw [measureReal_Icc_prod_Icc_eq_Ioc h.toPermuton x₁ x₂ y₁ y₂]
  let μ := h.toPermuton.toMeasure
  have hm₁ := measureReal_union (μ := μ) (s₁ := Set.Iic x₁ ×ˢ Set.Iic y₂)
    (s₂ := Set.Ioc x₁ x₂ ×ˢ Set.Iic y₂)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.1.not_ge h1.1)
    (measurableSet_Ioc.prod measurableSet_Iic)
  have hm₂ := measureReal_union (μ := μ) (s₁ := Set.Ioc x₁ x₂ ×ˢ Set.Iic y₁)
    (s₂ := Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1.not_ge h1.2)
    (measurableSet_Ioc.prod measurableSet_Ioc)
  have hm₃ := measureReal_union (μ := μ) (s₁ := Set.Iic x₁ ×ˢ Set.Iic y₁)
    (s₂ := Set.Ioc x₁ x₂ ×ˢ Set.Iic y₁)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.1.not_ge h1.1)
    (measurableSet_Ioc.prod measurableSet_Iic)
  rw [← Set.union_prod, Set.Iic_union_Ioc_eq_Iic hx] at hm₁ hm₃
  rw [← Set.prod_union, Set.Iic_union_Ioc_eq_Iic hy] at hm₂
  have hcdf : μ.real (Set.Ioc x₁ x₂ ×ˢ Set.Ioc y₁ y₂) =
      jointCdf μ x₂ y₂ - jointCdf μ x₂ y₁ - jointCdf μ x₁ y₂ + jointCdf μ x₁ y₁ := by
    simp only [jointCdf_def]; linarith
  rw [hcdf]
  dsimp only [μ]
  rw [h.jointCdf_toPermuton ⟨hx0.trans hx, hx1⟩ ⟨hy0.trans hy, hy1⟩,
    h.jointCdf_toPermuton ⟨hx0.trans hx, hx1⟩ ⟨hy0, hy.trans hy1⟩,
    h.jointCdf_toPermuton ⟨hx0, hx.trans hx1⟩ ⟨hy0.trans hy, hy1⟩,
    h.jointCdf_toPermuton ⟨hx0, hx.trans hx1⟩ ⟨hy0, hy.trans hy1⟩]
  ring

/-- Corner mass characterization `μ_h([x, 1] × [0, y]) = h(x, y)` for `x, y ∈ [0, 1]`. -/
@[grind =]
theorem measureReal_Icc_one_prod_zero_toPermuton (h : HeightFun) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    h.toPermuton.toMeasure.real (Set.Icc x 1 ×ˢ Set.Icc 0 y) = h x y := by
  rw [h.measureReal_rect_toPermuton hx.1 hx.2 le_rfl le_rfl hy.1 hy.2,
    h.apply_zero_right, h.apply_one_left, h.apply_one_left]
  ring

/-- Canonical embedding of `HeightFun` into `C(unitInterval × unitInterval, ℝ)`. -/
def toContinuousMap (h : HeightFun) : C(unitInterval × unitInterval, ℝ) where
  toFun p := h p.1 p.2
  continuous_toFun := h.continuous_uncurry.comp (continuous_subtype_val.prodMap
    continuous_subtype_val)

@[simp, grind =]
theorem toContinuousMap_apply (h : HeightFun) (p : unitInterval × unitInterval) :
    h.toContinuousMap p = h p.1 p.2 := rfl

/-- `HeightFun.toContinuousMap` is injective. -/
theorem toContinuousMap_injective : Function.Injective HeightFun.toContinuousMap := by
  intro h₁ h₂ heq
  refine ext_on_Icc fun x hx y hy ↦ ?_
  exact congrArg (fun f : C(unitInterval × unitInterval, ℝ) ↦ f (⟨x, hx⟩, ⟨y, hy⟩)) heq

/-- Uniform `L^∞` `MetricSpace` on `HeightFun` induced from `C(unitInterval × unitInterval, ℝ)`. -/
instance instMetricSpace : MetricSpace HeightFun :=
  MetricSpace.induced toContinuousMap toContinuousMap_injective inferInstance

/-- Definitional unfolding of `dist` on `HeightFun`. -/
theorem dist_def (h₁ h₂ : HeightFun) :
    dist h₁ h₂ = dist h₁.toContinuousMap h₂.toContinuousMap := rfl

/-- `toContinuousMap` is an isometry from `HeightFun` into `C(unitInterval × unitInterval, ℝ)`. -/
theorem isometry_toContinuousMap : Isometry HeightFun.toContinuousMap :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `equivCopula` is an isometry with respect to the uniform norm on copulas. -/
theorem dist_equivCopula (h₁ h₂ : HeightFun) :
    dist (equivCopula h₁).toContinuousMap (equivCopula h₂).toContinuousMap = dist h₁ h₂ := by
  rw [dist_def]
  have hrel : ∀ p : unitInterval × unitInterval,
      dist ((equivCopula h₁).toContinuousMap p) ((equivCopula h₂).toContinuousMap p) =
        dist (h₁.toContinuousMap p) (h₂.toContinuousMap p) := fun p ↦ by
    simp only [Real.dist_eq, Copula.toContinuousMap_apply, equivCopula_apply,
      toContinuousMap_apply]
    rw [show ((p.2 : ℝ) - h₁ p.1 p.2) - ((p.2 : ℝ) - h₂ p.1 p.2) =
      -(h₁ p.1 p.2 - h₂ p.1 p.2) by ring, abs_neg]
  refine le_antisymm (ContinuousMap.dist_le_iff_of_nonempty.mpr fun p ↦ ?_)
    (ContinuousMap.dist_le_iff_of_nonempty.mpr fun p ↦ ?_)
  · rw [hrel p]; exact ContinuousMap.dist_apply_le_dist p
  · rw [← hrel p]; exact ContinuousMap.dist_apply_le_dist p

/-- Pointwise bound `|h₁ x y - h₂ x y| ≤ dist h₁ h₂` for all `x, y : ℝ`. -/
theorem abs_sub_le_dist (h₁ h₂ : HeightFun) (x y : ℝ) :
    |h₁ x y - h₂ x y| ≤ dist h₁ h₂ := by
  rw [h₁.clamp_eq x y, h₂.clamp_eq x y, dist_def]
  simpa only [Real.dist_eq, toContinuousMap_apply] using
    ContinuousMap.dist_apply_le_dist (f := h₁.toContinuousMap) (g := h₂.toContinuousMap)
      (Set.projIcc 0 1 zero_le_one x, Set.projIcc 0 1 zero_le_one y)

/-- Supremum characterization `dist h₁ h₂ ≤ d ↔ ∀ x ∈ [0, 1], ∀ y ∈ [0, 1], |h₁ x y - h₂ x y| ≤ d`
for `0 ≤ d`. -/
theorem dist_le_iff {h₁ h₂ : HeightFun} {d : ℝ} (hd : 0 ≤ d) :
    dist h₁ h₂ ≤ d ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h₁ x y - h₂ x y| ≤ d := by
  rw [dist_def, ContinuousMap.dist_le hd]
  refine ⟨fun H x hx y hy ↦ by simpa [Real.dist_eq] using H (⟨x, hx⟩, ⟨y, hy⟩),
    fun H p ↦ by simpa [Real.dist_eq] using H p.1 p.1.2 p.2 p.2.2⟩

/-- Exact supremum formula `dist h₁ h₂ = sSup {|h₁ x y - h₂ x y| | (x, y) ∈ [0, 1]²}`. -/
theorem dist_eq_sSup (h₁ h₂ : HeightFun) :
    dist h₁ h₂ =
      sSup ((fun p : ℝ × ℝ ↦ |h₁ p.1 p.2 - h₂ p.1 p.2|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  let S := (fun p : ℝ × ℝ ↦ |h₁ p.1 p.2 - h₂ p.1 p.2|) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hne : S.Nonempty := ⟨|h₁ 0 0 - h₂ 0 0|, (0, 0),
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have hbdd : BddAbove S := ⟨dist h₁ h₂, fun _ ⟨p, _, hp⟩ ↦ hp ▸ abs_sub_le_dist h₁ h₂ p.1 p.2⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨p, _, hp⟩ ↦ hp ▸ abs_sub_le_dist h₁ h₂ p.1 p.2)
  have hnonneg : 0 ≤ sSup S :=
    (abs_nonneg (h₁ 0 0 - h₂ 0 0)).trans
      (le_csSup hbdd ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
  rw [dist_le_iff hnonneg]
  intro x hx y hy
  exact le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- **Compactness of `HeightFun`** in the uniform topology, inherited from Arzelà–Ascoli
compactness of bivariate copulas. -/
instance instCompactSpace : CompactSpace HeightFun := by
  rw [← isCompact_univ_iff]
  let sndMap : C(unitInterval × unitInterval, ℝ) := ⟨fun p ↦ (p.2 : ℝ), by fun_prop⟩
  have hrange : Set.range HeightFun.toContinuousMap =
      (fun f : C(unitInterval × unitInterval, ℝ) ↦ sndMap - f) ''
        Set.range Copula.toContinuousMap := by
    ext g
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine ⟨fun ⟨h, hh⟩ ↦ ⟨equivCopula h, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨equivCopula.symm C, ?_⟩⟩
    · ext p
      rw [← hh]
      simp [sndMap, equivCopula_apply]
    · ext p
      rw [← hC]
      rw [toContinuousMap_apply, equivCopula_symm_apply, Set.projIcc_val, Copula.cdf_coe]
      simp [sndMap]
  have hcomp : IsCompact (Set.range HeightFun.toContinuousMap) := by
    rw [hrange]
    exact Copula.isCompact_range_toContinuousMap.image (continuous_const.sub continuous_id)
  rw [isometry_toContinuousMap.isEmbedding.isCompact_iff, Set.image_univ]
  exact hcomp

private lemma measure_frontier_Iic_prod_Iic_eq_zero (μ : Permuton) (x y : ℝ) :
    μ.toMeasure (frontier (Set.Iic x ×ˢ Set.Iic y)) = 0 := by
  rw [frontier_prod_eq]
  have hsub1 : closure (Set.Iic x) ×ˢ frontier (Set.Iic y) ⊆ Set.univ ×ˢ {y} :=
    Set.prod_mono (Set.subset_univ _) (frontier_Iic_subset y)
  have hsub2 : frontier (Set.Iic x) ×ˢ closure (Set.Iic y) ⊆ {x} ×ˢ Set.univ :=
    Set.prod_mono (frontier_Iic_subset x) (Set.subset_univ _)
  exact measure_union_null (measure_mono_null hsub1 (measure_singleton_snd_eq_zero μ y))
    (measure_mono_null hsub2 (measure_singleton_fst_eq_zero μ x))

/-- Continuity of the inverse equivalence `Permuton → HeightFun`. -/
theorem continuous_equivPermuton_symm : Continuous equivPermuton.symm := by
  refine continuous_iff_continuousAt.mpr fun μ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have hpoint : ∀ q : unitInterval × unitInterval,
      ContinuousAt (fun ν : Permuton ↦ equivPermuton.symm ν (q.1 : ℝ) (q.2 : ℝ)) μ := fun q ↦ by
    have hprob : ContinuousAt Permuton.toProbMeasure μ :=
      Permuton.isClosedEmbedding_toProbMeasure.continuous.continuousAt
    have hport : Tendsto
        (fun ν : Permuton ↦
          (ν.toProbMeasure : Measure (ℝ × ℝ)) (Set.Iic (q.1 : ℝ) ×ˢ Set.Iic (q.2 : ℝ)))
        (𝓝 μ) (𝓝 ((μ.toProbMeasure : Measure (ℝ × ℝ))
          (Set.Iic (q.1 : ℝ) ×ˢ Set.Iic (q.2 : ℝ)))) :=
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob
        (by simpa using measure_frontier_Iic_prod_Iic_eq_zero μ q.1 q.2)
    have hreal : Tendsto (fun ν : Permuton ↦ jointCdf ν.toMeasure (q.1 : ℝ) (q.2 : ℝ))
        (𝓝 μ) (𝓝 (jointCdf μ.toMeasure (q.1 : ℝ) (q.2 : ℝ))) := by
      have hport' : Tendsto
          (fun ν : Permuton ↦ ν.toMeasure (Set.Iic (q.1 : ℝ) ×ˢ Set.Iic (q.2 : ℝ)))
          (𝓝 μ) (𝓝 (μ.toMeasure (Set.Iic (q.1 : ℝ) ×ˢ Set.Iic (q.2 : ℝ)))) := by
        simpa only [Permuton.toMeasure_toProbMeasure] using hport
      simpa only [Function.comp_def, jointCdf_def, measureReal_def] using
        (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure _)).comp hport'
    have heq : (fun ν : Permuton ↦ equivPermuton.symm ν (q.1 : ℝ) (q.2 : ℝ)) =
        fun ν : Permuton ↦ (q.2 : ℝ) - jointCdf ν.toMeasure (q.1 : ℝ) (q.2 : ℝ) := by
      ext ν
      have hcdf := (equivPermuton.symm ν).jointCdf_toPermuton q.1.2 q.2.2
      rw [toPermuton_equivPermuton_symm] at hcdf
      linarith
    have heq_μ : (equivPermuton.symm μ).toFun (q.1 : ℝ) (q.2 : ℝ) =
        (q.2 : ℝ) - jointCdf μ.toMeasure (q.1 : ℝ) (q.2 : ℝ) := by
      have hcdf := (equivPermuton.symm μ).jointCdf_toPermuton q.1.2 q.2.2
      rw [toPermuton_equivPermuton_symm] at hcdf
      linarith
    change Tendsto (fun ν : Permuton ↦ (equivPermuton.symm ν).toFun (q.1 : ℝ) (q.2 : ℝ))
      (𝓝 μ) (𝓝 ((equivPermuton.symm μ).toFun (q.1 : ℝ) (q.2 : ℝ)))
    rw [heq, heq_μ]
    exact tendsto_const_nhds.sub hreal
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun q : unitInterval × unitInterval ↦ Metric.ball q (ε / 8))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (by positivity)⟩)
  have hnhds : ∀ q ∈ t,
      {ν : Permuton |
        |equivPermuton.symm ν (q.1 : ℝ) (q.2 : ℝ) -
          equivPermuton.symm μ (q.1 : ℝ) (q.2 : ℝ)| < ε / 4} ∈ 𝓝 μ := fun q _ ↦ by
    have h := (Metric.tendsto_nhds.mp (hpoint q)) (ε / 4) (by positivity)
    simpa only [Real.dist_eq, Filter.Eventually, Filter.mem_mk] using h
  have hbi : (⋂ q ∈ t, {ν : Permuton |
      |equivPermuton.symm ν (q.1 : ℝ) (q.2 : ℝ) -
        equivPermuton.symm μ (q.1 : ℝ) (q.2 : ℝ)| < ε / 4}) ∈ 𝓝 μ :=
    (Filter.biInter_finset_mem t).mpr hnhds
  filter_upwards [hbi] with ν hν
  refine lt_of_le_of_lt ((dist_le_iff (by positivity : 0 ≤ 3 * ε / 4)).mpr fun x hx y hy ↦ ?_)
    (by linarith)
  let p : unitInterval × unitInterval := (⟨x, hx⟩, ⟨y, hy⟩)
  obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (ht_cover (Set.mem_univ p))
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpq
  have hq1 : |x - (q.1 : ℝ)| < ε / 8 := by
    change |((⟨x, hx⟩ : unitInterval) : ℝ) - (q.1 : ℝ)| < ε / 8
    exact hpq.1
  have hq2 : |y - (q.2 : ℝ)| < ε / 8 := by
    change |((⟨y, hy⟩ : unitInterval) : ℝ) - (q.2 : ℝ)| < ε / 8
    exact hpq.2
  have hlip1 := (equivPermuton.symm ν).abs_sub_le_add x q.1 y q.2
  have hlip2 := (equivPermuton.symm μ).abs_sub_le_add q.1 x q.2 y
  rw [abs_sub_comm (q.1 : ℝ) x, abs_sub_comm (q.2 : ℝ) y] at hlip2
  have hmid :
      |equivPermuton.symm ν (q.1 : ℝ) (q.2 : ℝ) -
        equivPermuton.symm μ (q.1 : ℝ) (q.2 : ℝ)| < ε / 4 :=
    Set.mem_iInter₂.mp hν q hqt
  have htri := (abs_add_le
    (equivPermuton.symm ν x y - equivPermuton.symm ν q.1 q.2)
    (equivPermuton.symm ν q.1 q.2 - equivPermuton.symm μ q.1 q.2)).trans
      (add_le_add hlip1 hmid.le)
  have htri2 := (abs_add_le
    ((equivPermuton.symm ν x y - equivPermuton.symm ν q.1 q.2) +
      (equivPermuton.symm ν q.1 q.2 - equivPermuton.symm μ q.1 q.2))
    (equivPermuton.symm μ q.1 q.2 - equivPermuton.symm μ x y)).trans
      (add_le_add htri hlip2)
  have heq_sum : equivPermuton.symm ν x y - equivPermuton.symm μ x y =
      ((equivPermuton.symm ν x y - equivPermuton.symm ν q.1 q.2) +
        (equivPermuton.symm ν q.1 q.2 - equivPermuton.symm μ q.1 q.2)) +
      (equivPermuton.symm μ q.1 q.2 - equivPermuton.symm μ x y) := by ring
  rw [heq_sum]
  exact le_trans htri2 (by linarith)

/-- **Topological homeomorphism `HeightFun ≃ₜ Permuton`** identifying the uniform metric topology on
normalized height functions `𝔉` with the weak topology on permutons. -/
def homeomorphPermuton : HeightFun ≃ₜ Permuton :=
  (Continuous.homeoOfEquivCompactToT2 (f := equivPermuton.symm)
    continuous_equivPermuton_symm).symm

@[simp, grind =]
theorem homeomorphPermuton_apply (h : HeightFun) :
    homeomorphPermuton h = h.toPermuton := rfl

@[simp, grind =]
theorem homeomorphPermuton_symm_apply (μ : Permuton) :
    homeomorphPermuton.symm μ = equivPermuton.symm μ := rfl

end HeightFun

/-! ### 2. Empirical Height Functions and Restricted Height Set `𝔉^{x,y,I}` -/

/-- Normalized empirical height function `h_σ ∈ 𝔉` of a permutation `σ : Equiv.Perm (Fin N)`
(`N ≥ 1`), corresponding under `HeightFun.equivPermuton` to `permPermuton σ`. -/
def permHeightFun {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) : HeightFun :=
  HeightFun.equivPermuton.symm (permPermuton σ)

/-- Definitional unfolding of `permHeightFun`. -/
theorem permHeightFun_def {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    permHeightFun σ = HeightFun.equivPermuton.symm (permPermuton σ) := rfl

@[simp, grind =]
theorem toPermuton_permHeightFun {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    (permHeightFun σ).toPermuton = permPermuton σ :=
  HeightFun.toPermuton_equivPermuton_symm (permPermuton σ)

/-- Corner mass evaluation `permHeightFun σ x y = μ_σ([x, 1] × [0, y])` for `x, y ∈ [0, 1]`. -/
theorem permHeightFun_apply_of_mem {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N))
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    permHeightFun σ x y = (permPermuton σ).toMeasure.real (Set.Icc x 1 ×ˢ Set.Icc 0 y) := by
  rw [← toPermuton_permHeightFun σ]
  exact ((permHeightFun σ).measureReal_Icc_one_prod_zero_toPermuton hx hy).symm

/-- Restricted height function class `𝔉^{x,y,I}`: all `h : HeightFun` that are flat (`rect_vol = 0`)
on every forbidden cell `(u, v)` with `I u v = false`. -/
def restrictedHeightSet {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : Set HeightFun :=
  {h : HeightFun | ∀ u v, I u v = false →
    h (x u.succ) (y v.succ) + h (x u.castSucc) (y v.castSucc) -
      h (x u.succ) (y v.castSucc) - h (x u.castSucc) (y v.succ) = 0}

/-- Definitional unfolding of `restrictedHeightSet`. -/
theorem restrictedHeightSet_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) :
    restrictedHeightSet x y I =
      {h : HeightFun | ∀ u v, I u v = false →
        h (x u.succ) (y v.succ) + h (x u.castSucc) (y v.castSucc) -
          h (x u.succ) (y v.castSucc) - h (x u.castSucc) (y v.succ) = 0} := rfl

@[simp, grind =]
theorem mem_restrictedHeightSet {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} {h : HeightFun} :
    h ∈ restrictedHeightSet x y I ↔
      ∀ u v, I u v = false →
        h (x u.succ) (y v.succ) + h (x u.castSucc) (y v.castSucc) -
          h (x u.succ) (y v.castSucc) - h (x u.castSucc) (y v.succ) = 0 := Iff.rfl

private lemma continuous_eval_heightFun (a b : ℝ) : Continuous (fun h : HeightFun ↦ h a b) :=
  continuous_iff_continuousAt.mpr fun h₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun h hh ↦ (HeightFun.abs_sub_le_dist h h₀ a b).trans_lt hh⟩

/-- `restrictedHeightSet x y I` is closed in `HeightFun`. -/
theorem isClosed_restrictedHeightSet {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : IsClosed (restrictedHeightSet x y I) := by
  have heq : restrictedHeightSet x y I =
      ⋂ (u : Fin k) (v : Fin l) (_ : I u v = false),
        {h : HeightFun |
          h (x u.succ) (y v.succ) + h (x u.castSucc) (y v.castSucc) -
            h (x u.succ) (y v.castSucc) - h (x u.castSucc) (y v.succ) = 0} := by
    ext h; simp [restrictedHeightSet]
  rw [heq]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq
    ((((continuous_eval_heightFun _ _).add (continuous_eval_heightFun _ _)).sub
      (continuous_eval_heightFun _ _)).sub (continuous_eval_heightFun _ _))
    continuous_const

/-- `restrictedHeightSet x y I` is compact in the uniform topology. -/
theorem isCompact_restrictedHeightSet {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) : IsCompact (restrictedHeightSet x y I) :=
  (isClosed_restrictedHeightSet x y I).isCompact

/-- Permuton cell-mass characterization of `restrictedHeightSet`: `h ∈ 𝔉^{x,y,I}` if and only if
`μ_h(cellIcc x y u v) = 0` whenever `I u v = false`. -/
theorem mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero {k l : ℕ}
    (x : UnitGrid k) (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool) (h : HeightFun) :
    h ∈ restrictedHeightSet x y I ↔
      ∀ u v, I u v = false → h.toPermuton.toMeasure (cellIcc x y u v) = 0 := by
  rw [mem_restrictedHeightSet]
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  have hx0 := (x.mem_Icc_zero_one u.castSucc).1
  have hx1 := (x.mem_Icc_zero_one u.succ).2
  have hxu : x u.castSucc ≤ x u.succ := (x.strictMono u.castSucc_lt_succ).le
  have hy0 := (y.mem_Icc_zero_one v.castSucc).1
  have hy1 := (y.mem_Icc_zero_one v.succ).2
  have hyv : y v.castSucc ≤ y v.succ := (y.strictMono v.castSucc_lt_succ).le
  have hrect := h.measureReal_rect_toPermuton hx0 hxu hx1 hy0 hyv hy1
  rw [← cellIcc_def] at hrect
  have hfin : h.toPermuton.toMeasure (cellIcc x y u v) ≠ ⊤ := measure_ne_top _ _
  rw [← measureReal_eq_zero_iff (h := hfin), hrect]
  exact ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma volume_Icc_inter_Icc_disjoint {k : ℕ} (x : UnitGrid k) {u₁ u₂ : Fin k}
    (hne : u₁ ≠ u₂) :
    volume (Set.Icc (x u₁.castSucc) (x u₁.succ) ∩ Set.Icc (x u₂.castSucc) (x u₂.succ)) = 0 := by
  rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (min_le_left _ _).trans
      ((x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans
      ((x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans (le_max_left _ _))

/-- Piecewise-constant block measure assigning mass `B u v` uniformly across `cellIcc x y u v`. -/
def blockMeasure {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (B : Matrix (Fin k) (Fin l) ℝ) :
    Measure (ℝ × ℝ) :=
  ∑ u : Fin k, ∑ v : Fin l,
    ENNReal.ofReal (B u v / (x.step u * y.step v)) • volume.restrict (cellIcc x y u v)

/-- Definitional unfolding of `blockMeasure`. -/
theorem blockMeasure_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (B : Matrix (Fin k) (Fin l) ℝ) :
    blockMeasure x y B =
      ∑ u : Fin k, ∑ v : Fin l,
        ENNReal.ofReal (B u v / (x.step u * y.step v)) • volume.restrict (cellIcc x y u v) := rfl

/-- If `B` has nonnegative entries, row sums `x.step`, and column sums `y.step`, then
`blockMeasure x y B` is a permuton. -/
theorem isPermuton_blockMeasure {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    {B : Matrix (Fin k) (Fin l) ℝ} (hB0 : ∀ u v, 0 ≤ B u v)
    (hrow : ∀ u, ∑ v, B u v = x.step u) (hcol : ∀ v, ∑ u, B u v = y.step v) :
    IsPermuton (blockMeasure x y B) := by
  let μ := blockMeasure x y B
  have hcell_vol : ∀ u v, volume (cellIcc x y u v) =
      ENNReal.ofReal (x.step u * y.step v) := fun u v ↦ by
    rw [cellIcc_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    change ENNReal.ofReal (x.step u) * ENNReal.ofReal (y.step v) =
      ENNReal.ofReal (x.step u * y.step v)
    rw [← ENNReal.ofReal_mul (x.step_pos u).le]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, blockMeasure, finset_sum_measure_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hcell_vol]
    have hterm : ∀ u v, ENNReal.ofReal (B u v / (x.step u * y.step v)) *
        ENNReal.ofReal (x.step u * y.step v) = ENNReal.ofReal (B u v) := fun u v ↦ by
      have hxy : 0 < x.step u * y.step v := mul_pos (x.step_pos u) (y.step_pos v)
      rw [← ENNReal.ofReal_mul (div_nonneg (hB0 u v) hxy.le), div_mul_cancel₀ _ hxy.ne']
    simp_rw [hterm]
    have hrow_enn : ∀ u, (∑ v, ENNReal.ofReal (B u v)) = ENNReal.ofReal (x.step u) := fun u ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hB0 u v, hrow u]
    simp_rw [hrow_enn]
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ (x.step_pos u).le, x.sum_step_eq_one,
      ENNReal.ofReal_one]
  have hsupp : μ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp only [μ, blockMeasure, finset_sum_measure_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc).compl]
    have hempty : ∀ u v, (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ ∩ cellIcc x y u v = ∅ :=
      fun u v ↦ Set.eq_empty_of_forall_notMem fun p ⟨hc, hp⟩ ↦ hc
        ⟨⟨(x.mem_Icc_zero_one u.castSucc).1.trans hp.1.1,
          hp.1.2.trans (x.mem_Icc_zero_one u.succ).2⟩,
         ⟨(y.mem_Icc_zero_one v.castSucc).1.trans hp.2.1,
          hp.2.2.trans (y.mem_Icc_zero_one v.succ).2⟩⟩
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hempty u v, measure_empty, mul_zero]
  rw [@isPermuton_iff_strip μ hprob hsupp]
  have hsum_interval : ∀ (m : ℕ) (z : UnitGrid m) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      ∑ u : Fin m, volume.real (Set.Icc a b ∩ Set.Icc (z u.castSucc) (z u.succ)) = b - a := by
    intro m z a b ha hab hb
    have hunion : (⋃ u : Fin m, Set.Icc a b ∩ Set.Icc (z u.castSucc) (z u.succ)) =
        Set.Icc a b := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
      let S := Finset.univ.filter fun u : Fin (m + 1) ↦ z u ≤ t
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ 0, by rw [z.apply_zero]; exact ha.trans ht.1⟩⟩
      by_cases ht1 : t = 1
      · have hm : 0 < m := z.pos_len
        let u : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        have hsucc : u.succ = Fin.last m := Fin.ext (Nat.sub_add_cancel hm)
        exact ⟨u, ht, by rw [ht1, ← z.apply_last]; exact z.monotone (Fin.le_last _),
          by rw [ht1, hsucc, z.apply_last]⟩
      · have ht_lt1 : t < 1 := lt_of_le_of_ne (ht.2.trans hb) ht1
        let w := S.max' hSne
        have hw_le : z w ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hw_ne_last : w ≠ Fin.last m := fun h ↦ by
          rw [h, z.apply_last] at hw_le; linarith
        let u : Fin m := ⟨w.val, lt_of_le_of_ne (Fin.le_last w) (Fin.val_ne_of_ne hw_ne_last)⟩
        have hcast : u.castSucc = w := Fin.ext rfl
        refine ⟨u, ht, hcast ▸ hw_le, ?_⟩
        by_contra hgt
        have hmem_succ : u.succ ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hgt⟩
        have hle_max : u.succ ≤ w := Finset.le_max' S u.succ hmem_succ
        change w.val + 1 ≤ w.val at hle_max; omega
    have hdisj : Pairwise fun u₁ u₂ : Fin m ↦
        AEDisjoint volume (Set.Icc a b ∩ Set.Icc (z u₁.castSucc) (z u₁.succ))
          (Set.Icc a b ∩ Set.Icc (z u₂.castSucc) (z u₂.succ)) := fun u₁ u₂ hne ↦ by
      refine measure_mono_null (fun t hmem ↦ ?_) (volume_Icc_inter_Icc_disjoint z hne)
      exact ⟨hmem.1.2, hmem.2.2⟩
    have hmeas : ∀ u : Fin m, MeasurableSet (Set.Icc a b ∩ Set.Icc (z u.castSucc) (z u.succ)) :=
      fun _ ↦ measurableSet_Icc.inter measurableSet_Icc
    have hv := measure_iUnion₀ (μ := volume) hdisj fun u ↦ (hmeas u).nullMeasurableSet
    rw [hunion, tsum_fintype, Real.volume_Icc] at hv
    have hfin : ∀ u ∈ (Finset.univ : Finset (Fin m)),
        volume (Set.Icc a b ∩ Set.Icc (z u.castSucc) (z u.succ)) ≠ ⊤ := fun u _ ↦
      ((measure_mono Set.inter_subset_left).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    have hreal := congrArg ENNReal.toReal hv
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_sum hfin] at hreal
    exact hreal.symm
  refine ⟨fun a b ha hab hb ↦ ?_, fun a b ha hab hb ↦ ?_⟩
  · have hfin_all : ∀ u ∈ (Finset.univ : Finset (Fin k)),
        (∑ v : Fin l, (ENNReal.ofReal (B u v / (x.step u * y.step v)) •
          volume.restrict (cellIcc x y u v)) (Set.Icc a b ×ˢ Set.Icc 0 1)) ≠ ⊤ := fun u _ ↦ by
      refine ENNReal.sum_ne_top.mpr fun v _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_right).trans_lt (by rw [hcell_vol]; simp)).ne
    rw [measureReal_def]
    simp only [μ, blockMeasure, finset_sum_measure_apply]
    rw [ENNReal.toReal_sum hfin_all]
    have hu_eq : ∀ u : Fin k,
        (∑ v : Fin l, (ENNReal.ofReal (B u v / (x.step u * y.step v)) •
          volume.restrict (cellIcc x y u v)) (Set.Icc a b ×ˢ Set.Icc 0 1)).toReal =
        volume.real (Set.Icc a b ∩ Set.Icc (x u.castSucc) (x u.succ)) := fun u ↦ by
      rw [ENNReal.toReal_sum fun v _ ↦ by
        rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((measure_mono Set.inter_subset_right).trans_lt (by rw [hcell_vol]; simp)).ne]
      have hv_eq : ∀ v : Fin l,
          ((ENNReal.ofReal (B u v / (x.step u * y.step v)) •
            volume.restrict (cellIcc x y u v)) (Set.Icc a b ×ˢ Set.Icc 0 1)).toReal =
          (B u v / x.step u) *
            volume.real (Set.Icc a b ∩ Set.Icc (x u.castSucc) (x u.succ)) := fun v ↦ by
        have hxy : 0 < x.step u * y.step v := mul_pos (x.step_pos u) (y.step_pos v)
        have hyv_inter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (y v.castSucc) (y v.succ) =
            Set.Icc (y v.castSucc) (y v.succ) :=
          Set.inter_eq_right.mpr (Set.Icc_subset_Icc (y.mem_Icc_zero_one v.castSucc).1
            (y.mem_Icc_zero_one v.succ).2)
        rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), cellIcc_def,
          Set.prod_inter_prod, hyv_inter, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Icc, ← UnitGrid.step_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (div_nonneg (hB0 u v) hxy.le),
          ENNReal.toReal_ofReal (y.step_pos v).le, ← measureReal_def]
        have hys_ne : y.step v ≠ 0 := (y.step_pos v).ne'
        have hxs_ne : x.step u ≠ 0 := (x.step_pos u).ne'
        field_simp [hys_ne, hxs_ne]
      simp_rw [hv_eq, ← Finset.sum_mul, ← Finset.sum_div, hrow u,
        div_self (x.step_pos u).ne', one_mul]
    simp_rw [hu_eq]
    exact hsum_interval k x a b ha hab hb
  · have hfin_all : ∀ u ∈ (Finset.univ : Finset (Fin k)),
        (∑ v : Fin l, (ENNReal.ofReal (B u v / (x.step u * y.step v)) •
          volume.restrict (cellIcc x y u v)) (Set.Icc 0 1 ×ˢ Set.Icc a b)) ≠ ⊤ := fun u _ ↦ by
      refine ENNReal.sum_ne_top.mpr fun v _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Set.inter_subset_right).trans_lt (by rw [hcell_vol]; simp)).ne
    rw [measureReal_def]
    simp only [μ, blockMeasure, finset_sum_measure_apply]
    rw [ENNReal.toReal_sum hfin_all]
    have hu_eq : ∀ u : Fin k,
        (∑ v : Fin l, (ENNReal.ofReal (B u v / (x.step u * y.step v)) •
          volume.restrict (cellIcc x y u v)) (Set.Icc 0 1 ×ˢ Set.Icc a b)).toReal =
        ∑ v : Fin l, (B u v / y.step v) *
          volume.real (Set.Icc a b ∩ Set.Icc (y v.castSucc) (y v.succ)) := fun u ↦ by
      rw [ENNReal.toReal_sum fun v _ ↦ by
        rw [smul_apply, smul_eq_mul,
          Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((measure_mono Set.inter_subset_right).trans_lt (by rw [hcell_vol]; simp)).ne]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hxy : 0 < x.step u * y.step v := mul_pos (x.step_pos u) (y.step_pos v)
      have hxu_inter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (x u.castSucc) (x u.succ) =
          Set.Icc (x u.castSucc) (x u.succ) :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc (x.mem_Icc_zero_one u.castSucc).1
          (x.mem_Icc_zero_one u.succ).2)
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), cellIcc_def,
        Set.prod_inter_prod, hxu_inter, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, ← UnitGrid.step_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (hB0 u v) hxy.le),
        ENNReal.toReal_ofReal (x.step_pos u).le, ← measureReal_def]
      have hys_ne : y.step v ≠ 0 := (y.step_pos v).ne'
      have hxs_ne : x.step u ≠ 0 := (x.step_pos u).ne'
      field_simp [hys_ne, hxs_ne]
    simp_rw [hu_eq]
    rw [Finset.sum_comm]
    have hv_sum : ∀ v : Fin l,
        (∑ u : Fin k, (B u v / y.step v) *
          volume.real (Set.Icc a b ∩ Set.Icc (y v.castSucc) (y v.succ))) =
        volume.real (Set.Icc a b ∩ Set.Icc (y v.castSucc) (y v.succ)) := fun v ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_div, hcol v, div_self (y.step_pos v).ne', one_mul]
    simp_rw [hv_sum]
    exact hsum_interval l y a b ha hab hb

/-- Non-degeneracy of `(x, y, I)` implies that `restrictedHeightSet x y I` is nonempty (witnessed by
the piecewise-bilinear height function of `blockMeasure x y B`). -/
theorem nonempty_restrictedHeightSet_of_isNonDegenerate {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (hnd : IsNonDegenerate x.toRealGrid y.toRealGrid I) :
    (restrictedHeightSet x y I).Nonempty := by
  obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
  let μ : Permuton := ⟨blockMeasure x y B, isPermuton_blockMeasure x y hB0 hrow hcol⟩
  refine ⟨HeightFun.equivPermuton.symm μ, ?_⟩
  rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero, HeightFun.toPermuton_equivPermuton_symm]
  intro u v hI_false
  change blockMeasure x y B (cellIcc x y u v) = 0
  simp only [blockMeasure, finset_sum_measure_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
  by_cases huv : (u', v') = (u, v)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
    have hB_zero : B u' v' = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ Bool.false_ne_true (hI_false ▸ (hBpos u' v').mp hp))
        (hB0 u' v')
    simp [hB_zero]
  · have hm : MeasurableSet (cellIcc x y u v) := measurableSet_Icc.prod measurableSet_Icc
    change ENNReal.ofReal (B u' v' / (x.step u' * y.step v')) *
        (volume.restrict (cellIcc x y u' v')) (cellIcc x y u v) = 0
    rw [Measure.restrict_apply hm, Set.inter_comm, cellIcc_def, cellIcc_def,
      Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
    by_cases hu : u' = u
    · subst hu
      have hv : v ≠ v' := fun h ↦ huv (Prod.ext rfl h.symm)
      rw [volume_Icc_inter_Icc_disjoint y hv.symm, mul_zero, mul_zero]
    · rw [volume_Icc_inter_Icc_disjoint x hu, zero_mul, mul_zero]

/-- Exact bridge between discrete restricted permutations and `restrictedHeightSet`: under the
asymptotic grid rescaling `X_u = (M n) x_u` and `Y_v = (M n) y_v`, `permHeightFun σ` belongs to
`restrictedHeightSet` if and only if `σ` is restricted by `Ω^{X,Y,I}`. -/
theorem permHeightFun_mem_restrictedHeightSet_iff {k l : ℕ} (x : RationalUnitGrid k)
    (y : RationalUnitGrid l) (I : Matrix (Fin k) (Fin l) Bool) (M n : ℕ) (hMn : 0 < M * n)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    [NeZero (M * n)] (σ : Equiv.Perm (Fin (M * n))) :
    permHeightFun σ ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I ↔
      IsRestrictedPerm (x.toDiscreteGrid M n hMn hx_div) (y.toDiscreteGrid M n hMn hy_div) I σ := by
  let N := M * n
  let X := x.toDiscreteGrid M n hMn hx_div
  let Y := y.toDiscreteGrid M n hMn hy_div
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hMn
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero, toPermuton_permHeightFun,
    permPermuton_eq_empiricalPermuton_symm, toMeasure_empiricalPermuton]
  have hcell_inter : ∀ (m : Fin N) (u : Fin k) (v : Fin l),
      volume (cellIcc x.toUnitGrid y.toUnitGrid u v ∩ empiricalCell N (σ m) m) =
        if u = X.blockOf (σ m) ∧ v = Y.blockOf m then
          ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal (N : ℝ)⁻¹
        else 0 := fun m u v ↦ by
    have hxX : ∀ w : Fin (k + 1), x.toUnitGrid w = (X w : ℝ) / N := fun w ↦ by
      have hc := x.coe_toDiscreteGrid_apply M n hMn hx_div w
      have hc' : (X w : ℝ) = (N : ℝ) * x.toUnitGrid w := by
        simp [X, N, Nat.cast_mul, hc]
      field_simp [hN_ne]; linarith
    have hyY : ∀ w : Fin (l + 1), y.toUnitGrid w = (Y w : ℝ) / N := fun w ↦ by
      have hc := y.coe_toDiscreteGrid_apply M n hMn hy_div w
      have hc' : (Y w : ℝ) = (N : ℝ) * y.toUnitGrid w := by
        simp [Y, N, Nat.cast_mul, hc]
      field_simp [hN_ne]; linarith
    by_cases huv : u = X.blockOf (σ m) ∧ v = Y.blockOf m
    · rw [ite_eq_left huv]
      have hsub : empiricalCell N (σ m) m ⊆ cellIcc x.toUnitGrid y.toUnitGrid u v := by
        obtain ⟨hu1, hu2⟩ := huv.1 ▸ X.mem_blockOf (σ m)
        obtain ⟨hv1, hv2⟩ := huv.2 ▸ Y.mem_blockOf m
        rw [empiricalCell_def, cellIcc_def, hxX, hxX, hyY, hyY]
        refine Set.prod_mono (Set.Icc_subset_Icc ?_ ?_) (Set.Icc_subset_Icc ?_ ?_)
        · exact div_le_div_of_nonneg_right (by exact_mod_cast hu1) hN_pos.le
        · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hu2) hN_pos.le
        · exact div_le_div_of_nonneg_right (by exact_mod_cast hv1) hN_pos.le
        · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hv2) hN_pos.le
      rw [Set.inter_eq_right.mpr hsub, volume_empiricalCell]
    · rw [ite_eq_right huv, cellIcc_def, empiricalCell_def,
        Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
      by_cases hu : u = X.blockOf (σ m)
      · have hv : v ≠ Y.blockOf m := fun hv ↦ huv ⟨hu, hv⟩
        have hv0 : volume (Set.Icc (y.toUnitGrid v.castSucc) (y.toUnitGrid v.succ) ∩
            Set.Icc ((m : ℝ) / N) (((m : ℝ) + 1) / N)) = 0 := by
          rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos, hyY, hyY]
          obtain ⟨hb1, hb2⟩ := Y.mem_blockOf m
          rcases lt_or_gt_of_ne hv with hlt | hlt
          · have hle : Y v.succ ≤ Y (Y.blockOf m).castSucc :=
              Y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hle' : (Y v.succ : ℝ) / N ≤ (m : ℝ) / N :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle.trans hb1) hN_pos.le
            exact (min_le_left _ _).trans (hle'.trans (le_max_right _ _))
          · have hle : Y (Y.blockOf m).succ ≤ Y v.castSucc :=
              Y.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hle' : ((m : ℝ) + 1) / N ≤ (Y v.castSucc : ℝ) / N :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast (Nat.succ_le_of_lt hb2).trans hle) hN_pos.le
            exact (min_le_right _ _).trans (hle'.trans (le_max_left _ _))
        rw [hv0, mul_zero]
      · have hu0 : volume (Set.Icc (x.toUnitGrid u.castSucc) (x.toUnitGrid u.succ) ∩
            Set.Icc ((σ m : ℝ) / N) (((σ m : ℝ) + 1) / N)) = 0 := by
          rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos, hxX, hxX]
          obtain ⟨hb1, hb2⟩ := X.mem_blockOf (σ m)
          rcases lt_or_gt_of_ne hu with hlt | hlt
          · have hle : X u.succ ≤ X (X.blockOf (σ m)).castSucc :=
              X.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hle' : (X u.succ : ℝ) / N ≤ (σ m : ℝ) / N :=
              div_le_div_of_nonneg_right (by exact_mod_cast hle.trans hb1) hN_pos.le
            exact (min_le_left _ _).trans (hle'.trans (le_max_right _ _))
          · have hle : X (X.blockOf (σ m)).succ ≤ X u.castSucc :=
              X.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
            have hle' : ((σ m : ℝ) + 1) / N ≤ (X u.castSucc : ℝ) / N :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast (Nat.succ_le_of_lt hb2).trans hle) hN_pos.le
            exact (min_le_right _ _).trans (hle'.trans (le_max_left _ _))
        rw [hu0, zero_mul]
  rw [isRestrictedPerm_iff]
  refine ⟨fun H m ↦ ?_, fun H u v hIfalse ↦ ?_⟩
  · by_contra hnot
    have hIfalse : I (X.blockOf (σ m)) (Y.blockOf m) = false := Bool.eq_false_iff.mpr hnot
    have hzero := H (X.blockOf (σ m)) (Y.blockOf m) hIfalse
    rw [empiricalPermutonMeasure_def, finset_sum_measure_apply, Finset.sum_eq_zero_iff] at hzero
    have hm_zero := hzero (σ m) (Finset.mem_univ _)
    rw [smul_apply, smul_eq_mul, cellIcc_def,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      ← cellIcc_def] at hm_zero
    have heq_cell : empiricalCell N (σ m) (σ.symm (σ m)) = empiricalCell N (σ m) m := by simp
    rw [heq_cell, hcell_inter m (X.blockOf (σ m)) (Y.blockOf m)] at hm_zero
    simp only [and_self, ↓reduceIte] at hm_zero
    rw [← mul_assoc, ← ENNReal.ofReal_mul hN_pos.le, mul_inv_cancel₀ hN_ne, ENNReal.ofReal_one,
      one_mul, ENNReal.ofReal_eq_zero] at hm_zero
    linarith [inv_pos.mpr hN_pos]
  · rw [empiricalPermutonMeasure_def, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let m := σ.symm i
    have hi : i = σ m := (σ.apply_symm_apply i).symm
    rw [smul_apply, smul_eq_mul, cellIcc_def,
      Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
      ← cellIcc_def, hi, σ.symm_apply_apply, hcell_inter m u v]
    have hne : ¬ (u = X.blockOf (σ m) ∧ v = Y.blockOf m) := by
      rintro ⟨rfl, rfl⟩
      exact Bool.false_ne_true (hIfalse.symm.trans (H m))
    simp [hne]

end Papers.arxiv_2408_14446
