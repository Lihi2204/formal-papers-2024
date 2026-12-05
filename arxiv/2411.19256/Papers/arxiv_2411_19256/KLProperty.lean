module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kurdyka–Łojasiewicz Property, Power Desingularizers, and Discrete KL Recurrences

This module formalizes Definition 2.1 (`\label{Def:KL-property}`) of
`NMG.tex`, the power desingularizer family `χ(t) = κ t ^ θ`,
its exact bridge to `VariationalAnalysis.HasLocalSubdiffKLAt` and `TauCeti.lojasiewiczProfile`,
and the shared discrete KL recurrence lemmas (both unit-stride and stride-`s` forms) used in the
convergence-rate theorems for average and max nonmonotone proximal gradient methods, proved under
standard Lean axioms.

## Main declarations

- **KL desingularization functions and KL property**:
  - `Papers.«arxiv-2411.19256».IsKLDesingularizer`, `IsKLDesingularizer.isDesingularizingOn`,
    `IsKLDesingularizer.strictMonoOn`, `IsKLDesingularizer.mono`,
    `IsKLDesingularizer.deriv_mul_sub_le_sub`,
  - `Papers.«arxiv-2411.19256».HasKLPropertyWith`, `Papers.«arxiv-2411.19256».HasKLPropertyAt`,
    `HasKLPropertyWith.one_le_deriv_mul_infDist`, `HasKLPropertyWith.one_le_deriv_mul_norm`,
    `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`.
- **Power desingularizers**:
  - `Papers.«arxiv-2411.19256».powerDesingularizer`, `powerDesingularizer_of_nonneg`,
    `deriv_powerDesingularizer`, `isKLDesingularizer_powerDesingularizer`,
    `powerDesingularizer_eq_lojasiewiczProfile`.
- **Discrete KL rate recurrences**:
  - `rpow_sub_succ_rate_gt_one`, `rpow_sub_stride_rate_gt_one`,
    `convergesRLinearlyTo_of_stride_contraction`, `exists_eq_zero_of_stride_step_lower`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Section 2, Definition 2.1 (`\label{Def:KL-property}`, lines 366–389): `IsKLDesingularizer`,
  `HasKLPropertyWith`, `HasKLPropertyAt`, `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`,
  `powerDesingularizer`, `isKLDesingularizer_powerDesingularizer`.
- Discrete KL rate recurrences supporting Theorems 3.10 and 4.10 (`\label{Thm:Rate-of-Conv}`,
  `\label{Thm:maxRate-of-Conv}`): `rpow_sub_succ_rate_gt_one`, `rpow_sub_stride_rate_gt_one`,
  `convergesRLinearlyTo_of_stride_contraction`, `exists_eq_zero_of_stride_step_lower`.

-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2411_19256

/-! ### 1. Kurdyka–Łojasiewicz Desingularization Functions and KL Property -/

section KLProperty

/-- A function `χ : ℝ → ℝ` is a *KL desingularization function* on `[0, η]` if `0 < η`, `χ` is
continuous, concave, and nonnegative on `[0, η]`, `C¹` on `(0, η)`, satisfies `χ 0 = 0`, and has
strictly positive derivative on `(0, η)`. -/
def IsKLDesingularizer (η : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < η ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
    (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧ ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧
    χ 0 = 0 ∧ ∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t

/-- Definitional unfolding of `IsKLDesingularizer`. -/
theorem isKLDesingularizer_def (η : ℝ) (χ : ℝ → ℝ) :
    IsKLDesingularizer η χ =
      (0 < η ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
        (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧ ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧
        χ 0 = 0 ∧ ∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t) := by rfl

/-- Simplification characterization of `IsKLDesingularizer`. -/
@[simp, grind =]
theorem isKLDesingularizer_iff {η : ℝ} {χ : ℝ → ℝ} :
    IsKLDesingularizer η χ ↔
      0 < η ∧ ContinuousOn χ (Set.Icc 0 η) ∧ ConcaveOn ℝ (Set.Icc 0 η) χ ∧
        (∀ t ∈ Set.Icc 0 η, 0 ≤ χ t) ∧ ContDiffOn ℝ 1 χ (Set.Ioo 0 η) ∧
        χ 0 = 0 ∧ ∀ t ∈ Set.Ioo 0 η, 0 < deriv χ t := by rfl

namespace IsKLDesingularizer

/-- Positivity of the horizon `η`. -/
theorem eta_pos {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) : 0 < η := by exact h.1

/-- Continuity of `χ` on `Set.Icc 0 η`. -/
theorem continuousOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ContinuousOn χ (Set.Icc 0 η) := by exact h.2.1

/-- Concavity of `χ` on `Set.Icc 0 η`. -/
theorem concaveOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ConcaveOn ℝ (Set.Icc 0 η) χ := by exact h.2.2.1

/-- Nonnegativity of `χ` on `Set.Icc 0 η`. -/
theorem nonneg {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ} (ht : t ∈ Set.Icc 0 η) :
    0 ≤ χ t := by exact h.2.2.2.1 t ht

/-- `C¹` regularity of `χ` on `Set.Ioo 0 η`. -/
theorem contDiffOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    ContDiffOn ℝ 1 χ (Set.Ioo 0 η) := by exact h.2.2.2.2.1

/-- Vanishing of `χ` at `0`. -/
theorem map_zero {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) : χ 0 = 0 := by
  exact h.2.2.2.2.2.1

/-- Strict positivity of `deriv χ` on `Set.Ioo 0 η`. -/
theorem deriv_pos {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : 0 < deriv χ t := by exact h.2.2.2.2.2.2 t ht

/-- Differentiability of `χ` at every point of `Set.Ioo 0 η`. -/
theorem differentiableAt {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 η) : DifferentiableAt ℝ χ t :=
  ((h.contDiffOn t ht).differentiableWithinAt one_ne_zero).differentiableAt
    (isOpen_Ioo.mem_nhds ht)

/-- Every `IsKLDesingularizer η χ` on `[0, η]` restricts to `TauCeti.IsDesingularizingOn η χ` on
`[0, η)`. -/
theorem isDesingularizingOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    TauCeti.IsDesingularizingOn η χ :=
  ⟨h.eta_pos, h.map_zero, h.continuousOn.mono Ico_subset_Icc_self,
    h.concaveOn.subset Ico_subset_Icc_self (convex_Ico 0 η),
    fun _ ht ↦ ⟨h.differentiableAt ht, h.deriv_pos ht⟩⟩

/-- Strict monotonicity of a KL desingularizer on the closed interval `Set.Icc 0 η`. -/
theorem strictMonoOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    StrictMonoOn χ (Set.Icc 0 η) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 η) h.continuousOn ?_
  rw [interior_Icc]
  exact fun _ ht ↦ h.deriv_pos ht

/-- Monotonicity of a KL desingularizer on `Set.Icc 0 η`. -/
theorem monoOn {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) :
    MonotoneOn χ (Set.Icc 0 η) :=
  h.strictMonoOn.monotoneOn

/-- Strict positivity of `χ t` for `t ∈ Set.Ioc 0 η`. -/
theorem pos {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {t : ℝ} (ht : t ∈ Set.Ioc 0 η) :
    0 < χ t := by
  rw [← h.map_zero]
  exact h.strictMonoOn ⟨le_rfl, h.eta_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- Restriction of a KL desingularizer to any smaller positive horizon `0 < η' ≤ η`. -/
theorem mono {η η' : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) (hη' : 0 < η')
    (hle : η' ≤ η) : IsKLDesingularizer η' χ := by
  exact ⟨hη', h.continuousOn.mono (Icc_subset_Icc_right hle),
    h.concaveOn.subset (Icc_subset_Icc_right hle) (convex_Icc 0 η'),
    fun _ ht ↦ h.nonneg (Icc_subset_Icc_right hle ht),
    h.contDiffOn.mono (Ioo_subset_Ioo_right hle), h.map_zero,
    fun _ ht ↦ h.deriv_pos (Ioo_subset_Ioo_right hle ht)⟩

/-- Concave tangent inequality on `[0, η)` for `0 ≤ a ≤ b < η` and `0 < b`:
`deriv χ b * (b - a) ≤ χ b - χ a`. -/
theorem deriv_mul_sub_le_sub {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) (hbη : b < η) :
    deriv χ b * (b - a) ≤ χ b - χ a :=
  h.isDesingularizingOn.mul_sub_le_sub ha hab hbη hb0

/-- Two-sided concave tangent inequality on `[0, η]`: for any `a ∈ Set.Icc 0 η` and
`b ∈ Set.Ioo 0 η`, `deriv χ b * (b - a) ≤ χ b - χ a`. -/
theorem deriv_mul_sub_le_sub_of_mem_Icc {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 η) (hb : b ∈ Set.Ioo 0 η) :
    deriv χ b * (b - a) ≤ χ b - χ a := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact h.deriv_mul_sub_le_sub ha.1 hlt.le hb.1 hb.2
  · simp
  · have hslope := h.concaveOn.slope_le_deriv ⟨hb.1.le, hb.2.le⟩ ha hgt (h.differentiableAt hb)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hslope
    linarith

/-- Continuity at `0` from the right: if `u k → 0` with `u k ∈ Set.Icc 0 η` eventually, then
`χ (u k) → 0`. -/
theorem tendsto_zero_of_tendsto_Icc {η : ℝ} {χ : ℝ → ℝ} (h : IsKLDesingularizer η χ)
    {u : ℕ → ℝ} (hu_mem : ∀ᶠ k in atTop, u k ∈ Set.Icc 0 η)
    (hu_lim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ χ (u k)) atTop (𝓝 0) := by
  have hcont : ContinuousWithinAt χ (Set.Icc 0 η) 0 := h.continuousOn 0 ⟨le_rfl, h.eta_pos.le⟩
  rw [← h.map_zero]
  exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_mem)

end IsKLDesingularizer

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Explicit-parameter Kurdyka–Łojasiewicz property of `q : X → EReal` at `xStar : X` with horizon
`η > 0`, neighborhood `U ∈ nhds xStar`, and desingularizer `χ : ℝ → ℝ`: `∂q(xStar)` is nonempty,
`IsKLDesingularizer η χ` holds, and for every `x ∈ U` with finite value
`(q xStar).toReal < (q x).toReal < (q xStar).toReal + η`,
`1 ≤ deriv χ ((q x).toReal - (q xStar).toReal) * extInfDist 0 (innerLimitingSubdiff q x)` in
`EReal`. -/
def HasKLPropertyWith (q : X → EReal) (xStar : X) (η : ℝ) (U : Set X) (χ : ℝ → ℝ) : Prop :=
  (VariationalAnalysis.innerLimitingSubdiff q xStar).Nonempty ∧ U ∈ 𝓝 xStar ∧
    IsKLDesingularizer η χ ∧
    ∀ x ∈ U, q x ≠ ⊥ → q x ≠ ⊤ → (q xStar).toReal < (q x).toReal →
      (q x).toReal < (q xStar).toReal + η →
      (1 : EReal) ≤ ((deriv χ ((q x).toReal - (q xStar).toReal) : ℝ) : EReal) *
        extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff q x)

/-- Definitional unfolding of `HasKLPropertyWith`. -/
theorem hasKLPropertyWith_def (q : X → EReal) (xStar : X) (η : ℝ) (U : Set X) (χ : ℝ → ℝ) :
    HasKLPropertyWith q xStar η U χ =
      ((VariationalAnalysis.innerLimitingSubdiff q xStar).Nonempty ∧ U ∈ 𝓝 xStar ∧
        IsKLDesingularizer η χ ∧
        ∀ x ∈ U, q x ≠ ⊥ → q x ≠ ⊤ → (q xStar).toReal < (q x).toReal →
          (q x).toReal < (q xStar).toReal + η →
          (1 : EReal) ≤ ((deriv χ ((q x).toReal - (q xStar).toReal) : ℝ) : EReal) *
            extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff q x)) := by rfl

/-- Simplification characterization of `HasKLPropertyWith`. -/
@[simp, grind =]
theorem hasKLPropertyWith_iff {q : X → EReal} {xStar : X} {η : ℝ} {U : Set X} {χ : ℝ → ℝ} :
    HasKLPropertyWith q xStar η U χ ↔
      (VariationalAnalysis.innerLimitingSubdiff q xStar).Nonempty ∧ U ∈ 𝓝 xStar ∧
        IsKLDesingularizer η χ ∧
        ∀ x ∈ U, q x ≠ ⊥ → q x ≠ ⊤ → (q xStar).toReal < (q x).toReal →
          (q x).toReal < (q xStar).toReal + η →
          (1 : EReal) ≤ ((deriv χ ((q x).toReal - (q xStar).toReal) : ℝ) : EReal) *
            extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff q x) := by rfl

/-- Existential Kurdyka–Łojasiewicz property of `q : X → EReal` at `xStar : X`. -/
def HasKLPropertyAt (q : X → EReal) (xStar : X) : Prop :=
  ∃ η U χ, HasKLPropertyWith q xStar η U χ

/-- Definitional unfolding of `HasKLPropertyAt`. -/
theorem hasKLPropertyAt_def (q : X → EReal) (xStar : X) :
    HasKLPropertyAt q xStar = (∃ η U χ, HasKLPropertyWith q xStar η U χ) := by rfl

/-- Simplification characterization of `HasKLPropertyAt`. -/
@[simp, grind =]
theorem hasKLPropertyAt_iff {q : X → EReal} {xStar : X} :
    HasKLPropertyAt q xStar ↔ ∃ η U χ, HasKLPropertyWith q xStar η U χ := by rfl

/-- Restricting a `HasKLPropertyWith` witness to a smaller positive horizon `0 < η' ≤ η` and
smaller neighborhood `U' ⊆ U` (`U' ∈ 𝓝 xStar`). -/
theorem HasKLPropertyWith.shrink {q : X → EReal} {xStar : X} {η η' : ℝ} {U U' : Set X}
    {χ : ℝ → ℝ} (h : HasKLPropertyWith q xStar η U χ) (hη' : 0 < η') (hηle : η' ≤ η)
    (hU' : U' ∈ 𝓝 xStar) (hUsub : U' ⊆ U) :
    HasKLPropertyWith q xStar η' U' χ := by
  exact ⟨h.1, hU', h.2.2.1.mono hη' hηle,
    fun x hx hbot htop hlt1 hlt2 ↦ h.2.2.2 x (hUsub hx) hbot htop hlt1 (by linarith)⟩

/-- Under `HasKLPropertyWith`, when `innerLimitingSubdiff q x` is nonempty, the real-valued metric
distance inequality `1 ≤ deriv χ ((q x).toReal - (q xStar).toReal) * infDist 0 (∂q(x))` holds. -/
theorem HasKLPropertyWith.one_le_deriv_mul_infDist {q : X → EReal} {xStar : X} {η : ℝ}
    {U : Set X} {χ : ℝ → ℝ} (h : HasKLPropertyWith q xStar η U χ) {x : X}
    (hxU : x ∈ U) (hbot : q x ≠ ⊥) (htop : q x ≠ ⊤)
    (hlt1 : (q xStar).toReal < (q x).toReal) (hlt2 : (q x).toReal < (q xStar).toReal + η)
    (hne : (VariationalAnalysis.innerLimitingSubdiff q x).Nonempty) :
    1 ≤ deriv χ ((q x).toReal - (q xStar).toReal) *
      Metric.infDist 0 (VariationalAnalysis.innerLimitingSubdiff q x) := by
  have hineq := h.2.2.2 x hxU hbot htop hlt1 hlt2
  rwa [extInfDist_eq_coe_infDist_of_nonempty hne, ← EReal.coe_mul, ← EReal.coe_one,
    EReal.coe_le_coe_iff] at hineq

/-- Pointwise subgradient KL inequality: for every primal limiting subgradient
`ξ ∈ innerLimitingSubdiff q x`, `1 ≤ deriv χ ((q x).toReal - (q xStar).toReal) * ‖ξ‖`. -/
theorem HasKLPropertyWith.one_le_deriv_mul_norm {q : X → EReal} {xStar : X} {η : ℝ}
    {U : Set X} {χ : ℝ → ℝ} (h : HasKLPropertyWith q xStar η U χ) {x ξ : X}
    (hxU : x ∈ U) (hbot : q x ≠ ⊥) (htop : q x ≠ ⊤)
    (hlt1 : (q xStar).toReal < (q x).toReal) (hlt2 : (q x).toReal < (q xStar).toReal + η)
    (hξ : ξ ∈ VariationalAnalysis.innerLimitingSubdiff q x) :
    1 ≤ deriv χ ((q x).toReal - (q xStar).toReal) * ‖ξ‖ := by
  have hinf := h.one_le_deriv_mul_infDist hxU hbot htop hlt1 hlt2 ⟨ξ, hξ⟩
  have hd_pos : 0 < deriv χ ((q x).toReal - (q xStar).toReal) :=
    h.2.2.1.deriv_pos ⟨sub_pos.2 hlt1, by linarith⟩
  have hdist : Metric.infDist 0 (VariationalAnalysis.innerLimitingSubdiff q x) ≤ ‖ξ‖ := by
    simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : X)) hξ
  exact hinf.trans (mul_le_mul_of_nonneg_left hdist hd_pos.le)

private lemma innerSL_eq_toDual_kl [CompleteSpace X] (v : X) :
    innerSL ℝ v = InnerProductSpace.toDual ℝ X v := by
  ext w; rfl

/-- Equivalence between the primal `HasKLPropertyAt` and `VariationalAnalysis.HasLocalSubdiffKLAt`
on a complete real inner product space at any point `xStar` with nonempty
`innerLimitingSubdiff q xStar`. -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt [CompleteSpace X] {q : X → EReal} {xStar : X}
    (hne : (VariationalAnalysis.innerLimitingSubdiff q xStar).Nonempty) :
    HasKLPropertyAt q xStar ↔ VariationalAnalysis.HasLocalSubdiffKLAt q xStar := by
  constructor
  · rintro ⟨η, U, χ, hkl⟩
    rcases hne with ⟨ξ₀, hξ₀⟩
    refine ⟨ne_bot_of_mem_innerLimitingSubdiff hξ₀,
      mem_effDom_iff_ne_top.1 (mem_effDom_of_mem_innerLimitingSubdiff hξ₀),
      U, hkl.2.1, η, χ, hkl.2.2.1.isDesingularizingOn,
      fun x hxU hbot htop hval ζ hζ ↦ ?_⟩
    let ξ : X := (InnerProductSpace.toDual ℝ X).symm ζ
    have hξ : ξ ∈ VariationalAnalysis.innerLimitingSubdiff q x := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, innerSL_eq_toDual_kl,
        LinearIsometryEquiv.apply_symm_apply]
      exact hζ
    have hnorm : ‖ξ‖ = ‖ζ‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map ζ
    rw [← hnorm]
    exact hkl.one_le_deriv_mul_norm hxU hbot htop hval.1 hval.2 hξ
  · rintro ⟨_, _, U, hU, η, ψ, hdes, hkl⟩
    have hη2 : 0 < η / 2 := half_pos hdes.eta_pos
    have hsub_Icc : Set.Icc 0 (η / 2) ⊆ Set.Ico 0 η :=
      fun _ ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 (half_lt_self hdes.eta_pos)⟩
    have hsub_Ioo : Set.Ioo 0 (η / 2) ⊆ Set.Ioo 0 η :=
      Ioo_subset_Ioo_right (half_le_self hdes.eta_pos.le)
    have hdes_kl : IsKLDesingularizer (η / 2) ψ :=
      ⟨hη2, hdes.continuousOn.mono hsub_Icc,
        hdes.concaveOn.subset hsub_Icc (convex_Icc 0 (η / 2)),
        fun _ ht ↦ hdes.nonneg (hsub_Icc ht),
        (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hdes).mono hsub_Ioo,
        hdes.map_zero, fun _ ht ↦ hdes.deriv_pos (hsub_Ioo ht)⟩
    refine ⟨η / 2, U, ψ, hne, hU, hdes_kl, fun x hxU hbot htop hlt1 hlt2 ↦ ?_⟩
    set t : ℝ := (q x).toReal - (q xStar).toReal
    have ht : t ∈ Set.Ioo 0 η := ⟨sub_pos.2 hlt1, by linarith [hdes.eta_pos]⟩
    have hd_pos : 0 < deriv ψ t := hdes.deriv_pos ht
    by_cases hsub : (VariationalAnalysis.innerLimitingSubdiff q x).Nonempty
    · rw [extInfDist_eq_coe_infDist_of_nonempty hsub, ← EReal.coe_mul, ← EReal.coe_one,
        EReal.coe_le_coe_iff]
      have hinv : (deriv ψ t)⁻¹ ≤
          Metric.infDist 0 (VariationalAnalysis.innerLimitingSubdiff q x) := by
        rw [Metric.le_infDist hsub]
        intro ξ hξ
        rw [dist_zero_left, inv_le_iff_one_le_mul₀' hd_pos]
        have hζ : InnerProductSpace.toDual ℝ X ξ ∈ VariationalAnalysis.limitingSubdiff q x := by
          rw [← innerSL_eq_toDual_kl]
          exact hξ
        have hnorm : ‖InnerProductSpace.toDual ℝ X ξ‖ = ‖ξ‖ :=
          (InnerProductSpace.toDual ℝ X).norm_map ξ
        rw [← hnorm]
        exact hkl x hxU hbot htop ⟨hlt1, by linarith [hdes.eta_pos]⟩ _ hζ
      exact (inv_le_iff_one_le_mul₀' hd_pos).1 hinv
    · rw [Set.not_nonempty_iff_eq_empty.1 hsub, extInfDist_empty, EReal.coe_mul_top_of_pos hd_pos]
      exact le_top

/-! ### 2. Power Desingularizers -/

/-- Power KL desingularization function `χ(t) = κ * t ^ θ` for `t > 0` (extended by `0` on
`t ≤ 0`), parameterized by constant `κ > 0` and KL exponent `θ ∈ (0, 1]`. -/
noncomputable def powerDesingularizer (κ θ t : ℝ) : ℝ :=
  if 0 < t then κ * t ^ θ else 0

/-- Definitional unfolding of `powerDesingularizer`. -/
theorem powerDesingularizer_def (κ θ t : ℝ) :
    powerDesingularizer κ θ t = if 0 < t then κ * t ^ θ else 0 := by rfl

/-- Evaluation of `powerDesingularizer` on `0 < t`. -/
theorem powerDesingularizer_of_pos {κ θ t : ℝ} (ht : 0 < t) :
    powerDesingularizer κ θ t = κ * t ^ θ := by
  rw [powerDesingularizer_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- Evaluation of `powerDesingularizer` on `t ≤ 0`. -/
theorem powerDesingularizer_of_nonpos {κ θ t : ℝ} (ht : t ≤ 0) :
    powerDesingularizer κ θ t = 0 := by
  rw [powerDesingularizer_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht.not_gt

/-- `powerDesingularizer κ θ 0 = 0`. -/
@[simp, grind =]
theorem powerDesingularizer_zero (κ θ : ℝ) : powerDesingularizer κ θ 0 = 0 :=
  powerDesingularizer_of_nonpos le_rfl

/-- When `0 < θ` and `0 ≤ t`, `powerDesingularizer κ θ t = κ * t ^ θ`. -/
theorem powerDesingularizer_of_nonneg {κ θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    powerDesingularizer κ θ t = κ * t ^ θ := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow hθ.ne']
  · exact powerDesingularizer_of_pos hpos

/-- For `0 < t`, `powerDesingularizer κ θ` has derivative `κ * θ * t ^ (θ - 1)` at `t`. -/
theorem hasDerivAt_powerDesingularizer {κ θ t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerDesingularizer κ θ) (κ * θ * t ^ (θ - 1)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ κ * s ^ θ) (κ * (θ * t ^ (θ - 1))) t :=
    (Real.hasDerivAt_rpow_const (x := t) (p := θ) (Or.inl ht.ne')).const_mul κ
  rw [← mul_assoc] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with _ hs
  exact powerDesingularizer_of_pos hs

/-- Derivative formula `deriv (powerDesingularizer κ θ) t = κ * θ * t ^ (θ - 1)` for `0 < t`. -/
theorem deriv_powerDesingularizer {κ θ t : ℝ} (ht : 0 < t) :
    deriv (powerDesingularizer κ θ) t = κ * θ * t ^ (θ - 1) :=
  (hasDerivAt_powerDesingularizer ht).deriv

/-- Identification of `powerDesingularizer κ θ` (`0 < θ`) with `TauCeti.lojasiewiczProfile`:
`powerDesingularizer κ θ = TauCeti.lojasiewiczProfile (κ * θ) (1 - θ)`. -/
theorem powerDesingularizer_eq_lojasiewiczProfile {κ θ : ℝ} (hθ : 0 < θ) :
    powerDesingularizer κ θ = TauCeti.lojasiewiczProfile (κ * θ) (1 - θ) := by
  ext t
  by_cases ht : 0 < t
  · rw [powerDesingularizer_of_pos ht, TauCeti.lojasiewiczProfile_of_pos ht]
    have hsub : 1 - (1 - θ) = θ := by ring
    rw [hsub, mul_div_cancel_right₀ κ hθ.ne']
  · have hle : t ≤ 0 := not_lt.1 ht
    rw [powerDesingularizer_of_nonpos hle, TauCeti.lojasiewiczProfile_of_nonpos hle]

/-- For any `0 < η`, `0 < κ`, and `θ ∈ Set.Ioc 0 1`, `powerDesingularizer κ θ` is a valid KL
desingularization function on `[0, η]`. -/
theorem isKLDesingularizer_powerDesingularizer {η κ θ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hθ : θ ∈ Set.Ioc 0 1) :
    IsKLDesingularizer η (powerDesingularizer κ θ) := by
  have hcont : ContinuousOn (powerDesingularizer κ θ) (Set.Icc 0 η) :=
    (continuousOn_const.mul (Real.continuous_rpow_const hθ.1.le).continuousOn).congr
      fun _ ht ↦ powerDesingularizer_of_nonneg hθ.1 ht.1
  have hconc : ConcaveOn ℝ (Set.Icc 0 η) (powerDesingularizer κ θ) :=
    (((Real.concaveOn_rpow hθ.1.le hθ.2).smul hκ.le).subset
      Icc_subset_Ici_self (convex_Icc 0 η)).congr
      fun _ ht ↦ (powerDesingularizer_of_nonneg hθ.1 ht.1).symm
  have hdes1 : TauCeti.IsDesingularizingOn (η + 1) (powerDesingularizer κ θ) := by
    rw [powerDesingularizer_eq_lojasiewiczProfile hθ.1]
    exact TauCeti.isDesingularizingOn_lojasiewiczProfile (by linarith)
      (mul_pos hκ hθ.1) ⟨sub_nonneg.2 hθ.2, by linarith [hθ.1]⟩
  have hcd : ContDiffOn ℝ 1 (powerDesingularizer κ θ) (Set.Ioo 0 η) :=
    (VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn hdes1).mono
      (Ioo_subset_Ioo_right (by linarith))
  refine ⟨hη, hcont, hconc, fun _ ht ↦ ?_, hcd, powerDesingularizer_zero κ θ, fun _ ht ↦ ?_⟩
  · rw [powerDesingularizer_of_nonneg hθ.1 ht.1]
    exact mul_nonneg hκ.le (Real.rpow_nonneg ht.1 θ)
  · rw [deriv_powerDesingularizer ht.1]
    exact mul_pos (mul_pos hκ hθ.1) (Real.rpow_pos_of_pos ht.1 _)

end KLProperty

/-! ### 3. Discrete KL Recurrence Lemmas (Unit-Stride and Stride-`s`) -/

section DiscreteKLRecurrences

/-- Converting a backward-evaluated power recurrence `Δ (k + 1) ^ α ≤ C * (Δ k - Δ (k + 1))`
(with `α > 1` and `Δ k ≤ 1`) into a forward-evaluated recurrence `Δ k ^ α ≤ C' * (Δ k - Δ (k + 1))`
and deriving the `O(k ^ (-1 / (α - 1)))` tail rate. -/
theorem rpow_sub_succ_rate_gt_one {Δ : ℕ → ℝ} {α C : ℝ} {N : ℕ}
    (hα : 1 < α)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k)
    (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hΔ_le1 : ∀ k ≥ N, Δ k ≤ 1)
    (hstep : ∀ k ≥ N, 0 < Δ (k + 1) → Δ (k + 1) ^ α ≤ C * (Δ k - Δ (k + 1))) :
    ∃ (η₁ : ℝ) (K : ℕ), 0 < η₁ ∧ ∀ k ≥ K, Δ k ≤ η₁ * (k : ℝ) ^ (-(1 / (α - 1))) := by
  let C' : ℝ := max 2 (2 ^ α * C)
  have hC'_pos : 0 < C' := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hfwd : ∀ k ≥ N, 0 < Δ k → Δ k ^ α ≤ C' * (Δ k - Δ (k + 1)) := by
    intro k hk hpos
    by_cases hhalf : Δ k / 2 ≤ Δ (k + 1)
    · have hpos1 : 0 < Δ (k + 1) := lt_of_lt_of_le (half_pos hpos) hhalf
      have hpow : (Δ k / 2) ^ α ≤ Δ (k + 1) ^ α :=
        Real.rpow_le_rpow (half_pos hpos).le hhalf (by linarith)
      have hdiv : (Δ k / 2) ^ α = Δ k ^ α / 2 ^ α :=
        Real.div_rpow hpos.le two_pos.le α
      have h2pos : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
      have h1 : Δ k ^ α ≤ 2 ^ α * Δ (k + 1) ^ α := by
        rw [hdiv, div_le_iff₀ h2pos] at hpow
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hstep k hk hpos1) h2pos.le
      have hdiff_nn : 0 ≤ Δ k - Δ (k + 1) := sub_nonneg.2 (hΔ_anti k hk)
      exact h1.trans (h2.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right 2 (2 ^ α * C)) hdiff_nn))
    · push Not at hhalf
      have hdiff : Δ k / 2 ≤ Δ k - Δ (k + 1) := by linarith
      have hpow_le : Δ k ^ α ≤ Δ k := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos (hΔ_le1 k hk) hα.le
      have h2le : (2 : ℝ) ≤ C' := le_max_left _ _
      have hdiff_nn : 0 ≤ Δ k - Δ (k + 1) := sub_nonneg.2 (hΔ_anti k hk)
      calc Δ k ^ α ≤ Δ k := hpow_le
        _ = 2 * (Δ k / 2) := by ring
        _ ≤ 2 * (Δ k - Δ (k + 1)) := by linarith
        _ ≤ C' * (Δ k - Δ (k + 1)) := mul_le_mul_of_nonneg_right h2le hdiff_nn
  have hrate := Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one hα hC'_pos hΔ_nn hΔ_anti hfwd
  let η₁ : ℝ := (2 * C' / (α - 1)) ^ (1 / (α - 1))
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC'_pos) hα1) _
  refine ⟨η₁, max (2 * N) 1, hη₁, fun k hk ↦ ?_⟩
  have hbound := hrate k hk
  have hcoeff : ((α - 1) / (2 * C')) ^ (-(1 / (α - 1))) = η₁ := by
    have hpos : 0 < (α - 1) / (2 * C') := div_pos hα1 (mul_pos two_pos hC'_pos)
    rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]
  rwa [hcoeff] at hbound

/-- Stride-`s` (`0 < s`) version of `rpow_sub_succ_rate_gt_one`: if a nonincreasing nonnegative
sequence `Δ : ℕ → ℝ` (eventually `≤ 1`) satisfies `Δ (k + s) ^ α ≤ C * (Δ k - Δ (k + s))` for
`α > 1` and `k ≥ N`, then `Δ k ≤ η₁ * k ^ (-1 / (α - 1))` eventually. -/
theorem rpow_sub_stride_rate_gt_one {Δ : ℕ → ℝ} {α C : ℝ} {s N : ℕ}
    (hs : 0 < s) (hα : 1 < α)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k)
    (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hΔ_le1 : ∀ k ≥ N, Δ k ≤ 1)
    (hstep : ∀ k ≥ N, 0 < Δ (k + s) → Δ (k + s) ^ α ≤ C * (Δ k - Δ (k + s))) :
    ∃ (η₁ : ℝ) (K : ℕ), 0 < η₁ ∧ ∀ k ≥ K, Δ k ≤ η₁ * (k : ℝ) ^ (-(1 / (α - 1))) := by
  have hanti_add : ∀ a d : ℕ, N ≤ a → Δ (a + d) ≤ Δ a := by
    intro a d ha
    induction d with
    | zero => simp
    | succ d ih => exact (hΔ_anti (a + d) (by omega)).trans ih
  let u : ℕ → ℝ := fun j ↦ Δ (N + j * s)
  have hu_nn : ∀ j ≥ 0, 0 ≤ u j := fun j _ ↦ hΔ_nn (N + j * s) (Nat.le_add_right N _)
  have hu_anti : ∀ j ≥ 0, u (j + 1) ≤ u j := by
    intro j _
    dsimp [u]
    have heq : N + (j + 1) * s = N + j * s + s := by ring
    rw [heq]
    exact hanti_add (N + j * s) s (Nat.le_add_right N _)
  have hu_le1 : ∀ j ≥ 0, u j ≤ 1 := fun j _ ↦ hΔ_le1 (N + j * s) (Nat.le_add_right N _)
  have hu_step : ∀ j ≥ 0, 0 < u (j + 1) → u (j + 1) ^ α ≤ C * (u j - u (j + 1)) := by
    intro j _ hpos
    dsimp [u] at hpos ⊢
    have heq : N + (j + 1) * s = N + j * s + s := by ring
    rw [heq] at hpos ⊢
    exact hstep (N + j * s) (Nat.le_add_right N _) hpos
  obtain ⟨η₀, J₀, hη₀, hJ₀⟩ := rpow_sub_succ_rate_gt_one hα hu_nn hu_anti hu_le1 hu_step
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  let K : ℕ := max (N + (J₀ + 1) * s) (2 * (N + s))
  let η₁ : ℝ := η₀ * ((2 * (s : ℝ)) ^ (1 / (α - 1)))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hη₁ : 0 < η₁ := mul_pos hη₀ (Real.rpow_pos_of_pos (mul_pos two_pos hs_pos) _)
  refine ⟨η₁, K, hη₁, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := by omega
  let j : ℕ := (k - N) / s
  have hj_ge : J₀ ≤ j := by
    have hk1 : N + (J₀ + 1) * s ≤ k := (le_max_left _ _).trans hk
    have hsub : (J₀ + 1) * s ≤ k - N := by omega
    have hdiv : J₀ + 1 ≤ (k - N) / s := (Nat.le_div_iff_mul_le hs).2 hsub
    omega
  have hj_pos : 0 < j := by
    have hk2 : 2 * (N + s) ≤ k := (le_max_right _ _).trans hk
    have hsub : s ≤ k - N := by omega
    have hdiv : 1 ≤ (k - N) / s := (Nat.le_div_iff_mul_le hs).2 (by simpa using hsub)
    omega
  have hidx_le : N + j * s ≤ k := by
    have hmul : j * s ≤ k - N := Nat.div_mul_le_self (k - N) s
    omega
  have hΔ_le_u : Δ k ≤ u j := by
    dsimp [u]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hidx_le
    rw [hd]
    exact hanti_add (N + j * s) d (Nat.le_add_right N _)
  have hu_bound : u j ≤ η₀ * (j : ℝ) ^ (-(1 / (α - 1))) := hJ₀ j hj_ge
  have hk_le_2js : (k : ℝ) ≤ 2 * (s : ℝ) * (j : ℝ) := by
    have hrem0 : k - N < j * s + s := Nat.lt_div_mul_add (a := k - N) hs
    have hrem : k < N + j * s + s := by omega
    have hk2 : 2 * (N + s) ≤ k := (le_max_right _ _).trans hk
    have hnat : k ≤ 2 * s * j := by nlinarith
    exact_mod_cast hnat
  have hj_rpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiv_le : (k : ℝ) / (2 * (s : ℝ)) ≤ (j : ℝ) := by
    rw [div_le_iff₀ (mul_pos two_pos hs_pos)]
    linarith
  have hpow_mono : (j : ℝ) ^ (-(1 / (α - 1))) ≤
      ((k : ℝ) / (2 * (s : ℝ))) ^ (-(1 / (α - 1))) := by
    have hinv_le : (j : ℝ)⁻¹ ≤ ((k : ℝ) / (2 * (s : ℝ)))⁻¹ :=
      (inv_le_inv₀ hj_rpos (div_pos hk_rpos (mul_pos two_pos hs_pos))).2 hdiv_le
    rw [Real.rpow_neg hj_rpos.le, Real.rpow_neg (div_pos hk_rpos (mul_pos two_pos hs_pos)).le,
      ← Real.inv_rpow hj_rpos.le, ← Real.inv_rpow (div_pos hk_rpos (mul_pos two_pos hs_pos)).le]
    exact Real.rpow_le_rpow (inv_nonneg.2 hj_rpos.le) hinv_le (div_pos one_pos hα1).le
  have hsplit : ((k : ℝ) / (2 * (s : ℝ))) ^ (-(1 / (α - 1))) =
      (2 * (s : ℝ)) ^ (1 / (α - 1)) * (k : ℝ) ^ (-(1 / (α - 1))) := by
    rw [Real.rpow_neg (div_pos hk_rpos (mul_pos two_pos hs_pos)).le,
      Real.div_rpow hk_rpos.le (mul_pos two_pos hs_pos).le, inv_div, div_eq_mul_inv,
      ← Real.rpow_neg hk_rpos.le]
  calc Δ k ≤ u j := hΔ_le_u
    _ ≤ η₀ * (j : ℝ) ^ (-(1 / (α - 1))) := hu_bound
    _ ≤ η₀ * ((k : ℝ) / (2 * (s : ℝ))) ^ (-(1 / (α - 1))) :=
        mul_le_mul_of_nonneg_left hpow_mono hη₀.le
    _ = η₁ * (k : ℝ) ^ (-(1 / (α - 1))) := by rw [hsplit]; dsimp [η₁]; ring

/-- Stride-`s` (`0 < s`) geometric contraction `Δ (k + s) ≤ c * Δ k` (`c ∈ (0, 1)`) for a
nonincreasing nonnegative sequence `Δ : ℕ → ℝ` implies R-linear convergence of `Δ` to `0`. -/
theorem convergesRLinearlyTo_of_stride_contraction {Δ : ℕ → ℝ} {c : ℝ} {s N : ℕ}
    (hs : 0 < s) (hc0 : 0 < c) (hc1 : c < 1)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k)
    (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hstep : ∀ k ≥ N, Δ (k + s) ≤ c * Δ k) :
    Optimization.ConvergesRLinearlyTo Δ 0 := by
  have hanti_add : ∀ a d : ℕ, N ≤ a → Δ (a + d) ≤ Δ a := by
    intro a d ha
    induction d with
    | zero => simp
    | succ d ih => exact (hΔ_anti (a + d) (by omega)).trans ih
  let μ : ℝ := c ^ ((1 : ℝ) / (s : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hc0 _
  have hμ1 : μ < 1 := Real.rpow_lt_one hc0.le hc1 (div_pos one_pos hs_pos)
  let C : ℝ := (Δ N + 1) * μ ^ (-(N + s : ℝ))
  have hC_pos : 0 < C :=
    mul_pos (by linarith [hΔ_nn N le_rfl]) (Real.rpow_pos_of_pos hμ0 _)
  refine Optimization.convergesRLinearlyTo_iff_exists_norm_le.2 ⟨μ, ⟨hμ0, hμ1⟩, C, hC_pos, N, ?_⟩
  intro k hk
  rw [sub_zero, Real.norm_of_nonneg (hΔ_nn k hk)]
  let j : ℕ := (k - N) / s
  have hmul_le : j * s ≤ k - N := Nat.div_mul_le_self (k - N) s
  have hj_le : N + j * s ≤ k := by omega
  have hΔ_le_step : Δ k ≤ Δ (N + j * s) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj_le
    rw [hd]
    exact hanti_add (N + j * s) d (Nat.le_add_right N _)
  have hpow_step : ∀ m : ℕ, Δ (N + m * s) ≤ c ^ m * Δ N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : N + (m + 1) * s = N + m * s + s := by ring
      rw [heq, pow_succ', mul_assoc]
      exact (hstep (N + m * s) (Nat.le_add_right N _)).trans (mul_le_mul_of_nonneg_left ih hc0.le)
  have hμs : μ ^ s = c := by
    dsimp [μ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, one_div_mul_cancel hs_pos.ne', Real.rpow_one]
  have hrem0 : k - N < j * s + s := Nat.lt_div_mul_add (a := k - N) hs
  have hk_le_exp : (k : ℝ) ≤ (j * s : ℕ) + (N : ℝ) + (s : ℝ) := by
    have hnat : k ≤ j * s + N + s := by omega
    exact_mod_cast hnat
  have hμ_pow_le : μ ^ (j * s) ≤ μ ^ (-(N + s : ℝ)) * μ ^ k := by
    rw [← Real.rpow_natCast μ (j * s), ← Real.rpow_natCast μ k, ← Real.rpow_add hμ0]
    exact Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le (by linarith)
  calc Δ k ≤ Δ (N + j * s) := hΔ_le_step
    _ ≤ c ^ j * Δ N := hpow_step j
    _ = μ ^ (j * s) * Δ N := by rw [← hμs, ← pow_mul, mul_comm s j]
    _ ≤ (μ ^ (-(N + s : ℝ)) * μ ^ k) * Δ N :=
        mul_le_mul_of_nonneg_right hμ_pow_le (hΔ_nn N le_rfl)
    _ ≤ (μ ^ (-(N + s : ℝ)) * μ ^ k) * (Δ N + 1) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Real.rpow_nonneg hμ0.le _) (pow_nonneg hμ0.le _))
    _ = C * μ ^ k := by dsimp [C]; ring

/-- Stride-`s` (`0 < s`) finite termination lemma: if a nonincreasing nonnegative sequence `Δ`
satisfies `0 < Δ (k + s) → ξ ≤ Δ k - Δ (k + s)` for some `ξ > 0` and all `k ≥ N`, then `Δ`
vanishes eventually. -/
theorem exists_eq_zero_of_stride_step_lower {Δ : ℕ → ℝ} {ξ : ℝ} {s N : ℕ}
    (hs : 0 < s) (hξ : 0 < ξ)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k)
    (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hstep : ∀ k ≥ N, 0 < Δ (k + s) → ξ ≤ Δ k - Δ (k + s)) :
    ∃ K ≥ N, ∀ k ≥ K, Δ k = 0 := by
  have hanti_add : ∀ a d : ℕ, N ≤ a → Δ (a + d) ≤ Δ a := by
    intro a d ha
    induction d with
    | zero => simp
    | succ d ih => exact (hΔ_anti (a + d) (by omega)).trans ih
  by_contra hall
  push Not at hall
  have hpos_all : ∀ k ≥ N, 0 < Δ k := by
    intro k hk
    obtain ⟨m, hmk, hmne⟩ := hall k hk
    have hle : Δ m ≤ Δ k := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
      rw [hd]
      exact hanti_add k d hk
    have hmpos : 0 < Δ m := lt_of_le_of_ne (hΔ_nn m (hk.trans hmk)) (Ne.symm hmne)
    exact lt_of_lt_of_le hmpos hle
  have hdrop : ∀ j : ℕ, Δ (N + j * s) ≤ Δ N - (j : ℝ) * ξ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep (N + j * s) (Nat.le_add_right N _) (hpos_all _ (by omega))
      have heq : N + (j + 1) * s = N + j * s + s := by ring
      rw [heq, Nat.cast_succ]
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (Δ N / ξ)
  have hlt : Δ N < (j : ℝ) * ξ := (div_lt_iff₀ hξ).1 hj
  have hnn : 0 ≤ Δ (N + j * s) := hΔ_nn _ (Nat.le_add_right N _)
  linarith [hdrop j]

end DiscreteKLRecurrences

end Papers.arxiv_2411_19256
