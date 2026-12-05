module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Preliminaries and Kurdyka–Łojasiewicz Geometry for Sharpness-Aware Minimization

Core stationarity, smoothness, `L`-descent, Kurdyka–Łojasiewicz (`KL`) equivalences, and
desingularizing quasi-subadditivity properties for `arXiv:2401.08060` (*Fundamental Convergence
Analysis of Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau Luong, Boris S.
Mordukhovich, and Dat Ba Tran), proved under standard Lean axioms.

## Main declarations

- **Stationarity, Lipschitz gradients, and descent (`Section 2`)**:
  - `Papers.arxiv_2401_08060.IsStationaryPoint`
  - `Papers.arxiv_2401_08060.IsC1LipschitzGrad`,
    `Papers.arxiv_2401_08060.isC1LipschitzGrad_iff_hasLipschitzGrad`
  - `Papers.arxiv_2401_08060.SatisfiesDescentCondition`,
    `Papers.arxiv_2401_08060.IsC1LipschitzGrad.satisfiesDescentCondition`,
    `Papers.arxiv_2401_08060.isC1LipschitzGrad_iff_satisfiesDescentCondition_of_convexOn`,
    `Papers.arxiv_2401_08060.satisfiesDescentCondition_quad_sub_convex`,
    `Papers.arxiv_2401_08060.exists_satisfiesDescentCondition_not_isC1LipschitzGrad`
- **Kurdyka–Łojasiewicz property and desingularizing profiles (`Section 2`, `Appendix E`)**:
  - `Papers.arxiv_2401_08060.isDesingularizingOn_iff_contDiffOn_one`
  - `Papers.arxiv_2401_08060.SatisfiesKLAtWith`,
    `Papers.arxiv_2401_08060.HasKLPropertyAt`,
    `Papers.arxiv_2401_08060.hasKLPropertyAt_iff_ereal`,
    `Papers.arxiv_2401_08060.hasKLPropertyAt_iff_hasLocalSubdiffKLAt`
  - `Papers.arxiv_2401_08060.klPowerProfile`,
    `Papers.arxiv_2401_08060.hasKLPropertyAt_of_not_isStationaryPoint`
  - `Papers.arxiv_2401_08060.SatisfiesDesingularizingSumBound`,
    `Papers.arxiv_2401_08060.satisfiesDesingularizingSumBound_klPowerProfile`

## Source correspondence

- `neurips_2024.tex` (`arXiv:2401.08060`):
  - Section 2:
    `IsStationaryPoint`, `IsC1LipschitzGrad`, `SatisfiesDescentCondition`,
    `IsC1LipschitzGrad.satisfiesDescentCondition`,
    `isC1LipschitzGrad_iff_satisfiesDescentCondition_of_convexOn`,
    `satisfiesDescentCondition_quad_sub_convex`,
    `exists_satisfiesDescentCondition_not_isC1LipschitzGrad`.
  - Definition 2.1: `SatisfiesKLAtWith`, `HasKLPropertyAt`,
    `isDesingularizingOn_iff_contDiffOn_one`, `hasKLPropertyAt_iff_ereal`,
    `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`.
  - Remark 2.2:
    `satisfiesKLAtWith_klPowerProfile_of_not_isStationaryPoint`,
    `hasKLPropertyAt_of_not_isStationaryPoint`.
  - Assumption 2.3 and Remark E.1:
    `SatisfiesDesingularizingSumBound`, `satisfiesDesingularizingSumBound_klPowerProfile`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

/-! ### Stationarity, `C^{1, L}` smoothness, and the `L`-descent condition -/

/-- A point `xBar ∈ ℝⁿ` is a stationary point of `f : ℝⁿ → ℝ` if `∇ f xBar = 0`. -/
def IsStationaryPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  gradient f xBar = 0

theorem isStationaryPoint_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPoint f xBar = (gradient f xBar = 0) := by
  rfl

@[simp, grind =]
theorem isStationaryPoint_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPoint f xBar ↔ gradient f xBar = 0 :=
  Iff.rfl

/-- A function `f : ℝⁿ → ℝ` belongs to class `C^{1, L}` (`L > 0`) if `f` is `C¹`-smooth and its
gradient `∇ f` is globally `L`-Lipschitz continuous. -/
def IsC1LipschitzGrad {n : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ 1 f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

theorem isC1LipschitzGrad_def {n : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1LipschitzGrad L f =
      (0 < L ∧ ContDiff ℝ 1 f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
  rfl

@[simp, grind =]
theorem isC1LipschitzGrad_iff {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC1LipschitzGrad L f ↔
      0 < L ∧ ContDiff ℝ 1 f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Positivity of the Lipschitz constant `L` for `f ∈ C^{1, L}`. -/
theorem IsC1LipschitzGrad.pos {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LipschitzGrad L f) : 0 < L :=
  hf.1

/-- `C¹`-smoothness of `f` for `f ∈ C^{1, L}`. -/
theorem IsC1LipschitzGrad.contDiff {n : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC1LipschitzGrad L f) : ContDiff ℝ 1 f :=
  hf.2.1

/-- Global `L`-Lipschitz estimate on `∇ f` for `f ∈ C^{1, L}`. -/
theorem IsC1LipschitzGrad.norm_gradient_sub_le {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1LipschitzGrad L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  hf.2.2 x y

private lemma hasFDerivAt_innerSL_gradient_of_contDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hd : DifferentiableAt ℝ f x := (hf.differentiable one_ne_zero) x
  exact hd.hasGradientAt.hasFDerivAt

private lemma continuous_gradient_of_contDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd

/-- Bridge between `IsC1LipschitzGrad L f` and `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem isC1LipschitzGrad_iff_hasLipschitzGrad {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC1LipschitzGrad L f ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f) := by
  rw [isC1LipschitzGrad_iff, TauCeti.hasLipschitzGrad_iff]
  constructor
  · rintro ⟨hL, hcd, hlip⟩
    exact ⟨hL, hL.le, hasFDerivAt_innerSL_gradient_of_contDiff hcd, hlip⟩
  · rintro ⟨hL, _, hfderiv, hlip⟩
    have hdiff : Differentiable ℝ f := fun x ↦ (hfderiv x).differentiableAt
    have hgrad_cont : Continuous (gradient f) :=
      (TauCeti.hasLipschitzGrad_iff.2 ⟨hL.le, hfderiv, hlip⟩).continuous_grad
    have hfderiv_eq : fderiv ℝ f =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ∘ gradient f :=
      (toDual_comp_gradient (f := f)).symm
    have hfderiv_cont : Continuous (fderiv ℝ f) := by
      rw [hfderiv_eq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp hgrad_cont
    exact ⟨hL, contDiff_one_iff_fderiv.2 ⟨hdiff, hfderiv_cont⟩, hlip⟩

/-- Extract `TauCeti.HasLipschitzGrad L f (gradient f)` from `IsC1LipschitzGrad L f`. -/
theorem IsC1LipschitzGrad.hasLipschitzGrad {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1LipschitzGrad L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  (isC1LipschitzGrad_iff_hasLipschitzGrad.1 hf).2

/-- A `C¹`-smooth function `f : ℝⁿ → ℝ` satisfies the `L`-descent condition (`L > 0`) if
`f y ≤ f x + ⟪∇ f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ ℝⁿ`. -/
def SatisfiesDescentCondition {n : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ 1 f ∧
    ∀ x y, f y ≤ f x + ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

theorem satisfiesDescentCondition_def {n : ℕ} (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesDescentCondition L f =
      (0 < L ∧ ContDiff ℝ 1 f ∧
        ∀ x y, f y ≤ f x + ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem satisfiesDescentCondition_iff {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    SatisfiesDescentCondition L f ↔
      0 < L ∧ ContDiff ℝ 1 f ∧
        ∀ x y, f y ≤ f x + ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 :=
  Iff.rfl

/-- Positivity of `L` under `SatisfiesDescentCondition L f`. -/
theorem SatisfiesDescentCondition.pos {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : SatisfiesDescentCondition L f) : 0 < L :=
  hf.1

/-- `C¹`-smoothness of `f` under `SatisfiesDescentCondition L f`. -/
theorem SatisfiesDescentCondition.contDiff {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : SatisfiesDescentCondition L f) :
    ContDiff ℝ 1 f :=
  hf.2.1

/-- Continuity of `f` under `SatisfiesDescentCondition L f`. -/
theorem SatisfiesDescentCondition.continuous {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : SatisfiesDescentCondition L f) :
    Continuous f :=
  hf.2.1.continuous

/-- Continuity of `∇ f` under `SatisfiesDescentCondition L f`. -/
theorem SatisfiesDescentCondition.continuous_gradient {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : SatisfiesDescentCondition L f) :
    Continuous (gradient f) :=
  continuous_gradient_of_contDiff hf.2.1

/-- Quadratic upper bound from `SatisfiesDescentCondition L f`. -/
theorem SatisfiesDescentCondition.apply_le {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : SatisfiesDescentCondition L f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 :=
  hf.2.2 x y

/-- Every `C^{1, L}` function satisfies the `L`-descent condition. -/
theorem IsC1LipschitzGrad.satisfiesDescentCondition {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsC1LipschitzGrad L f) :
    SatisfiesDescentCondition L f :=
  ⟨hf.pos, hf.contDiff, hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq⟩

/-- For convex `C¹` functions on `ℝⁿ`, `C^{1, L}` gradient Lipschitzness and the `L`-descent
condition are equivalent (Baillon–Haddad equivalence). -/
theorem isC1LipschitzGrad_iff_satisfiesDescentCondition_of_convexOn {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f) :
    IsC1LipschitzGrad L f ↔ SatisfiesDescentCondition L f := by
  refine ⟨IsC1LipschitzGrad.satisfiesDescentCondition, ?_⟩
  rintro ⟨hL, hcd, hdesc⟩
  refine ⟨hL, hcd, fun x y ↦ ?_⟩
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hconv
    (hasFDerivAt_innerSL_gradient_of_contDiff hcd) hdesc x y
  have hcs : ⟪gradient f x - gradient f y, x - y⟫ ≤
      ‖gradient f x - gradient f y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  have hsq : ‖gradient f x - gradient f y‖ ^ 2 ≤
      ‖gradient f x - gradient f y‖ * (L * ‖x - y‖) := by
    calc ‖gradient f x - gradient f y‖ ^ 2
        ≤ L * ⟪gradient f x - gradient f y, x - y⟫ := hbh
      _ ≤ L * (‖gradient f x - gradient f y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hcs hL.le
      _ = ‖gradient f x - gradient f y‖ * (L * ‖x - y‖) := by ring
  rcases eq_or_lt_of_le (norm_nonneg (gradient f x - gradient f y)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hL.le (norm_nonneg _)
  · nlinarith

/-- Any difference `x ↦ (1 / 2) * ⟪A x, x⟫ + ⟪b, x⟫ + c - h x` of a quadratic form (with
`‖A‖ ≤ L` and `L > 0`) and a `C¹`-smooth convex function `h : ℝⁿ → ℝ` satisfies the `L`-descent
condition. -/
theorem satisfiesDescentCondition_quad_sub_convex {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 < L)
    (hA : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ L)
    (hh_cd : ContDiff ℝ 1 h) (hh_conv : ConvexOn ℝ Set.univ h) :
    SatisfiesDescentCondition L
      (fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫ +
        ⟪b, x⟫ + c - h x) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Tadj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint T
  let q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ⟪T x, x⟫ + ⟪b, x⟫ + c
  have hq_cd : ContDiff ℝ 1 q := by
    have hbilin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪T x, x⟫) :=
      ContDiff.inner (𝕜 := ℝ) T.contDiff contDiff_id
    have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪b, x⟫) :=
      (innerSL ℝ b).contDiff
    exact ((contDiff_const.mul hbilin).add hlin).add contDiff_const
  have hf_cd : ContDiff ℝ 1 (fun x ↦ q x - h x) := hq_cd.sub hh_cd
  have hq_fderiv : ∀ x,
      HasFDerivAt q (innerSL ℝ ((1 / 2 : ℝ) • (T x + Tadj x) + b)) x := fun x ↦ by
    have hpair := HasFDerivAt.inner ℝ T.hasFDerivAt (hasFDerivAt_id x)
    have hhalf := (hpair.const_mul (1 / 2 : ℝ)).add (innerSL ℝ b).hasFDerivAt
    have hconst := hhalf.add_const c
    refine hconst.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    have hadj : ⟪Tadj x, v⟫ = ⟪x, T v⟫ := ContinuousLinearMap.adjoint_inner_left T v x
    rw [hadj, real_inner_comm (T v) x]
  refine ⟨hL, hf_cd, fun x y ↦ ?_⟩
  have hh_fderiv : HasFDerivAt h (innerSL ℝ (gradient h x)) x :=
    hasFDerivAt_innerSL_gradient_of_contDiff hh_cd x
  have hh_sub : h x + ⟪gradient h x, y - x⟫ ≤ h y :=
    hh_conv.add_inner_le_of_hasFDerivAt hh_fderiv y
  have hf_grad : HasGradientAt (fun z ↦ q z - h z)
      (((1 / 2 : ℝ) • (T x + Tadj x) + b) - gradient h x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hq_fderiv x).sub hh_fderiv).congr_fderiv ?_
    ext v
    simp
  change q y - h y ≤ q x - h x + ⟪gradient (fun z ↦ q z - h z) x, y - x⟫ +
    (L / 2) * ‖y - x‖ ^ 2
  rw [hf_grad.gradient]
  have hquad_id : q y - q x - ⟪(1 / 2 : ℝ) • (T x + Tadj x) + b, y - x⟫ =
      (1 / 2 : ℝ) * ⟪T (y - x), y - x⟫ := by
    have hadj_y : ⟪Tadj x, y⟫ = ⟪T y, x⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have hadj_x : ⟪Tadj x, x⟫ = ⟪T x, x⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    dsimp [q]
    simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hadj_y, hadj_x]
    ring
  have hT_bound : ⟪T (y - x), y - x⟫ ≤ L * ‖y - x‖ ^ 2 := by
    calc ⟪T (y - x), y - x⟫
        ≤ ‖T (y - x)‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖y - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm (y - x)) (norm_nonneg _)
      _ = ‖T‖ * ‖y - x‖ ^ 2 := by ring
      _ ≤ L * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  rw [inner_sub_left]
  linarith

/-- Nonconvex separation witness: for `n ≥ 1`, `x ↦ (1 / 2) * ‖x‖ ^ 2 - ‖x‖ ^ 4` satisfies the
`1`-descent condition on `ℝⁿ` while failing `IsC1LipschitzGrad L'` for every `L' : ℝ`. -/
theorem exists_satisfiesDescentCondition_not_isC1LipschitzGrad (n : ℕ) [NeZero n] :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      SatisfiesDescentCondition 1 f ∧ ∀ L' : ℝ, ¬ IsC1LipschitzGrad L' f := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (‖x‖ ^ 2) ^ 2
  refine ⟨f, ?_, ?_⟩
  · have hnorm_sq_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) :=
      contDiff_norm_sq (𝕜 := ℝ)
    have hh_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ 2) :=
      hnorm_sq_cd.pow 2
    have hh_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        have hd : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
            a * b * (‖x‖ - ‖y‖) ^ 2 := by
          calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
              = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
                  rw [hab, one_mul]
            _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
        linarith [hsq1, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
      have h4 : (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 ≤
          a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 := by
        have hd : a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 =
            a * b * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 := by
          calc a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2
              = (a + b) * (a * (‖x‖ ^ 2) ^ 2 + b * (‖y‖ ^ 2) ^ 2) -
                  (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ^ 2 := by rw [hab, one_mul]
            _ = a * b * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 := by ring
        linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2))]
      exact (pow_le_pow_left₀ (sq_nonneg _) hsq 2).trans h4
    have hId : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rw [map_one]
      exact ContinuousLinearMap.norm_id_le
    have hdesc := satisfiesDescentCondition_quad_sub_convex
      (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 zero_lt_one hId hh_cd hh_conv
    have heq_f : (fun x ↦ (1 / 2 : ℝ) *
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) x, x⟫ +
        ⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫ + 0 - (‖x‖ ^ 2) ^ 2) = f := by
      ext x
      simp [f]
    rwa [heq_f] at hdesc
  · intro L' hL'
    rcases hL' with ⟨hL'_pos, _, hlip⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hgrad_at : ∀ r : ℝ,
        HasGradientAt f ((r - 4 * r ^ 3) • e₀) (r • e₀) := fun r ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hnsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (r • e₀)) (r • e₀) := by
        refine (hasStrictFDerivAt_norm_sq (r • e₀)).hasFDerivAt.congr_fderiv ?_
        ext v
        simp [two_smul]
      have h1 := hnsq.const_mul (1 / 2 : ℝ)
      have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ 2)
          ((‖r • e₀‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (r • e₀)) +
            (‖r • e₀‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (r • e₀))) (r • e₀) :=
        (hnsq.mul hnsq).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ sq (‖z‖ ^ 2))
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, sub_apply, add_apply,
        smul_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs, he₀,
        mul_one, sq_abs, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      ring
    let R : ℝ := max 1 L'
    have hR_ge1 : 1 ≤ R := le_max_left 1 L'
    have hR_geL : L' ≤ R := le_max_right 1 L'
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hR_ge1 (sq_nonneg R)]
    have hLR : L' * R ≤ R ^ 2 := by nlinarith
    have hstep := hlip (R • e₀) 0
    rw [(hgrad_at R).gradient,
      (by simpa using hgrad_at 0 : HasGradientAt f 0 0).gradient] at hstep
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, he₀, mul_one] at hstep
    have hneg : R - 4 * R ^ 3 < 0 := by linarith
    rw [abs_of_neg hneg, abs_of_pos hR_pos] at hstep
    linarith

/-! ### Kurdyka–Łojasiewicz (`KL`) property and desingularizing profiles -/

/-- Exact equivalence between `TauCeti.IsDesingularizingOn η φ` and `C¹`-smoothness with positive
derivative on `(0, η)` alongside continuity and concavity on `[0, η)`. -/
theorem isDesingularizingOn_iff_contDiffOn_one {η : ℝ} {φ : ℝ → ℝ} :
    TauCeti.IsDesingularizingOn η φ ↔
      0 < η ∧ φ 0 = 0 ∧ (∀ t ∈ Ico 0 η, 0 ≤ φ t) ∧
        ContinuousOn φ (Ico 0 η) ∧ ConcaveOn ℝ (Ico 0 η) φ ∧
        ContDiffOn ℝ 1 φ (Ioo 0 η) ∧ ∀ t ∈ Ioo 0 η, 0 < deriv φ t := by
  constructor
  · intro h
    exact ⟨h.eta_pos, h.map_zero, fun t ht ↦ h.nonneg ht, h.continuousOn, h.concaveOn,
      VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn h,
      fun t ht ↦ h.deriv_pos ht⟩
  · rintro ⟨hη, h0, _, hcont, hconc, hcd, hpos⟩
    rw [TauCeti.isDesingularizingOn_iff]
    refine ⟨hη, h0, hcont, hconc, fun r hr ↦ ⟨?_, hpos r hr⟩⟩
    exact (hcd.differentiableOn one_ne_zero).differentiableAt (Ioo_mem_nhds hr.1 hr.2)

/-- `SatisfiesKLAtWith f xBar η φ` holds when `φ` is a concave desingularizing function on
`[0, η)` (`η > 0`) and `1 ≤ φ'(f x - f xBar) * ‖∇ f x‖` holds for all `x` in a neighborhood of
`xBar` satisfying `0 < f x - f xBar < η`. -/
def SatisfiesKLAtWith {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (φ : ℝ → ℝ) : Prop :=
  TauCeti.IsDesingularizingOn η φ ∧
    ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, 0 < f x - f xBar → f x - f xBar < η →
      1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖

theorem satisfiesKLAtWith_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (η : ℝ) (φ : ℝ → ℝ) :
    SatisfiesKLAtWith f xBar η φ =
      (TauCeti.IsDesingularizingOn η φ ∧
        ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, 0 < f x - f xBar → f x - f xBar < η →
          1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖) := by
  rfl

@[simp, grind =]
theorem satisfiesKLAtWith_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {η : ℝ} {φ : ℝ → ℝ} :
    SatisfiesKLAtWith f xBar η φ ↔
      TauCeti.IsDesingularizingOn η φ ∧
        ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, 0 < f x - f xBar → f x - f xBar < η →
          1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖ :=
  Iff.rfl

/-- A function `f : ℝⁿ → ℝ` enjoys the Kurdyka–Łojasiewicz (`KL`) property at `xBar` if
`SatisfiesKLAtWith f xBar η φ` holds for some `η > 0` and desingularizing `φ`. -/
def HasKLPropertyAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ η φ, SatisfiesKLAtWith f xBar η φ

theorem hasKLPropertyAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    HasKLPropertyAt f xBar = (∃ η φ, SatisfiesKLAtWith f xBar η φ) := by
  rfl

@[simp, grind =]
theorem hasKLPropertyAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    HasKLPropertyAt f xBar ↔ ∃ η φ, SatisfiesKLAtWith f xBar η φ :=
  Iff.rfl

/-- Equivalence of `HasKLPropertyAt` with the extended-real formulation allowing `η ∈ (0, ∞]`
(`η : EReal`, `0 < η`). -/
theorem hasKLPropertyAt_iff_ereal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    HasKLPropertyAt f xBar ↔
      ∃ η : EReal, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ φ : ℝ → ℝ,
        φ 0 = 0 ∧
        (∀ t : ℝ, 0 ≤ t → (t : EReal) < η → 0 ≤ φ t) ∧
        ContinuousOn φ {t : ℝ | 0 ≤ t ∧ (t : EReal) < η} ∧
        ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ (t : EReal) < η} φ ∧
        ContDiffOn ℝ 1 φ {t : ℝ | 0 < t ∧ (t : EReal) < η} ∧
        (∀ t : ℝ, 0 < t → (t : EReal) < η → 0 < deriv φ t) ∧
        ∀ x ∈ U, 0 < f x - f xBar → ((f x - f xBar : ℝ) : EReal) < η →
          1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖ := by
  constructor
  · rintro ⟨η, φ, hdes, U, hU, hkl⟩
    rw [isDesingularizingOn_iff_contDiffOn_one] at hdes
    rcases hdes with ⟨hη, h0, hnn, hcont, hconc, hcd, hpos⟩
    have hIco : {t : ℝ | 0 ≤ t ∧ (t : EReal) < (η : EReal)} = Ico 0 η := by
      ext t; simp [EReal.coe_lt_coe_iff]
    have hIoo : {t : ℝ | 0 < t ∧ (t : EReal) < (η : EReal)} = Ioo 0 η := by
      ext t; simp [EReal.coe_lt_coe_iff]
    refine ⟨(η : EReal), EReal.coe_pos.2 hη, U, hU, φ, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht0 htη
      exact hnn t ⟨ht0, EReal.coe_lt_coe_iff.1 htη⟩
    · rwa [hIco]
    · rwa [hIco]
    · rwa [hIoo]
    · intro t ht0 htη
      exact hpos t ⟨ht0, EReal.coe_lt_coe_iff.1 htη⟩
    · intro x hx hpos_f hlt_f
      exact hkl x hx hpos_f (EReal.coe_lt_coe_iff.1 hlt_f)
  · rintro ⟨η, hη_pos, U, hU, φ, h0, hnn, hcont, hconc, hcd, hpos, hkl⟩
    let η₀ : ℝ := match η with
      | ⊤ => 1
      | ⊥ => 1
      | (r : ℝ) => r
    have hη₀_pos : 0 < η₀ := by
      cases η with
      | top => exact zero_lt_one
      | bot => exact absurd hη_pos (not_lt.2 bot_le)
      | coe r => exact EReal.coe_pos.1 hη_pos
    have hη₀_le : (η₀ : EReal) ≤ η := by
      cases η with
      | top => exact le_top
      | bot => exact absurd hη_pos (not_lt.2 bot_le)
      | coe r => exact le_rfl
    have hsub_Ico : Ico 0 η₀ ⊆ {t : ℝ | 0 ≤ t ∧ (t : EReal) < η} := fun t ht ↦
      ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans_le hη₀_le⟩
    have hsub_Ioo : Ioo 0 η₀ ⊆ {t : ℝ | 0 < t ∧ (t : EReal) < η} := fun t ht ↦
      ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans_le hη₀_le⟩
    refine ⟨η₀, φ, isDesingularizingOn_iff_contDiffOn_one.2
      ⟨hη₀_pos, h0, fun t ht ↦ hnn t (hsub_Ico ht).1 (hsub_Ico ht).2,
        hcont.mono hsub_Ico, hconc.subset hsub_Ico (convex_Ico 0 η₀),
        hcd.mono hsub_Ioo, fun t ht ↦ hpos t (hsub_Ioo ht).1 (hsub_Ioo ht).2⟩,
      U, hU, fun x hx h1 h2 ↦
        hkl x hx h1 ((EReal.coe_lt_coe_iff.2 h2).trans_le hη₀_le)⟩

/-- For any `C¹`-smooth function `f : ℝⁿ → ℝ`, `HasKLPropertyAt f xBar` coincides with the
limiting-subdifferential KL property `VariationalAnalysis.HasLocalSubdiffKLAt` on
`(f · : EReal)`. -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    HasKLPropertyAt f xBar ↔
      VariationalAnalysis.HasLocalSubdiffKLAt (fun x ↦ (f x : EReal)) xBar := by
  rw [hasKLPropertyAt_iff, VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  have hsub : ∀ x,
      VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x = {fderiv ℝ f x} :=
    fun x ↦ VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf.contDiffAt
  have hnorm : ∀ x, ‖fderiv ℝ f x‖ = ‖gradient f x‖ := fun x ↦ by
    rw [← toDual_gradient (f := f) (x := x), LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨η, φ, hdes, U, hU, hkl⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, U, hU, η, φ,
      VariationalAnalysis.satisfiesSubdiffKLOn_iff.2 ⟨hdes, ?_⟩⟩
    intro x hx _ _ hmem ξ hξ
    rw [EReal.toReal_coe, EReal.toReal_coe] at hmem
    rw [hsub x, mem_singleton_iff] at hξ
    rw [hξ, hnorm x]
    exact hkl x hx (sub_pos.2 hmem.1) (by linarith [hmem.2])
  · rintro ⟨_, _, U, hU, η, φ, hsubkl⟩
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hsubkl
    rcases hsubkl with ⟨hdes, hkl⟩
    refine ⟨η, φ, hdes, U, hU, fun x hx hpos hlt ↦ ?_⟩
    have hmem : ((f x : EReal)).toReal ∈ Ioo ((f xBar : EReal)).toReal
        (((f xBar : EReal)).toReal + η) := by
      simp only [EReal.toReal_coe]
      exact ⟨by linarith, by linarith⟩
    have h1 := hkl x hx (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmem (fderiv ℝ f x)
      (by rw [hsub x]; exact mem_singleton _)
    rwa [hnorm x] at h1

/-- Power desingularizing profile `φ(t) = M * (max t 0) ^ (1 - q)`, agreeing with `M * t ^ (1 - q)`
for all `t ≥ 0`. -/
noncomputable def klPowerProfile (M q t : ℝ) : ℝ :=
  M * (max t 0) ^ (1 - q)

theorem klPowerProfile_def (M q t : ℝ) :
    klPowerProfile M q t = M * (max t 0) ^ (1 - q) := by
  rfl

/-- On `[0, ∞)`, `klPowerProfile M q t` coincides with `M * t ^ (1 - q)`. -/
theorem klPowerProfile_of_nonneg {M q t : ℝ} (ht : 0 ≤ t) :
    klPowerProfile M q t = M * t ^ (1 - q) := by
  rw [klPowerProfile_def, max_eq_left ht]

@[simp, grind =]
theorem klPowerProfile_zero (M : ℝ) {q : ℝ} (hq : q < 1) :
    klPowerProfile M q 0 = 0 := by
  rw [klPowerProfile_of_nonneg le_rfl, Real.zero_rpow (sub_pos.2 hq).ne', mul_zero]

/-- Derivative formula `(klPowerProfile M q)'(t) = M * (1 - q) * t ^ (-q)` for `t > 0`. -/
theorem hasDerivAt_klPowerProfile {M q t : ℝ} (ht : 0 < t) :
    HasDerivAt (klPowerProfile M q) (M * (1 - q) * t ^ (-q)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ M * s ^ (1 - q)) (M * ((1 - q) * t ^ (1 - q - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul M
  have heq : klPowerProfile M q =ᶠ[𝓝 t] fun s : ℝ ↦ M * s ^ (1 - q) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact klPowerProfile_of_nonneg hs.le
  convert hpow.congr_of_eventuallyEq heq using 1
  have hexp : 1 - q - 1 = -q := by ring
  rw [hexp]
  ring

@[simp]
theorem deriv_klPowerProfile {M q t : ℝ} (ht : 0 < t) :
    deriv (klPowerProfile M q) t = M * (1 - q) * t ^ (-q) :=
  (hasDerivAt_klPowerProfile ht).deriv

/-- `klPowerProfile M q` is a valid desingularizing function on `[0, η)` for every `η > 0`,
`M > 0`, and `q ∈ [0, 1)`. -/
theorem isDesingularizingOn_klPowerProfile {η M q : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hq : q ∈ Ico (0 : ℝ) 1) :
    TauCeti.IsDesingularizingOn η (klPowerProfile M q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hloj := TauCeti.isDesingularizingOn_lojasiewiczProfile (η := η)
    (c := M * (1 - q)) (θ := q) hη (mul_pos hM h1q) hq
  have heq : Set.EqOn (TauCeti.lojasiewiczProfile (M * (1 - q)) q) (klPowerProfile M q)
      (Ici 0) := fun t ht ↦ by
    rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hq.2 ht, klPowerProfile_of_nonneg ht,
      mul_div_cancel_right₀ M h1q.ne']
  rw [TauCeti.isDesingularizingOn_iff] at hloj ⊢
  rcases hloj with ⟨_, _, hcont, hconc, _⟩
  refine ⟨hη, klPowerProfile_zero M hq.2,
    hcont.congr fun t ht ↦ (heq ht.1).symm,
    hconc.congr fun t ht ↦ heq ht.1, fun r hr ↦ ?_⟩
  exact ⟨(hasDerivAt_klPowerProfile hr.1).differentiableAt, by
    rw [deriv_klPowerProfile hr.1]
    exact mul_pos (mul_pos hM h1q) (Real.rpow_pos_of_pos hr.1 (-q))⟩

/-- Every `C¹`-smooth function `f : ℝⁿ → ℝ` satisfies the KL property at every nonstationary
point `xBar` (`∇ f xBar ≠ 0`) with power profile `klPowerProfile M q` for any exponent
`q ∈ [0, 1)`. -/
theorem satisfiesKLAtWith_klPowerProfile_of_not_isStationaryPoint {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {xBar : EuclideanSpace ℝ (Fin n)} (hstat : ¬ IsStationaryPoint f xBar)
    {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    ∃ M > 0, SatisfiesKLAtWith f xBar 1 (klPowerProfile M q) := by
  rw [isStationaryPoint_iff] at hstat
  have hpos_norm : 0 < ‖gradient f xBar‖ := norm_pos_iff.2 hstat
  have hcont_grad : Continuous (gradient f) := continuous_gradient_of_contDiff hf
  let c₀ : ℝ := ‖gradient f xBar‖ / 2
  have hc₀ : 0 < c₀ := half_pos hpos_norm
  have hU : {x | c₀ ≤ ‖gradient f x‖} ∈ 𝓝 xBar :=
    hcont_grad.norm.continuousAt.preimage_mem_nhds (Ici_mem_nhds (half_lt_self hpos_norm))
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  let M : ℝ := 1 / ((1 - q) * c₀)
  have hM : 0 < M := div_pos zero_lt_one (mul_pos h1q hc₀)
  refine ⟨M, hM, isDesingularizingOn_klPowerProfile zero_lt_one hM hq,
    {x | c₀ ≤ ‖gradient f x‖}, hU, fun x hx hfx_pos hfx_lt ↦ ?_⟩
  rw [deriv_klPowerProfile hfx_pos]
  have hrpow_ge : 1 ≤ (f x - f xBar) ^ (-q) := by
    have hle : (f x - f xBar) ^ q ≤ 1 := by
      calc (f x - f xBar) ^ q ≤ 1 ^ q := Real.rpow_le_rpow hfx_pos.le hfx_lt.le hq.1
        _ = 1 := Real.one_rpow q
    rw [Real.rpow_neg hfx_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hfx_pos q) |>.2 hle
  calc (1 : ℝ)
      = M * (1 - q) * 1 * c₀ := by
          dsimp [M]; field_simp [h1q.ne', hc₀.ne']
    _ ≤ M * (1 - q) * (f x - f xBar) ^ (-q) * ‖gradient f x‖ := by
        refine mul_le_mul ?_ hx hc₀.le (mul_nonneg (mul_nonneg hM.le h1q.le)
          (Real.rpow_nonneg hfx_pos.le (-q)))
        exact mul_le_mul_of_nonneg_left hrpow_ge (mul_nonneg hM.le h1q.le)

/-- `HasKLPropertyAt f xBar` holds automatically at every nonstationary point of a `C¹`-smooth
function `f`. -/
theorem hasKLPropertyAt_of_not_isStationaryPoint {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    {xBar : EuclideanSpace ℝ (Fin n)} (hstat : ¬ IsStationaryPoint f xBar) :
    HasKLPropertyAt f xBar := by
  obtain ⟨M, _, hkl⟩ := satisfiesKLAtWith_klPowerProfile_of_not_isStationaryPoint hf hstat
    (q := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨1, klPowerProfile M (1 / 2), hkl⟩

/-- Quasi-subadditivity of `(φ')⁻¹` on `(0, η)`, requiring `C * (φ'(x + y))⁻¹ ≤ (φ' x)⁻¹ + (φ' y)⁻¹`
whenever `x, y ∈ (0, η)` and `x + y < η`. -/
def SatisfiesDesingularizingSumBound (η : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ x ∈ Ioo 0 η, ∀ y ∈ Ioo 0 η, x + y < η →
    C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹

theorem satisfiesDesingularizingSumBound_def (η : ℝ) (φ : ℝ → ℝ) :
    SatisfiesDesingularizingSumBound η φ =
      (∃ C > 0, ∀ x ∈ Ioo 0 η, ∀ y ∈ Ioo 0 η, x + y < η →
        C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹) := by
  rfl

@[simp, grind =]
theorem satisfiesDesingularizingSumBound_iff {η : ℝ} {φ : ℝ → ℝ} :
    SatisfiesDesingularizingSumBound η φ ↔
      ∃ C > 0, ∀ x ∈ Ioo 0 η, ∀ y ∈ Ioo 0 η, x + y < η →
        C * (deriv φ (x + y))⁻¹ ≤ (deriv φ x)⁻¹ + (deriv φ y)⁻¹ :=
  Iff.rfl

/-- `SatisfiesDesingularizingSumBound η (klPowerProfile M q)` holds with constant `C = 1` for every
power desingularizing function `φ(t) = M * t ^ (1 - q)` with `M > 0` and `q ∈ [0, 1)`. -/
theorem satisfiesDesingularizingSumBound_klPowerProfile {M q : ℝ} (hM : 0 < M)
    (hq : q ∈ Ico (0 : ℝ) 1) (η : ℝ) :
    SatisfiesDesingularizingSumBound η (klPowerProfile M q) := by
  refine ⟨1, zero_lt_one, fun x hx y hy _ ↦ ?_⟩
  have hxy : 0 < x + y := add_pos hx.1 hy.1
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  rw [one_mul, deriv_klPowerProfile hx.1, deriv_klPowerProfile hy.1, deriv_klPowerProfile hxy]
  have hinv : ∀ t : ℝ, 0 < t → (M * (1 - q) * t ^ (-q))⁻¹ = t ^ q / (M * (1 - q)) := fun t ht ↦ by
    rw [mul_inv_rev, Real.rpow_neg ht.le, inv_inv, div_eq_mul_inv]
  rw [hinv x hx.1, hinv y hy.1, hinv (x + y) hxy, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hM h1q).le
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · simp
  · have h1 : x / (x + y) ≤ (x / (x + y)) ^ q := by
      have hdiv_pos : 0 < x / (x + y) := div_pos hx.1 hxy
      have hdiv_le : x / (x + y) ≤ 1 := (div_le_one hxy).2 (by linarith [hy.1])
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hq.2.le
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ q := by
      have hdiv_pos : 0 < y / (x + y) := div_pos hy.1 hxy
      have hdiv_le : y / (x + y) ≤ 1 := (div_le_one hxy).2 (by linarith [hx.1])
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hq.2.le
    have hsum : 1 ≤ (x ^ q + y ^ q) / (x + y) ^ q := by
      calc (1 : ℝ) = x / (x + y) + y / (x + y) := by rw [← add_div, div_self hxy.ne']
        _ ≤ (x / (x + y)) ^ q + (y / (x + y)) ^ q := add_le_add h1 h2
        _ = (x ^ q + y ^ q) / (x + y) ^ q := by
            rw [Real.div_rpow hx.1.le hxy.le, Real.div_rpow hy.1.le hxy.le, add_div]
    exact (one_le_div (Real.rpow_pos_of_pos hxy q)).1 hsum

end Papers.arxiv_2401_08060
