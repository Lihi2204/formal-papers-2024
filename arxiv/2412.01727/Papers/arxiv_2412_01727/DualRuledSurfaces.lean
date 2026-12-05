module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khadidja Derkaoui, Fouzi Hathout, Murat
   Bekar, Yusuf Yayli, "Ruled surfaces and hyper-dual tangent sphere bundle", arXiv:2412.01727,
   https://arxiv.org/abs/2412.01727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_01727.DualHyperDualFoundations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Ruled Surfaces, Hyper-Dual Arc-Length Developability, and Euclidean Congruences

This module formalizes Section 4 (*Ruled surfaces according to hyper-dual tangent sphere bundle*)
of K. Derkaoui, F. Hathout, M. Bekar, and Y. Yayli, *Ruled surfaces and hyper-dual tangent sphere
bundle* (`arXiv:2412.01727v1`), under standard Lean axioms:

1. **Dual ruled surfaces and the hyper-dual correspondence**: parametric ruled surfaces
   `dualRuledSurface` in `DualVec`, developability criteria `IsDevelopableDualAt` and
   `IsDevelopableDual`, the ruled surface `hyperDualCurveRuledSurface` (`A × A* + U • A`)
   associated with a hyper-dual sphere curve `Γ₂`, exact recovery of `(A, A*)` from `Φ₂`, and the
   canonical bijections `hyperDualSphereCurveEquivCanonicalDualRuled` and
   `hyperDualSphereCurveEquivOrientedDualLineCongruence`.
2. **Differential developability characterization**: differentiation of `⟨A, A⟩ = 1` and
   `⟨A, A*⟩ = 0` along curves in `𝕊²_{𝔻₂}`, the determinant identity
   `det((A × A*)', A, A') = ⟨A', A*'⟩` (`= -det((A × A*)', A', A)`), and the four-component
   criterion `⟪a₀', a₂'⟫ = 0 ∧ ⟪a₀', a₃'⟫ = -⟪a₁', a₂'⟫` (`isDevelopableDualAt_hyperDualCurve_iff`
   and `isDevelopableDual_hyperDualCurve_iff`).
3. **Hyper-dual, dual, and real arc-length criteria**: `realCurveArcLength`, `dualCurveArcLength`,
   and `hyperDualCurveArcLength` via `intervalIntegral`, component expansions of hyper-dual arc
   length, the Hathout–Bekar–Yayli dual arc-length developability equivalence, the equivalence
   between dual developability and equality of hyper-dual and dual arc lengths, the sharp joint
   equivalence with real arc length, and a smooth unit-speed counterexample separating the two
   branches.
4. **Euclidean real/dual surface decomposition and shifted coupled pairs**: decomposition of
   `Φ₂(t, u + ε u*)` into the real ruled surface `dualRuledRealPart` (`I`) and orthogonal-ruling
   congruence `dualRuledDualPart` (`II`) with base curve `congruenceBaseCurve` (`K`), together
   with the shifted coupled family `shiftedRealPart` (`Ī`) and `shiftedDualPart` (`ĪĪ`), a smooth
   unit-norm counterexample where `Ī` and `ĪĪ` lie in parallel disjoint planes, the exact
   compatibility condition `⟪a₁, a₂⟫ = ⟪a₁, a₃⟫` and normalized shift `prop3NormalizedG`, and a
   non-degenerate smooth witness on `U𝕊²_{𝔻₂}`.

## Main declarations

- Dual ruled surfaces & bijections: `dualRuledSurface`, `IsDevelopableDualAt`,
  `IsDevelopableDual`, `hyperDualCurveBase`, `hyperDualCurveRuledSurface`,
  `recoverHyperDualCurveFromSurface`, `hyperDualCurveRuledSurface_injOn`,
  `unitHyperDualSphereEquivOrientedDualLine`, `hyperDualSphereCurveEquivCanonicalDualRuled`,
  `hyperDualSphereCurveEquivOrientedDualLineCongruence`.
- Differential developability: `dualInner_self_deriv_eq_zero`,
  `dualInner_deriv_fst_add_snd_eq_zero`, `det_hyperDualCurveRuledSurface_eq_dualInner_deriv`,
  `det_hyperDualCurveRuledSurface_swap_eq_neg_dualInner_deriv`,
  `isDevelopableDualAt_hyperDualCurve_iff`, `isDevelopableDual_hyperDualCurve_iff`.
- Arc-length developability & counterexample: `realCurveArcLength`, `dualCurveArcLength`,
  `hyperDualCurveArcLength`, `hyperDualCurveArcLength_eq_dualPair`,
  `hyperDualCurveArcLength_eq_four_components`, `hyperDualCurveArcLength_of_unitSpeed`,
  `isDevelopableReal_hyperDualFst_iff_inner_deriv`,
  `isDevelopableReal_hyperDualFst_iff_same_arcLength`, `isDevelopableDual_iff_same_dual_arcLength`,
  `isDevelopableDual_iff_cor2_disjunction`, `isDevelopableDual_and_real_iff_same_real_arcLength`,
  `erratum_cor_2_part_ii_counterexample`.
- Euclidean congruences & shifted pairs: `dualRuledRealPart`, `congruenceBaseCurve`,
  `dualRuledDualPart`, `hyperDualCurveRuledSurface_decomp`,
  `prop2_real_surface_and_orthogonal_congruence`, `shiftedRealPart`, `shiftedDualPart`,
  `prop3PaperF`, `prop3PaperG`, `prop3NormalizedG`, `erratum_prop_3_disjoint_planes_counterexample`,
  `prop3_common_base_iff`, `prop3_infinite_family`, `prop3_nondegenerate_unitSphere_witness`.

## Source correspondence (`arXiv:2412.01727v1`)

- Section 4, Definition 7 and Theorem 8: `dualRuledSurface`, `IsDevelopableDualAt`,
  `IsDevelopableDual`, `hyperDualCurveBase`, `hyperDualCurveRuledSurface`,
  `recoverHyperDualCurveFromSurface`, `hyperDualSphereCurveEquivCanonicalDualRuled`,
  `hyperDualSphereCurveEquivOrientedDualLineCongruence`.
- Section 4, Proposition 9: `det_hyperDualCurveRuledSurface_eq_dualInner_deriv`,
  `det_hyperDualCurveRuledSurface_swap_eq_neg_dualInner_deriv`,
  `isDevelopableDualAt_hyperDualCurve_iff`, `isDevelopableDual_hyperDualCurve_iff`.
- Section 4, Corollary 10 and Eqs. (15)–(16): `realCurveArcLength`, `dualCurveArcLength`,
  `hyperDualCurveArcLength`, `hyperDualCurveArcLength_eq_dualPair`,
  `hyperDualCurveArcLength_eq_four_components`, `hyperDualCurveArcLength_of_unitSpeed`,
  `isDevelopableReal_hyperDualFst_iff_same_arcLength`,
  `isDevelopableDual_iff_same_dual_arcLength`, `isDevelopableDual_iff_cor2_disjunction`,
  `isDevelopableDual_and_real_iff_same_real_arcLength`, `erratum_cor_2_part_ii_counterexample`.
- Section 4, Proposition 11: `dualRuledRealPart`, `congruenceBaseCurve`, `dualRuledDualPart`,
  `hyperDualCurveRuledSurface_decomp`, `prop2_real_surface_and_orthogonal_congruence`.
- Section 4, Proposition 12 and Eq. (17): `shiftedRealPart`, `shiftedDualPart`, `prop3PaperF`,
  `prop3PaperG`, `prop3NormalizedG`, `erratum_prop_3_disjoint_planes_counterexample`,
  `prop3_common_base_iff`, `prop3_infinite_family`, `prop3_nondegenerate_unitSphere_witness`.

## Formalization notes

- **Section 4, Corollary 10 (`arXiv:2412.01727v1`)**: Assertion (i)
  (`hyperDualCurveArcLength Γ₂ = inl ∘ dualCurveArcLength A`) is already necessary and sufficient
  for `Φ₂` to be developable (`isDevelopableDual_iff_same_dual_arcLength`), so the literal
  disjunction `iff ((i) or (ii))` holds (`isDevelopableDual_iff_cor2_disjunction`), while assertion
  (ii) separately characterizes the stronger conjunction of dual developability of `Φ₂` and real
  developability of `Φ` (`isDevelopableDual_and_real_iff_same_real_arcLength`), as witnessed by
  `erratum_cor_2_part_ii_counterexample`.
- **Section 4, Proposition 12 and Eq. (17) (`arXiv:2412.01727v1`)**: The printed proof breaks off
  mid-sentence. Along `{a₀, a₁, a₀ × a₁}` (for `a₁ ≠ 0`), matching `Ī(t, 0) = ĪĪ(t, 0)` requires
  dividing `g(t)` by `‖a₁(t)‖²` (`prop3NormalizedG`, agreeing with `prop3PaperG` when
  `‖a₁(t)‖ = 1`) together with the normal compatibility `⟪a₁(t), a₂(t)⟫ = ⟪a₁(t), a₃(t)⟫`
  (`prop3_common_base_iff`); `erratum_prop_3_disjoint_planes_counterexample` exhibits a smooth
  curve in `U𝕊²_{𝔻₂}` with `‖a₁(t)‖ = 1` where `Ī` and `ĪĪ` lie in the disjoint planes `z = 0`
  and `z = 1` for every choice of `f`, `g`, and `u*`.
-/

public section

open DualNumber Filter Function Matrix MeasureTheory Set TrivSqZeroExt WithLp
open scoped ContDiff Interval Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_01727

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Dual ruled surfaces in `DualVec` and the `𝕊²_{𝔻₂}` correspondence -/

/-- Parametric ruled surface `Φ₂(t, U) = B(t) + U • B*(t)` in `DualVec` with base curve `B`,
ruling curve `B*`, real parameter `t : ℝ`, and dual ruling parameter `U : DualReal`. -/
def dualRuledSurface (B BStar : ℝ → DualVec) (t : ℝ) (U : DualReal) : DualVec :=
  B t + U • BStar t

/-- Definitional unfolding of `dualRuledSurface`. -/
theorem dualRuledSurface_def (B BStar : ℝ → DualVec) (t : ℝ) (U : DualReal) :
    dualRuledSurface B BStar t U = B t + U • BStar t := by rfl

@[simp, grind =] theorem dualRuledSurface_zero_right (B BStar : ℝ → DualVec) (t : ℝ) :
    dualRuledSurface B BStar t 0 = B t := by simp [dualRuledSurface_def]

/-- Recovering the ruling `B*(t)` of `dualRuledSurface` as `Φ₂(t, 1) - Φ₂(t, 0)`. -/
theorem dualRuledSurface_one_sub_zero (B BStar : ℝ → DualVec) (t : ℝ) :
    dualRuledSurface B BStar t 1 - dualRuledSurface B BStar t 0 = BStar t := by
  simp [dualRuledSurface_def]

@[simp, grind =] theorem dualVecFst_dualRuledSurface
    (B BStar : ℝ → DualVec) (t : ℝ) (U : DualReal) :
    dualVecFst (dualRuledSurface B BStar t U) =
      dualVecFst (B t) + U.fst • dualVecFst (BStar t) := by simp [dualRuledSurface_def]

@[simp, grind =] theorem dualVecSnd_dualRuledSurface
    (B BStar : ℝ → DualVec) (t : ℝ) (U : DualReal) :
    dualVecSnd (dualRuledSurface B BStar t U) =
      dualVecSnd (B t) + (U.fst • dualVecSnd (BStar t) + U.snd • dualVecFst (BStar t)) := by
  simp [dualRuledSurface_def]

/-- Pointwise developability `det(B'(t), B*(t), B*'(t)) = 0` of `dualRuledSurface B BStar`
at `t`. -/
def IsDevelopableDualAt (B BStar : ℝ → DualVec) (t : ℝ) : Prop :=
  Matrix.det ![deriv B t, BStar t, deriv BStar t] = 0

/-- Definitional unfolding of `IsDevelopableDualAt`. -/
theorem isDevelopableDualAt_def (B BStar : ℝ → DualVec) (t : ℝ) :
    IsDevelopableDualAt B BStar t ↔ Matrix.det ![deriv B t, BStar t, deriv BStar t] = 0 := by rfl

/-- Global developability `∀ t, IsDevelopableDualAt B BStar t` of `dualRuledSurface B BStar`. -/
def IsDevelopableDual (B BStar : ℝ → DualVec) : Prop := ∀ t, IsDevelopableDualAt B BStar t

/-- Definitional unfolding of `IsDevelopableDual`. -/
theorem isDevelopableDual_def (B BStar : ℝ → DualVec) :
    IsDevelopableDual B BStar ↔ ∀ t, IsDevelopableDualAt B BStar t := by rfl

/-- Swapping the last two rows of a `3 × 3` matrix over `DualReal` negates the determinant. -/
theorem det_dualVec_swap_last (U V W : DualVec) :
    Matrix.det ![U, W, V] = -Matrix.det ![U, V, W] := by
  rw [← triple_product_eq_det, ← triple_product_eq_det, ← cross_anticomm, dotProduct_neg]

/-- Equivalence of `det(B'(t), B*'(t), B*(t)) = 0` with `IsDevelopableDualAt B BStar t`. -/
theorem det_swap_eq_zero_iff_isDevelopableDualAt (B BStar : ℝ → DualVec) (t : ℝ) :
    Matrix.det ![deriv B t, deriv BStar t, BStar t] = 0 ↔ IsDevelopableDualAt B BStar t := by
  rw [det_dualVec_swap_last, neg_eq_zero, isDevelopableDualAt_def]

/-- Dual triple-product characterization `⟨B'(t), B*(t) × B*'(t)⟩ = 0` of pointwise dual
developability. -/
theorem isDevelopableDualAt_iff_dualInner_cross (B BStar : ℝ → DualVec) (t : ℝ) :
    IsDevelopableDualAt B BStar t ↔
      dualInner (deriv B t) (BStar t ⨯₃ deriv BStar t) = 0 := by
  rw [isDevelopableDualAt_def, ← triple_product_eq_det, ← dualInner_def]

/-- Canonical orthogonal base curve `B(t) = A(t) × A*(t)` in `DualVec` associated with a hyper-dual
curve `Γ₂(t) = A(t) + ε* A*(t)`. -/
def hyperDualCurveBase (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : DualVec :=
  hyperDualVecFst (Γ₂ t) ⨯₃ hyperDualVecSnd (Γ₂ t)

/-- Definitional unfolding of `hyperDualCurveBase`. -/
theorem hyperDualCurveBase_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    hyperDualCurveBase Γ₂ t = hyperDualVecFst (Γ₂ t) ⨯₃ hyperDualVecSnd (Γ₂ t) := by rfl

/-- Canonical dual ruled surface `Φ₂(t, U) = A(t) × A*(t) + U • A(t)` associated with a hyper-dual
curve `Γ₂ : ℝ → HyperDualVec`. -/
def hyperDualCurveRuledSurface (Γ₂ : ℝ → HyperDualVec) (t : ℝ) (U : DualReal) : DualVec :=
  dualRuledSurface (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) t U

/-- Definitional unfolding of `hyperDualCurveRuledSurface`. -/
theorem hyperDualCurveRuledSurface_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) (U : DualReal) :
    hyperDualCurveRuledSurface Γ₂ t U =
      dualRuledSurface (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) t U := by rfl

@[simp, grind =] theorem hyperDualCurveRuledSurface_apply
    (Γ₂ : ℝ → HyperDualVec) (t : ℝ) (U : DualReal) :
    hyperDualCurveRuledSurface Γ₂ t U =
      hyperDualVecFst (Γ₂ t) ⨯₃ hyperDualVecSnd (Γ₂ t) + U • hyperDualVecFst (Γ₂ t) := by rfl

private lemma mem_unitSphere_of_mem_unitUnitSphere {A₂ : HyperDualVec}
    (h : A₂ ∈ unitHyperDualUnitSphereSet) : A₂ ∈ unitHyperDualSphereSet :=
  mem_unitHyperDualSphereSet_iff.mpr
    ((isUnitHyperDualUnitVec_def A₂).mp (mem_unitHyperDualUnitSphereSet_iff.mp h)).1

/-- Exact pointwise recovery of both `DualVec` components `(A(t), A*(t))` of any hyper-dual sphere
curve `Γ₂` from its associated dual ruled surface `Φ₂ = hyperDualCurveRuledSurface Γ₂`. -/
theorem recoverHyperDualCurveFromSurface {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) (t : ℝ) :
    let Φ₂ := hyperDualCurveRuledSurface Γ₂
    Φ₂ t 1 - Φ₂ t 0 = hyperDualVecFst (Γ₂ t) ∧
      Φ₂ t 0 ⨯₃ (Φ₂ t 1 - Φ₂ t 0) = hyperDualVecSnd (Γ₂ t) := by
  obtain ⟨hA_unit, hAAStar⟩ :=
    isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))
  have hAA : hyperDualVecFst (Γ₂ t) ⬝ᵥ hyperDualVecFst (Γ₂ t) = 1 :=
    dotProduct_self_of_isUnitDualVec hA_unit
  have hAStarA : hyperDualVecSnd (Γ₂ t) ⬝ᵥ hyperDualVecFst (Γ₂ t) = 0 := by
    rw [dotProduct_comm, ← dualInner_def]; exact hAAStar
  dsimp only
  have hsub : hyperDualCurveRuledSurface Γ₂ t 1 - hyperDualCurveRuledSurface Γ₂ t 0 =
      hyperDualVecFst (Γ₂ t) := by
    rw [hyperDualCurveRuledSurface_def, hyperDualCurveRuledSurface_def,
      dualRuledSurface_one_sub_zero]
  refine ⟨hsub, ?_⟩
  rw [hsub, hyperDualCurveRuledSurface_def, dualRuledSurface_zero_right, hyperDualCurveBase_def,
    cross_cross_eq_smul_sub_smul, hAA, hAStarA, one_smul, zero_smul, sub_zero]

/-- Injectivity of `Γ₂ ↦ hyperDualCurveRuledSurface Γ₂` on curves valued in
`unitHyperDualSphereSet`. -/
theorem hyperDualCurveRuledSurface_injOn :
    Set.InjOn hyperDualCurveRuledSurface
      {Γ₂ : ℝ → HyperDualVec | ∀ t, Γ₂ t ∈ unitHyperDualSphereSet} := by
  intro Γ₂ hΓ₂ Δ₂ hΔ₂ hEq; funext t
  have hrec₁ := recoverHyperDualCurveFromSurface hΓ₂ t
  have hrec₂ := recoverHyperDualCurveFromSurface hΔ₂ t
  dsimp only at hrec₁ hrec₂; rw [hEq] at hrec₁
  exact hyperDualVec_ext (hrec₁.1.symm.trans hrec₂.1) (hrec₁.2.symm.trans hrec₂.2)

/-- Canonical bijection between curves `ℝ → UnitHyperDualSphere` and orthogonal-directrix
unit-ruling dual ruled surface data `(B, B*)` satisfying `IsUnitDualVec (B* t)` and
`⟨B(t), B*(t)⟩ = 0` for every `t : ℝ`. -/
def hyperDualSphereCurveEquivCanonicalDualRuled :
    (ℝ → UnitHyperDualSphere) ≃
      {p : (ℝ → DualVec) × (ℝ → DualVec) //
        ∀ t, IsUnitDualVec (p.2 t) ∧ dualInner (p.1 t) (p.2 t) = 0} where
  toFun Γ :=
    ⟨(hyperDualCurveBase (fun s ↦ (Γ s).1), fun s ↦ hyperDualVecFst (Γ s).1), fun t ↦ by
      dsimp only
      obtain ⟨hA, _⟩ :=
        isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp (Γ t).2)
      exact ⟨hA, by rw [hyperDualCurveBase_def, dualInner_comm, dualInner_self_cross]⟩⟩
  invFun p := fun t ↦
    ⟨mkHyperDualVec (p.1.2 t) (p.1.1 t ⨯₃ p.1.2 t), by
      rw [mem_unitHyperDualSphereSet_iff, isUnitHyperDualVec_iff_dualPair,
        hyperDualVecFst_mkHyperDualVec, hyperDualVecSnd_mkHyperDualVec]
      exact ⟨(p.2 t).1, dualInner_cross_self (p.1.1 t) (p.1.2 t)⟩⟩
  left_inv Γ := by
    funext t; apply Subtype.ext; dsimp only
    obtain ⟨hA_unit, hAAStar⟩ :=
      isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp (Γ t).2)
    have hAA : hyperDualVecFst (Γ t).1 ⬝ᵥ hyperDualVecFst (Γ t).1 = 1 :=
      dotProduct_self_of_isUnitDualVec hA_unit
    have hAStarA : hyperDualVecSnd (Γ t).1 ⬝ᵥ hyperDualVecFst (Γ t).1 = 0 := by
      rw [dotProduct_comm, ← dualInner_def]; exact hAAStar
    rw [hyperDualCurveBase_def, cross_cross_eq_smul_sub_smul, hAA, hAStarA, one_smul, zero_smul,
      sub_zero, mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd]
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · funext t; dsimp only
      obtain ⟨hBStar_unit, hBBStar⟩ := p.2 t
      have hBStar2 : p.1.2 t ⬝ᵥ p.1.2 t = 1 := dotProduct_self_of_isUnitDualVec hBStar_unit
      have hBBStar' : p.1.1 t ⬝ᵥ p.1.2 t = 0 := by rwa [← dualInner_def]
      rw [hyperDualCurveBase_def, hyperDualVecFst_mkHyperDualVec, hyperDualVecSnd_mkHyperDualVec,
        cross_cross_eq_smul_sub_smul', hBStar2, hBBStar', one_smul, zero_smul, sub_zero]
    · funext t; simp

@[simp, grind =] theorem hyperDualSphereCurveEquivCanonicalDualRuled_fst
    (Γ : ℝ → UnitHyperDualSphere) :
    (hyperDualSphereCurveEquivCanonicalDualRuled Γ).1.1 =
      hyperDualCurveBase (fun s ↦ (Γ s).1) := by rfl

@[simp, grind =] theorem hyperDualSphereCurveEquivCanonicalDualRuled_snd
    (Γ : ℝ → UnitHyperDualSphere) :
    (hyperDualSphereCurveEquivCanonicalDualRuled Γ).1.2 =
      fun s ↦ hyperDualVecFst (Γ s).1 := by rfl

/-- Canonical dual ruled surface from `hyperDualSphereCurveEquivCanonicalDualRuled Γ`. -/
theorem dualRuledSurface_hyperDualSphereCurveEquivCanonicalDualRuled
    (Γ : ℝ → UnitHyperDualSphere) :
    dualRuledSurface (hyperDualSphereCurveEquivCanonicalDualRuled Γ).1.1
        (hyperDualSphereCurveEquivCanonicalDualRuled Γ).1.2 =
      hyperDualCurveRuledSurface (fun s ↦ (Γ s).1) := by rfl

/-- Pointwise hyper-dual E. Study correspondence identifying `UnitHyperDualSphere` with oriented
dual lines `OrientedLineOver DualReal unitDualSphereSet` in `DualVec`. -/
def unitHyperDualSphereEquivOrientedDualLine :
    UnitHyperDualSphere ≃ OrientedLineOver DualReal unitDualSphereSet :=
  (Equiv.mk
    (fun A₂ : UnitHyperDualSphere ↦
      (⟨(hyperDualVecFst A₂.1, hyperDualVecSnd A₂.1), by
        obtain ⟨hA, hort⟩ :=
          isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp A₂.2)
        exact ⟨mem_unitDualSphereSet_iff.mpr hA, by rwa [← dualInner_def]⟩⟩ :
        {p : DualVec × DualVec | p.1 ∈ unitDualSphereSet ∧ p.1 ⬝ᵥ p.2 = 0}))
    (fun q ↦
      ⟨mkHyperDualVec q.1.1 q.1.2, by
        rw [mem_unitHyperDualSphereSet_iff, isUnitHyperDualVec_iff_dualPair,
          hyperDualVecFst_mkHyperDualVec, hyperDualVecSnd_mkHyperDualVec]
        exact ⟨mem_unitDualSphereSet_iff.mp q.2.1, by rw [dualInner_def]; exact q.2.2⟩⟩)
    (fun A₂ ↦ Subtype.ext (mkHyperDualVec_hyperDualVecFst_hyperDualVecSnd A₂.1))
    (fun q ↦ by apply Subtype.ext; apply Prod.ext <;> simp)).trans
    (orientedLineOverEquiv (R := DualReal) (S := unitDualSphereSet)
      (fun _ hA ↦ dotProduct_self_of_isUnitDualVec (mem_unitDualSphereSet_iff.mp hA))).symm

/-- Canonical bijection between curves `ℝ → UnitHyperDualSphere` and `1`-parameter families of
oriented dual lines `ℝ → OrientedLineOver DualReal unitDualSphereSet` whose carrier at parameter `t`
is `{ hyperDualCurveRuledSurface (fun s ↦ (Γ s).1) t U | U : DualReal }`. -/
def hyperDualSphereCurveEquivOrientedDualLineCongruence :
    (ℝ → UnitHyperDualSphere) ≃ (ℝ → OrientedLineOver DualReal unitDualSphereSet) :=
  Equiv.piCongrRight fun _ ↦ unitHyperDualSphereEquivOrientedDualLine

@[simp, grind =] theorem hyperDualSphereCurveEquivOrientedDualLineCongruence_dir
    (Γ : ℝ → UnitHyperDualSphere) (t : ℝ) :
    (hyperDualSphereCurveEquivOrientedDualLineCongruence Γ t).dir =
      hyperDualVecFst (Γ t).1 :=
  orientedLineOverEquiv_symm_dir _ _

@[simp, grind =] theorem hyperDualSphereCurveEquivOrientedDualLineCongruence_carrier
    (Γ : ℝ → UnitHyperDualSphere) (t : ℝ) :
    (hyperDualSphereCurveEquivOrientedDualLineCongruence Γ t).carrier =
      {x : DualVec | ∃ U : DualReal, x = hyperDualCurveRuledSurface (fun s ↦ (Γ s).1) t U} :=
  orientedLineOverEquiv_symm_carrier _ _

/-! ### 2. Differential developability characterization on `𝕊²_{𝔻₂}` -/

private def dualRealFstCLM : DualReal →L[ℝ] ℝ := TrivSqZeroExt.fstCLM ℝ ℝ
private def dualRealSndCLM : DualReal →L[ℝ] ℝ := TrivSqZeroExt.sndCLM ℝ ℝ

private def hyperDualRealFstCLM : HyperDualReal →L[ℝ] DualReal where
  toFun := TrivSqZeroExt.fst; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := TrivSqZeroExt.continuous_fst

private def hyperDualRealSndCLM : HyperDualReal →L[ℝ] DualReal where
  toFun := TrivSqZeroExt.snd; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := TrivSqZeroExt.continuous_snd

private lemma differentiableAt_hyperDualVecFst {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    DifferentiableAt ℝ (fun s ↦ hyperDualVecFst (Γ₂ s)) t := by
  rw [differentiableAt_pi]; intro i
  have heq : (fun s ↦ hyperDualVecFst (Γ₂ s) i) = fun s ↦ hyperDualRealFstCLM (Γ₂ s i) := by
    funext s; rw [hyperDualVecFst_apply]; rfl
  rw [heq]; exact hyperDualRealFstCLM.differentiableAt.comp t (differentiableAt_pi.mp hΓ₂ i)

private lemma differentiableAt_hyperDualVecSnd {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    DifferentiableAt ℝ (fun s ↦ hyperDualVecSnd (Γ₂ s)) t := by
  rw [differentiableAt_pi]; intro i
  have heq : (fun s ↦ hyperDualVecSnd (Γ₂ s) i) = fun s ↦ hyperDualRealSndCLM (Γ₂ s i) := by
    funext s; rw [hyperDualVecSnd_apply]; rfl
  rw [heq]; exact hyperDualRealSndCLM.differentiableAt.comp t (differentiableAt_pi.mp hΓ₂ i)

private lemma contDiff_hyperDualVecFst {Γ₂ : ℝ → HyperDualVec} {n : ℕ∞ω}
    (hΓ₂ : ContDiff ℝ n Γ₂) : ContDiff ℝ n (fun s ↦ hyperDualVecFst (Γ₂ s)) := by
  rw [contDiff_pi]; intro i
  have heq : (fun s ↦ hyperDualVecFst (Γ₂ s) i) = fun s ↦ hyperDualRealFstCLM (Γ₂ s i) := by
    funext s; rw [hyperDualVecFst_apply]; rfl
  rw [heq]; exact hyperDualRealFstCLM.contDiff.comp (contDiff_pi.mp hΓ₂ i)

private lemma continuous_dualVecFst_comp {F : ℝ → DualVec} (hF : Continuous F) :
    Continuous (fun s ↦ dualVecFst (F s)) := by
  have heq : (fun s ↦ dualVecFst (F s)) = fun s ↦ toLp 2 (fun i ↦ dualRealFstCLM (F s i)) := by
    funext s; rw [dualVecFst_def]; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ dualRealFstCLM.continuous.comp ((continuous_apply i).comp hF))

private lemma continuous_dualVecSnd_comp {F : ℝ → DualVec} (hF : Continuous F) :
    Continuous (fun s ↦ dualVecSnd (F s)) := by
  have heq : (fun s ↦ dualVecSnd (F s)) = fun s ↦ toLp 2 (fun i ↦ dualRealSndCLM (F s i)) := by
    funext s; rw [dualVecSnd_def]; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ dualRealSndCLM.continuous.comp ((continuous_apply i).comp hF))

private lemma continuous_hyperDualVecFst_comp {F : ℝ → HyperDualVec} (hF : Continuous F) :
    Continuous (fun s ↦ hyperDualVecFst (F s)) := by
  rw [continuous_pi_iff]; intro i
  have heq : (fun s ↦ hyperDualVecFst (F s) i) = fun s ↦ hyperDualRealFstCLM (F s i) := by
    funext s; rw [hyperDualVecFst_apply]; rfl
  rw [heq]; exact hyperDualRealFstCLM.continuous.comp ((continuous_apply i).comp hF)

private lemma continuous_hyperDualVecSnd_comp {F : ℝ → HyperDualVec} (hF : Continuous F) :
    Continuous (fun s ↦ hyperDualVecSnd (F s)) := by
  rw [continuous_pi_iff]; intro i
  have heq : (fun s ↦ hyperDualVecSnd (F s) i) = fun s ↦ hyperDualRealSndCLM (F s i) := by
    funext s; rw [hyperDualVecSnd_apply]; rfl
  rw [heq]; exact hyperDualRealSndCLM.continuous.comp ((continuous_apply i).comp hF)

private lemma hasDerivAt_dualInner {F G : ℝ → DualVec} {F' G' : DualVec} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ dualInner (F s) (G s)) (dualInner F' (G t) + dualInner (F t) G') t := by
  have hFi := hasDerivAt_pi.mp hF; have hGi := hasDerivAt_pi.mp hG
  have hsum : (fun s ↦ dualInner (F s) (G s)) =
      fun s ↦ F s 0 * G s 0 + F s 1 * G s 1 + F s 2 * G s 2 := by
    funext s; rw [dualInner_def, dotProduct, Fin.sum_univ_three]
  rw [hsum]
  refine ((((hFi 0).mul (hGi 0)).add ((hFi 1).mul (hGi 1))).add
    ((hFi 2).mul (hGi 2))).congr_deriv ?_
  rw [dualInner_def, dualInner_def, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private lemma hasDerivAt_dualCross {F G : ℝ → DualVec} {F' G' : DualVec} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ F s ⨯₃ G s) (F' ⨯₃ G t + F t ⨯₃ G') t := by
  rw [hasDerivAt_pi]; have hFi := hasDerivAt_pi.mp hF; have hGi := hasDerivAt_pi.mp hG
  intro i; fin_cases i
  · exact (((hFi 1).mul (hGi 2)).sub ((hFi 2).mul (hGi 1))).congr_deriv
      (by simp [cross_apply]; ring)
  · exact (((hFi 2).mul (hGi 0)).sub ((hFi 0).mul (hGi 2))).congr_deriv
      (by simp [cross_apply]; ring)
  · exact (((hFi 0).mul (hGi 1)).sub ((hFi 1).mul (hGi 0))).congr_deriv
      (by simp [cross_apply]; ring)

private lemma deriv_hyperDualCurveBase {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) :
    deriv (hyperDualCurveBase Γ₂) t =
      deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t ⨯₃ hyperDualVecSnd (Γ₂ t) +
        hyperDualVecFst (Γ₂ t) ⨯₃ deriv (fun s ↦ hyperDualVecSnd (Γ₂ s)) t :=
  (hasDerivAt_dualCross (differentiableAt_hyperDualVecFst hΓ₂).hasDerivAt
    (differentiableAt_hyperDualVecSnd hΓ₂).hasDerivAt).deriv

/-- Along any curve `A : ℝ → DualVec` differentiable at `t` and eventually in `unitDualSphereSet`
near `t`, `⟨A(t), A'(t)⟩ = 0`. -/
theorem dualInner_self_deriv_eq_zero {A : ℝ → DualVec} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hmem : ∀ᶠ s in 𝓝 t, A s ∈ unitDualSphereSet) :
    dualInner (A t) (deriv A t) = 0 := by
  have hconst : (fun s ↦ dualInner (A s) (A s)) =ᶠ[𝓝 t] fun _ ↦ (1 : DualReal) :=
    hmem.mono fun s hs ↦ (isUnitDualVec_iff_dualInner.mp (mem_unitDualSphereSet_iff.mp hs)).2
  have hd : deriv (fun s ↦ dualInner (A s) (A s)) t =
      dualInner (deriv A t) (A t) + dualInner (A t) (deriv A t) :=
    (hasDerivAt_dualInner hA.hasDerivAt hA.hasDerivAt).deriv
  rw [hconst.deriv_eq, deriv_const, dualInner_comm (deriv A t) (A t)] at hd
  have htwo : (2 : DualReal) * dualInner (A t) (deriv A t) = 0 := by linear_combination hd.symm
  have htwo_fst : (2 : DualReal).fst ≠ 0 := by change (2 : ℝ) ≠ 0; norm_num
  calc
    dualInner (A t) (deriv A t)
      = (dualRealInv 2 * 2) * dualInner (A t) (deriv A t) := by
          rw [dualRealInv_mul htwo_fst, one_mul]
    _ = dualRealInv 2 * ((2 : DualReal) * dualInner (A t) (deriv A t)) := by ring
    _ = 0 := by rw [htwo, mul_zero]

/-- Along any curve `Γ₂ : ℝ → HyperDualVec` differentiable at `t` and eventually in
`unitHyperDualSphereSet` near `t`, `⟨A'(t), A*(t)⟩ + ⟨A(t), A*'(t)⟩ = 0`. -/
theorem dualInner_deriv_fst_add_snd_eq_zero {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) (hmem : ∀ᶠ s in 𝓝 t, Γ₂ s ∈ unitHyperDualSphereSet) :
    dualInner (deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t) (hyperDualVecSnd (Γ₂ t)) +
      dualInner (hyperDualVecFst (Γ₂ t)) (deriv (fun s ↦ hyperDualVecSnd (Γ₂ s)) t) = 0 := by
  have hconst :
      (fun s ↦ dualInner (hyperDualVecFst (Γ₂ s)) (hyperDualVecSnd (Γ₂ s))) =ᶠ[𝓝 t]
        fun _ ↦ (0 : DualReal) :=
    hmem.mono fun s hs ↦
      (isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp hs)).2
  have hd := (hasDerivAt_dualInner (differentiableAt_hyperDualVecFst hΓ₂).hasDerivAt
    (differentiableAt_hyperDualVecSnd hΓ₂).hasDerivAt).deriv
  rw [hconst.deriv_eq, deriv_const] at hd
  exact hd.symm

/-- Local determinant identity for the dual ruled surface of a hyper-dual sphere curve:
`det((A × A*)'(t), A(t), A'(t)) = ⟨A'(t), A*'(t)⟩`. -/
theorem det_hyperDualCurveRuledSurface_eq_dualInner_deriv {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) (hmem : ∀ᶠ s in 𝓝 t, Γ₂ s ∈ unitHyperDualSphereSet) :
    Matrix.det ![deriv (hyperDualCurveBase Γ₂) t, hyperDualVecFst (Γ₂ t),
        deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t] =
      dualInner (deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t)
        (deriv (fun s ↦ hyperDualVecSnd (Γ₂ s)) t) := by
  set A : ℝ → DualVec := fun s ↦ hyperDualVecFst (Γ₂ s)
  set AStar : ℝ → DualVec := fun s ↦ hyperDualVecSnd (Γ₂ s)
  obtain ⟨hA_unit, hAAStar⟩ :=
    isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp hmem.self_of_nhds)
  have hAA : A t ⬝ᵥ A t = 1 := dotProduct_self_of_isUnitDualVec hA_unit
  have hAStarA : AStar t ⬝ᵥ A t = 0 := by rw [dotProduct_comm, ← dualInner_def]; exact hAAStar
  have hA_mem : ∀ᶠ s in 𝓝 t, A s ∈ unitDualSphereSet :=
    hmem.mono fun s hs ↦ mem_unitDualSphereSet_iff.mpr
      (isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp hs)).1
  have hAA' : A t ⬝ᵥ deriv A t = 0 := by
    rw [← dualInner_def]
    exact dualInner_self_deriv_eq_zero (differentiableAt_hyperDualVecFst hΓ₂) hA_mem
  have hA'A : deriv A t ⬝ᵥ A t = 0 := by rw [dotProduct_comm, hAA']
  rw [← triple_product_eq_det, deriv_hyperDualCurveBase hΓ₂, add_dotProduct, cross_dot_cross,
    cross_dot_cross, hA'A, hAStarA, hAA, hAA', dualInner_def,
    dotProduct_comm (deriv AStar t) (deriv A t)]
  ring

/-- Swapped-row determinant identity `det((A × A*)'(t), A'(t), A(t)) = -⟨A'(t), A*'(t)⟩`. -/
theorem det_hyperDualCurveRuledSurface_swap_eq_neg_dualInner_deriv
    {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) (hmem : ∀ᶠ s in 𝓝 t, Γ₂ s ∈ unitHyperDualSphereSet) :
    Matrix.det ![deriv (hyperDualCurveBase Γ₂) t, deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t,
        hyperDualVecFst (Γ₂ t)] =
      -dualInner (deriv (fun s ↦ hyperDualVecFst (Γ₂ s)) t)
        (deriv (fun s ↦ hyperDualVecSnd (Γ₂ s)) t) := by
  rw [det_dualVec_swap_last, det_hyperDualCurveRuledSurface_eq_dualInner_deriv hΓ₂ hmem]

/-- Local four-component developability criterion for `hyperDualCurveRuledSurface Γ₂` at `t`:
when `Γ₂` is differentiable at `t` and lies in `unitHyperDualSphereSet` eventually near `t`,
developability at `t` is equivalent to `⟪a₀'(t), a₂'(t)⟫ = 0` and
`⟪a₀'(t), a₃'(t)⟫ = -⟪a₁'(t), a₂'(t)⟫`. -/
theorem isDevelopableDualAt_hyperDualCurve_iff {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : DifferentiableAt ℝ Γ₂ t) (hmem : ∀ᶠ s in 𝓝 t, Γ₂ s ∈ unitHyperDualSphereSet) :
    IsDevelopableDualAt (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) t ↔
      ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec2 (Γ₂ s)) t⟫ = 0 ∧
        ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec3 (Γ₂ s)) t⟫ =
          -⟪deriv (fun s ↦ hdVec1 (Γ₂ s)) t, deriv (fun s ↦ hdVec2 (Γ₂ s)) t⟫ := by
  rw [isDevelopableDualAt_def, det_hyperDualCurveRuledSurface_eq_dualInner_deriv hΓ₂ hmem,
    TrivSqZeroExt.ext_iff, fst_dualInner, snd_dualInner, TrivSqZeroExt.fst_zero,
    TrivSqZeroExt.snd_zero, deriv_hyperDualVecFst hΓ₂, deriv_hyperDualVecSnd hΓ₂,
    deriv_hdVec0 hΓ₂, deriv_hdVec1 hΓ₂, deriv_hdVec2 hΓ₂, deriv_hdVec3 hΓ₂,
    ← hdVec0_def, ← hdVec1_def, ← hdVec2_def, ← hdVec3_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- Global four-component developability criterion for `hyperDualCurveRuledSurface Γ₂` along a
differentiable curve `Γ₂` in `unitHyperDualSphereSet`. -/
theorem isDevelopableDual_hyperDualCurve_iff {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : Differentiable ℝ Γ₂) (hmem : ∀ s, Γ₂ s ∈ unitHyperDualSphereSet) :
    IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) ↔
      ∀ t, ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec2 (Γ₂ s)) t⟫ = 0 ∧
        ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec3 (Γ₂ s)) t⟫ =
          -⟪deriv (fun s ↦ hdVec1 (Γ₂ s)) t, deriv (fun s ↦ hdVec2 (Γ₂ s)) t⟫ :=
  forall_congr' fun t ↦
    isDevelopableDualAt_hyperDualCurve_iff (hΓ₂ t) (Eventually.of_forall hmem)

/-! ### 3. Real, dual, and hyper-dual arc-length parameters and developability -/

/-- Euclidean arc-length function `s₀(t) = ∫ s in 0..t, ‖a₀'(s)‖` of `a₀ : ℝ → ℝ³`. -/
def realCurveArcLength (a₀ : ℝ → ℝ³) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, ‖deriv a₀ s‖

/-- Definitional unfolding of `realCurveArcLength`. -/
theorem realCurveArcLength_def (a₀ : ℝ → ℝ³) (t : ℝ) :
    realCurveArcLength a₀ t = ∫ s in (0 : ℝ)..t, ‖deriv a₀ s‖ := by rfl

@[simp, grind =] theorem realCurveArcLength_zero (a₀ : ℝ → ℝ³) :
    realCurveArcLength a₀ 0 = 0 := by simp [realCurveArcLength_def]

/-- Unit-speed curve `‖a₀'(s)‖ = 1` has `realCurveArcLength a₀ t = t`. -/
theorem realCurveArcLength_of_unitSpeed {a₀ : ℝ → ℝ³}
    (hunit : ∀ s, ‖deriv a₀ s‖ = 1) (t : ℝ) :
    realCurveArcLength a₀ t = t := by simp [realCurveArcLength_def, hunit]

/-- Dual arc-length function `S(t) = ∫ s in 0..t, |A'(s)|` of `A : ℝ → DualVec`. -/
def dualCurveArcLength (A : ℝ → DualVec) (t : ℝ) : DualReal :=
  ∫ s in (0 : ℝ)..t, dualVecNorm (deriv A s)

/-- Definitional unfolding of `dualCurveArcLength`. -/
theorem dualCurveArcLength_def (A : ℝ → DualVec) (t : ℝ) :
    dualCurveArcLength A t = ∫ s in (0 : ℝ)..t, dualVecNorm (deriv A s) := by rfl

@[simp, grind =] theorem dualCurveArcLength_zero (A : ℝ → DualVec) :
    dualCurveArcLength A 0 = 0 := by simp [dualCurveArcLength_def]

/-- Hyper-dual arc-length function `t₂(t) = ∫ s in 0..t, |Γ₂'(s)|` of `Γ₂ : ℝ → HyperDualVec`. -/
def hyperDualCurveArcLength (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : HyperDualReal :=
  ∫ s in (0 : ℝ)..t, hyperDualVecNorm (deriv Γ₂ s)

/-- Definitional unfolding of `hyperDualCurveArcLength`. -/
theorem hyperDualCurveArcLength_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    hyperDualCurveArcLength Γ₂ t = ∫ s in (0 : ℝ)..t, hyperDualVecNorm (deriv Γ₂ s) := by rfl

@[simp, grind =] theorem hyperDualCurveArcLength_zero (Γ₂ : ℝ → HyperDualVec) :
    hyperDualCurveArcLength Γ₂ 0 = 0 := by simp [hyperDualCurveArcLength_def]

private lemma fst_intervalIntegral_dualReal {f : ℝ → DualReal} (hf : Continuous f) (a b : ℝ) :
    (∫ s in a..b, f s).fst = ∫ s in a..b, (f s).fst :=
  (dualRealFstCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma snd_intervalIntegral_dualReal {f : ℝ → DualReal} (hf : Continuous f) (a b : ℝ) :
    (∫ s in a..b, f s).snd = ∫ s in a..b, (f s).snd :=
  (dualRealSndCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma fst_intervalIntegral_hyperDualReal {f : ℝ → HyperDualReal}
    (hf : Continuous f) (a b : ℝ) :
    (∫ s in a..b, f s).fst = ∫ s in a..b, (f s).fst :=
  (hyperDualRealFstCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma snd_intervalIntegral_hyperDualReal {f : ℝ → HyperDualReal}
    (hf : Continuous f) (a b : ℝ) :
    (∫ s in a..b, f s).snd = ∫ s in a..b, (f s).snd :=
  (hyperDualRealSndCLM.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma forall_intervalIntegral_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) :
    (∀ t : ℝ, (∫ s in (0 : ℝ)..t, f s) = 0) ↔ ∀ t : ℝ, f t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ by simp [h]⟩
  have hfun : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, f s) = fun _ ↦ (0 : E) := funext h
  have hd := Continuous.deriv_integral f hf 0 t
  rw [hfun, deriv_const] at hd; exact hd.symm

private lemma continuous_mkDualReal {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun s ↦ (⟨x s, y s⟩ : DualReal)) :=
  ((TrivSqZeroExt.continuous_inl.comp hx).add (TrivSqZeroExt.continuous_inr.comp hy)).congr
    fun s ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨x s, y s⟩

private lemma continuous_mkHyperDualReal {x y : ℝ → DualReal}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun s ↦ (⟨x s, y s⟩ : HyperDualReal)) :=
  ((TrivSqZeroExt.continuous_inl.comp hx).add (TrivSqZeroExt.continuous_inr.comp hy)).congr
    fun s ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨x s, y s⟩

private lemma continuous_dualVecNorm_deriv_of_contDiff {A : ℝ → DualVec}
    (hA : ContDiff ℝ 1 A) (hreg : ∀ t, deriv (fun s ↦ dualVecFst (A s)) t ≠ 0) :
    Continuous (fun s ↦ dualVecNorm (deriv A s)) := by
  have hAd : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hAc : Continuous (deriv A) := hA.continuous_deriv le_rfl
  have h0c := continuous_dualVecFst_comp hAc; have h1c := continuous_dualVecSnd_comp hAc
  have hnorm_ne : ∀ s, ‖dualVecFst (deriv A s)‖ ≠ 0 := fun s ↦ by
    rw [← deriv_dualVecFst (hAd s)]; exact norm_ne_zero_iff.mpr (hreg s)
  exact (continuous_mkDualReal h0c.norm ((h0c.inner h1c).div h0c.norm hnorm_ne)).congr
    fun s ↦ (dualVecNorm_def (deriv A s)).symm

private lemma continuous_hyperDualVecNorm_deriv {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) :
    Continuous (fun s ↦ hyperDualVecNorm (deriv Γ₂ s)) := by
  have hΓd : Differentiable ℝ Γ₂ := hΓ₂.differentiable one_ne_zero
  have hΓc : Continuous (deriv Γ₂) := hΓ₂.continuous_deriv le_rfl
  have hA : ContDiff ℝ 1 (fun s ↦ hyperDualVecFst (Γ₂ s)) := contDiff_hyperDualVecFst hΓ₂
  have hregA : ∀ t, deriv (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) t ≠ 0 := by
    simpa only [← hdVec0_def] using hreg
  have hnormA : Continuous (fun s ↦ dualVecNorm (hyperDualVecFst (deriv Γ₂ s))) :=
    (continuous_dualVecNorm_deriv_of_contDiff hA hregA).congr fun s ↦ by
      rw [deriv_hyperDualVecFst (hΓd s)]
  have hAc := continuous_hyperDualVecFst_comp hΓc
  have hAStarc := continuous_hyperDualVecSnd_comp hΓc
  have hmul_i (i : Fin 3) : Continuous
      (fun s ↦ hyperDualVecFst (deriv Γ₂ s) i * hyperDualVecSnd (deriv Γ₂ s) i) :=
    ((continuous_apply i).comp hAc).mul ((continuous_apply i).comp hAStarc)
  have hinner : Continuous
      (fun s ↦ dualInner (hyperDualVecFst (deriv Γ₂ s)) (hyperDualVecSnd (deriv Γ₂ s))) :=
    (((hmul_i 0).add (hmul_i 1)).add (hmul_i 2)).congr fun s ↦ by
      dsimp only [Pi.add_apply]; rw [dualInner_def, dotProduct, Fin.sum_univ_three]
  have hfst_ne : ∀ s, (dualVecNorm (hyperDualVecFst (deriv Γ₂ s))).fst ≠ 0 := fun s ↦ by
    rw [fst_dualVecNorm, ← hdVec0_def, ← deriv_hdVec0 (hΓd s)]
    exact norm_ne_zero_iff.mpr (hreg s)
  have hfc := TrivSqZeroExt.continuous_fst.comp hnormA
  have hsc := TrivSqZeroExt.continuous_snd.comp hnormA
  have hinv : Continuous (fun s ↦ dualRealInv (dualVecNorm (hyperDualVecFst (deriv Γ₂ s)))) :=
    (continuous_mkDualReal (hfc.inv₀ hfst_ne)
      (hsc.neg.div (hfc.pow 2) fun s ↦ pow_ne_zero 2 (hfst_ne s))).congr
      fun s ↦ (dualRealInv_def _).symm
  exact (continuous_mkHyperDualReal hnormA (hinner.mul hinv)).congr
    fun s ↦ (hyperDualVecNorm_def (deriv Γ₂ s)).symm

/-- Dual-pair integral decomposition of `hyperDualCurveArcLength` for a `C¹` regular curve:
`t₂(t) = S(t) + ε* ∫₀ᵗ ⟨A'(s), A*'(s)⟩ / |A'(s)| ds`. -/
theorem hyperDualCurveArcLength_eq_dualPair {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) (t : ℝ) :
    hyperDualCurveArcLength Γ₂ t =
      ⟨dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t,
        ∫ s in (0 : ℝ)..t,
          dualInner (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s)
            (deriv (fun τ ↦ hyperDualVecSnd (Γ₂ τ)) s) *
            dualRealInv (dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s))⟩ := by
  have hΓd : Differentiable ℝ Γ₂ := hΓ₂.differentiable one_ne_zero
  have hc := continuous_hyperDualVecNorm_deriv hΓ₂ hreg
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [hyperDualCurveArcLength_def, fst_intervalIntegral_hyperDualReal hc, dualCurveArcLength_def]
    congr 1; funext s; rw [fst_hyperDualVecNorm, deriv_hyperDualVecFst (hΓd s)]
  · rw [hyperDualCurveArcLength_def, snd_intervalIntegral_hyperDualReal hc]
    congr 1; funext s
    rw [snd_hyperDualVecNorm, deriv_hyperDualVecFst (hΓd s), deriv_hyperDualVecSnd (hΓd s)]

/-- Real-and-dual component integral expansion of `dualCurveArcLength` for a `C¹` regular dual
curve `A(t) = a₀(t) + ε a₁(t)`. -/
theorem dualCurveArcLength_eq_components {A : ℝ → DualVec}
    (hA : ContDiff ℝ 1 A) (hreg : ∀ t, deriv (fun s ↦ dualVecFst (A s)) t ≠ 0) (t : ℝ) :
    dualCurveArcLength A t =
      ⟨realCurveArcLength (fun s ↦ dualVecFst (A s)) t,
        ∫ s in (0 : ℝ)..t,
          ⟪deriv (fun τ ↦ dualVecFst (A τ)) s, deriv (fun τ ↦ dualVecSnd (A τ)) s⟫ /
            ‖deriv (fun τ ↦ dualVecFst (A τ)) s‖⟩ := by
  have hAd : Differentiable ℝ A := hA.differentiable one_ne_zero
  have hc := continuous_dualVecNorm_deriv_of_contDiff hA hreg
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [dualCurveArcLength_def, fst_intervalIntegral_dualReal hc, realCurveArcLength_def]
    congr 1; funext s; rw [fst_dualVecNorm, deriv_dualVecFst (hAd s)]
  · rw [dualCurveArcLength_def, snd_intervalIntegral_dualReal hc]
    congr 1; funext s
    rw [snd_dualVecNorm, deriv_dualVecFst (hAd s), deriv_dualVecSnd (hAd s)]

/-- Full expansion of `hyperDualCurveArcLength` in terms of `realCurveArcLength`, the `ε` integral
`∫₀ᵗ ⟪a₀'(s), a₁'(s)⟫ / ‖a₀'(s)‖ ds`, and the `ε*` integral. -/
theorem hyperDualCurveArcLength_eq_four_components {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) (t : ℝ) :
    hyperDualCurveArcLength Γ₂ t =
      ⟨⟨realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t,
          ∫ s in (0 : ℝ)..t,
            ⟪deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s, deriv (fun τ ↦ hdVec1 (Γ₂ τ)) s⟫ /
              ‖deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s‖⟩,
        ∫ s in (0 : ℝ)..t,
          dualInner (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s)
            (deriv (fun τ ↦ hyperDualVecSnd (Γ₂ τ)) s) *
            dualRealInv (dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s))⟩ := by
  have hA : ContDiff ℝ 1 (fun s ↦ hyperDualVecFst (Γ₂ s)) := contDiff_hyperDualVecFst hΓ₂
  have hregA : ∀ t, deriv (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) t ≠ 0 := by
    simpa only [← hdVec0_def] using hreg
  rw [hyperDualCurveArcLength_eq_dualPair hΓ₂ hreg t, dualCurveArcLength_eq_components hA hregA t]
  simp only [← hdVec0_def, ← hdVec1_def]; rfl

/-- Unit-speed specialization (`∀ s, ‖a₀'(s)‖ = 1`) of `hyperDualCurveArcLength`, where the leading
real arc-length term reduces to `t`. -/
theorem hyperDualCurveArcLength_of_unitSpeed {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hunit : ∀ s, ‖deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s‖ = 1) (t : ℝ) :
    hyperDualCurveArcLength Γ₂ t =
      ⟨⟨t, ∫ s in (0 : ℝ)..t,
            ⟪deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s, deriv (fun τ ↦ hdVec1 (Γ₂ τ)) s⟫⟩,
        ∫ s in (0 : ℝ)..t,
          dualInner (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s)
            (deriv (fun τ ↦ hyperDualVecSnd (Γ₂ τ)) s) *
            dualRealInv (dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s))⟩ := by
  have hreg : ∀ s, deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s ≠ 0 := by
    intro s hs; have h1 := hunit s; rw [hs, norm_zero] at h1; norm_num at h1
  rw [hyperDualCurveArcLength_eq_four_components hΓ₂ hreg t, realCurveArcLength_of_unitSpeed hunit]
  simp only [hunit, div_one]; rfl

private lemma hasDerivAt_eucCross {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s).cross (g s)) (f'.cross (g t) + (f t).cross g') t := by
  have hfL := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have hgL := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg
  have hfi := hasDerivAt_pi.mp hfL; have hgi := hasDerivAt_pi.mp hgL
  have hcr : HasDerivAt (fun s ↦ ofLp (f s) ⨯₃ ofLp (g s))
      (ofLp f' ⨯₃ ofLp (g t) + ofLp (f t) ⨯₃ ofLp g') t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv
        (by simp [cross_apply]; ring)
    · exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv
        (by simp [cross_apply]; ring)
    · exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv
        (by simp [cross_apply]; ring)
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hcr

/-- Pointwise triple-product identity `(a₀ × a₁)' · (a₀ × a₀') = ⟪a₀', a₁'⟫` along a differentiable
curve `A(t) = a₀(t) + ε a₁(t)` in `unitDualSphereSet`. -/
theorem tripleProd_realRuled_of_unitDualCurve {A : ℝ → DualVec} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hmem : ∀ᶠ s in 𝓝 t, A s ∈ unitDualSphereSet) :
    (deriv (fun s ↦ (dualVecFst (A s)).cross (dualVecSnd (A s))) t).tripleProd
        (dualVecFst (A t)) (deriv (fun s ↦ dualVecFst (A s)) t) =
      ⟪deriv (fun s ↦ dualVecFst (A s)) t, deriv (fun s ↦ dualVecSnd (A s)) t⟫ := by
  have ha₀ := (hasDerivAt_dualVecFst hA.hasDerivAt).differentiableAt
  have ha₁ := (hasDerivAt_dualVecSnd hA.hasDerivAt).differentiableAt
  obtain ⟨hnorm, h01⟩ :=
    isUnitDualVec_iff.mp (mem_unitDualSphereSet_iff.mp hmem.self_of_nhds)
  have h00 : ⟪dualVecFst (A t), dualVecFst (A t)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have h00' : ⟪dualVecFst (A t), deriv (fun s ↦ dualVecFst (A s)) t⟫ = 0 := by
    have hd := congrArg TrivSqZeroExt.fst (dualInner_self_deriv_eq_zero hA hmem)
    simpa [deriv_dualVecFst hA] using hd
  have h00'r : ⟪deriv (fun s ↦ dualVecFst (A s)) t, dualVecFst (A t)⟫ = 0 := by
    rw [real_inner_comm, h00']
  have h01r : ⟪dualVecSnd (A t), dualVecFst (A t)⟫ = 0 := by rw [real_inner_comm, h01]
  have hcomm :
      ⟪deriv (fun s ↦ dualVecSnd (A s)) t, deriv (fun s ↦ dualVecFst (A s)) t⟫ =
        ⟪deriv (fun s ↦ dualVecFst (A s)) t, deriv (fun s ↦ dualVecSnd (A s)) t⟫ :=
    real_inner_comm _ _
  have hd_cross : deriv (fun s ↦ (dualVecFst (A s)).cross (dualVecSnd (A s))) t =
      (deriv (fun s ↦ dualVecFst (A s)) t).cross (dualVecSnd (A t)) +
        (dualVecFst (A t)).cross (deriv (fun s ↦ dualVecSnd (A s)) t) :=
    (hasDerivAt_eucCross ha₀.hasDerivAt ha₁.hasDerivAt).deriv
  rw [EuclideanSpace.tripleProd_def, hd_cross, inner_add_left, EuclideanSpace.inner_cross_cross,
    EuclideanSpace.inner_cross_cross, h00'r, h01r, h00, h00', hcomm]
  ring

/-- Developability of the real ruled surface `(a₀ × a₁) + u a₀` associated with the dual component
`A(t) = hyperDualVecFst (Γ₂ t)` is equivalent to `∀ t, ⟪a₀'(t), a₁'(t)⟫ = 0`. -/
theorem isDevelopableReal_hyperDualFst_iff_inner_deriv {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : Differentiable ℝ Γ₂) (hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) :
    IsDevelopableReal
        (fun s ↦ (dualVecFst (hyperDualVecFst (Γ₂ s))).cross (dualVecSnd (hyperDualVecFst (Γ₂ s))))
        (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) ↔
      ∀ t, ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec1 (Γ₂ s)) t⟫ = 0 := by
  have hA_mem : ∀ s, hyperDualVecFst (Γ₂ s) ∈ unitDualSphereSet := fun s ↦
    mem_unitDualSphereSet_iff.mpr
      (isUnitHyperDualVec_iff_dualPair.mp (mem_unitHyperDualSphereSet_iff.mp (hmem s))).1
  rw [isDevelopableReal_def]; refine forall_congr' fun t ↦ ?_
  rw [isDevelopableRealAt_def,
    tripleProd_realRuled_of_unitDualCurve (differentiableAt_hyperDualVecFst (hΓ₂ t))
      (Eventually.of_forall hA_mem)]
  simp only [← hdVec0_def, ← hdVec1_def]

/-- Hathout–Bekar–Yayli dual arc-length criterion for `A(t) = hyperDualVecFst (Γ₂ t)`:
the real ruled surface `(a₀ × a₁) + u a₀` is developable if and only if `A` and `a₀` have the same
arc-length function (`dualCurveArcLength A t = inl (realCurveArcLength a₀ t)` for all `t`). -/
theorem isDevelopableReal_hyperDualFst_iff_same_arcLength {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet)
    (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) :
    IsDevelopableReal
        (fun s ↦ (dualVecFst (hyperDualVecFst (Γ₂ s))).cross (dualVecSnd (hyperDualVecFst (Γ₂ s))))
        (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) ↔
      ∀ t, dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t =
        TrivSqZeroExt.inl (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t) := by
  have hΓd : Differentiable ℝ Γ₂ := hΓ₂.differentiable one_ne_zero
  have hA : ContDiff ℝ 1 (fun s ↦ hyperDualVecFst (Γ₂ s)) := contDiff_hyperDualVecFst hΓ₂
  have hregA : ∀ t, deriv (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) t ≠ 0 := by
    simpa only [← hdVec0_def] using hreg
  have hc_int : Continuous
      (fun s ↦ ⟪deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s, deriv (fun τ ↦ hdVec1 (Γ₂ τ)) s⟫ /
        ‖deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s‖) :=
    (TrivSqZeroExt.continuous_snd.comp
      (continuous_dualVecNorm_deriv_of_contDiff hA hregA)).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [snd_dualVecNorm, deriv_hyperDualVecFst (hΓd s), ← hdVec0_def, ← hdVec1_def,
        deriv_hdVec0 (hΓd s), deriv_hdVec1 (hΓd s)]
  rw [isDevelopableReal_hyperDualFst_iff_inner_deriv hΓd hmem]
  have hrhs : (∀ t, dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t =
        TrivSqZeroExt.inl (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t)) ↔
      ∀ t, (∫ s in (0 : ℝ)..t,
        ⟪deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s, deriv (fun τ ↦ hdVec1 (Γ₂ τ)) s⟫ /
          ‖deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s‖) = 0 := by
    refine forall_congr' fun t ↦ ?_
    have hcomp := dualCurveArcLength_eq_components hA hregA t
    have hfst0 : (dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t).fst =
        realCurveArcLength (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s))) t :=
      congrArg TrivSqZeroExt.fst hcomp
    have hsnd0 : (dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t).snd =
        ∫ s in (0 : ℝ)..t,
          ⟪deriv (fun τ ↦ dualVecFst (hyperDualVecFst (Γ₂ τ))) s,
              deriv (fun τ ↦ dualVecSnd (hyperDualVecFst (Γ₂ τ))) s⟫ /
            ‖deriv (fun τ ↦ dualVecFst (hyperDualVecFst (Γ₂ τ))) s‖ :=
      congrArg TrivSqZeroExt.snd hcomp
    rw [TrivSqZeroExt.ext_iff, hfst0, hsnd0]
    simp [← hdVec0_def, ← hdVec1_def]
  rw [hrhs, forall_intervalIntegral_eq_zero_iff hc_int]
  refine forall_congr' fun t ↦ ?_
  simp only [div_eq_zero_iff, norm_eq_zero, hreg t, or_false]

/-- Dual developability of `hyperDualCurveRuledSurface Γ₂` for a `C¹` regular curve on
`unitHyperDualSphereSet` is necessary and sufficient for `Γ₂` and `A = hyperDualVecFst ∘ Γ₂` to
share the same arc-length function (`hyperDualCurveArcLength Γ₂ t = inl (dualCurveArcLength A t)`
for all `t`). -/
theorem isDevelopableDual_iff_same_dual_arcLength {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet)
    (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) :
    IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) ↔
      ∀ t, hyperDualCurveArcLength Γ₂ t =
        TrivSqZeroExt.inl (dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t) := by
  have hΓd : Differentiable ℝ Γ₂ := hΓ₂.differentiable one_ne_zero
  set g : ℝ → DualReal := fun s ↦
    dualInner (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s)
      (deriv (fun τ ↦ hyperDualVecSnd (Γ₂ τ)) s) *
      dualRealInv (dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) s))
  have hg_cont : Continuous g :=
    (TrivSqZeroExt.continuous_snd.comp
      (continuous_hyperDualVecNorm_deriv hΓ₂ hreg)).congr fun s ↦ by
      dsimp only [Function.comp_apply, g]
      rw [snd_hyperDualVecNorm, deriv_hyperDualVecFst (hΓd s), deriv_hyperDualVecSnd (hΓd s)]
  have hrhs : (∀ t, hyperDualCurveArcLength Γ₂ t =
        TrivSqZeroExt.inl (dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t)) ↔
      ∀ t, (∫ s in (0 : ℝ)..t, g s) = 0 := by
    refine forall_congr' fun t ↦ ?_
    have hdp := hyperDualCurveArcLength_eq_dualPair hΓ₂ hreg t
    have hfst : (hyperDualCurveArcLength Γ₂ t).fst =
        dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t :=
      congrArg TrivSqZeroExt.fst hdp
    have hsnd : (hyperDualCurveArcLength Γ₂ t).snd = ∫ s in (0 : ℝ)..t, g s :=
      congrArg TrivSqZeroExt.snd hdp
    rw [TrivSqZeroExt.ext_iff, hfst, hsnd]; simp
  rw [hrhs, forall_intervalIntegral_eq_zero_iff hg_cont, isDevelopableDual_def]
  refine forall_congr' fun t ↦ ?_
  rw [isDevelopableDualAt_def,
    det_hyperDualCurveRuledSurface_eq_dualInner_deriv (hΓd t) (Eventually.of_forall hmem)]
  have hnorm_fst : (dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) t)).fst ≠ 0 := by
    rw [fst_dualVecNorm, deriv_hyperDualVecFst (hΓd t), ← hdVec0_def, ← deriv_hdVec0 (hΓd t)]
    exact norm_ne_zero_iff.mpr (hreg t)
  refine ⟨fun h0 ↦ by simp only [g, h0, zero_mul], fun h0 ↦ ?_⟩
  calc
    dualInner (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) t)
        (deriv (fun τ ↦ hyperDualVecSnd (Γ₂ τ)) t)
      = g t * dualVecNorm (deriv (fun τ ↦ hyperDualVecFst (Γ₂ τ)) t) := by
          simp only [g, mul_assoc, dualRealInv_mul hnorm_fst, mul_one]
    _ = 0 := by rw [h0, zero_mul]

/-- Sharp joint arc-length equivalence: both the dual ruled surface `Φ₂` of `Γ₂` and the real ruled
surface `Φ` of `A = hyperDualVecFst ∘ Γ₂` are developable if and only if the hyper-dual arc length
of `Γ₂` equals the embedded real arc length `inl (inl (realCurveArcLength a₀ t))` for every `t`. -/
theorem isDevelopableDual_and_real_iff_same_real_arcLength {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet)
    (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) :
    (IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) ∧
      IsDevelopableReal
        (fun s ↦ (dualVecFst (hyperDualVecFst (Γ₂ s))).cross
          (dualVecSnd (hyperDualVecFst (Γ₂ s))))
        (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s)))) ↔
      ∀ t, hyperDualCurveArcLength Γ₂ t =
        TrivSqZeroExt.inl (TrivSqZeroExt.inl
          (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t)) := by
  rw [isDevelopableDual_iff_same_dual_arcLength hΓ₂ hmem hreg,
    isDevelopableReal_hyperDualFst_iff_same_arcLength hΓ₂ hmem hreg]
  refine ⟨fun ⟨h1, h2⟩ t ↦ by rw [h1 t, h2 t], fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · have ht := h t
    have hfst : (hyperDualCurveArcLength Γ₂ t).fst =
        dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t :=
      congrArg TrivSqZeroExt.fst (hyperDualCurveArcLength_eq_dualPair hΓ₂ hreg t)
    have hfst' : (hyperDualCurveArcLength Γ₂ t).fst =
        TrivSqZeroExt.inl (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t) := by
      simpa using congrArg TrivSqZeroExt.fst ht
    rw [ht, ← hfst', hfst]
  · have hfst : (hyperDualCurveArcLength Γ₂ t).fst =
        dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t :=
      congrArg TrivSqZeroExt.fst (hyperDualCurveArcLength_eq_dualPair hΓ₂ hreg t)
    simpa [hfst] using congrArg TrivSqZeroExt.fst (h t)

/-- Disjunctive arc-length equivalence matching the literal statement in the source text: because
branch (ii) implies branch (i), `IsDevelopableDual` is logically equivalent to the disjunction of
branch (i) and branch (ii). -/
theorem isDevelopableDual_iff_cor2_disjunction {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ContDiff ℝ 1 Γ₂) (hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet)
    (hreg : ∀ t, deriv (fun s ↦ hdVec0 (Γ₂ s)) t ≠ 0) :
    IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) ↔
      (∀ t, hyperDualCurveArcLength Γ₂ t =
          TrivSqZeroExt.inl (dualCurveArcLength (fun s ↦ hyperDualVecFst (Γ₂ s)) t)) ∨
        ((∀ t, hyperDualCurveArcLength Γ₂ t =
            TrivSqZeroExt.inl (TrivSqZeroExt.inl
              (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) t))) ∧
          IsDevelopableReal
            (fun s ↦ (dualVecFst (hyperDualVecFst (Γ₂ s))).cross
              (dualVecSnd (hyperDualVecFst (Γ₂ s))))
            (fun s ↦ dualVecFst (hyperDualVecFst (Γ₂ s)))) := by
  rw [← isDevelopableDual_iff_same_dual_arcLength hΓ₂ hmem hreg,
    ← isDevelopableDual_and_real_iff_same_real_arcLength hΓ₂ hmem hreg]
  tauto

private def circleVec0 (t : ℝ) : ℝ³ := toLp 2 ![Real.cos t, Real.sin t, 0]
private def circleVecPerp (t : ℝ) : ℝ³ := toLp 2 ![-Real.sin t, Real.cos t, 0]
private def unitVecZ : ℝ³ := toLp 2 ![0, 0, 1]

private lemma contDiff_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {n : ℕ∞ω}
    (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁) (h2 : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : ℝ³)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i <;> [simpa using h0; simpa using h1; simpa using h2]

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' : ℝ} {t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t) (h2 : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![f₀', f₁', f₂']) t := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ?_
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> [simpa using h0; simpa using h1; simpa using h2]

private lemma contDiff_mkDualVec {a aStar : ℝ → ℝ³} {n : ℕ∞ω}
    (ha : ContDiff ℝ n a) (haStar : ContDiff ℝ n aStar) :
    ContDiff ℝ n (fun t ↦ mkDualVec (a t) (aStar t)) := by
  rw [contDiff_pi]; intro i
  have h1 := contDiff_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp ha) i
  have h2 := contDiff_pi.mp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp haStar) i
  have heq : (fun t ↦ mkDualVec (a t) (aStar t) i) =
      fun t ↦ TrivSqZeroExt.inlCLM ℝ ℝ (ofLp (a t) i) +
        TrivSqZeroExt.inrCLM ℝ ℝ (ofLp (aStar t) i) := by
    funext t; rw [mkDualVec_apply]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨ofLp (a t) i, ofLp (aStar t) i⟩).symm
  rw [heq]
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).contDiff.comp h1).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).contDiff.comp h2)

private lemma contDiff_mkHyperDualVec4 {a₀ a₁ a₂ a₃ : ℝ → ℝ³} {n : ℕ∞ω}
    (h0 : ContDiff ℝ n a₀) (h1 : ContDiff ℝ n a₁) (h2 : ContDiff ℝ n a₂) (h3 : ContDiff ℝ n a₃) :
    ContDiff ℝ n (fun t ↦ mkHyperDualVec4 (a₀ t) (a₁ t) (a₂ t) (a₃ t)) := by
  have hd1 := contDiff_mkDualVec h0 h1; have hd2 := contDiff_mkDualVec h2 h3
  rw [contDiff_pi]; intro i
  let inlHD : DualReal →L[ℝ] HyperDualReal :=
    { toFun := TrivSqZeroExt.inl, map_add' := TrivSqZeroExt.inl_add _,
      map_smul' := fun _ _ ↦ by simp, cont := TrivSqZeroExt.continuous_inl }
  let inrHD : DualReal →L[ℝ] HyperDualReal :=
    { toFun := TrivSqZeroExt.inr, map_add' := TrivSqZeroExt.inr_add _,
      map_smul' := fun _ _ ↦ by simp, cont := TrivSqZeroExt.continuous_inr }
  have heq : (fun t ↦ mkHyperDualVec4 (a₀ t) (a₁ t) (a₂ t) (a₃ t) i) =
      fun t ↦ inlHD (mkDualVec (a₀ t) (a₁ t) i) + inrHD (mkDualVec (a₂ t) (a₃ t) i) := by
    funext t; rw [mkHyperDualVec4_def, mkHyperDualVec_apply]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq _).symm
  rw [heq]
  exact (inlHD.contDiff.comp (contDiff_pi.mp hd1 i)).add
    (inrHD.contDiff.comp (contDiff_pi.mp hd2 i))

private lemma inner_toLp3 (u₀ u₁ u₂ v₀ v₁ v₂ : ℝ) :
    ⟪(toLp 2 ![u₀, u₁, u₂] : ℝ³), toLp 2 ![v₀, v₁, v₂]⟫ = u₀ * v₀ + u₁ * v₁ + u₂ * v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]
  simp

private lemma norm_toLp3_eq_one {u₀ u₁ u₂ : ℝ} (hsq : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) :
    ‖(toLp 2 ![u₀, u₁, u₂] : ℝ³)‖ = 1 := by
  have hn2 : ‖(toLp 2 ![u₀, u₁, u₂] : ℝ³)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp3]; linear_combination hsq
  nlinarith [norm_nonneg (toLp 2 ![u₀, u₁, u₂] : ℝ³)]

private lemma norm_circleVec0 (t : ℝ) : ‖circleVec0 t‖ = 1 :=
  norm_toLp3_eq_one (by linear_combination Real.cos_sq_add_sin_sq t)
private lemma norm_circleVecPerp (t : ℝ) : ‖circleVecPerp t‖ = 1 :=
  norm_toLp3_eq_one (by linear_combination Real.sin_sq_add_cos_sq t)
private lemma norm_unitVecZ : ‖unitVecZ‖ = 1 := norm_toLp3_eq_one (by norm_num)
private lemma deriv_circleVec0 (t : ℝ) : deriv circleVec0 t = circleVecPerp t :=
  (hasDerivAt_toLp3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t) (hasDerivAt_const t 0)).deriv

/-- **Smooth unit-speed counterexample separating dual developability from branch (ii).**
There exists a `C^∞` curve `Γ₂` on `unitHyperDualUnitSphereSet ⊆ unitHyperDualSphereSet` whose
base projection `a₀` is unit-speed (`∀ t, ‖a₀'(t)‖ = 1`), whose dual ruled surface `Φ₂` is
globally developable in `DualVec`, yet whose real ruled surface `(a₀ × a₁) + u a₀` is not
developable and whose hyper-dual arc length at `t = 1` differs from the embedded real arc length. -/
theorem erratum_cor_2_part_ii_counterexample :
    ∃ Γ₂ : ℝ → HyperDualVec,
      ContDiff ℝ ∞ Γ₂ ∧ (∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) ∧
      (∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1) ∧
      IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) ∧
      ¬IsDevelopableReal
        (fun s ↦ (hdVec0 (Γ₂ s)).cross (hdVec1 (Γ₂ s))) (fun s ↦ hdVec0 (Γ₂ s)) ∧
      hyperDualCurveArcLength Γ₂ 1 ≠
        TrivSqZeroExt.inl (TrivSqZeroExt.inl
          (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) 1)) := by
  let a₁ : ℝ → ℝ³ := fun t ↦ toLp 2 ![-(t * Real.sin t), t * Real.cos t, 0]
  let Γ₂ : ℝ → HyperDualVec := fun t ↦ mkHyperDualVec4 (circleVec0 t) (a₁ t) unitVecZ 0
  have hΓ₂_smooth : ContDiff ℝ ∞ Γ₂ :=
    contDiff_mkHyperDualVec4
      (contDiff_toLp3 Real.contDiff_cos Real.contDiff_sin contDiff_const)
      (contDiff_toLp3 (contDiff_id.mul Real.contDiff_sin).neg
        (contDiff_id.mul Real.contDiff_cos) contDiff_const)
      contDiff_const contDiff_const
  have hΓ₂_c1 : ContDiff ℝ 1 Γ₂ := hΓ₂_smooth.of_le (by simp)
  have hΓ₂_diff : Differentiable ℝ Γ₂ := hΓ₂_c1.differentiable one_ne_zero
  have hmem_unit : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet := by
    intro t
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_four_components]
    simp only [Γ₂, hdVec0_mkHyperDualVec4, hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4,
      hdVec3_mkHyperDualVec4, norm_circleVec0, norm_unitVecZ, inner_zero_right, true_and]
    exact ⟨by simp only [circleVec0, a₁, inner_toLp3]; ring,
      by simp [circleVec0, unitVecZ, inner_toLp3],
      by simp only [a₁, unitVecZ, inner_toLp3]; ring⟩
  have hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet :=
    fun t ↦ mem_unitSphere_of_mem_unitUnitSphere (hmem_unit t)
  have hunit : ∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1 := fun t ↦ by
    simp only [Γ₂, hdVec0_mkHyperDualVec4, deriv_circleVec0, norm_circleVecPerp]
  have hdev_dual : IsDevelopableDual (hyperDualCurveBase Γ₂) (fun s ↦ hyperDualVecFst (Γ₂ s)) := by
    rw [isDevelopableDual_hyperDualCurve_iff hΓ₂_diff hmem]; intro t; simp [Γ₂]
  have ha₁_deriv : ∀ t, deriv a₁ t =
      toLp 2 ![-Real.sin t - t * Real.cos t, Real.cos t - t * Real.sin t, 0] := fun t ↦
    (hasDerivAt_toLp3
      ((((hasDerivAt_id' t).smul (Real.hasDerivAt_sin t)).neg).congr_deriv
        (by simp [smul_eq_mul]; ring))
      (((hasDerivAt_id' t).smul (Real.hasDerivAt_cos t)).congr_deriv
        (by simp [smul_eq_mul]; ring))
      (hasDerivAt_const t 0)).deriv
  have hinner01 : ∀ t, ⟪deriv (fun s ↦ hdVec0 (Γ₂ s)) t, deriv (fun s ↦ hdVec1 (Γ₂ s)) t⟫ = 1 := by
    intro t
    simp only [Γ₂, hdVec0_mkHyperDualVec4, hdVec1_mkHyperDualVec4, deriv_circleVec0, ha₁_deriv,
      circleVecPerp, inner_toLp3]
    linear_combination Real.sin_sq_add_cos_sq t
  have hnot_real : ¬IsDevelopableReal
      (fun s ↦ (hdVec0 (Γ₂ s)).cross (hdVec1 (Γ₂ s))) (fun s ↦ hdVec0 (Γ₂ s)) := by
    have hiff := isDevelopableReal_hyperDualFst_iff_inner_deriv hΓ₂_diff hmem
    simp only [← hdVec0_def, ← hdVec1_def] at hiff
    rw [hiff]; intro hall; have h0 := hall 0; rw [hinner01 0] at h0; norm_num at h0
  have hne_arc : hyperDualCurveArcLength Γ₂ 1 ≠
      TrivSqZeroExt.inl (TrivSqZeroExt.inl
        (realCurveArcLength (fun s ↦ hdVec0 (Γ₂ s)) 1)) := by
    intro heq
    have hsnd := congrArg (fun w : HyperDualReal ↦ w.fst.snd) heq
    rw [hyperDualCurveArcLength_of_unitSpeed hΓ₂_c1 hunit 1] at hsnd
    change (∫ s in (0 : ℝ)..1,
      ⟪deriv (fun τ ↦ hdVec0 (Γ₂ τ)) s, deriv (fun τ ↦ hdVec1 (Γ₂ τ)) s⟫) = 0 at hsnd
    simp only [hinner01, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hsnd
    norm_num at hsnd
  exact ⟨Γ₂, hΓ₂_smooth, hmem_unit, hunit, hdev_dual, hnot_real, hne_arc⟩

/-! ### 4. Euclidean real ruled surface and orthogonal-ruling congruence -/

/-- Real (non-dual) surface component `I(t, u) = a₀(t) × a₂(t) + u • a₀(t)` in `ℝ³` of
`hyperDualCurveRuledSurface Γ₂ t ⟨u, u*⟩`. -/
def dualRuledRealPart (Γ₂ : ℝ → HyperDualVec) (t u : ℝ) : ℝ³ :=
  (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + u • hdVec0 (Γ₂ t)

/-- Definitional unfolding of `dualRuledRealPart`. -/
theorem dualRuledRealPart_def (Γ₂ : ℝ → HyperDualVec) (t u : ℝ) :
    dualRuledRealPart Γ₂ t u = (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + u • hdVec0 (Γ₂ t) := by rfl

/-- Common base curve `K(t) = a₁(t) × a₂(t) + a₀(t) × a₃(t)` in `ℝ³` of the dual-part ruled
surface congruence. -/
def congruenceBaseCurve (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : ℝ³ :=
  (hdVec1 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + (hdVec0 (Γ₂ t)).cross (hdVec3 (Γ₂ t))

/-- Definitional unfolding of `congruenceBaseCurve`. -/
theorem congruenceBaseCurve_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    congruenceBaseCurve Γ₂ t =
      (hdVec1 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + (hdVec0 (Γ₂ t)).cross (hdVec3 (Γ₂ t)) := by rfl

/-- Dual (`ε`) congruence component `II(t, u, u*) = K(t) + u • a₁(t) + u* • a₀(t)` in `ℝ³` of
`hyperDualCurveRuledSurface Γ₂ t ⟨u, u*⟩`. -/
def dualRuledDualPart (Γ₂ : ℝ → HyperDualVec) (t u uStar : ℝ) : ℝ³ :=
  congruenceBaseCurve Γ₂ t + u • hdVec1 (Γ₂ t) + uStar • hdVec0 (Γ₂ t)

/-- Definitional unfolding of `dualRuledDualPart`. -/
theorem dualRuledDualPart_def (Γ₂ : ℝ → HyperDualVec) (t u uStar : ℝ) :
    dualRuledDualPart Γ₂ t u uStar =
      congruenceBaseCurve Γ₂ t + u • hdVec1 (Γ₂ t) + uStar • hdVec0 (Γ₂ t) := by rfl

@[simp, grind =] theorem dualRuledDualPart_zero_zero (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    dualRuledDualPart Γ₂ t 0 0 = congruenceBaseCurve Γ₂ t := by simp [dualRuledDualPart_def]

/-- Exact decomposition `Φ₂(t, u + ε u*) = I(t, u) + ε II(t, u, u*)` of the dual ruled surface
associated with any hyper-dual curve `Γ₂`. -/
theorem hyperDualCurveRuledSurface_decomp (Γ₂ : ℝ → HyperDualVec) (t u uStar : ℝ) :
    hyperDualCurveRuledSurface Γ₂ t ⟨u, uStar⟩ =
      mkDualVec (dualRuledRealPart Γ₂ t u) (dualRuledDualPart Γ₂ t u uStar) := by
  let U : DualReal := TrivSqZeroExt.inl u + TrivSqZeroExt.inr uStar
  have hU : (⟨u, uStar⟩ : DualReal) = U := (TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨u, uStar⟩).symm
  have hmain : hyperDualCurveRuledSurface Γ₂ t U =
      mkDualVec (dualRuledRealPart Γ₂ t u) (dualRuledDualPart Γ₂ t u uStar) := by
    rw [hyperDualCurveRuledSurface_apply]; apply dualVec_ext
    · simp [U, dualRuledRealPart_def, hdVec0_def, hdVec2_def]
    · simp [U, dualRuledDualPart_def, congruenceBaseCurve_def, hdVec0_def, hdVec1_def, hdVec2_def,
        hdVec3_def]; abel
  exact hU.symm ▸ hmain

/-- Every curve `Γ₂` on `unitHyperDualSphereSet` induces the real ruled surface `I`
(`a₀ × a₂ + u a₀`) and a `2`-parameter congruence `II` whose parameter slices `u* = 0` and `u = 0`
are real ruled surfaces sharing the common base curve `K = congruenceBaseCurve Γ₂` with orthogonal
ruling directions `⟪a₁(t), a₀(t)⟫ = 0`. -/
theorem prop2_real_surface_and_orthogonal_congruence {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) :
    dualRuledRealPart Γ₂ =
        realRuledSurface (fun t ↦ (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)))
          (fun t ↦ hdVec0 (Γ₂ t)) ∧
      (fun t u ↦ dualRuledDualPart Γ₂ t u 0) =
        realRuledSurface (congruenceBaseCurve Γ₂) (fun t ↦ hdVec1 (Γ₂ t)) ∧
      (fun t uStar ↦ dualRuledDualPart Γ₂ t 0 uStar) =
        realRuledSurface (congruenceBaseCurve Γ₂) (fun t ↦ hdVec0 (Γ₂ t)) ∧
      (∀ t, dualRuledDualPart Γ₂ t 0 0 = congruenceBaseCurve Γ₂ t) ∧
      (∀ t, ⟪hdVec1 (Γ₂ t), hdVec0 (Γ₂ t)⟫ = 0) := by
  refine ⟨by ext t u; rw [dualRuledRealPart_def, realRuledSurface_def],
    by ext t u; simp [dualRuledDualPart_def, realRuledSurface_def],
    by ext t uStar; simp [dualRuledDualPart_def, realRuledSurface_def],
    fun t ↦ dualRuledDualPart_zero_zero Γ₂ t, fun t ↦ ?_⟩
  rw [real_inner_comm]
  exact (isUnitHyperDualVec_iff_four_components.mp
    (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))).2.1

/-! ### 5. Shifted coupled ruled surface pairs, disjoint-plane obstruction, and repair -/

/-- Shifted real-part ruled surface `Ī(t, u) = a₀(t) × a₂(t) + f(t) • a₀(t) + u • a₀(t)`. -/
def shiftedRealPart (Γ₂ : ℝ → HyperDualVec) (f : ℝ → ℝ) (t u : ℝ) : ℝ³ :=
  (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + f t • hdVec0 (Γ₂ t) + u • hdVec0 (Γ₂ t)

/-- Definitional unfolding of `shiftedRealPart`. -/
theorem shiftedRealPart_def (Γ₂ : ℝ → HyperDualVec) (f : ℝ → ℝ) (t u : ℝ) :
    shiftedRealPart Γ₂ f t u =
      (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + f t • hdVec0 (Γ₂ t) + u • hdVec0 (Γ₂ t) := by rfl

@[simp, grind =] theorem shiftedRealPart_zero_right (Γ₂ : ℝ → HyperDualVec) (f : ℝ → ℝ) (t : ℝ) :
    shiftedRealPart Γ₂ f t 0 = (hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)) + f t • hdVec0 (Γ₂ t) := by
  simp [shiftedRealPart_def]

/-- Shifted dual-part ruled surface
`ĪĪ(t, u) = K(t) + u • a₁(t) + g(t) • a₁(t) + u*(t) • a₀(t)`. -/
def shiftedDualPart (Γ₂ : ℝ → HyperDualVec) (g uStar : ℝ → ℝ) (t u : ℝ) : ℝ³ :=
  congruenceBaseCurve Γ₂ t + u • hdVec1 (Γ₂ t) + g t • hdVec1 (Γ₂ t) + uStar t • hdVec0 (Γ₂ t)

/-- Definitional unfolding of `shiftedDualPart`. -/
theorem shiftedDualPart_def (Γ₂ : ℝ → HyperDualVec) (g uStar : ℝ → ℝ) (t u : ℝ) :
    shiftedDualPart Γ₂ g uStar t u =
      congruenceBaseCurve Γ₂ t + u • hdVec1 (Γ₂ t) + g t • hdVec1 (Γ₂ t) +
        uStar t • hdVec0 (Γ₂ t) := by rfl

@[simp, grind =] theorem shiftedDualPart_zero_right
    (Γ₂ : ℝ → HyperDualVec) (g uStar : ℝ → ℝ) (t : ℝ) :
    shiftedDualPart Γ₂ g uStar t 0 =
      congruenceBaseCurve Γ₂ t + g t • hdVec1 (Γ₂ t) + uStar t • hdVec0 (Γ₂ t) := by
  simp [shiftedDualPart_def]

/-- Shift function `f(t) = ⟪a₁(t) × a₂(t), a₀(t)⟫ + u*(t)` from the source display. -/
def prop3PaperF (Γ₂ : ℝ → HyperDualVec) (uStar : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⟪(hdVec1 (Γ₂ t)).cross (hdVec2 (Γ₂ t)), hdVec0 (Γ₂ t)⟫ + uStar t

/-- Definitional unfolding of `prop3PaperF`. -/
theorem prop3PaperF_def (Γ₂ : ℝ → HyperDualVec) (uStar : ℝ → ℝ) (t : ℝ) :
    prop3PaperF Γ₂ uStar t =
      ⟪(hdVec1 (Γ₂ t)).cross (hdVec2 (Γ₂ t)), hdVec0 (Γ₂ t)⟫ + uStar t := by rfl

/-- Unnormalized shift function `g(t) = ⟪a₀(t) × (a₂(t) - a₃(t)), a₁(t)⟫` from the source
display. -/
def prop3PaperG (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : ℝ :=
  ⟪(hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t) - hdVec3 (Γ₂ t)), hdVec1 (Γ₂ t)⟫

/-- Definitional unfolding of `prop3PaperG`. -/
theorem prop3PaperG_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop3PaperG Γ₂ t =
      ⟪(hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t) - hdVec3 (Γ₂ t)), hdVec1 (Γ₂ t)⟫ := by rfl

/-- Normalized shift function `g(t) = ⟪a₀(t) × (a₂(t) - a₃(t)), a₁(t)⟫ / ‖a₁(t)‖ ^ 2`. -/
def prop3NormalizedG (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : ℝ :=
  prop3PaperG Γ₂ t / ‖hdVec1 (Γ₂ t)‖ ^ 2

/-- Definitional unfolding of `prop3NormalizedG`. -/
theorem prop3NormalizedG_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop3NormalizedG Γ₂ t = prop3PaperG Γ₂ t / ‖hdVec1 (Γ₂ t)‖ ^ 2 := by rfl

/-- When `‖hdVec1 (Γ₂ t)‖ = 1`, `prop3NormalizedG` coincides with `prop3PaperG`. -/
theorem prop3NormalizedG_eq_prop3PaperG_of_norm_one {Γ₂ : ℝ → HyperDualVec}
    (h1 : ∀ t, ‖hdVec1 (Γ₂ t)‖ = 1) :
    prop3NormalizedG Γ₂ = prop3PaperG Γ₂ := by funext t; simp [prop3NormalizedG_def, h1 t]

/-- **Smooth unit-norm counterexample where `shiftedRealPart` and `shiftedDualPart` lie in
disjoint parallel planes (`z = 0` and `z = 1`).**
There exists a `C^∞` curve `Γ₂` in `unitHyperDualUnitSphereSet ⊆ unitHyperDualSphereSet` with
`‖a₁(t)‖ = 1` and `‖a₀'(t)‖ = 1` everywhere such that for every choice of `f, g, uStar : ℝ → ℝ`
and all `t, u, v : ℝ`, `shiftedRealPart Γ₂ f t u ≠ shiftedDualPart Γ₂ g uStar t v`. -/
theorem erratum_prop_3_disjoint_planes_counterexample :
    ∃ Γ₂ : ℝ → HyperDualVec,
      ContDiff ℝ ∞ Γ₂ ∧ (∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) ∧
      (∀ t, ‖hdVec1 (Γ₂ t)‖ = 1) ∧ (∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1) ∧
      (∀ (f g uStar : ℝ → ℝ) (t u v : ℝ),
        shiftedRealPart Γ₂ f t u ≠ shiftedDualPart Γ₂ g uStar t v) := by
  let Γ₂ : ℝ → HyperDualVec :=
    fun t ↦ mkHyperDualVec4 (circleVec0 t) (circleVecPerp t) unitVecZ (circleVecPerp t)
  have hperp_smooth : ContDiff ℝ ∞ circleVecPerp :=
    contDiff_toLp3 Real.contDiff_sin.neg Real.contDiff_cos contDiff_const
  have hΓ₂_smooth : ContDiff ℝ ∞ Γ₂ :=
    contDiff_mkHyperDualVec4
      (contDiff_toLp3 Real.contDiff_cos Real.contDiff_sin contDiff_const)
      hperp_smooth contDiff_const hperp_smooth
  have hmem_unit : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet := by
    intro t
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_four_components]
    simp only [Γ₂, hdVec0_mkHyperDualVec4, hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4,
      hdVec3_mkHyperDualVec4, norm_circleVec0, norm_unitVecZ, true_and]
    exact ⟨by simp only [circleVec0, circleVecPerp, inner_toLp3]; ring,
      by simp [circleVec0, unitVecZ, inner_toLp3],
      by simp [unitVecZ, circleVecPerp, inner_toLp3],
      by simp only [circleVec0, circleVecPerp, unitVecZ, inner_toLp3]; ring⟩
  have hn1 : ∀ t, ‖hdVec1 (Γ₂ t)‖ = 1 := fun t ↦ by simp [Γ₂, norm_circleVecPerp]
  have hunit : ∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1 := fun t ↦ by
    simp [Γ₂, deriv_circleVec0, norm_circleVecPerp]
  refine ⟨Γ₂, hΓ₂_smooth, hmem_unit, hn1, hunit, ?_⟩
  intro f g uStar t u v heq
  have hz := congrFun (congrArg ofLp heq) 2
  have hz_lhs : ofLp (shiftedRealPart Γ₂ f t u) 2 = 0 := by
    simp [shiftedRealPart_def, Γ₂, circleVec0, unitVecZ, EuclideanSpace.ofLp_cross, cross_apply]
  have hz_rhs : ofLp (shiftedDualPart Γ₂ g uStar t v) 2 = 1 := by
    simp only [shiftedDualPart_def, congruenceBaseCurve_def, Γ₂, hdVec0_mkHyperDualVec4,
      hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4, hdVec3_mkHyperDualVec4, circleVec0,
      circleVecPerp, unitVecZ, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.ofLp_cross,
      cross_apply, Matrix.cons_val, smul_eq_mul]
    linear_combination Real.cos_sq_add_sin_sq t
  linarith

private lemma euc_cross_sub_right (u v w : ℝ³) :
    u.cross (v - w) = u.cross v - u.cross w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w, EuclideanSpace.cross_add_right,
    EuclideanSpace.cross_smul_right, neg_one_smul, ← sub_eq_add_neg]

private lemma orthogonal_frame_decomp {e₀ e₁ : ℝ³} (he₀ : ‖e₀‖ = 1) (he₁ : e₁ ≠ 0)
    (hort : ⟪e₀, e₁⟫ = 0) (v : ℝ³) :
    v = ⟪v, e₀⟫ • e₀ + (⟪v, e₁⟫ / ‖e₁‖ ^ 2) • e₁ +
      (⟪v, e₀.cross e₁⟫ / ‖e₁‖ ^ 2) • (e₀.cross e₁) := by
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫ = ‖e₁‖ ^ 2 := real_inner_self_eq_norm_sq e₁
  have hort' : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, hort]
  have hc_norm : ⟪e₀.cross e₁, e₀.cross e₁⟫ = ‖e₁‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_cross, he₀, hort]; ring
  have h1 : (e₀.cross e₁).cross (v.cross (e₀.cross e₁)) =
      (‖e₁‖ ^ 2) • v - ⟪v, e₀.cross e₁⟫ • (e₀.cross e₁) := by
    rw [EuclideanSpace.cross_cross_right, hc_norm, real_inner_comm (e₀.cross e₁) v]
  have h2 : (e₀.cross e₁).cross (v.cross (e₀.cross e₁)) =
      (‖e₁‖ ^ 2 * ⟪v, e₀⟫) • e₀ + ⟪v, e₁⟫ • e₁ := by
    rw [EuclideanSpace.cross_cross_right v e₀ e₁, euc_cross_sub_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_cross_left, EuclideanSpace.cross_cross_left,
      he₀_sq, he₁_sq, hort, hort']
    simp only [one_smul, zero_smul, sub_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_smul]
    rw [mul_comm (⟪v, e₀⟫) (‖e₁‖ ^ 2), add_comm]
  have hne2 : ‖e₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he₁)
  have hscal : (‖e₁‖ ^ 2) • v =
      (‖e₁‖ ^ 2 * ⟪v, e₀⟫) • e₀ + ⟪v, e₁⟫ • e₁ + ⟪v, e₀.cross e₁⟫ • (e₀.cross e₁) := by
    rw [← h2, h1, sub_add_cancel]
  have hinv := congrArg (fun w : ℝ³ ↦ (‖e₁‖ ^ 2)⁻¹ • w) hscal
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hne2, one_smul] at hinv
  conv_lhs => rw [hinv]
  rw [inv_mul_cancel_left₀ hne2, div_eq_inv_mul, div_eq_inv_mul]

private lemma shiftedRealPart_sub_shiftedDualPart_decomp {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) (ha₁ : ∀ t, hdVec1 (Γ₂ t) ≠ 0)
    (f g uStar : ℝ → ℝ) (t : ℝ) :
    shiftedRealPart Γ₂ f t 0 - shiftedDualPart Γ₂ g uStar t 0 =
      (f t - prop3PaperF Γ₂ uStar t) • hdVec0 (Γ₂ t) +
        (prop3NormalizedG Γ₂ t - g t) • hdVec1 (Γ₂ t) +
        ((⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ - ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫) /
          ‖hdVec1 (Γ₂ t)‖ ^ 2) • ((hdVec0 (Γ₂ t)).cross (hdVec1 (Γ₂ t))) := by
  obtain ⟨hn0, h01, h02, _⟩ :=
    isUnitHyperDualVec_iff_four_components.mp (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))
  set a₀ := hdVec0 (Γ₂ t); set a₁ := hdVec1 (Γ₂ t)
  set a₂ := hdVec2 (Γ₂ t); set a₃ := hdVec3 (Γ₂ t)
  set D := shiftedRealPart Γ₂ f t 0 - shiftedDualPart Γ₂ g uStar t 0
  have ha01 : ⟪a₀, a₁⟫ = 0 := h01
  have h10 : ⟪a₁, a₀⟫ = 0 := by rw [real_inner_comm, ha01]
  have h20 : ⟪a₂, a₀⟫ = 0 := by rw [real_inner_comm, h02]
  have h00 : ⟪a₀, a₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn0, one_pow]
  have h11 : ⟪a₁, a₁⟫ = ‖a₁‖ ^ 2 := real_inner_self_eq_norm_sq a₁
  have hne2 : ‖a₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha₁ t))
  have hD_def : D = (a₀.cross a₂ + f t • a₀) -
      ((a₁.cross a₂ + a₀.cross a₃) + g t • a₁ + uStar t • a₀) := by
    simp [D, shiftedRealPart_zero_right, shiftedDualPart_zero_right, congruenceBaseCurve_def,
      a₀, a₁, a₂, a₃]
  have hc0 : ⟪D, a₀⟫ = f t - prop3PaperF Γ₂ uStar t := by
    have hca0 : ⟪a₀.cross a₂, a₀⟫ = 0 := by rw [real_inner_comm, EuclideanSpace.inner_self_cross]
    have hca3 : ⟪a₀.cross a₃, a₀⟫ = 0 := by rw [real_inner_comm, EuclideanSpace.inner_self_cross]
    rw [hD_def, prop3PaperF_def]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hca0, hca3, h00, h10, a₀, a₁,
      a₂]
    ring
  have hc1 : ⟪D, a₁⟫ / ‖a₁‖ ^ 2 = prop3NormalizedG Γ₂ t - g t := by
    have hca1 : ⟪a₁.cross a₂, a₁⟫ = 0 := by rw [real_inner_comm, EuclideanSpace.inner_self_cross]
    have hD1 : ⟪D, a₁⟫ = prop3PaperG Γ₂ t - g t * ‖a₁‖ ^ 2 := by
      rw [hD_def, prop3PaperG_def, euc_cross_sub_right]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hca1, h11, ha01, a₀, a₁, a₂,
        a₃]
      ring
    rw [hD1, prop3NormalizedG_def, sub_div, mul_div_cancel_right₀ _ hne2]
  have hc2 : ⟪D, a₀.cross a₁⟫ = ⟪a₁, a₂⟫ - ⟪a₁, a₃⟫ := by
    have h21 : ⟪a₂, a₁⟫ = ⟪a₁, a₂⟫ := real_inner_comm _ _
    have h31 : ⟪a₃, a₁⟫ = ⟪a₁, a₃⟫ := real_inner_comm _ _
    rw [hD_def]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_self_cross, EuclideanSpace.inner_cross_self,
      EuclideanSpace.inner_cross_cross, h00, ha01, h10, h20, h21, h31]
    ring
  rw [orthogonal_frame_decomp hn0 (ha₁ t) ha01 D, hc0, hc1, hc2]

/-- **Necessary and sufficient compatibility condition for shifted common base curves.**
For any curve `Γ₂` on `unitHyperDualSphereSet` with `∀ t, hdVec1 (Γ₂ t) ≠ 0` and any function
`uStar : ℝ → ℝ`, there exist shift functions `f, g : ℝ → ℝ` making `shiftedRealPart Γ₂ f` and
`shiftedDualPart Γ₂ g uStar` share the same base curve at `u = 0` if and only if
`∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫`. -/
theorem prop3_common_base_iff {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) (ha₁ : ∀ t, hdVec1 (Γ₂ t) ≠ 0)
    (uStar : ℝ → ℝ) :
    (∃ f g : ℝ → ℝ, ∀ t, shiftedRealPart Γ₂ f t 0 = shiftedDualPart Γ₂ g uStar t 0) ↔
      ∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫ := by
  refine ⟨fun ⟨f, g, hfg⟩ t ↦ ?_, fun hcompat ↦ ⟨prop3PaperF Γ₂ uStar, prop3NormalizedG Γ₂, ?_⟩⟩
  · have hsub : shiftedRealPart Γ₂ f t 0 - shiftedDualPart Γ₂ g uStar t 0 = 0 :=
      sub_eq_zero.mpr (hfg t)
    have hinner :
        ⟪shiftedRealPart Γ₂ f t 0 - shiftedDualPart Γ₂ g uStar t 0,
          (hdVec0 (Γ₂ t)).cross (hdVec1 (Γ₂ t))⟫ = 0 := by rw [hsub, inner_zero_left]
    rw [shiftedRealPart_sub_shiftedDualPart_decomp hΓ₂ ha₁ f g uStar t] at hinner
    obtain ⟨hn0, h01, _, _⟩ :=
      isUnitHyperDualVec_iff_four_components.mp (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))
    have hc_sq :
        ⟪(hdVec0 (Γ₂ t)).cross (hdVec1 (Γ₂ t)),
          (hdVec0 (Γ₂ t)).cross (hdVec1 (Γ₂ t))⟫ = ‖hdVec1 (Γ₂ t)‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_cross, hn0, h01]; ring
    have hne2 : ‖hdVec1 (Γ₂ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha₁ t))
    simp only [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_self_cross,
      EuclideanSpace.inner_cross_self, hc_sq, mul_zero, add_zero, zero_add,
      div_mul_cancel₀ _ hne2] at hinner
    linarith
  · intro t; apply sub_eq_zero.mp
    rw [shiftedRealPart_sub_shiftedDualPart_decomp hΓ₂ ha₁
      (prop3PaperF Γ₂ uStar) (prop3NormalizedG Γ₂) uStar t, hcompat t]; simp

/-- **Repaired infinite family of coupled ruled surfaces sharing a common base curve and orthogonal
rulings.**
Under the compatibility condition `∀ t, ⟪a₁(t), a₂(t)⟫ = ⟪a₁(t), a₃(t)⟫`, every `uStar : ℝ → ℝ`
determines coupled ruled surfaces `shiftedRealPart Γ₂ (prop3PaperF Γ₂ uStar)` and
`shiftedDualPart Γ₂ (prop3NormalizedG Γ₂) uStar` sharing the same base curve at `u = 0` with
orthogonal ruling directions `⟪a₀(t), a₁(t)⟫ = 0`, and the map sending `uStar` to this common base
curve is injective (with `prop3NormalizedG Γ₂ = prop3PaperG Γ₂` whenever `∀ t, ‖a₁(t)‖ = 1`). -/
theorem prop3_infinite_family {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet) (ha₁ : ∀ t, hdVec1 (Γ₂ t) ≠ 0)
    (hcompat : ∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫) :
    (∀ (uStar : ℝ → ℝ) (t : ℝ),
      shiftedRealPart Γ₂ (prop3PaperF Γ₂ uStar) t 0 =
        shiftedDualPart Γ₂ (prop3NormalizedG Γ₂) uStar t 0) ∧
    (∀ t, ⟪hdVec0 (Γ₂ t), hdVec1 (Γ₂ t)⟫ = 0) ∧
    Function.Injective
      (fun uStar : ℝ → ℝ ↦ fun t ↦ shiftedRealPart Γ₂ (prop3PaperF Γ₂ uStar) t 0) ∧
    ((∀ t, ‖hdVec1 (Γ₂ t)‖ = 1) → prop3NormalizedG Γ₂ = prop3PaperG Γ₂) := by
  refine ⟨?_, fun t ↦ (isUnitHyperDualVec_iff_four_components.mp
      (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))).2.1, ?_,
    prop3NormalizedG_eq_prop3PaperG_of_norm_one⟩
  · intro uStar t; apply sub_eq_zero.mp
    rw [shiftedRealPart_sub_shiftedDualPart_decomp hΓ₂ ha₁
      (prop3PaperF Γ₂ uStar) (prop3NormalizedG Γ₂) uStar t, hcompat t]; simp
  · intro u₁ u₂ hEq; funext t
    have hin := congrArg (fun v : ℝ³ ↦ ⟪v, hdVec0 (Γ₂ t)⟫) (congrFun hEq t)
    obtain ⟨hn0, _, _, _⟩ :=
      isUnitHyperDualVec_iff_four_components.mp (mem_unitHyperDualSphereSet_iff.mp (hΓ₂ t))
    have h00 : ⟪hdVec0 (Γ₂ t), hdVec0 (Γ₂ t)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn0, one_pow]
    have hca : ⟪(hdVec0 (Γ₂ t)).cross (hdVec2 (Γ₂ t)), hdVec0 (Γ₂ t)⟫ = 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_self_cross]
    simp only [shiftedRealPart_zero_right, inner_add_left, real_inner_smul_left, hca, h00,
      prop3PaperF_def, zero_add, mul_one] at hin
    linarith

/-- Concrete non-degenerate `C^∞` curve witness on `unitHyperDualUnitSphereSet` satisfying
`‖deriv a₀ t‖ = 1`, `‖a₁(t)‖ = 1`, and `⟪a₁(t), a₂(t)⟫ = ⟪a₁(t), a₃(t)⟫ = 3 / 5 ≠ 0`, so both
`prop3NormalizedG Γ₂ = prop3PaperG Γ₂` and the infinite coupled family in `prop3_infinite_family`
apply non-vacuously. -/
theorem prop3_nondegenerate_unitSphere_witness :
    ∃ Γ₂ : ℝ → HyperDualVec,
      ContDiff ℝ ∞ Γ₂ ∧ (∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) ∧
      (∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1) ∧ (∀ t, ‖hdVec1 (Γ₂ t)‖ = 1) ∧
      (∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫) ∧
      (∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ ≠ 0) ∧
      (∀ (uStar : ℝ → ℝ) (t : ℝ),
        shiftedRealPart Γ₂ (prop3PaperF Γ₂ uStar) t 0 =
          shiftedDualPart Γ₂ (prop3PaperG Γ₂) uStar t 0) := by
  let a₂ : ℝ → ℝ³ := fun t ↦
    toLp 2 ![-(3 / 5 : ℝ) * Real.sin t, (3 / 5 : ℝ) * Real.cos t, 4 / 5]
  let a₃ : ℝ → ℝ³ := fun t ↦
    toLp 2 ![-(3 / 5 : ℝ) * Real.cos t - (3 / 5 : ℝ) * Real.sin t,
      -(3 / 5 : ℝ) * Real.sin t + (3 / 5 : ℝ) * Real.cos t, -(9 / 20 : ℝ)]
  let Γ₂ : ℝ → HyperDualVec := fun t ↦
    mkHyperDualVec4 (circleVec0 t) (circleVecPerp t) (a₂ t) (a₃ t)
  have hΓ₂_smooth : ContDiff ℝ ∞ Γ₂ :=
    contDiff_mkHyperDualVec4
      (contDiff_toLp3 Real.contDiff_cos Real.contDiff_sin contDiff_const)
      (contDiff_toLp3 Real.contDiff_sin.neg Real.contDiff_cos contDiff_const)
      (contDiff_toLp3 (contDiff_const.mul Real.contDiff_sin)
        (contDiff_const.mul Real.contDiff_cos) contDiff_const)
      (contDiff_toLp3
        ((contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin))
        ((contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos))
        contDiff_const)
  have hmem_unit : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet := by
    intro t
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_four_components]
    simp only [Γ₂, hdVec0_mkHyperDualVec4, hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4,
      hdVec3_mkHyperDualVec4, norm_circleVec0, true_and]
    refine ⟨norm_toLp3_eq_one (by linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq t),
      by simp only [circleVec0, circleVecPerp, inner_toLp3]; ring,
      by simp only [circleVec0, a₂, inner_toLp3]; ring,
      by simp only [a₂, a₃, inner_toLp3]
         linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq t,
      by simp only [circleVec0, circleVecPerp, a₂, a₃, inner_toLp3]
         linear_combination (-(3 / 5 : ℝ)) * Real.cos_sq_add_sin_sq t +
           (3 / 5 : ℝ) * Real.sin_sq_add_cos_sq t⟩
  have hunit : ∀ t, ‖deriv (fun s ↦ hdVec0 (Γ₂ s)) t‖ = 1 := fun t ↦ by
    simp [Γ₂, deriv_circleVec0, norm_circleVecPerp]
  have hn1 : ∀ t, ‖hdVec1 (Γ₂ t)‖ = 1 := fun t ↦ by simp [Γ₂, norm_circleVecPerp]
  have ha₁ : ∀ t, hdVec1 (Γ₂ t) ≠ 0 := by
    intro t h0; have h1 := hn1 t; rw [h0, norm_zero] at h1; norm_num at h1
  have h12 : ∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = 3 / 5 := fun t ↦ by
    simp only [Γ₂, hdVec1_mkHyperDualVec4, hdVec2_mkHyperDualVec4, circleVecPerp, a₂, inner_toLp3]
    linear_combination (3 / 5 : ℝ) * Real.sin_sq_add_cos_sq t
  have h13 : ∀ t, ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫ = 3 / 5 := fun t ↦ by
    simp only [Γ₂, hdVec1_mkHyperDualVec4, hdVec3_mkHyperDualVec4, circleVecPerp, a₃, inner_toLp3]
    linear_combination (3 / 5 : ℝ) * Real.sin_sq_add_cos_sq t
  have hcompat : ∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = ⟪hdVec1 (Γ₂ t), hdVec3 (Γ₂ t)⟫ :=
    fun t ↦ by rw [h12 t, h13 t]
  have hne0 : ∀ t, ⟪hdVec1 (Γ₂ t), hdVec2 (Γ₂ t)⟫ ≠ 0 := fun t ↦ by rw [h12 t]; norm_num
  have hmem : ∀ t, Γ₂ t ∈ unitHyperDualSphereSet :=
    fun t ↦ mem_unitSphere_of_mem_unitUnitSphere (hmem_unit t)
  obtain ⟨hfamily, _, _, hnormG⟩ := prop3_infinite_family hmem ha₁ hcompat
  rw [hnormG hn1] at hfamily
  exact ⟨Γ₂, hΓ₂_smooth, hmem_unit, hunit, hn1, hcompat, hne0, hfamily⟩

end Papers.arxiv_2412_01727
