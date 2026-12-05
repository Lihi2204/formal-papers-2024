module

/- Source paper attribution (adapted work):
   Adapted from: Andrew J. Young, "Directional descent", arXiv:2408.14308
   (2025-09-18 revision), https://arxiv.org/abs/2408.14308. Copyright (c) 2024-2025
   Andrew J. Young, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Subgradient Compactness and Optimal Non-Infinitesimal Descent Directions

This module formalizes the subgradient existence and compactness background proposition and the
optimal non-infinitesimal descent direction analysis for extended-real convex functions with a
unique global minimizer, adapted from Andrew J. Young, *"Directional descent"*, `arXiv:2408.14308`
(`2025-09-18` revision, Sections 3.3 and 5).

Given a proper extended-real convex function `f : E → EReal` with unique minimizer `xStar` and an
initial point `x₀ ≠ xStar` in its effective domain `{z | f z ≠ ⊤}`, the unit vector pointing from
`x₀` toward `xStar` is `optimalUnitDir x₀ xStar = ‖xStar - x₀‖⁻¹ • (xStar - x₀)`. Along any
positive step `δ • optimalUnitDir x₀ xStar`, the infimum over open rays `α > 0` recovers `f xStar`,
and `f` decreases strictly along the line segment `α ↦ x₀ + α • (xStar - x₀)` for
`0 ≤ α < β ≤ 1`. For ball-constrained finite steps `‖d‖ ≤ δ ≤ ‖xStar - x₀‖`, we establish both an
explicit two-dimensional counterexample for anisotropic convex functions and sharp characterizations
under dimension at most `1` or radial symmetry about `xStar`.

## Main declarations

* `Papers.arxiv_2408_14308.nonempty_and_isCompact_subdifferential_of_mem_interior` and
  `Papers.arxiv_2408_14308.nonempty_and_isCompact_subdifferential_euclidean`: nonemptiness and
  compactness of the subdifferential `TauCeti.subdifferential (innerₗ E) f x` at interior points of
  the effective domain on finite-dimensional inner product spaces and `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2408_14308.optimalUnitDir`: the unit direction `‖xStar - x₀‖⁻¹ • (xStar - x₀)` from
  `x₀` toward `xStar`, with norm and scaling lemmas `Papers.arxiv_2408_14308.optimalUnitDir_def`,
  `Papers.arxiv_2408_14308.optimalUnitDir_self`, `Papers.arxiv_2408_14308.norm_optimalUnitDir`,
  `Papers.arxiv_2408_14308.norm_smul_optimalUnitDir`, and
  `Papers.arxiv_2408_14308.norm_sub_smul_optimalUnitDir`.
* `Papers.arxiv_2408_14308.sInf_ray_optimalUnitDir_eq`,
  `Papers.arxiv_2408_14308.iInf_ray_optimalUnitDir_eq`,
  `Papers.arxiv_2408_14308.exists_norm_le_and_sInf_ray_eq`, and
  `Papers.arxiv_2408_14308.exists_norm_le_and_iInf_ray_eq`: open-ray infimum identities along
  `δ • optimalUnitDir x₀ xStar`.
* `Papers.arxiv_2408_14308.apply_segment_lt_of_lt` and
  `Papers.arxiv_2408_14308.apply_segment_lt_of_lt_euclidean`: strict decrease of a convex function
  with unique minimizer along `α ↦ x₀ + α • (xStar - x₀)` for `0 ≤ α < β ≤ 1`.
* `Papers.arxiv_2408_14308.anisotropicQuad2D`,
  `Papers.arxiv_2408_14308.convex_epigraph_anisotropicQuad2D`,
  `Papers.arxiv_2408_14308.zero_lt_anisotropicQuad2D_of_ne_zero`, and
  `Papers.arxiv_2408_14308.exists_optimalDirection_counterexample_fin_two`: explicit strictly convex
  quadratic counterexample on `EuclideanSpace ℝ (Fin 2)` showing that `δ • optimalUnitDir x₀ xStar`
  need not minimize `d ↦ f (x₀ + d)` over `‖d‖ ≤ δ ≤ ‖xStar - x₀‖` in dimension `n ≥ 2`.
* `Papers.arxiv_2408_14308.le_along_optimalUnitDir_of_finrank_le_one`,
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_of_finrank_le_one`,
  `Papers.arxiv_2408_14308.le_along_optimalUnitDir_fin_one`, and
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_fin_one`: unconditional optimality and strict
  optimality of `δ • optimalUnitDir x₀ xStar` when `Module.finrank ℝ E ≤ 1` (and on
  `EuclideanSpace ℝ (Fin 1)`).
* `Papers.arxiv_2408_14308.IsRadiallySymmetricAt`,
  `Papers.arxiv_2408_14308.le_along_optimalUnitDir_of_isRadiallySymmetricAt`,
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_of_isRadiallySymmetricAt`,
  `Papers.arxiv_2408_14308.le_along_optimalUnitDir_euclidean`, and
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_euclidean`: optimality and strict optimality of
  `δ • optimalUnitDir x₀ xStar` in arbitrary dimension for convex functions radially symmetric about
  `xStar`.

## Source correspondence

* Section 5, Proposition 9 (`\label{proposition_subgradient_existence}`, lines 400–408):
  `Papers.arxiv_2408_14308.nonempty_and_isCompact_subdifferential_of_mem_interior` and
  `Papers.arxiv_2408_14308.nonempty_and_isCompact_subdifferential_euclidean`.
* Section 3.3, unlabelled ray-infimum display (lines 210–217):
  `Papers.arxiv_2408_14308.optimalUnitDir`, `Papers.arxiv_2408_14308.sInf_ray_optimalUnitDir_eq`,
  `Papers.arxiv_2408_14308.iInf_ray_optimalUnitDir_eq`,
  `Papers.arxiv_2408_14308.exists_norm_le_and_sInf_ray_eq`, and
  `Papers.arxiv_2408_14308.exists_norm_le_and_iInf_ray_eq`.
* Section 3.3, Lemma 6 (`\label{lemma_strictly_decreasing}`, lines 304–334):
  `Papers.arxiv_2408_14308.apply_segment_lt_of_lt` and
  `Papers.arxiv_2408_14308.apply_segment_lt_of_lt_euclidean`.
* Section 3.3, Theorem 5 (`\label{theorem_optimal_direction}`, lines 220–300): counterexample in
  dimension `2` (`Papers.arxiv_2408_14308.exists_optimalDirection_counterexample_fin_two`) together
  with the sharp one-dimensional (`le_along_optimalUnitDir_of_finrank_le_one`,
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_of_finrank_le_one`) and radially symmetric
  (`Papers.arxiv_2408_14308.le_along_optimalUnitDir_of_isRadiallySymmetricAt`,
  `Papers.arxiv_2408_14308.lt_along_optimalUnitDir_of_isRadiallySymmetricAt`) theorems.
-/

public section

namespace Papers.arxiv_2408_14308

/-! ### Nonemptiness and compactness of the subdifferential -/

section Subdifferential

/-- On a finite-dimensional real inner product space, the subdifferential of a proper extended-real
convex function `f : E → EReal` (never taking the value `⊥`) is nonempty and compact at every
interior point of its effective domain `{z | f z ≠ ⊤}`. -/
theorem nonempty_and_isCompact_subdifferential_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ E) f x).Nonempty ∧
      IsCompact (TauCeti.subdifferential (innerₗ E) f x) := by
  refine ⟨TauCeti.nonempty_subdifferential_of_mem_interior hf hbot hx, ?_⟩
  simpa only [TauCeti.subgradientImage_singleton] using
    TauCeti.isCompact_subgradientImage hf hbot isCompact_singleton (Set.singleton_subset_iff.2 hx)

/-- On `n`-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`, the subdifferential of a proper
extended-real convex function `f` (never taking the value `⊥`) is nonempty and compact at every
interior point of its effective domain `{z | f z ≠ ⊤}`. -/
theorem nonempty_and_isCompact_subdifferential_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior {z | f z ≠ ⊤}) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x).Nonempty ∧
      IsCompact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x) :=
  nonempty_and_isCompact_subdifferential_of_mem_interior hf hbot hx

end Subdifferential

/-! ### Optimal unit direction and open-ray infimum identity -/

section OptimalUnitDir

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit direction `‖xStar - x₀‖⁻¹ • (xStar - x₀)` pointing from `x₀` toward `xStar` (equal
to `0` when `x₀ = xStar`). -/
noncomputable def optimalUnitDir (x₀ xStar : E) : E :=
  ‖xStar - x₀‖⁻¹ • (xStar - x₀)

theorem optimalUnitDir_def (x₀ xStar : E) :
    optimalUnitDir x₀ xStar = ‖xStar - x₀‖⁻¹ • (xStar - x₀) := by
  rw [optimalUnitDir]

@[simp, grind =]
theorem optimalUnitDir_self (x₀ : E) : optimalUnitDir x₀ x₀ = 0 := by
  simp [optimalUnitDir]

/-- When `x₀ ≠ xStar`, the direction `optimalUnitDir x₀ xStar` has unit norm. -/
theorem norm_optimalUnitDir {x₀ xStar : E} (hne : x₀ ≠ xStar) :
    ‖optimalUnitDir x₀ xStar‖ = 1 := by
  have hpos : 0 < ‖xStar - x₀‖ := norm_sub_pos_iff.2 hne.symm
  rw [optimalUnitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Scaling `optimalUnitDir x₀ xStar` by `δ ≥ 0` produces a vector of norm `δ` whenever
`x₀ ≠ xStar`. -/
theorem norm_smul_optimalUnitDir {x₀ xStar : E} {δ : ℝ} (hδ : 0 ≤ δ) (hne : x₀ ≠ xStar) :
    ‖δ • optimalUnitDir x₀ xStar‖ = δ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, norm_optimalUnitDir hne, mul_one]

/-- Scaling `optimalUnitDir x₀ xStar` by the distance `‖xStar - x₀‖` recovers the displacement
`xStar - x₀` whenever `x₀ ≠ xStar`. -/
theorem norm_sub_smul_optimalUnitDir {x₀ xStar : E} (hne : x₀ ≠ xStar) :
    ‖xStar - x₀‖ • optimalUnitDir x₀ xStar = xStar - x₀ := by
  have hne' : ‖xStar - x₀‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.symm)
  rw [optimalUnitDir_def, smul_smul, mul_inv_cancel₀ hne', one_smul]

/-- If `xStar` globally minimizes `f : E → EReal`, then for every `x₀ ≠ xStar` and `δ > 0`, the
infimum of `f` along the open ray `α ↦ x₀ + α • (δ • optimalUnitDir x₀ xStar)` (`α > 0`) equals
`f xStar`. -/
theorem sInf_ray_optimalUnitDir_eq {f : E → EReal} {x₀ xStar : E} {δ : ℝ}
    (hmin : ∀ x, f xStar ≤ f x) (hne : x₀ ≠ xStar) (hδ : 0 < δ) :
    sInf {v : EReal | ∃ α : ℝ, 0 < α ∧ f (x₀ + α • (δ • optimalUnitDir x₀ xStar)) = v} =
      f xStar := by
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨‖xStar - x₀‖ / δ, div_pos (norm_sub_pos_iff.2 hne.symm) hδ, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hδ.ne', norm_sub_smul_optimalUnitDir hne,
      add_sub_cancel]
  · exact le_sInf fun _ ⟨_, _, hv⟩ ↦ hv ▸ hmin _

/-- Indexed-infimum form of `sInf_ray_optimalUnitDir_eq`: if `xStar` globally minimizes
`f : E → EReal`, then for every `x₀ ≠ xStar` and `δ > 0`, the infimum over `{t : ℝ // 0 < t}` of
`f (x₀ + t • (δ • optimalUnitDir x₀ xStar))` equals `f xStar`. -/
theorem iInf_ray_optimalUnitDir_eq {f : E → EReal} {x₀ xStar : E} {δ : ℝ}
    (hmin : ∀ x, f xStar ≤ f x) (hne : x₀ ≠ xStar) (hδ : 0 < δ) :
    (⨅ α : {t : ℝ // 0 < t}, f (x₀ + (α : ℝ) • (δ • optimalUnitDir x₀ xStar))) = f xStar := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ hmin _)
  refine iInf_le_of_le ⟨‖xStar - x₀‖ / δ, div_pos (norm_sub_pos_iff.2 hne.symm) hδ⟩ ?_
  rw [smul_smul, div_mul_cancel₀ _ hδ.ne', norm_sub_smul_optimalUnitDir hne, add_sub_cancel]

/-- If `xStar` globally minimizes `f : E → EReal`, then for every `x₀ ≠ xStar` and `δ > 0`, there
exists a direction `d` with `‖d‖ ≤ δ` (namely `δ • optimalUnitDir x₀ xStar`) along whose open ray
`α > 0` the infimum of `f` equals `f xStar`. -/
theorem exists_norm_le_and_sInf_ray_eq {f : E → EReal} {x₀ xStar : E} {δ : ℝ}
    (hmin : ∀ x, f xStar ≤ f x) (hne : x₀ ≠ xStar) (hδ : 0 < δ) :
    ∃ d : E, ‖d‖ ≤ δ ∧
      sInf {v : EReal | ∃ α : ℝ, 0 < α ∧ f (x₀ + α • d) = v} = f xStar :=
  ⟨δ • optimalUnitDir x₀ xStar, (norm_smul_optimalUnitDir hδ.le hne).le,
    sInf_ray_optimalUnitDir_eq hmin hne hδ⟩

/-- Indexed-infimum form of `exists_norm_le_and_sInf_ray_eq`: if `xStar` globally minimizes
`f : E → EReal`, then for every `x₀ ≠ xStar` and `δ > 0`, there exists `d` with `‖d‖ ≤ δ` such
that `⨅ α : {t : ℝ // 0 < t}, f (x₀ + α • d) = f xStar`. -/
theorem exists_norm_le_and_iInf_ray_eq {f : E → EReal} {x₀ xStar : E} {δ : ℝ}
    (hmin : ∀ x, f xStar ≤ f x) (hne : x₀ ≠ xStar) (hδ : 0 < δ) :
    ∃ d : E, ‖d‖ ≤ δ ∧
      (⨅ α : {t : ℝ // 0 < t}, f (x₀ + (α : ℝ) • d)) = f xStar :=
  ⟨δ • optimalUnitDir x₀ xStar, (norm_smul_optimalUnitDir hδ.le hne).le,
    iInf_ray_optimalUnitDir_eq hmin hne hδ⟩

end OptimalUnitDir

/-! ### Strict decrease along the ray toward the unique minimizer -/

section StrictDecrease

/-- Unified ray monotonicity helper: whenever `0 ≤ β ≤ 1` and `α < β` (including `α < 0`), a
convex function `f : E → EReal` never taking `⊥` with unique minimizer `xStar` and `f x₀ ≠ ⊤`
satisfies `f (x₀ + β • (xStar - x₀)) < f (x₀ + α • (xStar - x₀))`. -/
private lemma apply_ray_lt_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {xStar : E} (hmin : ∀ x ≠ xStar, f xStar < f x) {x₀ : E} (hne : x₀ ≠ xStar)
    (hx₀ : f x₀ ≠ ⊤) {α β : ℝ} (hβ0 : 0 ≤ β) (hαβ : α < β) (hβ : β ≤ 1) :
    f (x₀ + β • (xStar - x₀)) < f (x₀ + α • (xStar - x₀)) := by
  have hxStar_top : f xStar ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le (hmin x₀ hne) le_top)
  have hzβ_eq : x₀ + β • (xStar - x₀) = (1 - β) • x₀ + β • xStar := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hzβ_top : f (x₀ + β • (xStar - x₀)) ≠ ⊤ := by
    rw [hzβ_eq]
    exact TauCeti.convex_setOf_ne_top hf hx₀ hxStar_top (sub_nonneg.2 hβ) hβ0 (sub_add_cancel 1 β)
  set zα : E := x₀ + α • (xStar - x₀)
  rcases eq_or_ne (f zα) ⊤ with hzα_top | hzα_top
  · rw [hzα_top]
    exact lt_top_iff_ne_top.2 hzβ_top
  have h1α : 0 < 1 - α := by linarith
  have hzα_ne : zα ≠ xStar := by
    intro h_eq
    have hsub : (1 - α) • (xStar - x₀) = 0 := by
      have h1 : xStar - zα = (1 - α) • (xStar - x₀) := by
        simp only [zα, sub_smul, one_smul]
        abel
      rw [h_eq, sub_self] at h1
      exact h1.symm
    rcases smul_eq_zero.1 hsub with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.1 h0).symm
  set γ : ℝ := (β - α) / (1 - α)
  have hγ_pos : 0 < γ := div_pos (sub_pos.2 hαβ) h1α
  have hγ_le : γ ≤ 1 := (div_le_one h1α).2 (by linarith)
  have hcomb : γ • xStar + (1 - γ) • zα = x₀ + β • (xStar - x₀) := by
    have hscal : γ + (1 - γ) * α = β := by
      have hmul : γ * (1 - α) = β - α := div_mul_cancel₀ (β - α) h1α.ne'
      linarith
    calc
      γ • xStar + (1 - γ) • zα
          = (γ + (1 - γ)) • x₀ + (γ + (1 - γ) * α) • (xStar - x₀) := by
            simp only [zα, smul_add, add_smul, smul_smul, smul_sub]
            abel
      _ = x₀ + β • (xStar - x₀) := by
            rw [add_sub_cancel, one_smul, hscal]
  have hconv :
      f (x₀ + β • (xStar - x₀)) ≤
        ((γ * (f xStar).toReal + (1 - γ) * (f zα).toReal : ℝ) : EReal) := by
    rw [← hcomb]
    exact TauCeti.le_coe_of_convex_epigraph hf hxStar_top hzα_top hγ_pos.le (sub_nonneg.2 hγ_le)
      (add_sub_cancel γ 1)
  have hlt_real : (f xStar).toReal < (f zα).toReal := by
    have hlt : f xStar < f zα := hmin zα hzα_ne
    rw [← EReal.coe_toReal hxStar_top (hbot xStar), ← EReal.coe_toReal hzα_top (hbot zα),
      EReal.coe_lt_coe_iff] at hlt
    exact hlt
  have hstrict :
      ((γ * (f xStar).toReal + (1 - γ) * (f zα).toReal : ℝ) : EReal) < f zα := by
    conv_rhs => rw [← EReal.coe_toReal hzα_top (hbot zα)]
    rw [EReal.coe_lt_coe_iff]
    nlinarith
  exact lt_of_le_of_lt hconv hstrict

/-- If `f : E → EReal` never takes the value `⊥`, has convex real epigraph, and has unique global
minimizer `xStar`, then for every `x₀ ≠ xStar` in the effective domain `{x | f x ≠ ⊤}` and every
`0 ≤ α < β ≤ 1`, `f (x₀ + β • (xStar - x₀)) < f (x₀ + α • (xStar - x₀))`. -/
theorem apply_segment_lt_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {xStar : E} (hmin : ∀ x ≠ xStar, f xStar < f x) {x₀ : E} (hne : x₀ ≠ xStar)
    (hx₀ : f x₀ ≠ ⊤) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    f (x₀ + β • (xStar - x₀)) < f (x₀ + α • (xStar - x₀)) :=
  apply_ray_lt_of_lt hbot hf hmin hne hx₀ (hα.trans hαβ.le) hαβ hβ

/-- Euclidean specialization of `apply_segment_lt_of_lt`: on `EuclideanSpace ℝ (Fin n)`, a proper
convex function `f` with unique minimizer `xStar` is strictly decreasing along the segment from
`x₀ ≠ xStar` (`f x₀ ≠ ⊤`) to `xStar`. -/
theorem apply_segment_lt_of_lt_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : ∀ x ≠ xStar, f xStar < f x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    f (x₀ + β • (xStar - x₀)) < f (x₀ + α • (xStar - x₀)) :=
  apply_segment_lt_of_lt hbot hf hmin hne hx₀ hα hαβ hβ

end StrictDecrease

/-! ### Anisotropic two-dimensional counterexample -/

section Counterexample2D

/-- The anisotropic strictly convex quadratic `x ↦ x₀² + 16 x₁²` on `EuclideanSpace ℝ (Fin 2)`
valued in `EReal`, whose unique global minimizer is `0`. -/
noncomputable def anisotropicQuad2D (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((x 0 ^ 2 + 16 * x 1 ^ 2 : ℝ) : EReal)

theorem anisotropicQuad2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicQuad2D x = ((x 0 ^ 2 + 16 * x 1 ^ 2 : ℝ) : EReal) := by
  rw [anisotropicQuad2D]

@[simp, grind =]
theorem anisotropicQuad2D_zero : anisotropicQuad2D 0 = 0 := by
  simp [anisotropicQuad2D]

/-- `anisotropicQuad2D` never takes the value `⊥`. -/
theorem anisotropicQuad2D_ne_bot (x : EuclideanSpace ℝ (Fin 2)) : anisotropicQuad2D x ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `anisotropicQuad2D` never takes the value `⊤` (its effective domain is `Set.univ`). -/
theorem anisotropicQuad2D_ne_top (x : EuclideanSpace ℝ (Fin 2)) : anisotropicQuad2D x ≠ ⊤ :=
  EReal.coe_ne_top _

/-- The real epigraph of `anisotropicQuad2D` is convex over `ℝ`. -/
theorem convex_epigraph_anisotropicQuad2D :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | anisotropicQuad2D p.1 ≤ p.2} := by
  rintro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, anisotropicQuad2D_def, EReal.coe_le_coe_iff, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hdiff :
        a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 + (1 - (a + b)) * (a * x 0 ^ 2 + b * y 0 ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have hdiff :
        a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 =
          a * b * (x 1 - y 1) ^ 2 + (1 - (a + b)) * (a * x 1 ^ 2 + b * y 1 ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- `0` is the strict unique global minimizer of `anisotropicQuad2D`. -/
theorem zero_lt_anisotropicQuad2D_of_ne_zero :
    ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → anisotropicQuad2D 0 < anisotropicQuad2D x := by
  intro x hx
  rw [anisotropicQuad2D_zero, anisotropicQuad2D_def, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  by_contra! hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  apply hx
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

/-- On `EuclideanSpace ℝ (Fin 2)`, the point `x₀ = (1, 1)`, step bound `δ = 1 ≤ √2 = ‖0 - x₀‖`,
and step `d = (0, -1)` satisfy `‖d‖ ≤ δ` and `d ≠ δ • optimalUnitDir x₀ 0`, yet
`anisotropicQuad2D (x₀ + d) < anisotropicQuad2D (x₀ + δ • optimalUnitDir x₀ 0)`: stepping toward
the unique global minimizer `0` does not minimize `anisotropicQuad2D` over the closed ball of
radius `δ` around `x₀`. -/
theorem exists_optimalDirection_counterexample_fin_two :
    ∃ (x₀ d : EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
      x₀ ≠ 0 ∧
      anisotropicQuad2D x₀ ≠ ⊤ ∧
      ‖d‖ ≤ δ ∧
      δ ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ ∧
      d ≠ δ • optimalUnitDir x₀ 0 ∧
      anisotropicQuad2D (x₀ + d) <
        anisotropicQuad2D (x₀ + δ • optimalUnitDir x₀ 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hx₀0 : x₀ 0 = 1 := rfl
  have hx₀1 : x₀ 1 = 1 := rfl
  have hd0 : d 0 = 0 := rfl
  have hd1 : d 1 = -1 := rfl
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h1 : x₀ 0 = 0 := by simp [h0]
    linarith
  have hd_norm : ‖d‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hx₀_norm : ‖x₀‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx₀0, hx₀1]
    norm_num
  have hx₀_sub_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ = Real.sqrt 2 := by
    rw [zero_sub, norm_neg, hx₀_norm]
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by simp
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hd_ne : d ≠ (1 : ℝ) • optimalUnitDir x₀ 0 := by
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [hd0, one_smul, optimalUnitDir_def, zero_sub, norm_neg, hx₀_norm, PiLp.smul_apply,
      PiLp.neg_apply, hx₀0, smul_eq_mul, mul_neg, mul_one] at hcoord
    linarith [inv_pos.2 hsqrt2_pos]
  refine ⟨x₀, d, 1, hx₀_ne, anisotropicQuad2D_ne_top x₀, hd_norm,
    hx₀_sub_norm ▸ h1_le_sqrt2, hd_ne, ?_⟩
  rw [anisotropicQuad2D_def, anisotropicQuad2D_def, EReal.coe_lt_coe_iff]
  have h_lhs : (x₀ + d) 0 ^ 2 + 16 * (x₀ + d) 1 ^ 2 = 1 := by
    simp only [PiLp.add_apply, hx₀0, hx₀1, hd0, hd1]
    norm_num
  have h_rhs :
      (x₀ + (1 : ℝ) • optimalUnitDir x₀ 0) 0 ^ 2 +
          16 * (x₀ + (1 : ℝ) • optimalUnitDir x₀ 0) 1 ^ 2 =
        17 * (1 - (Real.sqrt 2)⁻¹) ^ 2 := by
    simp only [one_smul, optimalUnitDir_def, zero_sub, norm_neg, hx₀_norm, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, hx₀0, hx₀1, smul_eq_mul]
    ring
  rw [h_lhs, h_rhs]
  have h43_lt : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_lt : (Real.sqrt 2)⁻¹ < 3 / 4 := by
    rw [inv_lt_comm₀ hsqrt2_pos (by norm_num)]
    simpa using h43_lt
  have hquarter : (1 / 4 : ℝ) < 1 - (Real.sqrt 2)⁻¹ := by linarith
  nlinarith

end Counterexample2D

/-! ### Unconditional optimality in dimension at most `1` -/

section DimensionLeOne

/-- In a real normed vector space of dimension at most `1`, if `f : E → EReal` never takes `⊥`,
has convex real epigraph, and has unique global minimizer `xStar`, then for every `x₀ ≠ xStar`
with `f x₀ ≠ ⊤`, every `δ ≤ ‖xStar - x₀‖`, and every `d ≠ δ • optimalUnitDir x₀ xStar` with
`‖d‖ ≤ δ`, `f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d)`. -/
theorem lt_along_optimalUnitDir_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {xStar : E}
    (hmin : ∀ x ≠ xStar, f xStar < f x) {x₀ d : E} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hd_ne : d ≠ δ • optimalUnitDir x₀ xStar) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := by
  set v : E := xStar - x₀
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hne.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  have hδ0 : 0 ≤ δ := (norm_nonneg d).trans hd
  have hspan : Submodule.span ℝ ({v} : Set E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
      finrank_span_singleton hv_ne
    have hle : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    omega
  have hd_mem : d ∈ Submodule.span ℝ ({v} : Set E) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hd_mem
  set β : ℝ := δ / ‖v‖
  have hβ0 : 0 ≤ β := div_nonneg hδ0 hv_pos.le
  have hβ1 : β ≤ 1 := (div_le_one hv_pos).2 hδ
  have hc_abs : |c| ≤ β := by
    rw [le_div_iff₀ hv_pos]
    simpa only [norm_smul, Real.norm_eq_abs] using hd
  have hc_le : c ≤ β := (le_abs_self c).trans hc_abs
  have hopt_eq : δ • optimalUnitDir x₀ xStar = β • v := by
    simp only [optimalUnitDir_def, smul_smul, β, v, div_eq_mul_inv]
  have hc_ne : c ≠ β := by
    intro h_eq
    exact hd_ne (by rw [h_eq, hopt_eq])
  rw [hopt_eq]
  exact apply_ray_lt_of_lt hbot hf hmin hne hx₀ hβ0 (lt_of_le_of_ne hc_le hc_ne) hβ1

/-- In a real normed vector space of dimension at most `1`, if `f : E → EReal` never takes `⊥`,
has convex real epigraph, and has unique global minimizer `xStar`, then for every `x₀ ≠ xStar`
with `f x₀ ≠ ⊤`, every `δ ≤ ‖xStar - x₀‖`, and every `d` with `‖d‖ ≤ δ`,
`f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d)`. -/
theorem le_along_optimalUnitDir_of_finrank_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 1) {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {xStar : E}
    (hmin : ∀ x ≠ xStar, f xStar < f x) {x₀ d : E} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d) := by
  by_cases hd_eq : d = δ • optimalUnitDir x₀ xStar
  · rw [hd_eq]
  · exact (lt_along_optimalUnitDir_of_finrank_le_one hdim hbot hf hmin hne hx₀ hd hδ hd_eq).le

/-- On `EuclideanSpace ℝ (Fin 1)`, for every proper convex `f` with unique minimizer `xStar`,
`x₀ ≠ xStar` (`f x₀ ≠ ⊤`), and `‖d‖ ≤ δ ≤ ‖xStar - x₀‖`,
`f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d)` unconditionally. -/
theorem le_along_optimalUnitDir_fin_one
    {f : EuclideanSpace ℝ (Fin 1) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ (Fin 1)} (hmin : ∀ x ≠ xStar, f xStar < f x)
    {x₀ d : EuclideanSpace ℝ (Fin 1)} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d) :=
  le_along_optimalUnitDir_of_finrank_le_one (by simp) hbot hf hmin hne hx₀ hd hδ

/-- On `EuclideanSpace ℝ (Fin 1)`, for every proper convex `f` with unique minimizer `xStar`,
`x₀ ≠ xStar` (`f x₀ ≠ ⊤`), and `‖d‖ ≤ δ ≤ ‖xStar - x₀‖` with `d ≠ δ • optimalUnitDir x₀ xStar`,
`f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d)` unconditionally. -/
theorem lt_along_optimalUnitDir_fin_one
    {f : EuclideanSpace ℝ (Fin 1) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ (Fin 1)} (hmin : ∀ x ≠ xStar, f xStar < f x)
    {x₀ d : EuclideanSpace ℝ (Fin 1)} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hd_ne : d ≠ δ • optimalUnitDir x₀ xStar) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  lt_along_optimalUnitDir_of_finrank_le_one (by simp) hbot hf hmin hne hx₀ hd hδ hd_ne

end DimensionLeOne

/-! ### Optimality in arbitrary dimension under radial symmetry about `xStar` -/

section RadialSymmetry

/-- A function `f : E → EReal` is radially symmetric about `xStar` when `f (xStar + u)` depends
only on the norm `‖u‖`. -/
def IsRadiallySymmetricAt {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (xStar : E) :
    Prop :=
  ∀ u v : E, ‖u‖ = ‖v‖ → f (xStar + u) = f (xStar + v)

theorem isRadiallySymmetricAt_def {E : Type*} [NormedAddCommGroup E] (f : E → EReal)
    (xStar : E) :
    IsRadiallySymmetricAt f xStar =
      ∀ u v : E, ‖u‖ = ‖v‖ → f (xStar + u) = f (xStar + v) := by
  rw [IsRadiallySymmetricAt]

@[simp, grind =]
theorem isRadiallySymmetricAt_iff {E : Type*} [NormedAddCommGroup E] {f : E → EReal}
    {xStar : E} :
    IsRadiallySymmetricAt f xStar ↔
      ∀ u v : E, ‖u‖ = ‖v‖ → f (xStar + u) = f (xStar + v) := by
  rw [IsRadiallySymmetricAt]

/-- In any real inner product space, if `f : E → EReal` never takes `⊥`, has convex real epigraph,
has unique global minimizer `xStar`, and is radially symmetric about `xStar`, then for every
`x₀ ≠ xStar` with `f x₀ ≠ ⊤`, every `δ ≤ ‖xStar - x₀‖`, and every
`d ≠ δ • optimalUnitDir x₀ xStar` with `‖d‖ ≤ δ`,
`f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d)`. -/
theorem lt_along_optimalUnitDir_of_isRadiallySymmetricAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {xStar : E} (hmin : ∀ x ≠ xStar, f xStar < f x) (hrad : IsRadiallySymmetricAt f xStar)
    {x₀ d : E} {δ : ℝ} (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤)
    (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hd_ne : d ≠ δ • optimalUnitDir x₀ xStar) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) := by
  set u : E := x₀ - xStar
  set y : E := u + d
  have hu_norm : ‖u‖ = ‖xStar - x₀‖ := norm_sub_rev x₀ xStar
  have hu_pos : 0 < ‖u‖ := hu_norm ▸ norm_sub_pos_iff.2 hne.symm
  have hδ0 : 0 ≤ δ := (norm_nonneg d).trans hd
  have hδu : δ ≤ ‖u‖ := hu_norm.symm ▸ hδ
  have hopt_eq : δ • optimalUnitDir x₀ xStar = -((δ / ‖u‖) • u) := by
    have hsub : xStar - x₀ = -u := (neg_sub x₀ xStar).symm
    rw [optimalUnitDir_def, hu_norm.symm, hsub, smul_neg, smul_neg, smul_smul, div_eq_mul_inv]
  have hy_lb : ‖u‖ - δ ≤ ‖y‖ := by
    have htri : ‖u‖ ≤ ‖u + d‖ + ‖-d‖ := by
      simpa only [add_neg_cancel_right] using norm_add_le (u + d) (-d)
    rw [norm_neg] at htri
    linarith
  have hy_gt : ‖u‖ - δ < ‖y‖ := by
    refine lt_of_le_of_ne hy_lb ?_
    intro h_eq
    have hsq_y : ‖u‖ ^ 2 + 2 * inner ℝ u d + ‖d‖ ^ 2 = (‖u‖ - δ) ^ 2 := by
      rw [← norm_add_sq_real u d, ← h_eq]
    have hsq_w :
        ‖(δ / ‖u‖) • u + d‖ ^ 2 =
          (δ / ‖u‖) ^ 2 * ‖u‖ ^ 2 + 2 * (δ / ‖u‖) * inner ℝ u d + ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ0 hu_pos.le),
        mul_pow, real_inner_smul_left]
      ring
    have hmul_u : (δ / ‖u‖) * ‖u‖ = δ := div_mul_cancel₀ δ hu_pos.ne'
    have hident :
        ‖u‖ * ‖(δ / ‖u‖) • u + d‖ ^ 2 = -(‖u‖ - δ) * (δ ^ 2 - ‖d‖ ^ 2) := by
      have hterm1 : ‖u‖ * ((δ / ‖u‖) ^ 2 * ‖u‖ ^ 2) = ‖u‖ * δ ^ 2 := by
        have hsq : (δ / ‖u‖) ^ 2 * ‖u‖ ^ 2 = ((δ / ‖u‖) * ‖u‖) ^ 2 := by ring
        rw [hsq, hmul_u]
      have hterm2 : ‖u‖ * (2 * (δ / ‖u‖) * inner ℝ u d) = δ * (2 * inner ℝ u d) := by
        calc
          ‖u‖ * (2 * (δ / ‖u‖) * inner ℝ u d)
              = ((δ / ‖u‖) * ‖u‖) * (2 * inner ℝ u d) := by ring
          _ = δ * (2 * inner ℝ u d) := by rw [hmul_u]
      calc
        ‖u‖ * ‖(δ / ‖u‖) • u + d‖ ^ 2
            = ‖u‖ * ((δ / ‖u‖) ^ 2 * ‖u‖ ^ 2) +
                ‖u‖ * (2 * (δ / ‖u‖) * inner ℝ u d) + ‖u‖ * ‖d‖ ^ 2 := by
              rw [hsq_w]
              ring
        _ = ‖u‖ * δ ^ 2 + δ * (2 * inner ℝ u d) + ‖u‖ * ‖d‖ ^ 2 := by
              rw [hterm1, hterm2]
        _ = -(‖u‖ - δ) * (δ ^ 2 - ‖d‖ ^ 2) := by
              nlinarith [hsq_y]
    have hnonpos : -(‖u‖ - δ) * (δ ^ 2 - ‖d‖ ^ 2) ≤ 0 := by
      have hd_sq : ‖d‖ ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [norm_nonneg d]) hd
      nlinarith
    have hw_sq_zero : ‖(δ / ‖u‖) • u + d‖ ^ 2 = 0 := by
      have hw_nonneg : 0 ≤ ‖(δ / ‖u‖) • u + d‖ ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hu_pos.le hw_nonneg]
    have hw_zero : (δ / ‖u‖) • u + d = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 hw_sq_zero)
    exact hd_ne (by rw [hopt_eq, eq_neg_iff_add_eq_zero, add_comm, hw_zero])
  have hy_ray : f (x₀ + d) = f (x₀ + (1 - ‖y‖ / ‖u‖) • (xStar - x₀)) := by
    have hx₀d : x₀ + d = xStar + y := by
      simp only [y, u]
      abel
    have hnorm_eq : ‖y‖ = ‖(‖y‖ / ‖u‖) • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg y) hu_pos.le),
        div_mul_cancel₀ _ hu_pos.ne']
    have hvec : xStar + (‖y‖ / ‖u‖) • u = x₀ + (1 - ‖y‖ / ‖u‖) • (xStar - x₀) := by
      simp only [u, sub_smul, one_smul, smul_sub]
      abel
    rw [hx₀d, hrad y ((‖y‖ / ‖u‖) • u) hnorm_eq, hvec]
  have hopt_ray :
      x₀ + δ • optimalUnitDir x₀ xStar = x₀ + (δ / ‖u‖) • (xStar - x₀) := by
    rw [optimalUnitDir_def, hu_norm.symm, smul_smul, div_eq_mul_inv]
  have hαβ : 1 - ‖y‖ / ‖u‖ < δ / ‖u‖ := by
    have hdiv : (‖u‖ - δ) / ‖u‖ < ‖y‖ / ‖u‖ := div_lt_div_of_pos_right hy_gt hu_pos
    have hsplit : (‖u‖ - δ) / ‖u‖ = 1 - δ / ‖u‖ := by
      rw [sub_div, div_self hu_pos.ne']
    linarith
  rw [hy_ray, hopt_ray]
  exact apply_ray_lt_of_lt hbot hf hmin hne hx₀ (div_nonneg hδ0 hu_pos.le) hαβ
    ((div_le_one hu_pos).2 hδu)

/-- In any real inner product space, if `f : E → EReal` never takes `⊥`, has convex real epigraph,
has unique global minimizer `xStar`, and is radially symmetric about `xStar`, then for every
`x₀ ≠ xStar` with `f x₀ ≠ ⊤`, every `δ ≤ ‖xStar - x₀‖`, and every `d` with `‖d‖ ≤ δ`,
`f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d)`. -/
theorem le_along_optimalUnitDir_of_isRadiallySymmetricAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {xStar : E} (hmin : ∀ x ≠ xStar, f xStar < f x) (hrad : IsRadiallySymmetricAt f xStar)
    {x₀ d : E} {δ : ℝ} (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤)
    (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d) := by
  by_cases hd_eq : d = δ • optimalUnitDir x₀ xStar
  · rw [hd_eq]
  · exact
      (lt_along_optimalUnitDir_of_isRadiallySymmetricAt hbot hf hmin hrad hne hx₀ hd hδ hd_eq).le

/-- Euclidean specialization of `le_along_optimalUnitDir_of_isRadiallySymmetricAt`: on
`EuclideanSpace ℝ (Fin n)`, for a proper convex `f` with unique minimizer `xStar` that is radially
symmetric about `xStar`, stepping by `δ • optimalUnitDir x₀ xStar` minimizes `d ↦ f (x₀ + d)` over
the closed ball `‖d‖ ≤ δ ≤ ‖xStar - x₀‖`. -/
theorem le_along_optimalUnitDir_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : ∀ x ≠ xStar, f xStar < f x)
    (hrad : IsRadiallySymmetricAt f xStar)
    {x₀ d : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) ≤ f (x₀ + d) :=
  le_along_optimalUnitDir_of_isRadiallySymmetricAt hbot hf hmin hrad hne hx₀ hd hδ

/-- Euclidean specialization of `lt_along_optimalUnitDir_of_isRadiallySymmetricAt`: on
`EuclideanSpace ℝ (Fin n)`, for a proper convex `f` with unique minimizer `xStar` that is radially
symmetric about `xStar`, `δ • optimalUnitDir x₀ xStar` is the strict unique minimizer of
`d ↦ f (x₀ + d)` over `‖d‖ ≤ δ ≤ ‖xStar - x₀‖`. -/
theorem lt_along_optimalUnitDir_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : ∀ x ≠ xStar, f xStar < f x)
    (hrad : IsRadiallySymmetricAt f xStar)
    {x₀ d : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hne : x₀ ≠ xStar) (hx₀ : f x₀ ≠ ⊤) (hd : ‖d‖ ≤ δ) (hδ : δ ≤ ‖xStar - x₀‖)
    (hd_ne : d ≠ δ • optimalUnitDir x₀ xStar) :
    f (x₀ + δ • optimalUnitDir x₀ xStar) < f (x₀ + d) :=
  lt_along_optimalUnitDir_of_isRadiallySymmetricAt hbot hf hmin hrad hne hx₀ hd hδ hd_ne

end RadialSymmetry

end Papers.arxiv_2408_14308
