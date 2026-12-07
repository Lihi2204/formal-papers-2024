module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05185.MultiParametricLinear
public import Papers.arxiv_2408_05185.Models

import Mathlib.Tactic.FinCases

/-!
# Multi-Parametric Linear Programming Theory and Matrix Assembly for Screening

This module formalizes the general multi-parametric linear programming ($\mathrm{MPLP}$)
partition, critical-region convexity, piecewise-affine optimal value theory, and matrix assembly
infrastructure from Section 4.1 of `arXiv:2408.05185v1` ("Efficient Unit Commitment Constraint
Screening under Uncertainty" by Xuan He, Honglin Wen, Yufan Zhang, Yize Chen, and Danny H. K.
Tsang):

1. **MPLP optimal partition, critical regions, and value functions**:
   - `mplp_optimalPartition`, `mplp_criticalRegion_partition_and_convex`,
     `mplp_convex_and_piecewiseAffine`, `convexOn_and_piecewiseAffine_add_affine`,
     `concaveOn_and_piecewiseAffine_neg_add_affine`, `PiecewiseAffineBounds`, and
     `piecewiseAffine_of_mplp`.
2. **Matrix assembly and block-vector packing helpers for screening MPLPs**:
   - `kdelta`, `mkMat`, `pairFinEquiv`, `sumFinEquiv`, `col2Equiv`, `col3Equiv`, `col3Pack`,
     `col3Unpack`, `ptdfOffsetAffine`, `ptdf_box_iff`, `ptdf_ro_box_iff`, and
     `piecewiseAffine_ptdf_screening`.

## Source correspondence

- `arxiv_ver.tex`: Section 4.1 (Eq. `(13)`,
  Definition 1 Eqs. `(14)`–`(15)`, Lemma 3, Theorem 1, and Eq. `(17)`), together
  with Figure 4 (`MPP_region.jpg`).

## Formalization Notes

None in the general MPLP theory; see `ScreeningMplp.lean` and `MultiAreaModel.lean` for Section 4
screening-model notes.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2408_05185

/-! ### Section 4.1: MPLP Optimal Partition, Critical Regions, and Value Functions -/

section MplpTheory

/-- Optimal active/inactive constraint partition `(mplpActiveSet, mplpInactiveSet)` for a
right-hand-side MPLP. -/
theorem mplp_optimalPartition {m n p : ℕ} {K : Type*} [CommSemiring K] [PartialOrder K]
    (a : Fin n → K) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (F : Matrix (Fin m) (Fin p) K) (θ : Fin p → K) :
    Disjoint (Optimization.mplpActiveSet a A b F θ) (Optimization.mplpInactiveSet a A b F θ) ∧
    Optimization.mplpActiveSet a A b F θ ∪ Optimization.mplpInactiveSet a A b F θ = Finset.univ :=
  ⟨Optimization.mplpActiveSet_disjoint_inactiveSet a A b F θ,
    Optimization.mplpActiveSet_union_inactiveSet a A b F θ⟩

/-- Partition and convexity of MPLP critical regions under primal attainment and strict
complementarity. -/
theorem mplp_criticalRegion_partition_and_convex {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ))
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (Optimization.mplpOptSet a A b F θ).Nonempty)
    (hsc : ∀ s₀ : Finset (Fin m), ∀ θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀,
      ∃ μ ∈ Optimization.mplpDualFeasible a A,
        -(b + F *ᵥ θ) ⬝ᵥ μ = Optimization.mplpOptVal a A b F θ ∧ ∀ j ∈ s₀, 0 < μ j) :
    Pairwise (Function.onFun Disjoint (Optimization.mplpCriticalRegion a A b F Θ)) ∧
    (⋃ s₀ : Finset (Fin m), Optimization.mplpCriticalRegion a A b F Θ s₀) = Θ ∧
    (∀ θ ∈ Θ, ∃! s₀ : Finset (Fin m), θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀) ∧
    (∀ s₀ : Finset (Fin m), Convex ℝ (Optimization.mplpCriticalRegion a A b F Θ s₀)) := by
  refine ⟨Optimization.pairwise_disjoint_mplpCriticalRegion a A b F Θ,
    Optimization.iUnion_mplpCriticalRegion_eq a A b F Θ, fun θ hθ ↦ ?_, fun s₀ ↦ ?_⟩
  · exact ⟨Optimization.mplpActiveSet a A b F θ,
      Optimization.mem_mplpCriticalRegion_iff.mpr ⟨hθ, rfl⟩,
      fun s₁ hs₁ ↦ (Optimization.mem_mplpCriticalRegion_iff.mp hs₁).2.symm⟩
  · exact Optimization.convex_mplpCriticalRegion_of_strictComp_real a A b F Θ s₀ hΘ hopt (hsc s₀)

/-- Convexity, critical-region affinity, finite affine-supremum representation, and continuity of
`Optimization.mplpOptVal a A b F` over a convex set `Θ`. -/
theorem mplp_convex_and_piecewiseAffine {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (Optimization.mplpOptSet a A b F θ).Nonempty) :
    ConvexOn ℝ Θ (Optimization.mplpOptVal a A b F) ∧
    (∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ Optimization.mplpOptVal a A b F θ) ∧
      ∀ θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀,
        Optimization.mplpOptVal a A b F θ = φ θ) ∧
    (Θ.Nonempty → ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, Optimization.mplpOptVal a A b F θ = ℱ.sup' hℱ (fun φ ↦ φ θ)) ∧
    ContinuousOn (Optimization.mplpOptVal a A b F) Θ :=
  ⟨Optimization.convexOn_mplpOptVal a A b F hΘ hopt,
    fun s₀ ↦ Optimization.exists_affineMap_eqOn_mplpCriticalRegion a A b F Θ hopt s₀,
    fun hΘne ↦ Optimization.exists_finset_affineMap_sup'_eq_mplpOptVal a A b F hΘne hopt,
    Optimization.continuousOn_mplpOptVal a A b F hopt⟩

private def addAffine {p : ℕ} (φ ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) : (Fin p → ℝ) →ᵃ[ℝ] ℝ where
  toFun θ := φ θ + ψ θ
  linear := φ.linear + ψ.linear
  map_vadd' p' v := by
    rw [φ.map_vadd p' v, ψ.map_vadd p' v]
    simp only [vadd_eq_add, LinearMap.add_apply]
    ring

private def negAffine {p : ℕ} (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) : (Fin p → ℝ) →ᵃ[ℝ] ℝ where
  toFun θ := -φ θ
  linear := -φ.linear
  map_vadd' p' v := by
    rw [φ.map_vadd p' v]
    simp only [vadd_eq_add, LinearMap.neg_apply]
    ring

private lemma convexOn_affineMap {p : ℕ} {Θ : Set (Fin p → ℝ)} (hΘ : Convex ℝ Θ)
    (ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) : ConvexOn ℝ Θ ψ := by
  refine ⟨hΘ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hsmul : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, ← hab, add_sub_cancel_right]
  rw [hsmul, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, ← hab, add_sub_cancel_right]
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

private lemma continuous_affineMap {p : ℕ} (ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) : Continuous ψ := by
  have hfun : (ψ : (Fin p → ℝ) → ℝ) =
      fun θ ↦ (∑ i : Fin p, θ i * ψ.linear (Pi.single i 1)) + ψ 0 := by
    ext θ
    have hθ : θ = ∑ i : Fin p, θ i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : ψ.linear θ = ∑ i : Fin p, θ i * ψ.linear (Pi.single i 1) := by
      conv_lhs => rw [hθ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [show ψ θ = ψ.linear θ + ψ 0 by simpa [vadd_eq_add] using ψ.map_vadd 0 θ, hlin]
  rw [hfun]
  have hsum : Continuous fun θ : Fin p → ℝ ↦
      ∑ i ∈ (Finset.univ : Finset (Fin p)), θ i * ψ.linear (Pi.single i 1) := by
    induction (Finset.univ : Finset (Fin p)) using Finset.induction with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_apply i).mul continuous_const).add ih
  exact hsum.add continuous_const

/-- Adding any affine map `ψ` to `Optimization.mplpOptVal a A b F` preserves convexity,
critical-region affinity, finite max-affine representation, and continuity on `Θ`. -/
theorem convexOn_and_piecewiseAffine_add_affine {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (Optimization.mplpOptSet a A b F θ).Nonempty)
    (ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) :
    ConvexOn ℝ Θ (fun θ ↦ Optimization.mplpOptVal a A b F θ + ψ θ) ∧
    (∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ Optimization.mplpOptVal a A b F θ + ψ θ) ∧
      ∀ θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀,
        Optimization.mplpOptVal a A b F θ + ψ θ = φ θ) ∧
    (Θ.Nonempty → ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, Optimization.mplpOptVal a A b F θ + ψ θ = ℱ.sup' hℱ (fun φ ↦ φ θ)) ∧
    ContinuousOn (fun θ ↦ Optimization.mplpOptVal a A b F θ + ψ θ) Θ := by
  classical
  obtain ⟨hConv, hAff, hSup, hCont⟩ := mplp_convex_and_piecewiseAffine a A b F hΘ hopt
  refine ⟨hConv.add (convexOn_affineMap hΘ ψ), fun s₀ ↦ ?_, fun hΘne ↦ ?_,
    hCont.add (continuous_affineMap ψ).continuousOn⟩
  · obtain ⟨φ, hle, heq⟩ := hAff s₀
    exact ⟨addAffine φ ψ, fun θ hθ ↦ add_le_add (hle θ hθ) le_rfl,
      fun θ hθ ↦ by simp [addAffine, heq θ hθ]⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hSup hΘne
    refine ⟨ℱ.image (fun φ ↦ addAffine φ ψ), hℱ.image _, fun θ hθ ↦ ?_⟩
    rw [hEq θ hθ]
    refine le_antisymm ?_ ?_
    · obtain ⟨φ, hφ, hmax⟩ := Finset.exists_mem_eq_sup' hℱ (fun φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ θ)
      rw [hmax]
      exact Finset.le_sup' (fun φ' : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ' θ)
        (Finset.mem_image_of_mem (fun φ ↦ addAffine φ ψ) hφ)
    · refine Finset.sup'_le (hℱ.image _) _ fun φ' hφ' ↦ ?_
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hφ'
      exact add_le_add (Finset.le_sup' (fun φ₀ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ₀ θ) hφ) le_rfl

/-- Negating `Optimization.mplpOptVal a A b F + ψ` yields concavity, critical-region affinity,
finite min-affine representation, and continuity on `Θ`. -/
theorem concaveOn_and_piecewiseAffine_neg_add_affine {m n p : ℕ}
    (a : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (hΘ : Convex ℝ Θ) (hopt : ∀ θ ∈ Θ, (Optimization.mplpOptSet a A b F θ).Nonempty)
    (ψ : (Fin p → ℝ) →ᵃ[ℝ] ℝ) :
    ConcaveOn ℝ Θ (fun θ ↦ -(Optimization.mplpOptVal a A b F θ + ψ θ)) ∧
    (∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, -(Optimization.mplpOptVal a A b F θ + ψ θ) ≤ φ θ) ∧
      ∀ θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀,
        -(Optimization.mplpOptVal a A b F θ + ψ θ) = φ θ) ∧
    (Θ.Nonempty → ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, -(Optimization.mplpOptVal a A b F θ + ψ θ) = ℱ.inf' hℱ (fun φ ↦ φ θ)) ∧
    ContinuousOn (fun θ ↦ -(Optimization.mplpOptVal a A b F θ + ψ θ)) Θ := by
  classical
  obtain ⟨hConv, hAff, hSup, hCont⟩ := convexOn_and_piecewiseAffine_add_affine a A b F hΘ hopt ψ
  refine ⟨hConv.neg, fun s₀ ↦ ?_, fun hΘne ↦ ?_, hCont.neg⟩
  · obtain ⟨φ, hle, heq⟩ := hAff s₀
    exact ⟨negAffine φ, fun θ hθ ↦ neg_le_neg (hle θ hθ),
      fun θ hθ ↦ by simp [negAffine, heq θ hθ]⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hSup hΘne
    refine ⟨ℱ.image negAffine, hℱ.image _, fun θ hθ ↦ ?_⟩
    rw [hEq θ hθ]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (hℱ.image _) _ fun φ' hφ' ↦ ?_
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hφ'
      exact neg_le_neg (Finset.le_sup' (fun φ₀ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ₀ θ) hφ)
    · obtain ⟨φ, hφ, hmax⟩ := Finset.exists_mem_eq_sup' hℱ (fun φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ θ)
      rw [hmax]
      exact Finset.inf'_le (fun φ' : (Fin p → ℝ) →ᵃ[ℝ] ℝ ↦ φ' θ)
        (Finset.mem_image_of_mem negAffine hφ)

/-- Convexity/concavity, critical-region affinity, finite max/min-affine representation, and
continuity for paired lower and upper parametric optimal value functions `(fMin, fMax)`. -/
@[expose, reducible] def PiecewiseAffineBounds {m n p : ℕ}
    (aMin aMax : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) (Θ : Set (Fin p → ℝ)) (fMin fMax : (Fin p → ℝ) → ℝ) : Prop :=
  (ConvexOn ℝ Θ fMin ∧
    (∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, φ θ ≤ fMin θ) ∧
      ∀ θ ∈ Optimization.mplpCriticalRegion aMin A b F Θ s₀, fMin θ = φ θ) ∧
    (Θ.Nonempty → ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, fMin θ = ℱ.sup' hℱ (fun φ ↦ φ θ)) ∧ ContinuousOn fMin Θ) ∧
  (ConcaveOn ℝ Θ fMax ∧
    (∀ s₀ : Finset (Fin m), ∃ φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ,
      (∀ θ ∈ Θ, fMax θ ≤ φ θ) ∧
      ∀ θ ∈ Optimization.mplpCriticalRegion aMax A b F Θ s₀, fMax θ = φ θ) ∧
    (Θ.Nonempty → ∃ (ℱ : Finset ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (hℱ : ℱ.Nonempty),
      ∀ θ ∈ Θ, fMax θ = ℱ.inf' hℱ (fun φ ↦ φ θ)) ∧ ContinuousOn fMax Θ)

/-- Derives `PiecewiseAffineBounds` for paired minimum/maximum screening functions agreeing with
shifted MPLP optimal values `(mplpOptVal aMin ... + ψMin, -(mplpOptVal aMax ... + ψMax))`. -/
theorem piecewiseAffine_of_mplp {m n p : ℕ}
    (aMin aMax : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin p) ℝ) {Θ : Set (Fin p → ℝ)}
    (fMin fMax : (Fin p → ℝ) → ℝ) (ψMin ψMax : (Fin p → ℝ) →ᵃ[ℝ] ℝ)
    (hΘ : Convex ℝ Θ)
    (hoptMin : ∀ θ ∈ Θ, (Optimization.mplpOptSet aMin A b F θ).Nonempty)
    (hoptMax : ∀ θ ∈ Θ, (Optimization.mplpOptSet aMax A b F θ).Nonempty)
    (hEqMin : ∀ θ ∈ Θ, fMin θ = Optimization.mplpOptVal aMin A b F θ + ψMin θ)
    (hEqMax : ∀ θ ∈ Θ, fMax θ = -(Optimization.mplpOptVal aMax A b F θ + ψMax θ)) :
    PiecewiseAffineBounds aMin aMax A b F Θ fMin fMax := by
  obtain ⟨hConv, hAffMin, hSup, hContMin⟩ :=
    convexOn_and_piecewiseAffine_add_affine aMin A b F hΘ hoptMin ψMin
  obtain ⟨hConc, hAffMax, hInf, hContMax⟩ :=
    concaveOn_and_piecewiseAffine_neg_add_affine aMax A b F hΘ hoptMax ψMax
  refine ⟨⟨hConv.congr fun θ hθ ↦ (hEqMin θ hθ).symm, fun s₀ ↦ ?_, fun hΘne ↦ ?_,
      hContMin.congr hEqMin⟩,
    ⟨hConc.congr fun θ hθ ↦ (hEqMax θ hθ).symm, fun s₀ ↦ ?_, fun hΘne ↦ ?_,
      hContMax.congr hEqMax⟩⟩
  · obtain ⟨φ, hle, heq⟩ := hAffMin s₀
    exact ⟨φ, fun θ hθ ↦ (hle θ hθ).trans_eq (hEqMin θ hθ).symm,
      fun θ hθ ↦ (hEqMin θ (Optimization.mem_mplpCriticalRegion_iff.mp hθ).1).trans (heq θ hθ)⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hSup hΘne
    exact ⟨ℱ, hℱ, fun θ hθ ↦ (hEqMin θ hθ).trans (hEq θ hθ)⟩
  · obtain ⟨φ, hle, heq⟩ := hAffMax s₀
    exact ⟨φ, fun θ hθ ↦ (hEqMax θ hθ).trans_le (hle θ hθ),
      fun θ hθ ↦ (hEqMax θ (Optimization.mem_mplpCriticalRegion_iff.mp hθ).1).trans (heq θ hθ)⟩
  · obtain ⟨ℱ, hℱ, hEq⟩ := hInf hΘne
    exact ⟨ℱ, hℱ, fun θ hθ ↦ (hEqMax θ hθ).trans (hEq θ hθ)⟩

end MplpTheory

/-! ### Matrix Assembly Helpers for Screening MPLPs -/

section MatrixHelpers

/-- Kronecker-delta indicator vector `fun i' ↦ if i' = i then v else 0`. -/
def kdelta {n : ℕ} (i : Fin n) (v : ℝ) : Fin n → ℝ := fun i' ↦ if i' = i then v else 0

@[simp]
lemma sum_kdelta_mul {n : ℕ} (i : Fin n) (v : ℝ) (f : Fin n → ℝ) :
    (∑ i', kdelta i v i' * f i') = v * f i := by
  simp [kdelta]

/-- Reindexes a row-and-column function `R → C → ℝ` into `Matrix (Fin m) (Fin n) ℝ`. -/
def mkMat {m n : ℕ} {R C : Type*} (eR : R ≃ Fin m) (eC : C ≃ Fin n)
    (f : R → C → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ f (eR.symm r) (eC.symm c)

/-- Evaluates a `mkMat` matrix-vector product at row `eR r`. -/
theorem mkMat_mulVec {m n : ℕ} {R C : Type*} [Fintype C]
    (eR : R ≃ Fin m) (eC : C ≃ Fin n) (f : R → C → ℝ) (y : Fin n → ℝ) (r : R) :
    (mkMat eR eC f *ᵥ y) (eR r) = ∑ c : C, f r c * y (eC c) := by
  simp only [mkMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [← eC.symm.sum_comp fun c ↦ f r c * y (eC c)]
  simp only [Equiv.apply_symm_apply]

/-- Row-wise characterization of MPLP feasibility for `mkMat`-assembled matrices. -/
theorem mem_mplpFeasible_mkMat_iff {m n p : ℕ} {R C P : Type*}
    [Fintype C] [Fintype P] (eR : R ≃ Fin m) (eC : C ≃ Fin n) (eP : P ≃ Fin p)
    (fA : R → C → ℝ) (b : R → ℝ) (fF : R → P → ℝ) (θ : Fin p → ℝ) (y : Fin n → ℝ) :
    y ∈ Optimization.mplpFeasible (mkMat eR eC fA) (b ∘ eR.symm) (mkMat eR eP fF) θ ↔
      ∀ r : R, (∑ c : C, fA r c * y (eC c)) ≤ b r + ∑ q : P, fF r q * θ (eP q) := by
  rw [Optimization.mem_mplpFeasible_iff]
  refine ⟨fun h r ↦ ?_, fun h r' ↦ ?_⟩
  · have hr : (mkMat eR eC fA *ᵥ y) (eR r) ≤ (b ∘ eR.symm + mkMat eR eP fF *ᵥ θ) (eR r) :=
      h (eR r)
    rwa [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply,
      mkMat_mulVec eR eC fA y r, mkMat_mulVec eR eP fF θ r] at hr
  · obtain ⟨r, rfl⟩ := eR.surjective r'
    rw [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply,
      mkMat_mulVec eR eC fA y r, mkMat_mulVec eR eP fF θ r]
    exact h r

/-- Expresses `sInf (obj '' S)` in terms of `Optimization.mplpOptVal cost A b F θ + offset` via
pack/unpack equivalence. -/
theorem sInf_eq_mplpOptVal_add {m n p : ℕ} {C : Type*}
    (pack : C → Fin n → ℝ) (unpack : (Fin n → ℝ) → C) (h_up : ∀ c, unpack (pack c) = c)
    {cost : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {S : Set C} {obj : C → ℝ} {offset : ℝ}
    (hFeas : ∀ y, y ∈ Optimization.mplpFeasible A b F θ ↔ unpack y ∈ S)
    (hObj : ∀ y, cost ⬝ᵥ y + offset = obj (unpack y))
    (hopt : (Optimization.mplpOptSet cost A b F θ).Nonempty) :
    sInf (obj '' S) = Optimization.mplpOptVal cost A b F θ + offset := by
  obtain ⟨y₀, hy₀⟩ := hopt
  have hleast : IsLeast (obj '' S) (obj (unpack y₀)) := by
    refine ⟨⟨unpack y₀, (hFeas y₀).mp hy₀.mem_mplpFeasible, rfl⟩, ?_⟩
    rintro _ ⟨c, hcS, rfl⟩
    have hpc : pack c ∈ Optimization.mplpFeasible A b F θ := by rwa [hFeas, h_up]
    have hle : cost ⬝ᵥ y₀ + offset ≤ cost ⬝ᵥ pack c + offset :=
      add_le_add (hy₀.dotProduct_le hpc) le_rfl
    rwa [hObj y₀, hObj (pack c), h_up] at hle
  rw [hleast.csInf_eq, ← hObj y₀, hy₀.dotProduct_eq_mplpOptVal]

/-- Expresses `sSup (obj '' S)` in terms of `-(Optimization.mplpOptVal cost A b F θ + offset)` via
pack/unpack equivalence. -/
theorem sSup_eq_neg_mplpOptVal_add {m n p : ℕ} {C : Type*}
    (pack : C → Fin n → ℝ) (unpack : (Fin n → ℝ) → C) (h_up : ∀ c, unpack (pack c) = c)
    {cost : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {F : Matrix (Fin m) (Fin p) ℝ} {θ : Fin p → ℝ} {S : Set C} {obj : C → ℝ} {offset : ℝ}
    (hFeas : ∀ y, y ∈ Optimization.mplpFeasible A b F θ ↔ unpack y ∈ S)
    (hObj : ∀ y, cost ⬝ᵥ y + offset = -obj (unpack y))
    (hopt : (Optimization.mplpOptSet cost A b F θ).Nonempty) :
    sSup (obj '' S) = -(Optimization.mplpOptVal cost A b F θ + offset) := by
  obtain ⟨y₀, hy₀⟩ := hopt
  have hgreat : IsGreatest (obj '' S) (obj (unpack y₀)) := by
    refine ⟨⟨unpack y₀, (hFeas y₀).mp hy₀.mem_mplpFeasible, rfl⟩, ?_⟩
    rintro _ ⟨c, hcS, rfl⟩
    have hpc : pack c ∈ Optimization.mplpFeasible A b F θ := by rwa [hFeas, h_up]
    have hle : cost ⬝ᵥ y₀ + offset ≤ cost ⬝ᵥ pack c + offset :=
      add_le_add (hy₀.dotProduct_le hpc) le_rfl
    rw [hObj y₀, hObj (pack c), h_up] at hle
    linarith
  rw [hgreat.csSup_eq, ← hy₀.dotProduct_eq_mplpOptVal, hObj y₀, neg_neg]

/-- Rewrites PTDF matrix inequality rows into symmetric two-sided line-flow limits for `k ≠ j`. -/
theorem ptdf_box_iff {N M : ℕ} (G : PowerGrid N M) (j : Fin M)
    (x l : Fin N → ℝ) (hL : Fin M → ℝ) :
    ((∀ k, (∑ i, if k = j then (0 : ℝ) else -(G.ptdf i k * x i)) ≤
        (if k = j then 0 else hL k) + ∑ i, if k = j then 0 else -(G.ptdf i k * l i)) ∧
      ∀ k, (∑ i, if k = j then (0 : ℝ) else G.ptdf i k * x i) ≤
        (if k = j then 0 else hL k) + ∑ i, if k = j then 0 else G.ptdf i k * l i) ↔
      ∀ k ≠ j, -hL k ≤ G.lineFlow x l k ∧ G.lineFlow x l k ≤ hL k := by
  have hsub : ∀ k, ∑ i, G.ptdf i k * (x i - l i) =
      (∑ i, G.ptdf i k * x i) - ∑ i, G.ptdf i k * l i := by
    intro k
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine ⟨fun ⟨hlo, hhi⟩ k hkj ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have h1 := hlo k
    have h2 := hhi k
    simp only [hkj, ↓reduceIte, Finset.sum_neg_distrib] at h1 h2
    rw [PowerGrid.lineFlow_apply, hsub]
    exact ⟨by linarith, by linarith⟩
  · by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte, Finset.sum_neg_distrib]
      have hk := (h k hkj).1
      rw [PowerGrid.lineFlow_apply, hsub] at hk
      linarith
  · by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]
      have hk := (h k hkj).2
      rw [PowerGrid.lineFlow_apply, hsub] at hk
      linarith

/-- Rewrites robust PTDF matrix inequality rows into symmetric two-sided line-flow limits at
`l - ω` for `k ≠ j`. -/
theorem ptdf_ro_box_iff {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (x ω l : Fin N → ℝ) :
    ((∀ k, (∑ i, if k = j then (0 : ℝ) else -(G.ptdf i k * x i)) +
          (∑ i, if k = j then 0 else -(G.ptdf i k * ω i)) ≤
        (if k = j then 0 else G.flowLimit k) + ∑ i, if k = j then 0 else -(G.ptdf i k * l i)) ∧
      ∀ k, (∑ i, if k = j then (0 : ℝ) else G.ptdf i k * x i) +
          (∑ i, if k = j then 0 else G.ptdf i k * ω i) ≤
        (if k = j then 0 else G.flowLimit k) + ∑ i, if k = j then 0 else G.ptdf i k * l i) ↔
      ∀ k ≠ j, -G.flowLimit k ≤ G.lineFlow x (l - ω) k ∧
        G.lineFlow x (l - ω) k ≤ G.flowLimit k := by
  have hflow : ∀ k, G.lineFlow x (l - ω) k =
      (∑ i, G.ptdf i k * x i) + (∑ i, G.ptdf i k * ω i) - ∑ i, G.ptdf i k * l i := by
    intro k
    rw [PowerGrid.lineFlow_apply]
    simp_rw [Pi.sub_apply, show ∀ i, G.ptdf i k * (x i - (l i - ω i)) =
      G.ptdf i k * x i + G.ptdf i k * ω i - G.ptdf i k * l i from fun i ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine ⟨fun ⟨hlo, hhi⟩ k hkj ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have h1 := hlo k
    have h2 := hhi k
    simp only [hkj, ↓reduceIte, Finset.sum_neg_distrib] at h1 h2
    rw [hflow]
    exact ⟨by linarith, by linarith⟩
  · by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte, Finset.sum_neg_distrib]
      have hk := (h k hkj).1
      rw [hflow] at hk
      linarith
  · by_cases hkj : k = j
    · simp [hkj]
    · simp only [hkj, ↓reduceIte]
      have hk := (h k hkj).2
      rw [hflow] at hk
      linarith

/-- Explicit `finSumFinEquiv` for concrete dimensions `a` and `b`. -/
def pairFinEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv

/-- Combines two `Fin`-indexed equivalences into a sum equivalence. -/
def sumFinEquiv {A B : Type*} {a b : ℕ} (eA : A ≃ Fin a) (eB : B ≃ Fin b) :
    A ⊕ B ≃ Fin (a + b) :=
  (eA.sumCongr eB).trans (pairFinEquiv a b)

/-- Canonical equivalence `Fin N ⊕ Fin N ≃ Fin (N + N)`. -/
def col2Equiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (N + N) := pairFinEquiv N N

/-- Canonical equivalence `(Fin N ⊕ Fin N) ⊕ Fin N ≃ Fin (N + N + N)`. -/
def col3Equiv (N : ℕ) : (Fin N ⊕ Fin N) ⊕ Fin N ≃ Fin (N + N + N) :=
  sumFinEquiv (pairFinEquiv N N) (Equiv.refl (Fin N))

/-- Packs three `Fin N → ℝ` vectors into `Fin (N + N + N) → ℝ`. -/
def col3Pack {N : ℕ} (a b c : Fin N → ℝ) : Fin (N + N + N) → ℝ :=
  Sum.elim (Sum.elim a b) c ∘ (col3Equiv N).symm

/-- Unpacks three `Fin N → ℝ` vectors from `Fin (N + N + N) → ℝ`. -/
def col3Unpack {N : ℕ} (y : Fin (N + N + N) → ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ y (col3Equiv N (Sum.inl (Sum.inl i))),
   fun i ↦ y (col3Equiv N (Sum.inl (Sum.inr i))),
   fun i ↦ y (col3Equiv N (Sum.inr i)))

/-- Definitional expansion of `col3Unpack`. -/
theorem col3Unpack_def {N : ℕ} (y : Fin (N + N + N) → ℝ) :
    col3Unpack y =
      (fun i ↦ y (col3Equiv N (Sum.inl (Sum.inl i))),
       fun i ↦ y (col3Equiv N (Sum.inl (Sum.inr i))),
       fun i ↦ y (col3Equiv N (Sum.inr i))) := by rfl

/-- First block projection of `col3Unpack`. -/
@[simp]
theorem col3Unpack_fst {N : ℕ} (y : Fin (N + N + N) → ℝ) (i : Fin N) :
    (col3Unpack y).1 i = y (col3Equiv N (Sum.inl (Sum.inl i))) := by rfl

/-- Second block projection of `col3Unpack`. -/
@[simp]
theorem col3Unpack_snd_fst {N : ℕ} (y : Fin (N + N + N) → ℝ) (i : Fin N) :
    (col3Unpack y).2.1 i = y (col3Equiv N (Sum.inl (Sum.inr i))) := by rfl

/-- Third block projection of `col3Unpack`. -/
@[simp]
theorem col3Unpack_snd_snd {N : ℕ} (y : Fin (N + N + N) → ℝ) (i : Fin N) :
    (col3Unpack y).2.2 i = y (col3Equiv N (Sum.inr i)) := by rfl

@[simp]
lemma col3Unpack_pack {N : ℕ} (abc : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    col3Unpack (col3Pack abc.1 abc.2.1 abc.2.2) = abc := by
  ext i <;> simp [col3Unpack, col3Pack]

/-- Affine offset `-sgn * ∑ i, G.ptdf i j * lHat i` relating PTDF dot-product objectives to
`sgn * G.lineFlow`. -/
def ptdfOffsetAffine {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ) :
    (Fin N → ℝ) →ᵃ[ℝ] ℝ where
  toFun lHat := -sgn * ∑ i, G.ptdf i j * lHat i
  linear :=
    { toFun := fun v ↦ -sgn * ∑ i, G.ptdf i j * v i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mul_add, Finset.sum_add_distrib]

@[simp]
lemma ptdfOffsetAffine_apply {N M : ℕ} (G : PowerGrid N M) (j : Fin M) (sgn : ℝ)
    (lHat : Fin N → ℝ) :
    ptdfOffsetAffine G j sgn lHat = -sgn * ∑ i, G.ptdf i j * lHat i := by rfl

/-- Derives `PiecewiseAffineBounds` for PTDF-based screening infima and suprema from feasibility
and objective-offset equivalences. -/
theorem piecewiseAffine_ptdf_screening {N M m n : ℕ} (G : PowerGrid N M) (j : Fin M)
    {C : Type*} (pack : C → Fin n → ℝ) (unpack : (Fin n → ℝ) → C)
    (h_up : ∀ c, unpack (pack c) = c)
    (costMin costMax : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (F : Matrix (Fin m) (Fin N) ℝ) {ΘHat : Set (Fin N → ℝ)} (hΘ : Convex ℝ ΘHat)
    (S : (Fin N → ℝ) → Set C) (obj : (Fin N → ℝ) → C → ℝ)
    (hFeas : ∀ lHat y, y ∈ Optimization.mplpFeasible A b F lHat ↔ unpack y ∈ S lHat)
    (hObjMin : ∀ lHat y, costMin ⬝ᵥ y + ptdfOffsetAffine G j 1 lHat = obj lHat (unpack y))
    (hObjMax : ∀ lHat y,
      costMax ⬝ᵥ y + ptdfOffsetAffine G j (-1) lHat = -obj lHat (unpack y))
    (hoptMin : ∀ lHat ∈ ΘHat, (Optimization.mplpOptSet costMin A b F lHat).Nonempty)
    (hoptMax : ∀ lHat ∈ ΘHat, (Optimization.mplpOptSet costMax A b F lHat).Nonempty) :
    PiecewiseAffineBounds costMin costMax A b F ΘHat
      (fun lHat ↦ sInf (obj lHat '' S lHat)) (fun lHat ↦ sSup (obj lHat '' S lHat)) :=
  piecewiseAffine_of_mplp costMin costMax A b F _ _
    (ptdfOffsetAffine G j 1) (ptdfOffsetAffine G j (-1)) hΘ hoptMin hoptMax
    (fun lHat hl ↦ sInf_eq_mplpOptVal_add pack unpack h_up (hFeas lHat) (hObjMin lHat)
      (hoptMin lHat hl))
    (fun lHat hl ↦ sSup_eq_neg_mplpOptVal_add pack unpack h_up (hFeas lHat) (hObjMax lHat)
      (hoptMax lHat hl))

end MatrixHelpers

/-! ### Non-Degenerate Multi-Region MPLP Critical-Region Witness -/

section CriticalRegionWitness

/-- **Multi-Region MPLP Critical-Region Witness (Definition 1 and Lemma 3)**: on the 1D
two-constraint MPLP `min {-y | y ≤ 1, y ≤ θ}` over `Θ = [0, 2]`, discharges primal attainment
and strict complementarity via `Optimization.mem_mplpDualFeasible_iff`, invokes
`mplp_criticalRegion_partition_and_convex`, and verifies three distinct nonempty critical regions
`{1}` (for `θ < 1`), `{0, 1}` (at `θ = 1`), and `{0}` (for `θ > 1`) together with Definition 1
active/inactive sets and optimal values. -/
theorem twoRegionMplp_criticalRegion_witness :
    let a : Fin 1 → ℝ := ![-1]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let b : Fin 2 → ℝ := ![1, 0]
    let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Θ : Set (Fin 1 → ℝ) := {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 2}
    Pairwise (Function.onFun Disjoint (Optimization.mplpCriticalRegion a A b F Θ)) ∧
      (⋃ s₀ : Finset (Fin 2), Optimization.mplpCriticalRegion a A b F Θ s₀) = Θ ∧
      (∀ θ ∈ Θ, ∃! s₀ : Finset (Fin 2), θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀) ∧
      (∀ s₀ : Finset (Fin 2), Convex ℝ (Optimization.mplpCriticalRegion a A b F Θ s₀)) ∧
      ![0] ∈ Optimization.mplpCriticalRegion a A b F Θ {1} ∧
      ![1] ∈ Optimization.mplpCriticalRegion a A b F Θ {0, 1} ∧
      ![2] ∈ Optimization.mplpCriticalRegion a A b F Θ {0} ∧
      (0 : Fin 2) ∈ Optimization.mplpInactiveSet a A b F ![0] ∧
      (1 : Fin 2) ∈ Optimization.mplpInactiveSet a A b F ![2] ∧
      Optimization.mplpOptVal a A b F ![0] = 0 ∧
      Optimization.mplpOptVal a A b F ![2] = -1 := by
  intro a A b F Θ
  have hΘ : Convex ℝ Θ := by
    rw [convex_iff_add_mem]
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    simp only [Θ, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hfeas_iff : ∀ θ (y : Fin 1 → ℝ),
      y ∈ Optimization.mplpFeasible A b F θ ↔ y 0 ≤ 1 ∧ y 0 ≤ θ 0 := by
    intro θ y
    rw [Optimization.mem_mplpFeasible_iff, Fin.forall_fin_two]
    simp [A, b, F, Matrix.mulVec, dotProduct]
  have hyStar_opt : ∀ θ, ![min 1 (θ 0)] ∈ Optimization.mplpOptSet a A b F θ := by
    intro θ
    refine ⟨(hfeas_iff θ ![min 1 (θ 0)]).mpr ⟨min_le_left _ _, min_le_right _ _⟩, fun z hz ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := (hfeas_iff θ z).mp hz
    have hzm : z 0 ≤ min 1 (θ 0) := le_min hz1 hz2
    simp only [a, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, one_mul,
      neg_le_neg_iff]
    exact hzm
  have hopt_eq : ∀ θ (y : Fin 1 → ℝ),
      y ∈ Optimization.mplpOptSet a A b F θ → y 0 = min 1 (θ 0) := by
    intro θ y hy
    have h1 := (hyStar_opt θ).dotProduct_le hy.mem_mplpFeasible
    have h2 := hy.dotProduct_le (hyStar_opt θ).mem_mplpFeasible
    simp only [a, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, one_mul,
      neg_le_neg_iff] at h1 h2
    linarith
  have hval : ∀ θ, Optimization.mplpOptVal a A b F θ = -min 1 (θ 0) := by
    intro θ
    have h := (hyStar_opt θ).dotProduct_eq_mplpOptVal
    simp only [a, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, one_mul] at h
    exact h.symm
  have hact_lt : ∀ {θ : Fin 1 → ℝ}, θ 0 < 1 →
      Optimization.mplpActiveSet a A b F θ = {1} := by
    intro θ hθ
    ext i
    rw [Optimization.mem_mplpActiveSet_iff, Finset.mem_singleton]
    fin_cases i <;> dsimp
    · simp only [Fin.reduceEq, iff_false, not_forall]
      refine ⟨![min 1 (θ 0)], hyStar_opt θ, ?_⟩
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul, zero_mul, add_zero, min_eq_right (le_of_lt hθ)]
      linarith
    · simp only [iff_true]
      intro y hy
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, zero_add]
      rw [hopt_eq θ y hy, min_eq_right (le_of_lt hθ)]
  have hact_gt : ∀ {θ : Fin 1 → ℝ}, 1 < θ 0 →
      Optimization.mplpActiveSet a A b F θ = {0} := by
    intro θ hθ
    ext i
    rw [Optimization.mem_mplpActiveSet_iff, Finset.mem_singleton]
    fin_cases i <;> dsimp
    · simp only [iff_true]
      intro y hy
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
      rw [hopt_eq θ y hy, min_eq_left (le_of_lt hθ)]
    · simp only [Fin.reduceEq, iff_false, not_forall]
      refine ⟨![min 1 (θ 0)], hyStar_opt θ, ?_⟩
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, zero_add, min_eq_left (le_of_lt hθ)]
      linarith
  have hact_eq : ∀ {θ : Fin 1 → ℝ}, θ 0 = 1 →
      Optimization.mplpActiveSet a A b F θ = {0, 1} := by
    intro θ hθ
    ext i
    rw [Optimization.mem_mplpActiveSet_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> dsimp
    · simp only [Fin.reduceEq, or_false, iff_true]
      intro y hy
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
      rw [hopt_eq θ y hy, hθ, min_self]
    · simp only [or_true, iff_true]
      intro y hy
      simp only [A, b, F, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, zero_add]
      rw [hopt_eq θ y hy, hθ, min_self]
  have hdual : ∀ μ : Fin 2 → ℝ,
      0 ≤ μ 0 → 0 ≤ μ 1 → μ 0 + μ 1 = 1 → μ ∈ Optimization.mplpDualFeasible a A := by
    intro μ h0 h1 hsum
    rw [Optimization.mem_mplpDualFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> assumption, ?_⟩
    ext k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, A, a, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    linarith
  have hsc : ∀ s₀ : Finset (Fin 2), ∀ θ ∈ Optimization.mplpCriticalRegion a A b F Θ s₀,
      ∃ μ ∈ Optimization.mplpDualFeasible a A,
        -(b + F *ᵥ θ) ⬝ᵥ μ = Optimization.mplpOptVal a A b F θ ∧ ∀ j ∈ s₀, 0 < μ j := by
    intro s₀ θ hθ
    rw [Optimization.mem_mplpCriticalRegion_iff] at hθ
    rcases lt_trichotomy (θ 0) 1 with hlt | heq | hgt
    · have hs₀ : s₀ = {1} := hθ.2.symm.trans (hact_lt hlt)
      subst hs₀
      refine ⟨![0, 1], hdual ![0, 1] le_rfl zero_le_one (by norm_num), ?_, fun j hj ↦ ?_⟩
      · rw [hval θ, min_eq_right (le_of_lt hlt)]
        simp [b, F, dotProduct]
      · simp only [Finset.mem_singleton] at hj
        subst hj
        norm_num
    · have hs₀ : s₀ = {0, 1} := hθ.2.symm.trans (hact_eq heq)
      subst hs₀
      refine ⟨![1 / 2, 1 / 2], hdual ![1 / 2, 1 / 2] (by norm_num) (by norm_num) (by norm_num),
        ?_, fun j hj ↦ ?_⟩
      · rw [hval θ, heq, min_self]
        simp [b, F, dotProduct, heq]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num
    · have hs₀ : s₀ = {0} := hθ.2.symm.trans (hact_gt hgt)
      subst hs₀
      refine ⟨![1, 0], hdual ![1, 0] zero_le_one le_rfl (by norm_num), ?_, fun j hj ↦ ?_⟩
      · rw [hval θ, min_eq_left (le_of_lt hgt)]
        simp [b, F, dotProduct]
      · simp only [Finset.mem_singleton] at hj
        subst hj
        norm_num
  obtain ⟨hpair, hunion, huniq, hconv⟩ :=
    mplp_criticalRegion_partition_and_convex a A b F Θ hΘ
      (fun θ _ ↦ ⟨![min 1 (θ 0)], hyStar_opt θ⟩) hsc
  have hr0 : ![0] ∈ Optimization.mplpCriticalRegion a A b F Θ {1} := by
    rw [Optimization.mem_mplpCriticalRegion_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, hact_lt (by norm_num)⟩
  have hr1 : ![1] ∈ Optimization.mplpCriticalRegion a A b F Θ {0, 1} := by
    rw [Optimization.mem_mplpCriticalRegion_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, hact_eq (by norm_num)⟩
  have hr2 : ![2] ∈ Optimization.mplpCriticalRegion a A b F Θ {0} := by
    rw [Optimization.mem_mplpCriticalRegion_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, hact_gt (by norm_num)⟩
  have hinact0 : (0 : Fin 2) ∈ Optimization.mplpInactiveSet a A b F ![0] := by
    rw [Optimization.mem_mplpInactiveSet_iff]
    have hopt0 : (![0] : Fin 1 → ℝ) ∈ Optimization.mplpOptSet a A b F ![0] := by
      simpa [show min (1 : ℝ) ((![0] : Fin 1 → ℝ) 0) = 0 by norm_num] using hyStar_opt ![0]
    refine ⟨![0], hopt0, ?_⟩
    simp [A, b, F, Matrix.mulVec, dotProduct]
  have hinact2 : (1 : Fin 2) ∈ Optimization.mplpInactiveSet a A b F ![2] := by
    rw [Optimization.mem_mplpInactiveSet_iff]
    have hopt2 : (![1] : Fin 1 → ℝ) ∈ Optimization.mplpOptSet a A b F ![2] := by
      simpa [show min (1 : ℝ) ((![2] : Fin 1 → ℝ) 0) = 1 by norm_num] using hyStar_opt ![2]
    refine ⟨![1], hopt2, ?_⟩
    simp [A, b, F, Matrix.mulVec, dotProduct]
  have hval0 : Optimization.mplpOptVal a A b F ![0] = 0 := by
    rw [hval ![0]]
    norm_num
  have hval2 : Optimization.mplpOptVal a A b F ![2] = -1 := by
    rw [hval ![2]]
    norm_num
  exact ⟨hpair, hunion, huniq, hconv, hr0, hr1, hr2, hinact0, hinact2, hval0, hval2⟩

end CriticalRegionWitness

end Papers.arxiv_2408_05185
