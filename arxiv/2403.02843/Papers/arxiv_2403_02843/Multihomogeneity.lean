module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.UniformSpace.Equiv

import PaperLib.Topology.Homeomorph.Homogeneous
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Strong Local Multihomogeneity and Property (P) on Locally Convex Spaces

This module formalizes uniform-space strong local multihomogeneity, property (P), local
homogeneity on open connected subsets of Hausdorff locally convex spaces, and strong local
multihomogeneity of open convex subsets in real dimension at least `3` under standard Lean axioms,
following Nilson C. Bernardes, Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred
Peris (`arXiv:2403.02843v2`). (The `2`-dimensional extension of property (P) and uniform-space
topological stability live in `Papers.arxiv_2403_02843.UniformStability`.)

## Main declarations

* `Papers.arxiv_2403_02843.IsStronglyLocallyMultihomogeneous`: strong local multihomogeneity of
  a uniform space `X`.
* `Papers.arxiv_2403_02843.HasPropertyP`: property (P) for a uniform space `X`.
* `Papers.arxiv_2403_02843.IsStronglyLocallyMultihomogeneous.hasPropertyP`: strong local
  multihomogeneity implies property (P).
* `Papers.arxiv_2403_02843.polynormableSpace_real_of_rcLike`: restriction of scalars from
  `RCLike 𝕜` to `ℝ` preserves `PolynormableSpace`.
* `Papers.arxiv_2403_02843.exists_homeomorph_apply_eq_compl_fixed`: any two points of an open
  connected subset `C` of a real locally convex space are exchanged by a self-homeomorphism of `X`
  fixing `Cᶜ` pointwise.
* `Papers.arxiv_2403_02843.isStronglyLocallyMultihomogeneous_open_convex`: every open convex
  subset of a Hausdorff locally convex space of real dimension at least `3` is strongly locally
  multihomogeneous.

## Source correspondence

* Section 3 (`Manuscript.tex`, lines 936–1235):
  - Definition 16 (lines 959–969): `IsStronglyLocallyMultihomogeneous`.
  - Remark 17 (lines 971–982): `HasPropertyP`, `IsStronglyLocallyMultihomogeneous.hasPropertyP`.
  - Theorem 18 (`\label{LCS-USLMH}`, lines 990–992 and 1155–1234):
    `isStronglyLocallyMultihomogeneous_open_convex`.
  - Lemma 19 (`\label{LemmaHom}`, lines 996–1151): `exists_homeomorph_apply_eq_compl_fixed`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped Pointwise SetRel Uniformity

namespace Papers.arxiv_2403_02843

/-! ### 1. Strong local multihomogeneity and property (P) on uniform spaces -/

section UniformMultihomogeneity

/-- A uniform space `X` is **strongly locally multihomogeneous** if for every entourage
`V ∈ 𝓤 X`, there exists an entourage `U ∈ 𝓤 X` with `U ⊆ V` such that for every integer `k ≥ 1`
and all injective tuples `a, b : Fin k → X` satisfying `(a j, b j) ∈ U` for all `j`, there exists
a self-homeomorphism `h : X ≃ₜ X` mapping each `a j` to `b j`, carrying each right `U`-ball
`SetRel.ball (SetRel.inv U) (a j) = {y | (a j, y) ∈ U}` into `SetRel.ball (SetRel.inv V) (a j)`,
and fixing the complement of `⋃ j, SetRel.ball (SetRel.inv U) (a j)` pointwise. -/
def IsStronglyLocallyMultihomogeneous (X : Type*) [UniformSpace X] : Prop :=
  ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
      (∀ j, (a j, b j) ∈ U) →
      ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧
        (∀ j, h '' SetRel.ball (SetRel.inv U) (a j) ⊆ SetRel.ball (SetRel.inv V) (a j)) ∧
        (∀ x, x ∉ ⋃ j, SetRel.ball (SetRel.inv U) (a j) → h x = x)

/-- Definitional unfolding of `IsStronglyLocallyMultihomogeneous`. -/
theorem isStronglyLocallyMultihomogeneous_def (X : Type*) [UniformSpace X] :
    IsStronglyLocallyMultihomogeneous X =
      (∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧
        ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
          (∀ j, (a j, b j) ∈ U) →
          ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧
            (∀ j, h '' SetRel.ball (SetRel.inv U) (a j) ⊆ SetRel.ball (SetRel.inv V) (a j)) ∧
            (∀ x, x ∉ ⋃ j, SetRel.ball (SetRel.inv U) (a j) → h x = x)) := rfl

/-- Logical characterization of `IsStronglyLocallyMultihomogeneous`. -/
@[simp, grind =] theorem isStronglyLocallyMultihomogeneous_iff {X : Type*} [UniformSpace X] :
    IsStronglyLocallyMultihomogeneous X ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧
        ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
          (∀ j, (a j, b j) ∈ U) →
          ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧
            (∀ j, h '' SetRel.ball (SetRel.inv U) (a j) ⊆ SetRel.ball (SetRel.inv V) (a j)) ∧
            (∀ x, x ∉ ⋃ j, SetRel.ball (SetRel.inv U) (a j) → h x = x) := Iff.rfl

/-- A uniform space `X` satisfies **property (P)** if for every entourage `V ∈ 𝓤 X`, there exists
an entourage `U ∈ 𝓤 X` such that for every integer `k ≥ 1` and all injective tuples
`a, b : Fin k → X` with `(a j, b j) ∈ U` for all `j`, there exists a self-homeomorphism
`h : X ≃ₜ X` mapping each `a j` to `b j` and satisfying `(x, h x) ∈ V` for all `x : X`. -/
def HasPropertyP (X : Type*) [UniformSpace X] : Prop :=
  ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X,
    ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
      (∀ j, (a j, b j) ∈ U) →
      ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧ (∀ x, (x, h x) ∈ V)

/-- Definitional unfolding of `HasPropertyP`. -/
theorem hasPropertyP_def (X : Type*) [UniformSpace X] :
    HasPropertyP X =
      (∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X,
        ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
          (∀ j, (a j, b j) ∈ U) →
          ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧ (∀ x, (x, h x) ∈ V)) := rfl

/-- Logical characterization of `HasPropertyP`. -/
@[simp, grind =] theorem hasPropertyP_iff {X : Type*} [UniformSpace X] :
    HasPropertyP X ↔
      ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X,
        ∀ (k : ℕ), 1 ≤ k → ∀ (a b : Fin k → X), Injective a → Injective b →
          (∀ j, (a j, b j) ∈ U) →
          ∃ h : X ≃ₜ X, (∀ j, h (a j) = b j) ∧ (∀ x, (x, h x) ∈ V) := Iff.rfl

/-- Every strongly locally multihomogeneous uniform space satisfies property (P). -/
theorem IsStronglyLocallyMultihomogeneous.hasPropertyP {X : Type*} [UniformSpace X]
    (hX : IsStronglyLocallyMultihomogeneous X) : HasPropertyP X := by
  intro V hV
  obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_of_uniformity hV
  obtain ⟨U, hU, hUW, hmult⟩ := hX W hW
  refine ⟨U, hU, fun k hk a b ha hb hab ↦ ?_⟩
  obtain ⟨h, hmap, hball, hfix⟩ := hmult k hk a b ha hb hab
  refine ⟨h, hmap, fun x ↦ ?_⟩
  by_cases hx : x ∈ ⋃ j, SetRel.ball (SetRel.inv U) (a j)
  · rcases mem_iUnion.mp hx with ⟨j, hxj⟩
    exact hWV ⟨a j, hWs (hUW hxj), hball j ⟨x, hxj, rfl⟩⟩
  · rw [hfix x hx]; exact refl_mem_uniformity hV

/-- Transport of `IsStronglyLocallyMultihomogeneous` along a uniform equivalence `X ≃ᵤ Y`. -/
theorem isStronglyLocallyMultihomogeneous_of_uniformEquiv {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] (e : X ≃ᵤ Y) (hX : IsStronglyLocallyMultihomogeneous X) :
    IsStronglyLocallyMultihomogeneous Y := by
  intro V hV
  obtain ⟨U₀, hU₀, hU₀V, hmult⟩ := hX (Prod.map e e ⁻¹' V) (e.uniformContinuous hV)
  refine ⟨Prod.map e.symm e.symm ⁻¹' U₀, e.symm.uniformContinuous hU₀,
    fun ⟨y₁, y₂⟩ hp ↦ by simpa [Prod.map_apply] using hU₀V hp,
    fun k hk a b ha hb hab ↦ ?_⟩
  obtain ⟨h, hmap, hball, hfix⟩ := hmult k hk (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j))
    (e.symm.injective.comp ha) (e.symm.injective.comp hb) hab
  refine ⟨e.toHomeomorph.symm.trans (h.trans e.toHomeomorph), fun j ↦ ?_, fun j ↦ ?_,
    fun y hy ↦ ?_⟩
  · change e (h (e.symm (a j))) = b j; rw [hmap j, e.apply_symm_apply]
  · rintro _ ⟨y, hy, rfl⟩
    change (a j, e (h (e.symm y))) ∈ V
    simpa [SetRel.mem_ball, SetRel.mem_inv, Prod.map_apply] using hball j ⟨e.symm y, hy, rfl⟩
  · have hx : e.symm y ∉ ⋃ j, SetRel.ball (SetRel.inv U₀) (e.symm (a j)) := fun hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨j, hj⟩
      exact hy (mem_iUnion.mpr ⟨j, hj⟩)
    change e (h (e.symm y)) = y; rw [hfix (e.symm y) hx, e.apply_symm_apply]

/-- Equivalence of `IsStronglyLocallyMultihomogeneous` across a uniform equivalence `X ≃ᵤ Y`. -/
theorem isStronglyLocallyMultihomogeneous_iff_of_uniformEquiv {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] (e : X ≃ᵤ Y) :
    IsStronglyLocallyMultihomogeneous X ↔ IsStronglyLocallyMultihomogeneous Y :=
  ⟨isStronglyLocallyMultihomogeneous_of_uniformEquiv e,
    isStronglyLocallyMultihomogeneous_of_uniformEquiv e.symm⟩

/-- Transport of `HasPropertyP` along a uniform equivalence `X ≃ᵤ Y`. -/
theorem hasPropertyP_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) (hX : HasPropertyP X) : HasPropertyP Y := by
  intro V hV
  obtain ⟨U₀, hU₀, hP⟩ := hX (Prod.map e e ⁻¹' V) (e.uniformContinuous hV)
  refine ⟨Prod.map e.symm e.symm ⁻¹' U₀, e.symm.uniformContinuous hU₀,
    fun k hk a b ha hb hab ↦ ?_⟩
  obtain ⟨h, hmap, hclose⟩ := hP k hk (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j))
    (e.symm.injective.comp ha) (e.symm.injective.comp hb) hab
  refine ⟨e.toHomeomorph.symm.trans (h.trans e.toHomeomorph), fun j ↦ ?_, fun y ↦ ?_⟩
  · change e (h (e.symm (a j))) = b j; rw [hmap j, e.apply_symm_apply]
  · change (y, e (h (e.symm y))) ∈ V; simpa [Prod.map_apply] using hclose (e.symm y)

/-- Equivalence of `HasPropertyP` across a uniform equivalence `X ≃ᵤ Y`. -/
theorem hasPropertyP_iff_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) : HasPropertyP X ↔ HasPropertyP Y :=
  ⟨hasPropertyP_of_uniformEquiv e, hasPropertyP_of_uniformEquiv e.symm⟩

/-- Every subsingleton uniform space is strongly locally multihomogeneous. -/
theorem isStronglyLocallyMultihomogeneous_of_subsingleton (X : Type*) [UniformSpace X]
    [Subsingleton X] : IsStronglyLocallyMultihomogeneous X :=
  fun V hV ↦ ⟨V, hV, Subset.rfl, fun _ _ _ _ _ _ _ ↦
    ⟨Homeomorph.refl X, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp, fun _ _ ↦ rfl⟩⟩

/-- Every subsingleton uniform space has property (P). -/
theorem hasPropertyP_of_subsingleton (X : Type*) [UniformSpace X] [Subsingleton X] :
    HasPropertyP X :=
  (isStronglyLocallyMultihomogeneous_of_subsingleton X).hasPropertyP

end UniformMultihomogeneity

/-! ### 2. Scalar restriction for polynormable spaces -/

section ScalarRestriction

private instance instRingHomIsometricAlgebraMapReal (𝕜 : Type*) [RCLike 𝕜] :
    RingHomIsometric (algebraMap ℝ 𝕜) :=
  ⟨fun {r} ↦ by simp⟩

/-- Scalar restriction from `RCLike 𝕜` to `ℝ` preserves `PolynormableSpace`: every locally convex
topological vector space over `𝕜` (`ℝ` or `ℂ`) whose topology is generated by `𝕜`-seminorms is
also a `PolynormableSpace` over `ℝ`. -/
theorem polynormableSpace_real_of_rcLike (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [TopologicalSpace X]
    [PolynormableSpace 𝕜 X] : PolynormableSpace ℝ X := by
  let idSemi : X →ₛₗ[algebraMap ℝ 𝕜] X :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by change r • x = (algebraMap ℝ 𝕜 r) • x; rw [algebraMap_smul] }
  exact Topology.IsInducing.polynormableSpace (f := idSemi) Topology.IsInducing.id

end ScalarRestriction

/-! ### 3. Local homogeneity on open connected sets in Hausdorff locally convex spaces -/

section OpenConnectedHomogeneity

/-- Piecewise-linear strictly increasing self-map of `ℝ` fixing `(-∞, t₁]` and `[1, ∞)` pointwise
and sending `u` to `v` when `0 < t₁ < u < 1` and `t₁ < v < 1`. -/
private noncomputable def plInterp (t₁ u v t : ℝ) : ℝ :=
  if t ≤ t₁ then t
  else if t ≤ u then t₁ + (v - t₁) / (u - t₁) * (t - t₁)
  else if t ≤ 1 then v + (1 - v) / (1 - u) * (t - u)
  else t

private lemma continuous_plInterp (t₁ u v : ℝ) (hu : t₁ < u) (hu1 : u < 1) :
    Continuous (plInterp t₁ u v) := by
  let g₃ : ℝ → ℝ := fun t ↦ if t ≤ 1 then v + (1 - v) / (1 - u) * (t - u) else t
  have hg₃ : Continuous g₃ := continuous_if_le continuous_id continuous_const
    (by fun_prop) continuous_id.continuousOn fun x hx ↦ by
      subst hx; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.ne')]; ring
  let g₂ : ℝ → ℝ := fun t ↦ if t ≤ u then t₁ + (v - t₁) / (u - t₁) * (t - t₁) else g₃ t
  have hg₂ : Continuous g₂ := continuous_if_le continuous_id continuous_const
    (by fun_prop) hg₃.continuousOn fun x hx ↦ by
      subst hx; dsimp [g₃]
      rw [ite_eq_left hu1.le, div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')]; ring
  change Continuous fun t ↦ if t ≤ t₁ then t else g₂ t
  refine continuous_if_le continuous_id continuous_const
    continuous_id.continuousOn hg₂.continuousOn fun x hx ↦ ?_
  subst hx; dsimp [g₂]; rw [ite_eq_left hu.le]; ring

private lemma plInterp_of_le_t₁ {t₁ u v t : ℝ} (ht : t ≤ t₁) :
    plInterp t₁ u v t = t := ite_eq_left ht

private lemma plInterp_of_one_le {t₁ u v t : ℝ} (ht₁ : t₁ < u) (hu1 : u < 1) (ht : 1 ≤ t) :
    plInterp t₁ u v t = t := by
  rcases ht.eq_or_lt with rfl | hlt
  · unfold plInterp
    rw [ite_eq_right (not_le.mpr (ht₁.trans hu1)), ite_eq_right (not_le.mpr hu1),
      ite_eq_left le_rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.ne')]; ring
  · unfold plInterp
    rw [ite_eq_right (not_le.mpr ((ht₁.trans hu1).trans hlt)),
      ite_eq_right (not_le.mpr (hu1.trans hlt)), ite_eq_right (not_le.mpr hlt)]

private lemma plInterp_apply_mid {t₁ u v : ℝ} (ht₁ : t₁ < u) :
    plInterp t₁ u v u = v := by
  unfold plInterp
  rw [ite_eq_right (not_le.mpr ht₁), ite_eq_left le_rfl,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht₁.ne')]; ring

private lemma plInterp_gt_t₁ {t₁ u v t : ℝ} (hu : t₁ < u) (hu1 : u < 1)
    (hv : t₁ < v) (hv1 : v < 1) (ht : t₁ < t) : t₁ < plInterp t₁ u v t := by
  unfold plInterp; rw [ite_eq_right (not_le.mpr ht)]
  split_ifs with htu ht1
  · linarith [mul_pos (div_pos (sub_pos.mpr hv) (sub_pos.mpr hu)) (sub_pos.mpr ht)]
  · linarith [mul_pos (div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu1)) (sub_pos.mpr (not_le.mp htu))]
  · exact (hu.trans hu1).trans (not_le.mp ht1)

private lemma plInterp_comp_self {t₁ u v : ℝ} (hu : t₁ < u) (hu1 : u < 1)
    (hv : t₁ < v) (hv1 : v < 1) (t : ℝ) :
    plInterp t₁ v u (plInterp t₁ u v t) = t := by
  by_cases htt₁ : t ≤ t₁
  · rw [plInterp_of_le_t₁ htt₁, plInterp_of_le_t₁ htt₁]
  · push Not at htt₁
    by_cases htu : t ≤ u
    · have h1 : plInterp t₁ u v t = t₁ + (v - t₁) / (u - t₁) * (t - t₁) := by
        unfold plInterp; rw [ite_eq_right (not_le.mpr htt₁), ite_eq_left htu]
      have hslope : 0 < (v - t₁) / (u - t₁) := div_pos (sub_pos.mpr hv) (sub_pos.mpr hu)
      have hgt : t₁ < t₁ + (v - t₁) / (u - t₁) * (t - t₁) :=
        by linarith [mul_pos hslope (sub_pos.mpr htt₁)]
      have hle : t₁ + (v - t₁) / (u - t₁) * (t - t₁) ≤ v := by
        have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right htu t₁) hslope.le
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu.ne')] at hm; linarith
      rw [h1]; unfold plInterp; rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hle]
      field_simp [sub_ne_zero.mpr hu.ne', sub_ne_zero.mpr hv.ne']; ring
    · push Not at htu
      by_cases ht1 : t ≤ 1
      · have h1 : plInterp t₁ u v t = v + (1 - v) / (1 - u) * (t - u) := by
          unfold plInterp
          rw [ite_eq_right (not_le.mpr htt₁), ite_eq_right (not_le.mpr htu), ite_eq_left ht1]
        have hslope : 0 < (1 - v) / (1 - u) := div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu1)
        have hgt : v < v + (1 - v) / (1 - u) * (t - u) :=
          by linarith [mul_pos hslope (sub_pos.mpr htu)]
        have hle : v + (1 - v) / (1 - u) * (t - u) ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right ht1 u) hslope.le
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.ne')] at hm; linarith
        rw [h1]; unfold plInterp
        rw [ite_eq_right (not_le.mpr (hv.trans hgt)), ite_eq_right (not_le.mpr hgt),
          ite_eq_left hle]
        field_simp [sub_ne_zero.mpr hu1.ne', sub_ne_zero.mpr hv1.ne']; ring
      · push Not at ht1
        rw [plInterp_of_one_le hu hu1 ht1.le, plInterp_of_one_le hv hv1 ht1.le]

/-- Radial homeomorphism along a ray inside the unit seminorm ball `{x | q x < 1}` fixing
`{x | 1 ≤ q x}` and `{x | q x = 0}` pointwise. -/
private lemma step1_unit {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousSMul ℝ X]
    (q : Seminorm ℝ X) (hq : Continuous q) {a b : X} (ha0 : 0 < q a) (ha1 : q a < 1)
    {r : ℝ} (hr : 0 < r) (hb : b = r • a) (hb1 : q b < 1) :
    ∃ h : X ≃ₜ X, h a = b ∧ ∀ x : X, (1 ≤ q x ∨ q x = 0) → h x = x := by
  have hb0 : 0 < q b := by rw [hb, map_smul_eq_mul, Real.norm_of_nonneg hr.le]; positivity
  let t₁ : ℝ := min (q a) (q b) / 2
  have ht₁_pos : 0 < t₁ := half_pos (lt_min ha0 hb0)
  have ht₁_a : t₁ < q a := (half_lt_self (lt_min ha0 hb0)).trans_le (min_le_left _ _)
  have ht₁_b : t₁ < q b := (half_lt_self (lt_min ha0 hb0)).trans_le (min_le_right _ _)
  let fMap : ℝ → ℝ → X → X := fun u v x ↦
    if q x ≤ t₁ then x else (plInterp t₁ u v (q x) / q x) • x
  have hf_cont : ∀ u v, t₁ < u → u < 1 → Continuous (fMap u v) := by
    intro u v hu hu1
    have hU₁ : IsOpen {x : X | q x < (3 / 4 : ℝ) * t₁} := isOpen_lt hq continuous_const
    have hU₂ : IsOpen {x : X | t₁ / 2 < q x} := isOpen_lt continuous_const hq
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : q x < (3 / 4 : ℝ) * t₁
    · refine ContinuousAt.congr continuousAt_id (Filter.EventuallyEq.symm ?_)
      filter_upwards [hU₁.mem_nhds hx] with y hy
      change fMap u v y = y
      have hy' : q y < (3 / 4 : ℝ) * t₁ := hy
      dsimp [fMap]; rw [ite_eq_left (by linarith)]
    · have hx2 : t₁ / 2 < q x := by linarith
      let g₂ : X → X := fun y ↦ (plInterp t₁ u v (q y) / q y) • y
      have hg₂ : ContinuousAt g₂ x :=
        (((continuous_plInterp t₁ u v hu hu1).comp hq).continuousAt.div
          hq.continuousAt (by linarith)).smul continuousAt_id
      refine hg₂.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hU₂.mem_nhds hx2] with y hy
      have hy' : t₁ / 2 < q y := hy
      by_cases hyt : q y ≤ t₁
      · dsimp [fMap, g₂]
        rw [ite_eq_left hyt, plInterp_of_le_t₁ hyt, div_self (by linarith), one_smul]
      · dsimp [fMap, g₂]; rw [ite_eq_right hyt]
  have hf_q : ∀ u v, t₁ < u → u < 1 → t₁ < v → v < 1 → ∀ x,
      q (fMap u v x) = plInterp t₁ u v (q x) := by
    intro u v hu hu1 hv hv1 x
    by_cases hxt : q x ≤ t₁
    · dsimp [fMap]; rw [ite_eq_left hxt, plInterp_of_le_t₁ hxt]
    · push Not at hxt; dsimp [fMap]; rw [ite_eq_right (not_le.mpr hxt)]
      have hpos : 0 < plInterp t₁ u v (q x) / q x :=
        div_pos (ht₁_pos.trans (plInterp_gt_t₁ hu hu1 hv hv1 hxt)) (ht₁_pos.trans hxt)
      rw [map_smul_eq_mul, Real.norm_of_nonneg hpos.le,
        div_mul_cancel₀ _ (ht₁_pos.trans hxt).ne']
  have hf_comp : ∀ u v, t₁ < u → u < 1 → t₁ < v → v < 1 → ∀ x,
      fMap v u (fMap u v x) = x := by
    intro u v hu hu1 hv hv1 x
    by_cases hxt : q x ≤ t₁
    · dsimp [fMap]; rw [ite_eq_left hxt, ite_eq_left hxt]
    · push Not at hxt
      have hqy := hf_q u v hu hu1 hv hv1 x
      have hgt : t₁ < q (fMap u v x) := hqy ▸ plInterp_gt_t₁ hu hu1 hv hv1 hxt
      have h1 : fMap u v x = (plInterp t₁ u v (q x) / q x) • x := by
        dsimp [fMap]; rw [ite_eq_right (not_le.mpr hxt)]
      have h2 : fMap v u (fMap u v x) =
          (plInterp t₁ v u (q (fMap u v x)) / q (fMap u v x)) • fMap u v x := by
        dsimp [fMap]; rw [ite_eq_right (not_le.mpr hgt)]
      rw [h2, hqy, plInterp_comp_self hu hu1 hv hv1, h1, smul_smul]
      have hqx : q x ≠ 0 := (ht₁_pos.trans hxt).ne'
      have hpne : plInterp t₁ u v (q x) ≠ 0 :=
        (ht₁_pos.trans (plInterp_gt_t₁ hu hu1 hv hv1 hxt)).ne'
      have hmul : q x / plInterp t₁ u v (q x) * (plInterp t₁ u v (q x) / q x) = 1 := by
        field_simp [hqx, hpne]
      rw [hmul, one_smul]
  refine ⟨{ toFun := fMap (q a) (q b)
            invFun := fMap (q b) (q a)
            left_inv := hf_comp (q a) (q b) ht₁_a ha1 ht₁_b hb1
            right_inv := hf_comp (q b) (q a) ht₁_b hb1 ht₁_a ha1
            continuous_toFun := hf_cont (q a) (q b) ht₁_a ha1
            continuous_invFun := hf_cont (q b) (q a) ht₁_b hb1 }, ?_, ?_⟩
  · change fMap (q a) (q b) a = b; dsimp [fMap]
    rw [ite_eq_right (not_le.mpr ht₁_a), plInterp_apply_mid ht₁_a,
      hb, map_smul_eq_mul, Real.norm_of_nonneg hr.le, mul_div_cancel_right₀ _ ha0.ne']
  · rintro x (hq1 | hq0)
    · change fMap (q a) (q b) x = x; dsimp [fMap]
      rw [ite_eq_right (not_le.mpr ((ht₁_a.trans ha1).trans_le hq1)),
        plInterp_of_one_le ht₁_a ha1 hq1, div_self (zero_lt_one.trans_le hq1).ne', one_smul]
    · change fMap (q a) (q b) x = x; dsimp [fMap]; rw [ite_eq_left (hq0 ▸ ht₁_pos.le)]

/-- Radial homeomorphism inside `{x | q (x - x₀) < R}` moving `a` to `b` along a ray from `x₀`. -/
private lemma step1_ball {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (q : Seminorm ℝ X) (hq : Continuous q) (x₀ : X) {R : ℝ} (hR : 0 < R)
    {a b : X} (ha : q (a - x₀) < R) (ha0 : 0 < q (a - x₀))
    {r : ℝ} (hr : 0 < r) (hb_eq : b - x₀ = r • (a - x₀)) (hb : q (b - x₀) < R) :
    ∃ h : X ≃ₜ X, h a = b ∧ ∀ x : X, R ≤ q (x - x₀) → h x = x := by
  let q' : Seminorm ℝ X := q.comp (LinearMap.lsmul ℝ X R⁻¹)
  have hq'_apply : ∀ z : X, q' z = R⁻¹ * q z := fun z ↦ by
    change q (R⁻¹ • z) = R⁻¹ * q z
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hq' : Continuous q' := by
    have : (q' : X → ℝ) = fun z ↦ R⁻¹ * q z := funext hq'_apply
    rw [this]; exact continuous_const.mul hq
  have ha'0 : 0 < q' (a - x₀) := by rw [hq'_apply]; exact mul_pos (inv_pos.mpr hR) ha0
  have ha'1 : q' (a - x₀) < 1 := by rw [hq'_apply, inv_mul_lt_iff₀ hR, mul_one]; exact ha
  have hb'1 : q' (b - x₀) < 1 := by rw [hq'_apply, inv_mul_lt_iff₀ hR, mul_one]; exact hb
  obtain ⟨h₀, hh₀_ab, hh₀_fix⟩ := step1_unit q' hq' ha'0 ha'1 hr hb_eq hb'1
  refine ⟨((Homeomorph.addRight (-x₀)).trans h₀).trans (Homeomorph.addRight x₀), ?_, ?_⟩
  · change h₀ (a + -x₀) + x₀ = b; rw [← sub_eq_add_neg, hh₀_ab, sub_add_cancel]
  · intro x hx; change h₀ (x + -x₀) + x₀ = x; rw [← sub_eq_add_neg]
    have hx1 : 1 ≤ q' (x - x₀) := by rw [hq'_apply, le_inv_mul_iff₀ hR, mul_one]; exact hx
    rw [hh₀_fix (x - x₀) (Or.inl hx1), sub_add_cancel]

/-- Homeomorphism moving any `a` with `0 < q (a - x₀) < R` to `x₀` fixing `{x | R ≤ q (x - x₀)}`. -/
private lemma step2_ball {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (q : Seminorm ℝ X) (hq : Continuous q) (x₀ : X) {R : ℝ}
    {a : X} (ha : q (a - x₀) < R) (ha0 : 0 < q (a - x₀)) :
    ∃ h : X ≃ₜ X, h a = x₀ ∧ ∀ x : X, R ≤ q (x - x₀) → h x = x := by
  let t : ℝ := (R - q (a - x₀)) / 3
  have ht : 0 < t := by dsimp [t]; linarith
  let R' : ℝ := R - t
  have hR' : 0 < R' := by dsimp [R', t]; linarith
  let x₀' : X := x₀ - (t / q (a - x₀)) • (a - x₀)
  have hx₀_diff : x₀ - x₀' = (t / q (a - x₀)) • (a - x₀) := by dsimp [x₀']; abel
  have hq_x₀ : q (x₀ - x₀') = t := by
    rw [hx₀_diff, map_smul_eq_mul, Real.norm_of_nonneg (div_pos ht ha0).le,
      div_mul_cancel₀ _ ha0.ne']
  have ha_diff : a - x₀' = ((q (a - x₀) + t) / q (a - x₀)) • (a - x₀) := by
    have h1 : a - x₀' = (a - x₀) + (x₀ - x₀') := by abel
    have h2 : (1 : ℝ) + t / q (a - x₀) = (q (a - x₀) + t) / q (a - x₀) := by
      field_simp [ha0.ne']
    rw [h1, hx₀_diff, ← h2, add_smul, one_smul]
  have hq_a : q (a - x₀') = q (a - x₀) + t := by
    have hpos : 0 < (q (a - x₀) + t) / q (a - x₀) := div_pos (by linarith) ha0
    rw [ha_diff, map_smul_eq_mul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ ha0.ne']
  have ha_R' : q (a - x₀') < R' := by rw [hq_a]; dsimp [R', t]; linarith
  have ha_pos' : 0 < q (a - x₀') := by rw [hq_a]; linarith
  have hx₀_R' : q (x₀ - x₀') < R' := by rw [hq_x₀]; dsimp [R', t]; linarith
  let lam : ℝ := t / (q (a - x₀) + t)
  have hlam : 0 < lam := div_pos ht (by linarith)
  have hrel : x₀ - x₀' = lam • (a - x₀') := by
    rw [hx₀_diff, ha_diff, smul_smul]; congr 1; dsimp [lam]
    have hne : q (a - x₀) + t ≠ 0 := by linarith
    field_simp [ha0.ne', hne]
  obtain ⟨h, hha, hhfix⟩ := step1_ball q hq x₀' hR' ha_R' ha_pos' hlam hrel hx₀_R'
  refine ⟨h, hha, fun x hx ↦ hhfix x ?_⟩
  have htri : q (x - x₀) ≤ q (x - x₀') + q (x₀' - x₀) := by
    have heq : x - x₀ = (x - x₀') + (x₀' - x₀) := by abel
    rw [heq]; exact map_add_le_add q _ _
  have hq_symm : q (x₀' - x₀) = t := by rw [← neg_sub, map_neg_eq_map, hq_x₀]
  dsimp [R']; linarith

/-- Homeomorphism moving any `a` to `b` inside `{x | q (x - x₀) < R}` fixing its complement
pointwise. -/
private lemma step3_ball {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (q : Seminorm ℝ X) (hq : Continuous q) (x₀ : X) {R : ℝ}
    {a b : X} (ha : q (a - x₀) < R) (hb : q (b - x₀) < R) :
    ∃ h : X ≃ₜ X, h a = b ∧ ∀ x : X, R ≤ q (x - x₀) → h x = x := by
  by_cases hq_zero : ∀ v : X, q v = 0
  · refine ⟨Homeomorph.addRight (b - a), add_sub_cancel a b, fun x hx ↦ ?_⟩
    linarith [hq_zero (a - x₀), hq_zero (x - x₀)]
  · push Not at hq_zero
    rcases hq_zero with ⟨v, hv_ne⟩
    have hv_pos : 0 < q v := lt_of_le_of_ne (apply_nonneg q v) hv_ne.symm
    let ε : ℝ := min (R - q (a - x₀)) (R - q (b - x₀)) / 3
    have hε : 0 < ε := by
      have := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb); dsimp [ε]; linarith
    have hex_s : ∃ s : ℝ, 0 ≤ s ∧ s * q v < ε ∧
        0 < q (a - (x₀ + s • v)) ∧ 0 < q (b - (x₀ + s • v)) := by
      let δ : ℝ := ε / (3 * q v)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hnot_two : ∀ z : X, ∀ s₁ s₂ : ℝ, s₁ ≠ s₂ →
          q (z - (x₀ + s₁ • v)) = 0 → q (z - (x₀ + s₂ • v)) ≠ 0 := by
        intro z s₁ s₂ hne hz1 hz2
        have hdiff : (s₂ - s₁) • v = (z - (x₀ + s₁ • v)) - (z - (x₀ + s₂ • v)) := by
          rw [sub_smul]; abel
        have hle : q ((s₂ - s₁) • v) ≤
            q (z - (x₀ + s₁ • v)) + q (z - (x₀ + s₂ • v)) :=
          hdiff ▸ map_sub_le_add q _ _
        rw [hz1, hz2, add_zero, map_smul_eq_mul, Real.norm_eq_abs] at hle
        linarith [mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) hv_pos]
      by_cases ha0 : q (a - (x₀ + (0 : ℝ) • v)) ≠ 0 ∧ q (b - (x₀ + (0 : ℝ) • v)) ≠ 0
      · exact ⟨0, le_rfl, by simp [hε],
          lt_of_le_of_ne (apply_nonneg _ _) ha0.1.symm,
          lt_of_le_of_ne (apply_nonneg _ _) ha0.2.symm⟩
      · by_cases ha1 : q (a - (x₀ + δ • v)) ≠ 0 ∧ q (b - (x₀ + δ • v)) ≠ 0
        · refine ⟨δ, hδ.le, ?_,
            lt_of_le_of_ne (apply_nonneg _ _) ha1.1.symm,
            lt_of_le_of_ne (apply_nonneg _ _) ha1.2.symm⟩
          have : δ * q v = ε / 3 := by dsimp [δ]; field_simp [hv_pos.ne']
          linarith
        · refine ⟨2 * δ, by positivity, ?_, ?_, ?_⟩
          · have : 2 * δ * q v = 2 * ε / 3 := by dsimp [δ]; field_simp [hv_pos.ne']
            linarith
          · refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm fun hz2 ↦ ?_)
            by_cases hza0 : q (a - (x₀ + (0 : ℝ) • v)) = 0
            · exact hnot_two a 0 (2 * δ) (by linarith) hza0 hz2
            · by_cases hza1 : q (a - (x₀ + δ • v)) = 0
              · exact hnot_two a δ (2 * δ) (by linarith) hza1 hz2
              · exact hnot_two b 0 δ (by linarith) (by tauto) (by tauto)
          · refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm fun hz2 ↦ ?_)
            by_cases hzb0 : q (b - (x₀ + (0 : ℝ) • v)) = 0
            · exact hnot_two b 0 (2 * δ) (by linarith) hzb0 hz2
            · by_cases hzb1 : q (b - (x₀ + δ • v)) = 0
              · exact hnot_two b δ (2 * δ) (by linarith) hzb1 hz2
              · exact hnot_two a 0 δ (by linarith) (by tauto) (by tauto)
    rcases hex_s with ⟨s, hs0, hsε, ha_pos', hb_pos'⟩
    let x₀' : X := x₀ + s • v
    have hq_shift : q (x₀' - x₀) < ε := by
      have : x₀' - x₀ = s • v := add_sub_cancel_left x₀ (s • v)
      rwa [this, map_smul_eq_mul, Real.norm_of_nonneg hs0]
    let R' : ℝ := R - ε
    have ha_R' : q (a - x₀') < R' := by
      have htri : q (a - x₀') ≤ q (a - x₀) + q (x₀ - x₀') :=
        (by abel : a - x₀' = (a - x₀) + (x₀ - x₀')) ▸ map_add_le_add q _ _
      have hsymm : q (x₀ - x₀') = q (x₀' - x₀) := by rw [← neg_sub, map_neg_eq_map]
      have hmin : min (R - q (a - x₀)) (R - q (b - x₀)) ≤ R - q (a - x₀) := min_le_left _ _
      dsimp [R', ε] at *; linarith
    have hb_R' : q (b - x₀') < R' := by
      have htri : q (b - x₀') ≤ q (b - x₀) + q (x₀ - x₀') :=
        (by abel : b - x₀' = (b - x₀) + (x₀ - x₀')) ▸ map_add_le_add q _ _
      have hsymm : q (x₀ - x₀') = q (x₀' - x₀) := by rw [← neg_sub, map_neg_eq_map]
      have hmin : min (R - q (a - x₀)) (R - q (b - x₀)) ≤ R - q (b - x₀) := min_le_right _ _
      dsimp [R', ε] at *; linarith
    obtain ⟨f, hfa, hffix⟩ := step2_ball q hq x₀' ha_R' ha_pos'
    obtain ⟨g, hgb, hgfix⟩ := step2_ball q hq x₀' hb_R' hb_pos'
    refine ⟨f.trans g.symm, ?_, fun x hx ↦ ?_⟩
    · change g.symm (f a) = b; rw [hfa, g.symm_apply_eq, hgb]
    · have hx' : R' ≤ q (x - x₀') := by
        have htri : q (x - x₀) ≤ q (x - x₀') + q (x₀' - x₀) :=
          (by abel : x - x₀ = (x - x₀') + (x₀' - x₀)) ▸ map_add_le_add q _ _
        dsimp [R']; linarith
      change g.symm (f x) = x; rw [hffix x hx', g.symm_apply_eq, hgfix x hx']

/-- **Local homogeneity on open connected sets**: for any open connected subset `C` of a real
polynormable space `X` and any `a, b ∈ C`, there exists a self-homeomorphism `h : X ≃ₜ X` such
that `h a = b` and `h x = x` for all `x ∉ C`. -/
theorem exists_homeomorph_apply_eq_compl_fixed {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [PolynormableSpace ℝ X] {C : Set X} (hCo : IsOpen C)
    (hCc : IsConnected C) {a b : X} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ h : X ≃ₜ X, h a = b ∧ ∀ x : X, x ∉ C → h x = x := by
  have : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup ℝ X
  have hnbhd : ∀ c ∈ C, ∃ B : Set X, IsOpen B ∧ c ∈ B ∧ B ⊆ C ∧
      ∀ y ∈ B, ∃ f : X ≃ₜ X, f c = y ∧ ∀ x : X, x ∉ C → f x = x := by
    intro c hcC
    have hsub_nhds : {v : X | c + v ∈ C} ∈ 𝓝 (0 : X) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hCo.mem_nhds hcC)
    obtain ⟨q, hq_cont, hq_sub⟩ :=
      (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp hsub_nhds
    let B : Set X := {z : X | q (z - c) < 1}
    have hB_open : IsOpen B :=
      isOpen_lt (hq_cont.comp (continuous_id.sub continuous_const)) continuous_const
    have hcB : c ∈ B := by simp [B]
    have hBC : B ⊆ C := fun z hz ↦ by
      have hzc : z - c ∈ q.ball 0 1 := by rw [Seminorm.mem_ball_zero]; exact hz
      simpa [add_sub_cancel] using hq_sub hzc
    refine ⟨B, hB_open, hcB, hBC, fun y hyB ↦ ?_⟩
    obtain ⟨f, hfc, hffix⟩ := step3_ball q hq_cont c hcB hyB
    exact ⟨f, hfc, fun x hxC ↦ hffix x (by by_contra! hlt; exact hxC (hBC hlt))⟩
  let O₁ : Set X := {y ∈ C | ∃ h : X ≃ₜ X, h a = y ∧ ∀ x : X, x ∉ C → h x = x}
  let O₂ : Set X := {y ∈ C | ¬ ∃ h : X ≃ₜ X, h a = y ∧ ∀ x : X, x ∉ C → h x = x}
  have hO₁_open : IsOpen O₁ := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨hcC, h₀, hh₀a, hh₀fix⟩
    obtain ⟨B, hB_open, hcB, hBC, hBf⟩ := hnbhd c hcC
    refine mem_of_superset (hB_open.mem_nhds hcB) fun y hyB ↦ ⟨hBC hyB, ?_⟩
    obtain ⟨f, hfc, hffix⟩ := hBf y hyB
    exact ⟨h₀.trans f, by change f (h₀ a) = y; rw [hh₀a, hfc],
      fun x hxC ↦ by change f (h₀ x) = x; rw [hh₀fix x hxC, hffix x hxC]⟩
  have hO₂_open : IsOpen O₂ := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨hcC, hnot⟩
    obtain ⟨B, hB_open, hcB, hBC, hBf⟩ := hnbhd c hcC
    refine mem_of_superset (hB_open.mem_nhds hcB) fun y hyB ↦ ⟨hBC hyB, ?_⟩
    rintro ⟨h₁, hh₁a, hh₁fix⟩
    obtain ⟨f, hfc, hffix⟩ := hBf y hyB
    exact hnot ⟨h₁.trans f.symm,
      by change f.symm (h₁ a) = c; rw [hh₁a, f.symm_apply_eq, hfc],
      fun x hxC ↦ by change f.symm (h₁ x) = x; rw [hh₁fix x hxC, f.symm_apply_eq, hffix x hxC]⟩
  by_contra hnot
  have hcov : C ⊆ O₁ ∪ O₂ := fun z hz ↦
    by_cases (fun h : ∃ f : X ≃ₜ X, f a = z ∧ ∀ x, x ∉ C → f x = x ↦ Or.inl ⟨hz, h⟩)
      (fun h ↦ Or.inr ⟨hz, h⟩)
  obtain ⟨_, _, hz₁, hz₂⟩ := hCc.isPreconnected O₁ O₂ hO₁_open hO₂_open hcov
    ⟨a, ha, ha, Homeomorph.refl X, rfl, fun _ _ ↦ rfl⟩ ⟨b, hb, hb, hnot⟩
  exact hz₂.2 hz₁.2

end OpenConnectedHomogeneity

/-! ### 4. Strong local multihomogeneity of open convex sets in dimension at least 3 -/

section TheoremMultihomogeneous

/-- Any three points `e 0 + τ • e 1 + τ^2 • e 2` at distinct scalars `τ₁, τ₂, τ₃` span all of
`{e 0, e 1, e 2}`, so if `e : Fin 3 → X` is `ℝ`-linearly independent, no `2`-generated subspace
`Submodule.span ℝ {u, w}` contains `e 0 + τ • e 1 + τ^2 • e 2` for three distinct scalars `τ`. -/
private lemma finite_moment_mem_span_pair {X : Type*} [AddCommGroup X] [Module ℝ X]
    {e : Fin 3 → X} (he : LinearIndependent ℝ e) (u w : X) :
    {τ : ℝ | e 0 + τ • e 1 + τ ^ 2 • e 2 ∈ Submodule.span ℝ ({u, w} : Set X)}.Finite := by
  let W : Submodule ℝ X := Submodule.span ℝ ({u, w} : Set X)
  let c : ℝ → X := fun τ ↦ e 0 + τ • e 1 + τ ^ 2 • e 2
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨τ₁, hτ₁⟩ := hinf.nonempty
  have hinf2 := hinf.sdiff (finite_singleton τ₁)
  obtain ⟨τ₂, hτ₂, hne12⟩ := hinf2.nonempty
  have hinf3 := hinf2.sdiff (finite_singleton τ₂)
  obtain ⟨τ₃, ⟨hτ₃, hne13⟩, hne23⟩ := hinf3.nonempty
  simp only [mem_singleton_iff] at hne12 hne13 hne23
  have hd12 : τ₂ - τ₁ ≠ 0 := sub_ne_zero.mpr hne12
  have hd13 : τ₃ - τ₁ ≠ 0 := sub_ne_zero.mpr hne13
  have hd23 : τ₃ - τ₂ ≠ 0 := sub_ne_zero.mpr hne23
  have hq_pair : ∀ {α β : ℝ}, c α ∈ W → c β ∈ W → α - β ≠ 0 → e 1 + (α + β) • e 2 ∈ W := by
    intro α β hα hβ hd
    have hsub : c α - c β ∈ W := W.sub_mem hα hβ
    have heq : (α - β)⁻¹ • (c α - c β) = e 1 + (α + β) • e 2 := by
      dsimp [c]
      have h1 : e 0 + α • e 1 + α ^ 2 • e 2 - (e 0 + β • e 1 + β ^ 2 • e 2) =
          (α - β) • e 1 + (α ^ 2 - β ^ 2) • e 2 := by rw [sub_smul, sub_smul]; abel
      rw [h1, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]; congr 1
      have : α ^ 2 - β ^ 2 = (α - β) * (α + β) := by ring
      rw [this, inv_mul_cancel_left₀ hd]
    exact heq ▸ W.smul_mem (α - β)⁻¹ hsub
  have hq1 := hq_pair hτ₂ hτ₁ hd12
  have hq2 := hq_pair hτ₃ hτ₁ hd13
  have he2 : e 2 ∈ W := by
    have hsub := W.sub_mem hq2 hq1
    have heq : (τ₃ - τ₂)⁻¹ • ((e 1 + (τ₃ + τ₁) • e 2) - (e 1 + (τ₂ + τ₁) • e 2)) = e 2 := by
      have h1 : (e 1 + (τ₃ + τ₁) • e 2) - (e 1 + (τ₂ + τ₁) • e 2) = (τ₃ - τ₂) • e 2 := by
        have : τ₃ - τ₂ = (τ₃ + τ₁) - (τ₂ + τ₁) := by ring
        rw [this, sub_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hd23, one_smul]
    exact heq ▸ W.smul_mem (τ₃ - τ₂)⁻¹ hsub
  have he1 : e 1 ∈ W := by
    simpa [add_sub_cancel_right] using W.sub_mem hq1 (W.smul_mem (τ₂ + τ₁) he2)
  have he0 : e 0 ∈ W := by
    have hsub := W.sub_mem hτ₁ (W.add_mem (W.smul_mem τ₁ he1) (W.smul_mem (τ₁ ^ 2) he2))
    exact (by dsimp [c]; abel : c τ₁ - (τ₁ • e 1 + τ₁ ^ 2 • e 2) = e 0) ▸ hsub
  let eW : Fin 3 → W := fun i ↦ ⟨e i, by fin_cases i; exacts [he0, he1, he2]⟩
  have heW : LinearIndependent ℝ eW := LinearIndependent.of_comp W.subtype he
  have h3_le : ((3 : ℕ) : Cardinal) ≤ Module.rank ℝ W := by
    simpa using heW.cardinal_lift_le_rank
  have hle_2 : Module.rank ℝ W ≤ ((2 : ℕ) : Cardinal) := by
    have hcard : Cardinal.mk ({u, w} : Set X) ≤ ((2 : ℕ) : Cardinal) :=
      Cardinal.mk_insert_le.trans (by simp; norm_num)
    exact (rank_span_le ({u, w} : Set X)).trans hcard
  have h32 : (3 : ℕ) ≤ 2 := Nat.cast_le.mp (h3_le.trans hle_2)
  omega

/-- If `p ∉ segment ℝ q₁ q₂`, `m - p ≠ 0`, `v ∉ span ℝ {m - p, q₂ - q₁}`, and
`v ∉ span ℝ {m - p, q₁ - p}`, then there is at most one `t > 0` for which
`segment ℝ p (m + t • v)` intersects `segment ℝ q₁ q₂`. -/
private lemma subsingleton_inter_segment_t {X : Type*} [AddCommGroup X] [Module ℝ X]
    {p m v q₁ q₂ : X} (hp_not : p ∉ segment ℝ q₁ q₂) (hmp : m - p ≠ 0)
    (hv_dir : v ∉ Submodule.span ℝ ({m - p, q₂ - q₁} : Set X))
    (hv_base : v ∉ Submodule.span ℝ ({m - p, q₁ - p} : Set X)) :
    {t : ℝ | 0 < t ∧ (segment ℝ p (m + t • v) ∩ segment ℝ q₁ q₂).Nonempty}.Subsingleton := by
  have mem_seg_iff : ∀ (x y z : X), z ∈ segment ℝ x y ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      z = x + s • (y - x) := by
    intro x y z; rw [segment_eq_image]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s, hs0, hs1, ?_⟩; change (1 - s) • x + s • y = x + s • (y - x)
      rw [sub_smul, one_smul, smul_sub]; abel
    · rintro ⟨s, hs0, hs1, rfl⟩
      refine ⟨s, ⟨hs0, hs1⟩, ?_⟩; change (1 - s) • x + s • y = x + s • (y - x)
      rw [sub_smul, one_smul, smul_sub]; abel
  rintro t₁ ⟨ht₁, z₁, hz₁_1, hz₁_2⟩ t₂ ⟨ht₂, z₂, hz₂_1, hz₂_2⟩
  rcases (mem_seg_iff p (m + t₁ • v) z₁).mp hz₁_1 with ⟨s₁, hs₁0, _, hzeq1⟩
  rcases (mem_seg_iff q₁ q₂ z₁).mp hz₁_2 with ⟨r₁, _, _, hreq1⟩
  rcases (mem_seg_iff p (m + t₂ • v) z₂).mp hz₂_1 with ⟨s₂, hs₂0, _, hzeq2⟩
  rcases (mem_seg_iff q₁ q₂ z₂).mp hz₂_2 with ⟨r₂, _, _, hreq2⟩
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁0 fun h0 ↦ hp_not <| by
    subst h0; simp only [zero_smul, add_zero] at hzeq1; exact hzeq1 ▸ hz₁_2
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂0 fun h0 ↦ hp_not <| by
    subst h0; simp only [zero_smul, add_zero] at hzeq2; exact hzeq2 ▸ hz₂_2
  have eq1 : s₁ • (m - p) + (s₁ * t₁) • v = (q₁ - p) + r₁ • (q₂ - q₁) := by
    have h12 : p + s₁ • (m + t₁ • v - p) = q₁ + r₁ • (q₂ - q₁) := hzeq1.symm.trans hreq1
    rw [(by abel : m + t₁ • v - p = (m - p) + t₁ • v), smul_add, smul_smul] at h12
    have hsub := congrArg (fun u ↦ u - p) h12
    rwa [(by abel : p + (s₁ • (m - p) + (s₁ * t₁) • v) - p = s₁ • (m - p) + (s₁ * t₁) • v),
      (by abel : q₁ + r₁ • (q₂ - q₁) - p = (q₁ - p) + r₁ • (q₂ - q₁))] at hsub
  have eq2 : s₂ • (m - p) + (s₂ * t₂) • v = (q₁ - p) + r₂ • (q₂ - q₁) := by
    have h12 : p + s₂ • (m + t₂ • v - p) = q₁ + r₂ • (q₂ - q₁) := hzeq2.symm.trans hreq2
    rw [(by abel : m + t₂ • v - p = (m - p) + t₂ • v), smul_add, smul_smul] at h12
    have hsub := congrArg (fun u ↦ u - p) h12
    rwa [(by abel : p + (s₂ • (m - p) + (s₂ * t₂) • v) - p = s₂ • (m - p) + (s₂ * t₂) • v),
      (by abel : q₁ + r₂ • (q₂ - q₁) - p = (q₁ - p) + r₂ • (q₂ - q₁))] at hsub
  have eq_diff : (s₁ * t₁ - s₂ * t₂) • v = (r₁ - r₂) • (q₂ - q₁) - (s₁ - s₂) • (m - p) := by
    have hsub := congrArg₂ (· - ·) eq1 eq2
    have hlhs : (s₁ • (m - p) + (s₁ * t₁) • v) - (s₂ • (m - p) + (s₂ * t₂) • v) =
        (s₁ - s₂) • (m - p) + (s₁ * t₁ - s₂ * t₂) • v := by rw [sub_smul, sub_smul]; abel
    have hrhs : (q₁ - p + r₁ • (q₂ - q₁)) - (q₁ - p + r₂ • (q₂ - q₁)) =
        (r₁ - r₂) • (q₂ - q₁) := by rw [sub_smul]; abel
    rw [hlhs, hrhs] at hsub
    simpa [add_sub_cancel_left] using congrArg (fun u ↦ u - (s₁ - s₂) • (m - p)) hsub
  have hst_eq : s₁ * t₁ = s₂ * t₂ := by
    by_contra hne
    have hne' : s₁ * t₁ - s₂ * t₂ ≠ 0 := sub_ne_zero.mpr hne
    apply hv_dir
    have hmem : (r₁ - r₂) • (q₂ - q₁) - (s₁ - s₂) • (m - p) ∈
        Submodule.span ℝ ({m - p, q₂ - q₁} : Set X) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hsmul := Submodule.smul_mem _ (s₁ * t₁ - s₂ * t₂)⁻¹ hmem
    rwa [← eq_diff, smul_smul, inv_mul_cancel₀ hne', one_smul] at hsmul
  have hlin : (s₁ - s₂) • (m - p) = (r₁ - r₂) • (q₂ - q₁) := by
    rw [sub_eq_zero.mpr hst_eq, zero_smul, eq_comm, sub_eq_zero] at eq_diff
    exact eq_diff.symm
  by_cases hs_eq : s₁ = s₂
  · rw [hs_eq] at hst_eq; exact mul_left_cancel₀ hs₂_pos.ne' hst_eq
  · exfalso
    by_cases hr_eq : r₁ = r₂
    · rw [hr_eq, sub_self, zero_smul] at hlin
      exact hmp ((smul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr hs_eq))
    · have hqp : q₂ - q₁ = ((s₁ - s₂) / (r₁ - r₂)) • (m - p) := by
        have := congrArg (fun u ↦ (r₁ - r₂)⁻¹ • u) hlin
        rw [smul_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr_eq), one_smul,
          inv_mul_eq_div] at this
        exact this.symm
      rw [hqp, smul_smul] at eq1
      have hv_mem : (s₁ * t₁) • v = (q₁ - p) + (r₁ * ((s₁ - s₂) / (r₁ - r₂)) - s₁) • (m - p) := by
        have hsub := congrArg (fun u ↦ u - s₁ • (m - p)) eq1
        rw [add_sub_cancel_left] at hsub
        rw [hsub, sub_smul]; abel
      apply hv_base
      have hmem : (q₁ - p) + (r₁ * ((s₁ - s₂) / (r₁ - r₂)) - s₁) • (m - p) ∈
          Submodule.span ℝ ({m - p, q₁ - p} : Set X) :=
        Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hpos : s₁ * t₁ ≠ 0 := (mul_pos hs₁_pos ht₁).ne'
      have hsmul := Submodule.smul_mem _ (s₁ * t₁)⁻¹ hmem
      rwa [← hv_mem, smul_smul, inv_mul_cancel₀ hpos, one_smul] at hsmul

/-- Constructing a single 2-segment path `segment ℝ p w ∪ segment ℝ w q` inside an open convex set
`D` avoiding a finite list of segments `segs`. -/
private lemma exists_two_segment_avoiding {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {e : Fin 3 → X} (he : LinearIndependent ℝ e)
    {D : Set X} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {p q : X} (hpD : p ∈ D) (hqD : q ∈ D) (hpq : p ≠ q)
    (segs : List (X × X)) (hp_segs : ∀ rq ∈ segs, p ∉ segment ℝ rq.1 rq.2)
    (hq_segs : ∀ rq ∈ segs, q ∉ segment ℝ rq.1 rq.2) :
    ∃ w ∈ D, (segment ℝ p w ∪ segment ℝ w q ⊆ D) ∧
      ∀ rq ∈ segs, Disjoint (segment ℝ p w ∪ segment ℝ w q) (segment ℝ rq.1 rq.2) := by
  let m : X := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hmD : m ∈ D := hDc hpD hqD (by norm_num) (by norm_num) (by norm_num)
  have hmp_ne : m - p ≠ 0 := by
    have : m - p = (1 / 2 : ℝ) • (q - p) := by dsimp [m]; rw [smul_sub]; module
    rw [this]; exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpq.symm)
  have hmq_ne : m - q ≠ 0 := by
    have : m - q = (-1 / 2 : ℝ) • (q - p) := by dsimp [m]; rw [smul_sub]; module
    rw [this]; exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hpq.symm)
  let c : ℝ → X := fun τ ↦ e 0 + τ • e 1 + τ ^ 2 • e 2
  have hbad_τ_fin :
      (⋃ rq ∈ segs,
        ({τ : ℝ | c τ ∈ Submodule.span ℝ ({m - p, rq.2 - rq.1} : Set X)} ∪
         {τ : ℝ | c τ ∈ Submodule.span ℝ ({m - p, rq.1 - p} : Set X)} ∪
         {τ : ℝ | c τ ∈ Submodule.span ℝ ({m - q, rq.2 - rq.1} : Set X)} ∪
         {τ : ℝ | c τ ∈ Submodule.span ℝ ({m - q, rq.1 - q} : Set X)})).Finite := by
    refine Finite.biUnion segs.finite_toSet fun rq _ ↦ ?_
    exact (((finite_moment_mem_span_pair he (m - p) (rq.2 - rq.1)).union
      (finite_moment_mem_span_pair he (m - p) (rq.1 - p))).union
      (finite_moment_mem_span_pair he (m - q) (rq.2 - rq.1))).union
      (finite_moment_mem_span_pair he (m - q) (rq.1 - q))
  obtain ⟨τ, -, hτ_good⟩ := (Set.infinite_univ.sdiff hbad_τ_fin).nonempty
  let v : X := c τ
  have hnhds0 : (fun t : ℝ ↦ m + t • v) ⁻¹' D ∈ 𝓝 (0 : ℝ) := by
    have hmem : D ∈ 𝓝 (m + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hDo.mem_nhds hmD
    have hcont : Continuous (fun t : ℝ ↦ m + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds hmem
  obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp hnhds0
  have hbad_t_fin :
      (⋃ rq ∈ segs,
        ({t : ℝ | 0 < t ∧ (segment ℝ p (m + t • v) ∩ segment ℝ rq.1 rq.2).Nonempty} ∪
         {t : ℝ | 0 < t ∧ (segment ℝ (m + t • v) q ∩ segment ℝ rq.1 rq.2).Nonempty})).Finite := by
    refine Finite.biUnion segs.finite_toSet fun rq hrq ↦ ?_
    have hv1 : v ∉ Submodule.span ℝ ({m - p, rq.2 - rq.1} : Set X) := fun h ↦
      hτ_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inl (Or.inl (Or.inl h))⟩)
    have hv2 : v ∉ Submodule.span ℝ ({m - p, rq.1 - p} : Set X) := fun h ↦
      hτ_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inl (Or.inl (Or.inr h))⟩)
    have hv3 : v ∉ Submodule.span ℝ ({m - q, rq.2 - rq.1} : Set X) := fun h ↦
      hτ_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inl (Or.inr h)⟩)
    have hv4 : v ∉ Submodule.span ℝ ({m - q, rq.1 - q} : Set X) := fun h ↦
      hτ_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inr h⟩)
    refine Finite.union (subsingleton_inter_segment_t (hp_segs rq hrq) hmp_ne hv1 hv2).finite ?_
    have heq_set : {t : ℝ | 0 < t ∧ (segment ℝ (m + t • v) q ∩ segment ℝ rq.1 rq.2).Nonempty} =
        {t : ℝ | 0 < t ∧ (segment ℝ q (m + t • v) ∩ segment ℝ rq.1 rq.2).Nonempty} := by
      ext t; simp only [mem_ofPred_eq, segment_symm ℝ (m + t • v) q]
    rw [heq_set]
    exact (subsingleton_inter_segment_t (hq_segs rq hrq) hmq_ne hv3 hv4).finite
  have hIoo_inf : (Ioo (0 : ℝ) ε).Infinite := Set.infinite_coe_iff.mp (Ioo.infinite hε)
  obtain ⟨t, ⟨ht0, htε⟩, ht_good⟩ := (hIoo_inf.sdiff hbad_t_fin).nonempty
  let w : X := m + t • v
  have hwD : w ∈ D :=
    hball_ε (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht0]; exact htε)
  refine ⟨w, hwD, union_subset (hDc.segment_subset hpD hwD) (hDc.segment_subset hwD hqD),
    fun rq hrq ↦ Disjoint.union_left ?_ ?_⟩
  · rw [Set.disjoint_iff_inter_eq_empty]
    by_contra! hne; exact ht_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inl ⟨ht0, hne⟩⟩)
  · rw [Set.disjoint_iff_inter_eq_empty]
    by_contra! hne; exact ht_good (mem_iUnion₂.mpr ⟨rq, hrq, Or.inr ⟨ht0, hne⟩⟩)

/-- Inductive construction of `k` pairwise disjoint 2-segment paths `P j` joining `a j` to `b' j`
inside `D j`, avoiding an arbitrary finite list `F` of extra points. -/
private lemma exists_disjoint_two_segment_paths {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {e : Fin 3 → X} (he : LinearIndependent ℝ e) :
    ∀ (k : ℕ) (D : Fin k → Set X) (a b' : Fin k → X) (F : List X),
      (∀ j, IsOpen (D j)) → (∀ j, Convex ℝ (D j)) →
      (∀ j, a j ∈ D j) → (∀ j, b' j ∈ D j) →
      Injective a → Injective b' → (∀ i j, a i ≠ b' j) →
      (∀ j, a j ∉ F) → (∀ j, b' j ∉ F) →
      ∃ w : Fin k → X,
        (∀ j, segment ℝ (a j) (w j) ∪ segment ℝ (w j) (b' j) ⊆ D j) ∧
        (∀ j, ∀ z ∈ F, z ∉ segment ℝ (a j) (w j) ∪ segment ℝ (w j) (b' j)) ∧
        Pairwise (fun i j ↦ Disjoint
          (segment ℝ (a i) (w i) ∪ segment ℝ (w i) (b' i))
          (segment ℝ (a j) (w j) ∪ segment ℝ (w j) (b' j))) := by
  intro k
  induction k with
  | zero =>
    intro D a b' F _ _ _ _ _ _ _ _ _
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro D a b' F hDo hDc haD hbD ha_inj hb_inj hab_ne haF hbF
    let F' : List X := a (Fin.last n) :: b' (Fin.last n) :: F
    have haF' : ∀ i : Fin n, a i.castSucc ∉ F' := by
      intro i hmem; simp only [F', List.mem_cons] at hmem
      rcases hmem with heq | heq | hF
      · exact Fin.castSucc_ne_last i (ha_inj heq)
      · exact hab_ne i.castSucc (Fin.last n) heq
      · exact haF i.castSucc hF
    have hbF' : ∀ i : Fin n, b' i.castSucc ∉ F' := by
      intro i hmem; simp only [F', List.mem_cons] at hmem
      rcases hmem with heq | heq | hF
      · exact hab_ne (Fin.last n) i.castSucc heq.symm
      · exact Fin.castSucc_ne_last i (hb_inj heq)
      · exact hbF i.castSucc hF
    obtain ⟨w₀, hw₀_sub, hw₀_F', hw₀_disj⟩ :=
      ih (fun i ↦ D i.castSucc) (fun i ↦ a i.castSucc) (fun i ↦ b' i.castSucc) F'
        (fun i ↦ hDo i.castSucc) (fun i ↦ hDc i.castSucc)
        (fun i ↦ haD i.castSucc) (fun i ↦ hbD i.castSucc)
        (ha_inj.comp (Fin.castSucc_injective n)) (hb_inj.comp (Fin.castSucc_injective n))
        (fun i j ↦ hab_ne i.castSucc j.castSucc) haF' hbF'
    let segs : List (X × X) :=
      (List.finRange n).map (fun i ↦ (a i.castSucc, w₀ i)) ++
      (List.finRange n).map (fun i ↦ (w₀ i, b' i.castSucc)) ++
      F.map (fun z ↦ (z, z))
    have ha_segs : ∀ rq ∈ segs, a (Fin.last n) ∉ segment ℝ rq.1 rq.2 := by
      intro rq hrq hmem; simp only [segs, List.mem_append, List.mem_map] at hrq
      rcases hrq with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨z, hzF, rfl⟩
      · exact hw₀_F' i (a (Fin.last n)) (by simp [F']) (Or.inl hmem)
      · exact hw₀_F' i (a (Fin.last n)) (by simp [F']) (Or.inr hmem)
      · rw [segment_same] at hmem; exact haF (Fin.last n) (mem_singleton_iff.mp hmem ▸ hzF)
    have hb_segs : ∀ rq ∈ segs, b' (Fin.last n) ∉ segment ℝ rq.1 rq.2 := by
      intro rq hrq hmem; simp only [segs, List.mem_append, List.mem_map] at hrq
      rcases hrq with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨z, hzF, rfl⟩
      · exact hw₀_F' i (b' (Fin.last n)) (by simp [F']) (Or.inl hmem)
      · exact hw₀_F' i (b' (Fin.last n)) (by simp [F']) (Or.inr hmem)
      · rw [segment_same] at hmem; exact hbF (Fin.last n) (mem_singleton_iff.mp hmem ▸ hzF)
    obtain ⟨w_last, _, hw_last_sub, hw_last_disj⟩ :=
      exists_two_segment_avoiding he (hDo (Fin.last n)) (hDc (Fin.last n))
        (haD (Fin.last n)) (hbD (Fin.last n)) (hab_ne (Fin.last n) (Fin.last n))
        segs ha_segs hb_segs
    let w : Fin (n + 1) → X := Fin.snoc w₀ w_last
    refine ⟨w, fun j ↦ ?_, fun j z hzF hz_mem ↦ ?_, fun i j hij ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa [w] using hw_last_sub
      | cast i => simpa [w] using hw₀_sub i
    · induction j using Fin.lastCases with
      | last =>
        simp only [w, Fin.snoc_last] at hz_mem
        have hd := hw_last_disj (z, z) (by simp [segs, hzF])
        rw [segment_same, disjoint_singleton_right] at hd; exact hd hz_mem
      | cast i =>
        simp only [w, Fin.snoc_castSucc] at hz_mem
        exact hw₀_F' i z (by simp [F', hzF]) hz_mem
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j₀ =>
          simp only [w, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hw_last_disj (a j₀.castSucc, w₀ j₀) (by
            simp only [segs, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl ⟨j₀, List.mem_finRange j₀, rfl⟩))).union_right
            (hw_last_disj (w₀ j₀, b' j₀.castSucc) (by
              simp only [segs, List.mem_append, List.mem_map]
              exact Or.inl (Or.inr ⟨j₀, List.mem_finRange j₀, rfl⟩)))
      | cast i₀ =>
        induction j using Fin.lastCases with
        | last =>
          simp only [w, Fin.snoc_last, Fin.snoc_castSucc]
          exact ((hw_last_disj (a i₀.castSucc, w₀ i₀) (by
            simp only [segs, List.mem_append, List.mem_map]
            exact Or.inl (Or.inl ⟨i₀, List.mem_finRange i₀, rfl⟩))).union_right
            (hw_last_disj (w₀ i₀, b' i₀.castSucc) (by
              simp only [segs, List.mem_append, List.mem_map]
              exact Or.inl (Or.inr ⟨i₀, List.mem_finRange i₀, rfl⟩)))).symm
        | cast j₀ =>
          simp only [w, Fin.snoc_castSucc]
          exact hw₀_disj (fun h ↦ hij (congrArg Fin.castSucc h))

/-- In a Hausdorff polynormable space, if `K₁, K₂` are disjoint compact sets, there exists `W ∈ 𝓝 0`
such that `Disjoint (K₁ + W) (K₂ + W)`. -/
private lemma exists_nhds_zero_disjoint_add_compact {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [PolynormableSpace ℝ X] [T2Space X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ W ∈ 𝓝 (0 : X), Disjoint (K₁ + W) (K₂ + W) := by
  have : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup ℝ X
  obtain ⟨V, hV_nhds, hKV⟩ :=
    compact_open_separated_add_right hK₁ hK₂.isClosed.isOpen_compl (disjoint_left.mp hdisj)
  obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp hV_nhds
  let W : Set X := {z : X | q z < 1 / 2}
  have hW_nhds : W ∈ 𝓝 (0 : X) :=
    (isOpen_lt hq_cont continuous_const).mem_nhds (by simp)
  refine ⟨W, hW_nhds, disjoint_left.mpr ?_⟩
  rintro _ ⟨x₁, hx₁, w₁, hw₁, rfl⟩ ⟨x₂, hx₂, w₂, hw₂, heq⟩
  have heq' : x₂ + w₂ = x₁ + w₁ := heq
  have hdiff : x₂ = x₁ + (w₁ - w₂) := by
    calc x₂ = (x₂ + w₂) - w₂ := by abel
      _ = (x₁ + w₁) - w₂ := by rw [heq']
      _ = x₁ + (w₁ - w₂) := by abel
  have hmemV : w₁ - w₂ ∈ V := by
    apply hq_sub
    rw [Seminorm.mem_ball_zero]
    have h1 : q w₁ < 1 / 2 := hw₁
    have h2 : q w₂ < 1 / 2 := hw₂
    have htri := map_sub_le_add q w₁ w₂
    linarith
  exact (hKV ⟨x₁, hx₁, w₁ - w₂, hmemV, hdiff.symm⟩) hx₂

/-- Finite composition of self-homeomorphisms supported in pairwise disjoint sets `S j`. -/
private lemma compose_disjoint_homeomorphs {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) (S : Fin k → Set X) (g : Fin k → (X ≃ₜ X)),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
      (∀ j, ∀ x, x ∉ S j → g j x = x) →
      ∃ G : X ≃ₜ X,
        (∀ j, ∀ x ∈ S j, G x = g j x) ∧
        (∀ x, x ∉ ⋃ j, S j → G x = x) := by
  intro k
  induction k with
  | zero =>
    intro S g _ _
    exact ⟨Homeomorph.refl X, fun j ↦ Fin.elim0 j, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro S g hdisj hfix
    obtain ⟨G₀, hG₀_in, hG₀_out⟩ := ih (fun i ↦ S i.castSucc) (fun i ↦ g i.castSucc)
      (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.castSucc_injective n h)))
      (fun i x hx ↦ hfix i.castSucc x hx)
    have hmem_in : ∀ j : Fin (n + 1), ∀ x ∈ S j, g j x ∈ S j := by
      intro j x hx; by_contra hgx
      have hmov : g j (g j x) = g j x := hfix j (g j x) hgx
      have heq : g j x = x := (g j).injective hmov
      exact hgx (heq.symm ▸ hx)
    refine ⟨G₀.trans (g (Fin.last n)), fun j x hx ↦ ?_, fun x hx ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        change g (Fin.last n) (G₀ x) = g (Fin.last n) x
        have hx_out : x ∉ ⋃ i : Fin n, S i.castSucc := fun hmem ↦ by
          rcases mem_iUnion.mp hmem with ⟨i, hi⟩
          exact disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) hi hx
        rw [hG₀_out x hx_out]
      | cast i =>
        change g (Fin.last n) (G₀ x) = g i.castSucc x
        rw [hG₀_in i x hx]
        exact hfix (Fin.last n) _
          (disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) (hmem_in i.castSucc x hx))
    · change g (Fin.last n) (G₀ x) = x
      rw [hG₀_out x (fun hmem ↦ by
            rcases mem_iUnion.mp hmem with ⟨i, hi⟩; exact hx (mem_iUnion.mpr ⟨i.castSucc, hi⟩)),
          hfix (Fin.last n) x (fun hmem ↦ hx (mem_iUnion.mpr ⟨Fin.last n, hmem⟩))]

private lemma isCompact_segment_real {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] (x y : X) :
    IsCompact (segment ℝ x y) := by
  rw [← Path.range_segment x y]
  exact isCompact_range (Path.segment x y).continuous

/-- **Strong local multihomogeneity of open convex sets in dimension at least `3`**: every open
convex subset `C` of a Hausdorff real locally convex space `X` of real dimension at least `3` is
strongly locally multihomogeneous. -/
theorem isStronglyLocallyMultihomogeneous_open_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℝ X] [T2Space X]
    (hrank : 3 ≤ Module.rank ℝ X) {C : Set X} (hCo : IsOpen C) (hCc : Convex ℝ C) :
    IsStronglyLocallyMultihomogeneous C := by
  obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (n := 3) (by exact_mod_cast hrank)
  intro V_C hV_C
  rw [uniformity_setCoe, mem_comap] at hV_C
  rcases hV_C with ⟨V_ent, hV_ent, hV_sub⟩
  have hnhds_basis := (𝓝 (0 : X)).basis_sets.uniformity_of_nhds_zero
  obtain ⟨V₀, hV₀, hV₀_ent⟩ := hnhds_basis.mem_iff.mp hV_ent
  obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp hV₀
  let U₀ : Set X := {x : X | q x < 1 / 5}
  have hU₀_open : IsOpen U₀ := isOpen_lt hq_cont continuous_const
  have h0U₀ : (0 : X) ∈ U₀ := by simp [U₀]
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : X) := hU₀_open.mem_nhds h0U₀
  have hU₀_conv : Convex ℝ U₀ := by
    have heq : U₀ = Seminorm.ball q 0 (1 / 5) := by
      ext z; rw [Seminorm.mem_ball_zero]; rfl
    exact heq ▸ Seminorm.convex_ball q 0 (1 / 5)
  let U_C : Set (C × C) := {p : C × C | (p.2 : X) - (p.1 : X) ∈ U₀}
  have hU_C_mem : U_C ∈ 𝓤 C := by
    rw [uniformity_setCoe]
    exact mem_comap.mpr ⟨{p : X × X | p.2 - p.1 ∈ U₀},
      hnhds_basis.mem_iff.mpr ⟨U₀, hU₀_nhds, Subset.rfl⟩, Subset.rfl⟩
  have hU_C_sub : U_C ⊆ V_C := by
    rintro ⟨x, y⟩ hxy
    apply hV_sub
    change ((x : X), (y : X)) ∈ V_ent
    apply hV₀_ent
    change (y : X) - (x : X) ∈ V₀
    apply hq_sub
    rw [Seminorm.mem_ball_zero]
    have hlt : q ((y : X) - (x : X)) < 1 / 5 := hxy
    linarith
  refine ⟨U_C, hU_C_mem, hU_C_sub, fun k _hk a b ha hb hab ↦ ?_⟩
  let D : Fin k → Set X := fun j ↦ ({(a j : X)} + U₀) ∩ C
  have hD_eq : ∀ j : Fin k, ∀ z : C,
      z ∈ SetRel.ball (SetRel.inv U_C) (a j) ↔ (z : X) ∈ D j := by
    intro j z
    simp only [SetRel.mem_ball, SetRel.mem_inv, U_C, mem_ofPred_eq, D, mem_inter_iff, z.2,
      and_true]
    constructor
    · intro h
      refine ⟨(a j : X), rfl, (z : X) - (a j : X), h, ?_⟩
      change (a j : X) + ((z : X) - (a j : X)) = (z : X)
      abel
    · rintro ⟨_, rfl, u, hu, heq⟩
      have heq' : (a j : X) + u = (z : X) := heq
      have hsub : (z : X) - (a j : X) = u := by rw [← heq']; abel
      rwa [hsub]
  have hD_open : ∀ j, IsOpen (D j) := fun j ↦ (hU₀_open.add_left).inter hCo
  have hD_conv : ∀ j, Convex ℝ (D j) := fun j ↦
    ((convex_singleton (a j : X)).add hU₀_conv).inter hCc
  have haD : ∀ j, (a j : X) ∈ D j := fun j ↦
    ⟨⟨(a j : X), rfl, 0, h0U₀, add_zero _⟩, (a j).2⟩
  have hbD : ∀ j, (b j : X) ∈ D j := fun j ↦ (hD_eq j (b j)).mp (hab j)
  have hsep_pair : ∀ p : {p : Fin k × Fin k // p.1 ≠ p.2},
      ∃ W ∈ 𝓝 (0 : X), Disjoint ({(b p.1.1 : X)} + W) ({(b p.1.2 : X)} + W) := fun p ↦ by
    have hne : (b p.1.1 : X) ≠ (b p.1.2 : X) := fun h ↦ p.2 (hb (Subtype.ext h))
    exact exists_nhds_zero_disjoint_add_compact isCompact_singleton isCompact_singleton
      (disjoint_singleton.mpr hne)
  choose W_sep hW_sep_nhds hW_sep_disj using hsep_pair
  have hU'_target : U₀ ∩ (⋂ j : Fin k, {v : X | (b j : X) + v ∈ D j}) ∩
      (⋂ p : {p : Fin k × Fin k // p.1 ≠ p.2}, W_sep p) ∈ 𝓝 (0 : X) := by
    refine inter_mem (inter_mem hU₀_nhds (iInter_mem.mpr fun j ↦ ?_)) (iInter_mem.mpr hW_sep_nhds)
    exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using (hD_open j).mem_nhds (hbD j))
  obtain ⟨q', hq'_cont, hq'_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp hU'_target
  let U' : Set X := Seminorm.ball q' 0 1
  have hU'_open : IsOpen U' := by
    have heq : U' = {x : X | q' x < 1} := by ext z; rw [Seminorm.mem_ball_zero]; rfl
    exact heq ▸ isOpen_lt hq'_cont continuous_const
  have hU'_conv : Convex ℝ U' := Seminorm.convex_ball q' 0 1
  have h0U' : (0 : X) ∈ U' := by simp [U']
  have hU'_sub_U₀ : U' ⊆ U₀ := fun z hz ↦ ((hq'_sub hz).1).1
  let B_ball : Fin k → Set X := fun j ↦ {(b j : X)} + U'
  have hbU'_sub_D : ∀ j : Fin k, B_ball j ⊆ D j := by
    rintro j _ ⟨_, rfl, v, hv, rfl⟩
    exact mem_iInter.mp ((hq'_sub hv).1).2 j
  have hbU'_disj : Pairwise (fun i j : Fin k ↦ Disjoint (B_ball i) (B_ball j)) :=
    fun i j hij ↦ (hW_sep_disj ⟨(i, j), hij⟩).mono
      (add_subset_add_left fun _ hz ↦ mem_iInter.mp (hq'_sub hz).2 ⟨(i, j), hij⟩)
      (add_subset_add_left fun _ hz ↦ mem_iInter.mp (hq'_sub hz).2 ⟨(i, j), hij⟩)
  have he0_ne : e 0 ≠ 0 := he.ne_zero 0
  have hb'_ex : ∀ j : Fin k, ∃ y ∈ B_ball j, ∀ i : Fin k, y ≠ (a i : X) := by
    intro j
    have hnhds : (fun t : ℝ ↦ t • e 0) ⁻¹' U' ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hU'_open.mem_nhds h0U')
    obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp hnhds
    have hbad_fin : (⋃ i : Fin k, {t : ℝ | (b j : X) + t • e 0 = (a i : X)}).Finite := by
      refine Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
      have hdiff : (t₁ - t₂) • e 0 = 0 := by
        rw [sub_smul]
        simpa [add_sub_add_left_eq_sub, sub_self] using congrArg₂ (· - ·) ht₁ ht₂
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right he0_ne)
    have hIoo_inf : (Ioo (0 : ℝ) δ).Infinite := Set.infinite_coe_iff.mp (Ioo.infinite hδ)
    obtain ⟨t, ⟨ht0, htδ⟩, ht_good⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
    have htU' : t • e 0 ∈ U' :=
      hball_δ (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht0]; exact htδ)
    exact ⟨(b j : X) + t • e 0, ⟨(b j : X), rfl, t • e 0, htU', rfl⟩,
      fun i heq ↦ ht_good (mem_iUnion.mpr ⟨i, heq⟩)⟩
  choose b' hb'_mem hb'_ne_a using hb'_ex
  have hb'_inj : Injective b' := fun i j hij ↦ by
    by_contra hne; exact disjoint_left.mp (hbU'_disj hne) (hb'_mem i) (hij ▸ hb'_mem j)
  obtain ⟨w, hw_sub, -, hw_disj⟩ := exists_disjoint_two_segment_paths he k D
    (fun j ↦ (a j : X)) b' [] hD_open hD_conv haD (fun j ↦ hbU'_sub_D j (hb'_mem j))
    (Subtype.val_injective.comp ha) hb'_inj (fun i j h ↦ hb'_ne_a j i h.symm) (by simp) (by simp)
  let P : Fin k → Set X := fun j ↦ segment ℝ (a j : X) (w j) ∪ segment ℝ (w j) (b' j)
  have hP_compact : ∀ j, IsCompact (P j) := fun j ↦
    (isCompact_segment_real (a j : X) (w j)).union (isCompact_segment_real (w j) (b' j))
  have hP_conn : ∀ j, IsConnected (P j) := fun j ↦
    IsConnected.union ⟨w j, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
      ((convex_segment (a j : X) (w j)).isConnected ⟨(a j : X), left_mem_segment ℝ _ _⟩)
      ((convex_segment (w j) (b' j)).isConnected ⟨w j, left_mem_segment ℝ _ _⟩)
  choose W_in hW_in_nhds hW_in_sub using fun j : Fin k ↦
    compact_open_separated_add_right (hP_compact j) (hD_open j) (hw_sub j)
  choose W_psep hW_psep_nhds hW_psep_disj using fun p : {p : Fin k × Fin k // p.1 ≠ p.2} ↦
    exists_nhds_zero_disjoint_add_compact (hP_compact p.1.1) (hP_compact p.1.2) (hw_disj p.2)
  obtain ⟨qZ, hqZ_cont, hqZ_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ X).mem_iff.mp
    (inter_mem (iInter_mem.mpr hW_in_nhds) (iInter_mem.mpr hW_psep_nhds))
  let Z : Set X := Seminorm.ball qZ 0 1
  have hZ_open : IsOpen Z := by
    have heq : Z = {x : X | qZ x < 1} := by ext z; rw [Seminorm.mem_ball_zero]; rfl
    exact heq ▸ isOpen_lt hqZ_cont continuous_const
  have h0Z : (0 : X) ∈ Z := by simp [Z]
  have hZ_conv : Convex ℝ Z := Seminorm.convex_ball qZ 0 1
  let C_tube : Fin k → Set X := fun j ↦ P j + Z
  have hC_conn : ∀ j, IsConnected (C_tube j) := by
    intro j
    have heq : C_tube j = (fun p : X × X ↦ p.1 + p.2) '' (P j ×ˢ Z) := by
      ext z; simp only [C_tube, Set.mem_add, mem_image, Prod.exists, mem_prod]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩,
        fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
    rw [heq]
    exact ((hP_conn j).prod (hZ_conv.isConnected ⟨0, h0Z⟩)).image _ continuous_add.continuousOn
  have hC_sub_D : ∀ j, C_tube j ⊆ D j := fun j ↦
    (add_subset_add_left (fun _ hz ↦ mem_iInter.mp (hqZ_sub hz).1 j)).trans (hW_in_sub j)
  have hC_disj : Pairwise (fun i j ↦ Disjoint (C_tube i) (C_tube j)) := fun i j hij ↦
    (hW_psep_disj ⟨(i, j), hij⟩).mono
      (add_subset_add_left fun _ hz ↦ mem_iInter.mp (hqZ_sub hz).2 ⟨(i, j), hij⟩)
      (add_subset_add_left fun _ hz ↦ mem_iInter.mp (hqZ_sub hz).2 ⟨(i, j), hij⟩)
  have ha_in_tube : ∀ j, (a j : X) ∈ C_tube j := fun j ↦
    ⟨(a j : X), Or.inl (left_mem_segment ℝ _ _), 0, h0Z, add_zero _⟩
  have hb'_in_tube : ∀ j, b' j ∈ C_tube j := fun j ↦
    ⟨b' j, Or.inr (right_mem_segment ℝ _ _), 0, h0Z, add_zero _⟩
  choose g_step hg_ab' hg_fix using fun j : Fin k ↦
    exists_homeomorph_apply_eq_compl_fixed (hZ_open.add_left) (hC_conn j)
      (ha_in_tube j) (hb'_in_tube j)
  obtain ⟨g_tot, hg_tot_in, hg_tot_out⟩ :=
    compose_disjoint_homeomorphs k C_tube g_step hC_disj hg_fix
  have hb_in_B : ∀ j, (b j : X) ∈ B_ball j := fun j ↦ ⟨(b j : X), rfl, 0, h0U', add_zero _⟩
  choose f_step hf_b'b hf_fix using fun j : Fin k ↦
    exists_homeomorph_apply_eq_compl_fixed (hU'_open.add_left)
      (((convex_singleton (b j : X)).add hU'_conv).isConnected ⟨(b j : X), hb_in_B j⟩)
      (hb'_mem j) (hb_in_B j)
  obtain ⟨f_tot, hf_tot_in, hf_tot_out⟩ :=
    compose_disjoint_homeomorphs k B_ball f_step hbU'_disj hf_fix
  let H : X ≃ₜ X := g_tot.trans f_tot
  have hg_fix_D : ∀ x : X, x ∉ ⋃ j, D j → g_tot x = x := fun x hx ↦
    hg_tot_out x fun hmem ↦ hx (iUnion_mono hC_sub_D hmem)
  have hf_fix_D : ∀ x : X, x ∉ ⋃ j, D j → f_tot x = x := fun x hx ↦
    hf_tot_out x fun hmem ↦ hx (iUnion_mono hbU'_sub_D hmem)
  have hH_rist : H ∈ Homeomorph.rigidStabilizer C := by
    rw [Homeomorph.mem_rigidStabilizer_iff]
    intro x hxC
    have hxD : x ∉ ⋃ j, D j := fun hmem ↦ hxC (iUnion_subset (fun _ ↦ inter_subset_right) hmem)
    change f_tot (g_tot x) = x
    rw [hg_fix_D x hxD, hf_fix_D x hxD]
  let h : C ≃ₜ C := Homeomorph.rigidStabilizerRestrictMonoidHom C ⟨H, hH_rist⟩
  have hh_coe : ∀ z : C, (h z : X) = f_tot (g_tot z.1) := fun z ↦
    Homeomorph.coe_rigidStabilizerRestrictMonoidHom_apply C ⟨H, hH_rist⟩ z
  have hq_g_diff : ∀ x : X, q (g_tot x - x) < 2 / 5 := by
    intro x
    by_cases hx : x ∈ ⋃ j, C_tube j
    · rcases mem_iUnion.mp hx with ⟨j, hxj⟩
      rw [hg_tot_in j x hxj]
      have hgj_in : g_step j x ∈ C_tube j := by
        by_contra hnot
        have hmov : g_step j (g_step j x) = g_step j x := hg_fix j _ hnot
        have heq : g_step j x = x := (g_step j).injective hmov
        exact hnot (heq.symm ▸ hxj)
      rcases (hC_sub_D j hxj).1 with ⟨_, rfl, u₁, hu₁, heq₁⟩
      rcases (hC_sub_D j hgj_in).1 with ⟨_, rfl, u₂, hu₂, heq₂⟩
      have heq₁' : (a j : X) + u₁ = x := heq₁
      have heq₂' : (a j : X) + u₂ = g_step j x := heq₂
      have hdiff : g_step j x - x = u₂ - u₁ := by
        calc g_step j x - x = ((a j : X) + u₂) - x := by rw [heq₂']
          _ = ((a j : X) + u₂) - ((a j : X) + u₁) := by rw [heq₁']
          _ = u₂ - u₁ := by abel
      have htri := map_sub_le_add q u₂ u₁
      have h1 : q u₁ < 1 / 5 := hu₁; have h2 : q u₂ < 1 / 5 := hu₂
      rw [hdiff]; linarith
    · rw [hg_tot_out x hx, sub_self, map_zero]; norm_num
  have hq_f_diff : ∀ x : X, q (f_tot x - x) < 2 / 5 := by
    intro x
    by_cases hx : x ∈ ⋃ j, B_ball j
    · rcases mem_iUnion.mp hx with ⟨j, hxj⟩
      rw [hf_tot_in j x hxj]
      have hfj_in : f_step j x ∈ B_ball j := by
        by_contra hnot
        have hmov : f_step j (f_step j x) = f_step j x := hf_fix j _ hnot
        have heq : f_step j x = x := (f_step j).injective hmov
        exact hnot (heq.symm ▸ hxj)
      rcases hxj with ⟨_, rfl, u₁, hu₁, heq₁⟩
      rcases hfj_in with ⟨_, rfl, u₂, hu₂, heq₂⟩
      have heq₁' : (b j : X) + u₁ = x := heq₁
      have heq₂' : (b j : X) + u₂ = f_step j x := heq₂
      have hdiff : f_step j x - x = u₂ - u₁ := by
        calc f_step j x - x = ((b j : X) + u₂) - x := by rw [heq₂']
          _ = ((b j : X) + u₂) - ((b j : X) + u₁) := by rw [heq₁']
          _ = u₂ - u₁ := by abel
      have htri := map_sub_le_add q u₂ u₁
      have h1 : q u₁ < 1 / 5 := hU'_sub_U₀ hu₁; have h2 : q u₂ < 1 / 5 := hU'_sub_U₀ hu₂
      rw [hdiff]; linarith
    · rw [hf_tot_out x hx, sub_self, map_zero]; norm_num
  refine ⟨h, fun j ↦ ?_, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · apply Subtype.ext; rw [hh_coe]
    rw [hg_tot_in j (a j : X) (ha_in_tube j), hg_ab' j, hf_tot_in j (b' j) (hb'_mem j), hf_b'b j]
  · rintro _ ⟨z, hz, rfl⟩
    apply hV_sub
    change ((a j : X), (h z : X)) ∈ V_ent
    apply hV₀_ent
    change (h z : X) - (a j : X) ∈ V₀
    apply hq_sub; rw [Seminorm.mem_ball_zero, hh_coe]
    have hza : q ((z : X) - (a j : X)) < 1 / 5 := hz
    have hsplit : f_tot (g_tot z.1) - (a j : X) =
        (f_tot (g_tot z.1) - g_tot z.1) + ((g_tot z.1 - z.1) + (z.1 - (a j : X))) := by abel
    have htri1 := map_add_le_add q (f_tot (g_tot z.1) - g_tot z.1)
      ((g_tot z.1 - z.1) + (z.1 - (a j : X)))
    have htri2 := map_add_le_add q (g_tot z.1 - z.1) (z.1 - (a j : X))
    have hf_lt := hq_f_diff (g_tot z.1); have hg_lt := hq_g_diff z.1
    rw [hsplit]; linarith
  · apply Subtype.ext; rw [hh_coe]
    have hzD : (z : X) ∉ ⋃ j, D j := fun hmem ↦ by
      rcases mem_iUnion.mp hmem with ⟨j, hj⟩
      exact hz (mem_iUnion.mpr ⟨j, (hD_eq j z).mpr hj⟩)
    rw [hg_fix_D z.1 hzD, hf_fix_D z.1 hzD]

end TheoremMultihomogeneous

end Papers.arxiv_2403_02843
