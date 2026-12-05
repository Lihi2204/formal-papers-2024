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

public import Papers.arxiv_2403_02843.ShadowingCompleteness
public import Papers.arxiv_2403_02843.UniformStability

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Topological Stability and Shadowing for Operators on Locally Convex Spaces

This module formalizes operator topological stability on topological vector spaces, its equivalence
with Walters uniform-space topological stability, hyperbolicity of topologically stable invertible
operators on the real line, finite shadowing and strict periodic shadowing of topologically stable
operators on arbitrary Hausdorff locally convex spaces, chain-recurrent dynamical consequences, the
Banach-space two-sided shadowing corollary, and the failure of topological stability without
sequential completeness under standard Lean axioms, following Nilson C. Bernardes,
Blas M. Caraballo, Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

## Main declarations

- **Operator topological stability and uniform-space bridges**:
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS`,
  `Papers.arxiv_2403_02843.isTopologicallyStableTVS_iff_uniform`,
  `Papers.arxiv_2403_02843.hasFiniteShadowingTVS_iff_uniform`,
  `Papers.arxiv_2403_02843.hasStrictPeriodicShadowingTVS_iff_uniform`.
- **One-dimensional real hyperbolicity**:
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.hasTrivialHyperbolicSplitting_real`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.isHyperbolic_real`.
- **Finite and strict periodic shadowing on locally convex spaces**:
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.shadowing`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.hasFiniteShadowingTVS`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.hasStrictPeriodicShadowingTVS`.
- **Chain-recurrent, Banach-space, and incompleteness consequences**:
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.periodicShadowing_consequences`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.shadowing_banach`,
  `Papers.arxiv_2403_02843.IsTopologicallyStableTVS.hasShadowingTVS_banach`,
  `Papers.arxiv_2403_02843.not_isTopologicallyStableTVS_counterexShift`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 3, lines 899–935,
1385–1388, and 1642–1647):
- Operator topological stability and uniform-space agreement (lines 904–914, Definition 22):
  `IsTopologicallyStableTVS`, `isTopologicallyStableTVS_iff_uniform`.
- Theorem 13 (`\label{TSO-FSP}`, lines 899–902 and 1385–1388):
  `IsTopologicallyStableTVS.isHyperbolic_real`, `IsTopologicallyStableTVS.shadowing`,
  `IsTopologicallyStableTVS.hasFiniteShadowingTVS`,
  `IsTopologicallyStableTVS.hasStrictPeriodicShadowingTVS`.
- Corollary 14 (lines 918–926): `IsTopologicallyStableTVS.periodicShadowing_consequences`.
- Corollary 15 (`\label{TSO-FSP-Cor}`, lines 931–934):
  `IsTopologicallyStableTVS.shadowing_banach`, `IsTopologicallyStableTVS.hasShadowingTVS_banach`.
- Remark 31 (lines 1642–1647): `not_isTopologicallyStableTVS_counterexShift`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped Cardinal Pointwise SetRel Uniformity ENNReal

namespace Papers.arxiv_2403_02843

/-! ### 1. Operator topological stability and uniform-space bridges -/

section DefsAndBridges

/-- An invertible continuous linear operator `T : X ≃L[𝕜] X` on a topological module `X` is
**topologically stable** if for every `0`-neighborhood `V ∈ 𝓝 0`, there exists `U ∈ 𝓝 0` such that
for every homeomorphism `S : X ≃ₜ X` satisfying `T x - S x ∈ U` for all `x : X`, there exists a
continuous map `φ : C(X, X)` with `T ∘ φ = φ ∘ S` and `φ x - x ∈ V` for all `x : X`. -/
def IsTopologicallyStableTVS {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) : Prop :=
  ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ S : X ≃ₜ X, (∀ x : X, T x - S x ∈ U) →
    ∃ φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧ (∀ x : X, φ x - x ∈ V)

/-- Propositional equality unfolding `IsTopologicallyStableTVS`. -/
theorem isTopologicallyStableTVS_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) :
    IsTopologicallyStableTVS T =
      (∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ S : X ≃ₜ X, (∀ x : X, T x - S x ∈ U) →
        ∃ φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧ (∀ x : X, φ x - x ∈ V)) := by rfl

/-- Equivalence characterizing `IsTopologicallyStableTVS`. -/
@[simp, grind =]
theorem isTopologicallyStableTVS_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X ≃L[𝕜] X} :
    IsTopologicallyStableTVS T ↔
      ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ S : X ≃ₜ X, (∀ x : X, T x - S x ∈ U) →
        ∃ φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧ (∀ x : X, φ x - x ∈ V) := by rfl

private lemma neg_mem_nhds_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) : -U ∈ 𝓝 (0 : X) := by
  have h1 : (fun x : X ↦ -x) ⁻¹' U ∈ 𝓝 (0 : X) :=
    continuous_neg.continuousAt (by simpa using hU)
  exact h1

private lemma mem_uniformity_iff_nhds_zero {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] {W : Set (X × X)} :
    W ∈ 𝓤 X ↔ ∃ V ∈ 𝓝 (0 : X), {p : X × X | p.2 - p.1 ∈ V} ⊆ W := by
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap]; rfl

private lemma entourage_of_nhds_zero_mem {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] {V : Set X} (hV : V ∈ 𝓝 (0 : X)) :
    {p : X × X | p.2 - p.1 ∈ V} ∈ 𝓤 X :=
  mem_uniformity_iff_nhds_zero.mpr ⟨V, hV, Subset.rfl⟩

private lemma entourage_sub_left_mem {X : Type*} [AddCommGroup X] [UniformSpace X]
    [IsUniformAddGroup X] {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    {p : X × X | p.1 - p.2 ∈ U} ∈ 𝓤 X := by
  refine Filter.mem_of_superset (entourage_of_nhds_zero_mem (neg_mem_nhds_zero hU)) fun p hp ↦ ?_
  have h1 : -(p.2 - p.1) ∈ U := Set.mem_neg.mp hp
  rwa [neg_sub] at h1

/-- On a uniform additive group, operator topological stability `IsTopologicallyStableTVS T` agrees
with Walters uniform-space topological stability `IsTopologicallyStableUniform T.toHomeomorph`. -/
theorem isTopologicallyStableTVS_iff_uniform {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] (T : X ≃L[𝕜] X) :
    IsTopologicallyStableTVS T ↔ IsTopologicallyStableUniform T.toHomeomorph := by
  refine ⟨fun h V_u hV_u ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨V, hV, hV_sub⟩ := mem_uniformity_iff_nhds_zero.mp hV_u
    obtain ⟨U, hU, hstab⟩ := h V hV
    refine ⟨{p : X × X | p.1 - p.2 ∈ U}, entourage_sub_left_mem hU, fun S hS ↦ ?_⟩
    obtain ⟨φ, hcomm, hclose⟩ := hstab S hS
    exact ⟨φ, fun x ↦ (hcomm x).symm, fun x ↦ hV_sub (hclose x)⟩
  · obtain ⟨U_u, hU_u, hstab⟩ := h {p : X × X | p.2 - p.1 ∈ V} (entourage_of_nhds_zero_mem hV)
    obtain ⟨W, hW, hW_sub⟩ := mem_uniformity_iff_nhds_zero.mp hU_u
    refine ⟨-W, neg_mem_nhds_zero hW, fun S hS ↦ ?_⟩
    obtain ⟨φ, hcomm, hclose⟩ := hstab S fun x ↦ hW_sub (by
      change S x - T x ∈ W
      have hx : -(T x - S x) ∈ W := Set.mem_neg.mp (hS x)
      rwa [neg_sub] at hx)
    exact ⟨φ, fun x ↦ (hcomm x).symm, hclose⟩

/-- On a uniform additive group, `HasFiniteShadowingTVS T` agrees with
`HasFiniteShadowingUniform ⇑T`. -/
theorem hasFiniteShadowingTVS_iff_uniform {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] (T : X →L[𝕜] X) :
    HasFiniteShadowingTVS T ↔ HasFiniteShadowingUniform (T : X → X) := by
  refine ⟨fun h V_u hV_u ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨W, hW, hW_sub⟩ := mem_uniformity_iff_nhds_zero.mp hV_u
    obtain ⟨U, hU, hsh⟩ := h (-W) (neg_mem_nhds_zero hW)
    refine ⟨{p : X × X | p.1 - p.2 ∈ U}, entourage_sub_left_mem hU, fun k x ⟨hk, hch⟩ ↦ ?_⟩
    obtain ⟨a, ha⟩ := hsh k x ⟨hk, hch⟩
    refine ⟨a, fun j hj ↦ hW_sub ?_⟩
    change (⇑T)^[j] a - x j ∈ W
    rw [← Dynamics.clm_pow_apply_eq_iterate]
    have h1 : -(x j - (T ^ j) a) ∈ W := Set.mem_neg.mp (ha j hj)
    rwa [neg_sub] at h1
  · obtain ⟨U_u, hU_u, hsh⟩ := h {p : X × X | p.1 - p.2 ∈ V} (entourage_sub_left_mem hV)
    obtain ⟨W, hW, hW_sub⟩ := mem_uniformity_iff_nhds_zero.mp hU_u
    refine ⟨-W, neg_mem_nhds_zero hW, fun k x ⟨hk, hch⟩ ↦ ?_⟩
    obtain ⟨a, ha⟩ := hsh k x ⟨hk, fun j hj ↦ hW_sub (by
      change x (j + 1) - T (x j) ∈ W
      have h1 : -(T (x j) - x (j + 1)) ∈ W := Set.mem_neg.mp (hch j hj)
      rwa [neg_sub] at h1)⟩
    refine ⟨a, fun j hj ↦ ?_⟩
    rw [Dynamics.clm_pow_apply_eq_iterate]
    exact ha j hj

/-- On a uniform additive group, `HasStrictPeriodicShadowingTVS T` agrees with
`HasStrictPeriodicShadowingUniform ⇑T`. -/
theorem hasStrictPeriodicShadowingTVS_iff_uniform {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] (T : X →L[𝕜] X) :
    HasStrictPeriodicShadowingTVS T ↔ HasStrictPeriodicShadowingUniform (T : X → X) := by
  rw [hasStrictPeriodicShadowingTVS_iff_cycle]
  refine ⟨fun h V_u hV_u ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨W, hW, hW_sub⟩ := mem_uniformity_iff_nhds_zero.mp hV_u
    obtain ⟨U, hU, hsh⟩ := h (-W) (neg_mem_nhds_zero hW)
    refine ⟨{p : X × X | p.1 - p.2 ∈ U}, entourage_sub_left_mem hU,
      fun k x ⟨⟨hk, hch⟩, hcyc⟩ ↦ ?_⟩
    obtain ⟨a, ha_per, ha⟩ := hsh k x ⟨⟨hk, hch⟩, hcyc⟩
    refine ⟨a, by rwa [← Dynamics.clm_pow_apply_eq_iterate], fun j hj ↦ hW_sub ?_⟩
    change (⇑T)^[j] a - x j ∈ W
    rw [← Dynamics.clm_pow_apply_eq_iterate]
    have h1 : -(x j - (T ^ j) a) ∈ W := Set.mem_neg.mp (ha j hj)
    rwa [neg_sub] at h1
  · obtain ⟨U_u, hU_u, hsh⟩ := h {p : X × X | p.1 - p.2 ∈ V} (entourage_sub_left_mem hV)
    obtain ⟨W, hW, hW_sub⟩ := mem_uniformity_iff_nhds_zero.mp hU_u
    refine ⟨-W, neg_mem_nhds_zero hW, fun k x ⟨⟨hk, hch⟩, hcyc⟩ ↦ ?_⟩
    obtain ⟨a, ha_per, ha⟩ := hsh k x ⟨⟨hk, fun j hj ↦ hW_sub (by
      change x (j + 1) - T (x j) ∈ W
      have h1 : -(T (x j) - x (j + 1)) ∈ W := Set.mem_neg.mp (hch j hj)
      rwa [neg_sub] at h1)⟩, hcyc⟩
    refine ⟨a, by rwa [Dynamics.clm_pow_apply_eq_iterate], fun j hj ↦ ?_⟩
    rw [Dynamics.clm_pow_apply_eq_iterate]
    exact ha j hj

private lemma isTopologicallyStableUniform_conj {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) {f : X ≃ₜ X} (hf : IsTopologicallyStableUniform f) :
    IsTopologicallyStableUniform (e.toHomeomorph.symm.trans (f.trans e.toHomeomorph)) := by
  let f' : Y ≃ₜ Y := e.toHomeomorph.symm.trans (f.trans e.toHomeomorph)
  intro V hV
  obtain ⟨U₀, hU₀, hstab⟩ := hf (Prod.map e e ⁻¹' V) (e.uniformContinuous hV)
  refine ⟨Prod.map e.symm e.symm ⁻¹' U₀, e.symm.uniformContinuous hU₀, fun g' hg' ↦ ?_⟩
  let g : X ≃ₜ X := e.toHomeomorph.trans (g'.trans e.toHomeomorph.symm)
  have hfg : ∀ x : X, (f x, g x) ∈ U₀ := fun x ↦ by
    have hx := hg' (e x)
    change (e.symm (f' (e x)), e.symm (g' (e x))) ∈ U₀ at hx
    have hf'x : e.symm (f' (e x)) = f x := by
      change e.symm (e (f (e.symm (e x)))) = f x
      rw [e.symm_apply_apply, e.symm_apply_apply]
    rwa [hf'x] at hx
  obtain ⟨h, hcomm, hclose⟩ := hstab g hfg
  let h' : C(Y, Y) :=
    ⟨fun y ↦ e (h (e.symm y)), e.toHomeomorph.continuous.comp
      (h.continuous.comp e.toHomeomorph.symm.continuous)⟩
  refine ⟨h', fun y ↦ ?_, fun y ↦ ?_⟩
  · change e (h (e.symm (g' y))) = e (f (e.symm (e (h (e.symm y)))))
    rw [e.symm_apply_apply, ← hcomm (e.symm y)]
    congr 2
    change e.symm (g' y) = e.symm (g' (e (e.symm y)))
    rw [e.apply_symm_apply]
  · change (y, e (h (e.symm y))) ∈ V
    have hy := hclose (e.symm y)
    change (e (e.symm y), e (h (e.symm y))) ∈ V at hy
    rwa [e.apply_symm_apply] at hy

private lemma conj_iterate {X Y : Type*} (e : X → Y) {f : X → X} {f' : Y → Y}
    (hconj : ∀ x : X, f' (e x) = e (f x)) (j : ℕ) (x : X) :
    f'^[j] (e x) = e (f^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, hconj, ih]

private lemma hasFiniteShadowingUniform_of_conj {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (e : X ≃ᵤ Y) {f : X → X} {f' : Y → Y} (hconj : ∀ x : X, f' (e x) = e (f x))
    (hf' : HasFiniteShadowingUniform f') : HasFiniteShadowingUniform f := by
  have hiter := conj_iterate e hconj
  intro V hV
  obtain ⟨U', hU', hsh⟩ := hf' (Prod.map e.symm e.symm ⁻¹' V) (e.symm.uniformContinuous hV)
  refine ⟨Prod.map e e ⁻¹' U', e.uniformContinuous hU', fun k x ⟨hk, hch⟩ ↦ ?_⟩
  obtain ⟨b, hb⟩ := hsh k (fun j ↦ e (x j)) ⟨hk, fun j hj ↦ by
    change (f' (e (x j)), e (x (j + 1))) ∈ U'
    rw [hconj]; exact hch j hj⟩
  refine ⟨e.symm b, fun j hj ↦ ?_⟩
  have hbj := hb j hj
  change (e.symm (e (x j)), e.symm (f'^[j] b)) ∈ V at hbj
  have hiter' : e.symm (f'^[j] b) = f^[j] (e.symm b) := by
    conv_lhs => rw [← e.apply_symm_apply b, hiter, e.symm_apply_apply]
  rwa [e.symm_apply_apply, hiter'] at hbj

private lemma hasStrictPeriodicShadowingUniform_of_conj {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] (e : X ≃ᵤ Y) {f : X → X} {f' : Y → Y} (hconj : ∀ x : X, f' (e x) = e (f x))
    (hf' : HasStrictPeriodicShadowingUniform f') : HasStrictPeriodicShadowingUniform f := by
  have hiter := conj_iterate e hconj
  intro V hV
  obtain ⟨U', hU', hsh⟩ := hf' (Prod.map e.symm e.symm ⁻¹' V) (e.symm.uniformContinuous hV)
  refine ⟨Prod.map e e ⁻¹' U', e.uniformContinuous hU', fun k x ⟨⟨hk, hch⟩, hcyc⟩ ↦ ?_⟩
  obtain ⟨b, hb_per, hb⟩ := hsh k (fun j ↦ e (x j)) ⟨⟨hk, fun j hj ↦ by
    change (f' (e (x j)), e (x (j + 1))) ∈ U'
    rw [hconj]; exact hch j hj⟩, congrArg e hcyc⟩
  refine ⟨e.symm b, ?_, fun j hj ↦ ?_⟩
  · apply e.injective
    rw [← hiter k (e.symm b), e.apply_symm_apply, hb_per]
  · have hbj := hb j hj
    change (e.symm (e (x j)), e.symm (f'^[j] b)) ∈ V at hbj
    have hiter' : e.symm (f'^[j] b) = f^[j] (e.symm b) := by
      conv_lhs => rw [← e.apply_symm_apply b, hiter, e.symm_apply_apply]
    rwa [e.symm_apply_apply, hiter'] at hbj

end DefsAndBridges

/-! ### 2. Hyperbolicity of topologically stable operators on `ℝ` -/

section RealLineHyperbolicity

private noncomputable def negDriftHomeomorph {η : ℝ} (hη : 0 < η) : ℝ ≃ₜ ℝ where
  toFun x := -x - η * max (-1) (min 1 x)
  invFun y := -(y - η * max (-1) (min 1 (y / (1 + η))))
  left_inv x := by
    dsimp only
    have h1η : (0 : ℝ) < 1 + η := by linarith
    rcases le_total x (-1) with hx1 | hx1
    · have hmin : min 1 x = x := min_eq_right (hx1.trans (by norm_num))
      have hmax : max (-1) (min 1 x) = -1 := by rw [hmin]; exact max_eq_left hx1
      have hdiv : 1 ≤ (-x - η * (-1)) / (1 + η) := by rw [le_div_iff₀ h1η]; linarith
      have hclamp : max (-1) (min 1 ((-x - η * (-1)) / (1 + η))) = 1 := by
        rw [min_eq_left hdiv, max_eq_right (by norm_num)]
      rw [hmax, hclamp]; ring
    · rcases le_total x 1 with hx2 | hx2
      · have hclamp1 : max (-1) (min 1 x) = x := by rw [min_eq_right hx2, max_eq_right hx1]
        have hdiv : (-x - η * x) / (1 + η) = -x := by field_simp [h1η.ne']; ring
        have hclamp2 : max (-1) (min 1 (-x)) = -x := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hclamp1, hdiv, hclamp2]; ring
      · have hclamp1 : max (-1) (min 1 x) = 1 := by
          rw [min_eq_left hx2, max_eq_right (by norm_num)]
        have hdiv : (-x - η * 1) / (1 + η) ≤ -1 := by rw [div_le_iff₀ h1η]; linarith
        have hclamp2 : max (-1) (min 1 ((-x - η * 1) / (1 + η))) = -1 := by
          rw [min_eq_right (hdiv.trans (by norm_num)), max_eq_left hdiv]
        rw [hclamp1, hclamp2]; ring
  right_inv y := by
    dsimp only
    have h1η : (0 : ℝ) < 1 + η := by linarith
    rcases le_total y (-(1 + η)) with hy1 | hy1
    · have hdiv : y / (1 + η) ≤ -1 := by rw [div_le_iff₀ h1η]; linarith
      have hclamp1 : max (-1) (min 1 (y / (1 + η))) = -1 := by
        rw [min_eq_right (hdiv.trans (by norm_num)), max_eq_left hdiv]
      have hx : 1 ≤ -(y - η * (-1)) := by linarith
      have hclamp2 : max (-1) (min 1 (-(y - η * (-1)))) = 1 := by
        rw [min_eq_left hx, max_eq_right (by norm_num)]
      rw [hclamp1, hclamp2]; ring
    · rcases le_total y (1 + η) with hy2 | hy2
      · have hdiv_lo : -1 ≤ y / (1 + η) := by rw [le_div_iff₀ h1η]; linarith
        have hdiv_hi : y / (1 + η) ≤ 1 := by rw [div_le_iff₀ h1η]; linarith
        have hclamp1 : max (-1) (min 1 (y / (1 + η))) = y / (1 + η) := by
          rw [min_eq_right hdiv_hi, max_eq_right hdiv_lo]
        have hx_eq : -(y - η * (y / (1 + η))) = -y / (1 + η) := by field_simp [h1η.ne']; ring
        have hclamp2 : max (-1) (min 1 (-y / (1 + η))) = -y / (1 + η) := by
          rw [min_eq_right (by rw [div_le_iff₀ h1η]; linarith),
            max_eq_right (by rw [le_div_iff₀ h1η]; linarith)]
        rw [hclamp1, hx_eq, hclamp2]; field_simp [h1η.ne']; ring
      · have hdiv : 1 ≤ y / (1 + η) := by rw [le_div_iff₀ h1η]; linarith
        have hclamp1 : max (-1) (min 1 (y / (1 + η))) = 1 := by
          rw [min_eq_left hdiv, max_eq_right (by norm_num)]
        have hx : -(y - η * 1) ≤ -1 := by linarith
        have hclamp2 : max (-1) (min 1 (-(y - η * 1))) = -1 := by
          rw [min_eq_right (hx.trans (by norm_num)), max_eq_left hx]
        rw [hclamp1, hclamp2]; ring
  continuous_toFun :=
    continuous_id.neg.sub
      (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))
  continuous_invFun :=
    (continuous_id.sub (continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_id.div_const (1 + η)))))).neg

private lemma negDriftHomeomorph_dist {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |-x - negDriftHomeomorph hη x| ≤ η := by
  change |-x - (-x - η * max (-1) (min 1 x))| ≤ η
  have h1 : |-x - (-x - η * max (-1) (min 1 x))| = η * |max (-1) (min 1 x)| := by
    rw [show -x - (-x - η * max (-1) (min 1 x)) = η * max (-1) (min 1 x) by ring,
      abs_mul, abs_of_pos hη]
  have hclamp : |max (-1) (min 1 x)| ≤ 1 :=
    abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 x)⟩
  rw [h1]; nlinarith

private lemma negDriftHomeomorph_sq_ge_one {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    negDriftHomeomorph hη (negDriftHomeomorph hη x) = x + 2 * η := by
  have hsx : negDriftHomeomorph hη x = -x - η := by
    change -x - η * max (-1) (min 1 x) = -x - η
    rw [min_eq_left hx, max_eq_right (by norm_num)]; ring
  rw [hsx]
  change -(-x - η) - η * max (-1) (min 1 (-x - η)) = x + 2 * η
  have hle : -x - η ≤ -1 := by linarith
  rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]; ring

private def negReflCLE : ℝ ≃L[ℝ] ℝ where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := neg_add x y
  map_smul' c x := by simp [smul_eq_mul]
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private lemma not_isTopologicallyStableTVS_id_real :
    ¬ IsTopologicallyStableTVS (ContinuousLinearEquiv.refl ℝ ℝ) := by
  intro hstab
  obtain ⟨U, hU, hsh⟩ := hstab (Metric.ball 0 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  let S : ℝ ≃ₜ ℝ := Homeomorph.addRight η
  obtain ⟨φ, hcomm, hclose⟩ := hsh S fun x ↦ hballU (by
    change dist (x - (x + η)) 0 < δ
    rw [dist_zero_right, show x - (x + η) = -η by ring, Real.norm_eq_abs, abs_neg, abs_of_pos hη]
    dsimp [η]; linarith)
  have hiter : ∀ n : ℕ, φ ((n : ℝ) * η) = φ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := (hcomm ((n : ℝ) * η)).symm
      change φ ((n : ℝ) * η + η) = φ ((n : ℝ) * η) at hstep
      rw [show ((n + 1 : ℕ) : ℝ) * η = (n : ℝ) * η + η by push_cast; ring, hstep, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt ((|φ 0| + 2) / η)
  have hn_gt : |φ 0| + 2 < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
  have hc := hclose ((n : ℝ) * η)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hiter n] at hc
  have habs := abs_sub_abs_le_abs_sub ((n : ℝ) * η) (φ 0)
  rw [abs_sub_comm] at hc
  have hn_pos : 0 < (n : ℝ) * η := lt_of_le_of_lt (by positivity) hn_gt
  rw [abs_of_pos hn_pos] at habs
  linarith

private lemma not_isTopologicallyStableTVS_neg_id_real :
    ¬ IsTopologicallyStableTVS negReflCLE := by
  intro hstab
  obtain ⟨U, hU, hsh⟩ := hstab (Metric.ball 0 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  let S : ℝ ≃ₜ ℝ := negDriftHomeomorph hη
  obtain ⟨φ, hcomm, hclose⟩ := hsh S fun x ↦ hballU (by
    change dist (-x - S x) 0 < δ
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (negDriftHomeomorph_dist hη x).trans_lt (by dsimp [η]; linarith))
  have hcomm2 : ∀ x : ℝ, φ (S (S x)) = φ x := fun x ↦ by
    have h1 : -φ (S x) = φ (S (S x)) := hcomm (S x)
    have h2 : -φ x = φ (S x) := hcomm x
    linarith
  have hiter : ∀ n : ℕ, φ (1 + 2 * (n : ℝ) * η) = φ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hge : (1 : ℝ) ≤ 1 + 2 * (n : ℝ) * η := by
        have hnonneg : 0 ≤ 2 * (n : ℝ) * η := by positivity
        linarith
      have hsq := negDriftHomeomorph_sq_ge_one hη hge
      have hstep := hcomm2 (1 + 2 * (n : ℝ) * η)
      rw [hsq, show 1 + 2 * (n : ℝ) * η + 2 * η = 1 + 2 * ((n + 1 : ℕ) : ℝ) * η by
        push_cast; ring] at hstep
      exact hstep.trans ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((|φ 1| + 2) / (2 * η))
  have hn_gt : |φ 1| + 2 < 2 * (n : ℝ) * η := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * η)).mp hn
    linarith
  have hc := hclose (1 + 2 * (n : ℝ) * η)
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hiter n] at hc
  have habs := abs_sub_abs_le_abs_sub (1 + 2 * (n : ℝ) * η) (φ 1)
  rw [abs_sub_comm] at hc
  rw [abs_of_pos (by positivity : 0 < 1 + 2 * (n : ℝ) * η)] at habs
  linarith

private lemma real_cle_apply_eq_mul (T : ℝ ≃L[ℝ] ℝ) (x : ℝ) : T x = T 1 * x := by
  conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

private lemma real_cle_pow_norm (T : ℝ ≃L[ℝ] ℝ) (n : ℕ) (x : ℝ) :
    ‖(T ^ n) x‖ = |T 1| ^ n * ‖x‖ := by
  induction n with
  | zero => simp [show (1 : ℝ ≃L[ℝ] ℝ) x = x from rfl]
  | succ n ih =>
    rw [pow_succ', show (T * T ^ n) x = T ((T ^ n) x) from rfl, real_cle_apply_eq_mul,
      norm_mul, Real.norm_eq_abs, ih, pow_succ', mul_assoc]

/-- Every topologically stable invertible continuous linear operator `T : ℝ ≃L[ℝ] ℝ` on the real
line has a trivial hyperbolic splitting. -/
theorem IsTopologicallyStableTVS.hasTrivialHyperbolicSplitting_real {T : ℝ ≃L[ℝ] ℝ}
    (hT : IsTopologicallyStableTVS T) :
    HasTrivialHyperbolicSplitting (T : ℝ →L[ℝ] ℝ) := by
  let c : ℝ := T 1
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have h1 : T (T.symm 1) = 1 := T.apply_symm_apply 1
    rw [real_cle_apply_eq_mul, show T 1 = c from rfl, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc1 : c ≠ 1 := fun h1 ↦ by
    have heq : T = ContinuousLinearEquiv.refl ℝ ℝ := by
      ext x; rw [real_cle_apply_eq_mul, show T 1 = c from rfl, h1, one_mul]; rfl
    exact not_isTopologicallyStableTVS_id_real (heq ▸ hT)
  have hcm1 : c ≠ -1 := fun hm1 ↦ by
    have heq : T = negReflCLE := by
      ext x; rw [real_cle_apply_eq_mul, show T 1 = c from rfl, hm1, neg_one_mul]; rfl
    exact not_isTopologicallyStableTVS_neg_id_real (heq ▸ hT)
  have habs_ne : |c| ≠ 1 := fun habs ↦ by
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp habs with hc | hc
    · exact hc1 hc
    · exact hcm1 hc
  have habs_pos : 0 < |c| := abs_pos.mpr hc0
  rcases habs_ne.lt_or_gt with hlt1 | hgt1
  · have htop : IsTopDirectSum2 (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) :=
      IsTopDirectSum2.of_projections
        (Submodule.topEquiv (R := ℝ) (M := ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
        0
        (fun x ↦ add_zero x)
        (fun ⟨_, _⟩ ↦ rfl)
        (fun z ↦ Subsingleton.elim _ _)
        (fun _ ↦ rfl)
        (fun z ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp z.2))
    refine ⟨⊤, ⊥, (isHyperbolicSplitting_cle_normed_iff T ⊤ ⊥).mpr
      ⟨htop, fun _ _ ↦ trivial, fun z hz ↦ by rw [(Submodule.mem_bot ℝ).mp hz, map_zero]; simp,
        1, zero_lt_one, |c|, ⟨habs_pos, hlt1⟩, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩, Or.inr rfl⟩
    · rw [one_mul, real_cle_pow_norm]
    · rw [(Submodule.mem_bot ℝ).mp z.2, map_zero, norm_zero, mul_zero]
  · have hsymm1 : T.symm 1 = c⁻¹ := by
      apply mul_left_cancel₀ hc0
      calc c * T.symm 1 = T (T.symm 1) := (real_cle_apply_eq_mul T _).symm
        _ = 1 := T.apply_symm_apply 1
        _ = c * c⁻¹ := (mul_inv_cancel₀ hc0).symm
    have htop : IsTopDirectSum2 (⊥ : Submodule ℝ ℝ) (⊤ : Submodule ℝ ℝ) :=
      (IsTopDirectSum2.of_projections
        (Submodule.topEquiv (R := ℝ) (M := ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
        0
        (fun x ↦ add_zero x)
        (fun ⟨_, _⟩ ↦ rfl)
        (fun z ↦ Subsingleton.elim _ _)
        (fun _ ↦ rfl)
        (fun z ↦ Subtype.ext ((Submodule.mem_bot ℝ).mp z.2))).symm
    refine ⟨⊥, ⊤, (isHyperbolicSplitting_cle_normed_iff T ⊥ ⊤).mpr
      ⟨htop, fun y hy ↦ by rw [(Submodule.mem_bot ℝ).mp hy, map_zero]; simp, fun _ _ ↦ trivial,
        1, zero_lt_one, |c|⁻¹, ⟨inv_pos.mpr habs_pos, inv_lt_one_of_one_lt₀ hgt1⟩,
        fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩, Or.inl rfl⟩
    · rw [(Submodule.mem_bot ℝ).mp y.2, map_zero, norm_zero, mul_zero]
    · rw [one_mul, real_cle_pow_norm, hsymm1, abs_inv, inv_pow]

/-- Every topologically stable invertible continuous linear operator `T : ℝ ≃L[ℝ] ℝ` on `ℝ` is
hyperbolic. -/
theorem IsTopologicallyStableTVS.isHyperbolic_real {T : ℝ ≃L[ℝ] ℝ}
    (hT : IsTopologicallyStableTVS T) :
    IsHyperbolic (T : ℝ →L[ℝ] ℝ) :=
  hT.hasTrivialHyperbolicSplitting_real.isHyperbolic

end RealLineHyperbolicity

/-! ### 3. Shadowing for topologically stable operators on locally convex spaces -/

section LCSShadowing

@[ext]
private structure RealScalarView (X : Type*) where
  val : X

private instance instAddCommGroupRealScalarView {X : Type*} [AddCommGroup X] :
    AddCommGroup (RealScalarView X) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := RealScalarView.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := RealScalarView.ext (zero_add _)
  add_zero _ := RealScalarView.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := RealScalarView.ext (zero_nsmul _)
  nsmul_succ n x := RealScalarView.ext (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := RealScalarView.ext (sub_eq_add_neg _ _)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' _ := RealScalarView.ext (zero_zsmul _)
  zsmul_succ' n x := RealScalarView.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := RealScalarView.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := RealScalarView.ext (neg_add_cancel _)
  add_comm _ _ := RealScalarView.ext (add_comm _ _)

private instance instModuleKRealScalarView {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : Module 𝕜 (RealScalarView X) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := RealScalarView.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := RealScalarView.ext (mul_smul _ _ _)
  smul_zero _ := RealScalarView.ext (smul_zero _)
  smul_add _ _ _ := RealScalarView.ext (smul_add _ _ _)
  add_smul _ _ _ := RealScalarView.ext (add_smul _ _ _)
  zero_smul _ := RealScalarView.ext (zero_smul 𝕜 _)

private instance instModuleRealRealScalarView {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : Module ℝ (RealScalarView X) where
  smul r x := ⟨(algebraMap ℝ 𝕜 r) • x.val⟩
  one_smul x := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 1) • x.val = x.val
    rw [map_one, one_smul])
  mul_smul r s x := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 (r * s)) • x.val = (algebraMap ℝ 𝕜 r) • ((algebraMap ℝ 𝕜 s) • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 r) • (0 : X) = 0
    exact smul_zero _)
  smul_add r x y := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 r) • (x.val + y.val) =
      (algebraMap ℝ 𝕜 r) • x.val + (algebraMap ℝ 𝕜 r) • y.val
    exact smul_add _ _ _)
  add_smul r s x := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 (r + s)) • x.val =
      (algebraMap ℝ 𝕜 r) • x.val + (algebraMap ℝ 𝕜 s) • x.val
    rw [map_add, add_smul])
  zero_smul x := RealScalarView.ext (by
    change (algebraMap ℝ 𝕜 0) • x.val = 0
    rw [map_zero, zero_smul])

private instance instIsScalarTowerRealScalarView {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : IsScalarTower ℝ 𝕜 (RealScalarView X) where
  smul_assoc r c x := RealScalarView.ext (by
    change (r • c) • x.val = (algebraMap ℝ 𝕜 r) • (c • x.val)
    rw [Algebra.smul_def, mul_smul])

private instance instUniformSpaceRealScalarView {X : Type*} [UniformSpace X] :
    UniformSpace (RealScalarView X) :=
  UniformSpace.comap RealScalarView.val ‹UniformSpace X›

private def realScalarViewUniformEquiv (X : Type*) [UniformSpace X] :
    RealScalarView X ≃ᵤ X where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

private instance instIsUniformAddGroupRealScalarView {X : Type*} [AddCommGroup X]
    [UniformSpace X] [IsUniformAddGroup X] : IsUniformAddGroup (RealScalarView X) where
  uniformContinuous_sub := uniformContinuous_comap' (uniformContinuous_sub.comp
    ((uniformContinuous_comap.comp uniformContinuous_fst).prodMk
      (uniformContinuous_comap.comp uniformContinuous_snd)))

private instance instT2SpaceRealScalarView {X : Type*} [UniformSpace X] [T2Space X] :
    T2Space (RealScalarView X) :=
  ⟨fun x y hne ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation (mt RealScalarView.ext hne)
    exact ⟨RealScalarView.val ⁻¹' u, RealScalarView.val ⁻¹' v,
      (realScalarViewUniformEquiv X).toHomeomorph.continuous.isOpen_preimage _ hu,
      (realScalarViewUniformEquiv X).toHomeomorph.continuous.isOpen_preimage _ hv,
      hxu, hyv, hd.preimage _⟩⟩

private instance instPolynormableKRealScalarView {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [PolynormableSpace 𝕜 X] :
    PolynormableSpace 𝕜 (RealScalarView X) := by
  let eLin : RealScalarView X →ₗ[𝕜] X :=
    { toFun := RealScalarView.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (realScalarViewUniformEquiv X).toHomeomorph.isInducing.polynormableSpace (f := eLin)

private instance instPolynormableRealRealScalarView {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [PolynormableSpace 𝕜 X] :
    PolynormableSpace ℝ (RealScalarView X) :=
  polynormableSpace_real_of_rcLike 𝕜 (RealScalarView X)

private theorem shadowing_of_isTopologicallyStable_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℝ E] [T2Space E]
    {T : E ≃L[ℝ] E} (hT : IsTopologicallyStableTVS T) :
    HasFiniteShadowingTVS (T : E →L[ℝ] E) ∧ HasStrictPeriodicShadowingTVS (T : E →L[ℝ] E) := by
  by_cases hrank2 : 2 ≤ Module.rank ℝ E
  · let eUniv : (Set.univ : Set E) ≃ᵤ E :=
      { toEquiv := Equiv.Set.univ E
        uniformContinuous_toFun := uniformContinuous_subtype_val
        uniformContinuous_invFun := uniformContinuous_id.subtype_mk _ }
    let fUniv : (Set.univ : Set E) ≃ₜ (Set.univ : Set E) :=
      eUniv.symm.toHomeomorph.symm.trans (T.toHomeomorph.trans eUniv.symm.toHomeomorph)
    have hfUniv_stab : IsTopologicallyStableUniform fUniv :=
      isTopologicallyStableUniform_conj eUniv.symm ((isTopologicallyStableTVS_iff_uniform T).mp hT)
    obtain ⟨hfin_u, hper_u⟩ :=
      IsTopologicallyStableUniform.shadowing_open_convex (𝕜 := ℝ) hrank2 isOpen_univ convex_univ
        hfUniv_stab
    have hconj : ∀ x : E, fUniv (eUniv.symm x) = eUniv.symm (T x) := fun _ ↦ rfl
    exact ⟨(hasFiniteShadowingTVS_iff_uniform (T : E →L[ℝ] E)).mpr
        (hasFiniteShadowingUniform_of_conj eUniv.symm hconj hfin_u),
      (hasStrictPeriodicShadowingTVS_iff_uniform (T : E →L[ℝ] E)).mpr
        (hasStrictPeriodicShadowingUniform_of_conj eUniv.symm hconj hper_u)⟩
  · push Not at hrank2
    have h_lt_aleph0 : Module.rank ℝ E < ℵ₀ := hrank2.trans Cardinal.ofNat_lt_aleph0
    have : Module.Finite ℝ E := Module.rank_lt_aleph0_iff.mp h_lt_aleph0
    have hfinrank_lt : Module.finrank ℝ E < 2 := by
      have hcast := Module.finrank_eq_rank ℝ E
      exact Nat.cast_lt.mp (hcast ▸ hrank2 : (Module.finrank ℝ E : Cardinal) < ((2 : ℕ) : Cardinal))
    rcases (by omega : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1) with h0 | h1
    · have : Subsingleton E := Module.subsingleton_of_rank_zero (by
        rw [← Module.finrank_eq_rank ℝ E, h0, Nat.cast_zero])
      exact ⟨fun V hV ↦ ⟨V, hV, fun _ x _ ↦ ⟨0, fun j _ ↦ by
          rw [Subsingleton.elim (x j - ((T : E →L[ℝ] E) ^ j) 0) 0]; exact mem_of_mem_nhds hV⟩⟩,
        fun V hV ↦ ⟨V, hV, fun _ x _ _ _ ↦ ⟨0, map_zero _, fun j ↦ by
          rw [Subsingleton.elim (x j - ((T : E →L[ℝ] E) ^ j) 0) 0]; exact mem_of_mem_nhds hV⟩⟩⟩
    · have hfr_real : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      obtain ⟨e_lin⟩ := Module.nonempty_linearEquiv_iff_lift_rank_eq (R := ℝ) (M := E)
        (M' := ℝ).mpr (by
          rw [← Module.finrank_eq_rank ℝ E, ← Module.finrank_eq_rank ℝ ℝ, h1, hfr_real]
          simp)
      let e_cle : E ≃L[ℝ] ℝ := e_lin.toContinuousLinearEquiv
      let e_u : E ≃ᵤ ℝ :=
        { toEquiv := e_cle.toEquiv
          uniformContinuous_toFun := e_cle.toContinuousLinearMap.uniformContinuous
          uniformContinuous_invFun := e_cle.symm.toContinuousLinearMap.uniformContinuous }
      let T_R : ℝ ≃L[ℝ] ℝ := e_cle.symm.trans (T.trans e_cle)
      have hT_R_stab : IsTopologicallyStableTVS T_R :=
        (isTopologicallyStableTVS_iff_uniform T_R).mpr
          (isTopologicallyStableUniform_conj e_u ((isTopologicallyStableTVS_iff_uniform T).mp hT))
      have hT_R_gh : IsGenHyperbolic (T_R : ℝ →L[ℝ] ℝ) :=
        hT_R_stab.isHyperbolic_real.isGenHyperbolic
      have hfin_R : HasFiniteShadowingTVS (T_R : ℝ →L[ℝ] ℝ) := hT_R_gh.hasFiniteShadowingTVS
      have hper_R : HasStrictPeriodicShadowingTVS (T_R : ℝ →L[ℝ] ℝ) :=
        hT_R_gh.hasStrictPeriodicShadowingTVS
      have hconj : ∀ x : E, T_R (e_u x) = e_u (T x) := fun x ↦ by
        change e_cle (T (e_cle.symm (e_cle x))) = e_cle (T x)
        rw [e_cle.symm_apply_apply]
      exact ⟨(hasFiniteShadowingTVS_iff_uniform (T : E →L[ℝ] E)).mpr
          (hasFiniteShadowingUniform_of_conj e_u hconj
            ((hasFiniteShadowingTVS_iff_uniform (T_R : ℝ →L[ℝ] ℝ)).mp hfin_R)),
        (hasStrictPeriodicShadowingTVS_iff_uniform (T : E →L[ℝ] E)).mpr
          (hasStrictPeriodicShadowingUniform_of_conj e_u hconj
            ((hasStrictPeriodicShadowingTVS_iff_uniform (T_R : ℝ →L[ℝ] ℝ)).mp hper_R))⟩

/-- **Finite and strict periodic shadowing of topologically stable operators**: on any Hausdorff
locally convex space `X` over `𝕜` (`ℝ` or `ℂ`), every topologically stable invertible continuous
linear operator `T : X ≃L[𝕜] X` has both the finite shadowing property and the strict periodic
shadowing property. -/
theorem IsTopologicallyStableTVS.shadowing {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X]
    {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) :
    HasFiniteShadowingTVS (T : X →L[𝕜] X) ∧ HasStrictPeriodicShadowingTVS (T : X →L[𝕜] X) := by
  let _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let e_v : RealScalarView X ≃ᵤ X := realScalarViewUniformEquiv X
  let T_v : RealScalarView X ≃L[ℝ] RealScalarView X :=
    { toFun := fun x ↦ ⟨T x.val⟩
      invFun := fun x ↦ ⟨T.symm x.val⟩
      left_inv := fun ⟨x⟩ ↦ RealScalarView.ext (T.symm_apply_apply x)
      right_inv := fun ⟨x⟩ ↦ RealScalarView.ext (T.apply_symm_apply x)
      map_add' := fun ⟨x⟩ ⟨y⟩ ↦ RealScalarView.ext (map_add T x y)
      map_smul' := fun r ⟨x⟩ ↦ RealScalarView.ext (map_smul T (algebraMap ℝ 𝕜 r) x)
      continuous_toFun := e_v.toHomeomorph.isInducing.continuous_iff.mpr
        (T.continuous.comp e_v.toHomeomorph.continuous)
      continuous_invFun := e_v.toHomeomorph.isInducing.continuous_iff.mpr
        (T.symm.continuous.comp e_v.toHomeomorph.continuous) }
  have hT_v_stab : IsTopologicallyStableTVS T_v :=
    (isTopologicallyStableTVS_iff_uniform T_v).mpr
      (isTopologicallyStableUniform_conj e_v.symm ((isTopologicallyStableTVS_iff_uniform T).mp hT))
  obtain ⟨hfin_v, hper_v⟩ := shadowing_of_isTopologicallyStable_real hT_v_stab
  have hconj : ∀ x : X, T_v (e_v.symm x) = e_v.symm (T x) := fun _ ↦ rfl
  exact ⟨(hasFiniteShadowingTVS_iff_uniform (T : X →L[𝕜] X)).mpr
      (hasFiniteShadowingUniform_of_conj e_v.symm hconj
        ((hasFiniteShadowingTVS_iff_uniform (T_v : RealScalarView X →L[ℝ] RealScalarView X)).mp
          hfin_v)),
    (hasStrictPeriodicShadowingTVS_iff_uniform (T : X →L[𝕜] X)).mpr
      (hasStrictPeriodicShadowingUniform_of_conj e_v.symm hconj
        ((hasStrictPeriodicShadowingTVS_iff_uniform
          (T_v : RealScalarView X →L[ℝ] RealScalarView X)).mp hper_v))⟩

/-- Every topologically stable invertible continuous linear operator `T : X ≃L[𝕜] X` on a Hausdorff
locally convex space has the finite shadowing property. -/
theorem IsTopologicallyStableTVS.hasFiniteShadowingTVS {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X]
    {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) :
    HasFiniteShadowingTVS (T : X →L[𝕜] X) :=
  hT.shadowing.1

/-- Every topologically stable invertible continuous linear operator `T : X ≃L[𝕜] X` on a Hausdorff
locally convex space has the strict periodic shadowing property. -/
theorem IsTopologicallyStableTVS.hasStrictPeriodicShadowingTVS {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    [T2Space X] {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) :
    HasStrictPeriodicShadowingTVS (T : X →L[𝕜] X) :=
  hT.shadowing.2

/-- **Chain-recurrent consequences of topological stability**: if `T : X ≃L[𝕜] X` on a Hausdorff
locally convex space `X` is topologically stable, then:
(a) `closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet (T : X →L[𝕜] X)` (periodic points of
`T` are dense in `CR(T)`);
(b) `T|_{CR(T)}` has the finite shadowing property and the strict periodic shadowing property;
(c) `T|_{CR(T)}` is topologically mixing and Devaney chaotic. -/
theorem IsTopologicallyStableTVS.periodicShadowing_consequences {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [PolynormableSpace 𝕜 X] [T2Space X] {T : X ≃L[𝕜] X} (hT : IsTopologicallyStableTVS T) :
    closure (Function.periodicPts ⇑(T : X →L[𝕜] X)) = tvsChainRecurrentSet (T : X →L[𝕜] X) ∧
      (HasFiniteShadowingTVS (restrictChainRecurrent (T : X →L[𝕜] X)) ∧
        HasStrictPeriodicShadowingTVS (restrictChainRecurrent (T : X →L[𝕜] X))) ∧
      (Dynamics.IsTopologicallyMixing ⇑(restrictChainRecurrent (T : X →L[𝕜] X)) ∧
        IsDevaneyChaotic ⇑(restrictChainRecurrent (T : X →L[𝕜] X))) :=
  hT.hasStrictPeriodicShadowingTVS.periodicShadowing_consequences

/-- **Banach-space shadowing of topologically stable operators**: on a Banach space `X` over `𝕜`
(`ℝ` or `ℂ`), every topologically stable invertible operator `T : X ≃L[𝕜] X` has both the two-sided
shadowing property and the strict periodic shadowing property. -/
theorem IsTopologicallyStableTVS.shadowing_banach {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hT : IsTopologicallyStableTVS T) :
    HasShadowingTVS T ∧ HasStrictPeriodicShadowingTVS (T : X →L[𝕜] X) :=
  ⟨(hasShadowingTVS_iff_hasFiniteShadowingTVS_banach T).mpr hT.hasFiniteShadowingTVS,
    hT.hasStrictPeriodicShadowingTVS⟩

/-- Every topologically stable invertible operator `T : X ≃L[𝕜] X` on a Banach space has the
two-sided shadowing property. -/
theorem IsTopologicallyStableTVS.hasShadowingTVS_banach {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hT : IsTopologicallyStableTVS T) :
    HasShadowingTVS T :=
  hT.shadowing_banach.1

/-- **Essentiality of sequential completeness for topological stability**: the generalized
hyperbolic invertible shift `counterexShift 𝕜 p` on the incomplete normed space
`finsuppLpSubmodule 𝕜 p` (`1 ≤ p ≤ ∞`) is **not** topologically stable. -/
theorem not_isTopologicallyStableTVS_counterexShift (𝕜 : Type*) (p : ℝ≥0∞) [RCLike 𝕜]
    [Fact (1 ≤ p)] :
    ¬ IsTopologicallyStableTVS (counterexShift 𝕜 p) :=
  fun hstab ↦ not_hasStrictPeriodicShadowingTVS_counterexShift 𝕜 p
    hstab.hasStrictPeriodicShadowingTVS

end LCSShadowing

end Papers.arxiv_2403_02843
