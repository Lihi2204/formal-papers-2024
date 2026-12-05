module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import Papers.arxiv_2411_10118.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Complemented Banach Douglas Factorization, Hilbert Specialization, and Whitley–Phillips Theory

This module formalizes Douglas's range-inclusion and operator-factorization theory for Banach and
Hilbert spaces under standard Lean axioms, together with Whitley's dyadic-tree proof of Phillips'
theorem that $c_0(\mathbb{N} \times \mathbb{Z})$ is uncomplemented in
$\ell^\infty(\mathbb{N} \times \mathbb{Z})$ and the resulting counterexamples to unqualified Banach
existence and kernel-only uniqueness in Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`).

## Main declarations

* `Papers.arxiv_2411_10118.two_le_topDim_of_ne_zero_of_forall_ne_smul`: lower bound
  `2 ≤ topDim 𝕜 X` for any normed space containing two `𝕜`-linearly independent vectors.
* `Papers.arxiv_2411_10118.banachRightFactorThru`: canonical reduced right Douglas factor
  `X₁ →L[𝕜] X₂` of `U : X₁ →L[𝕜] X₃` through `V : X₂ →L[𝕜] X₃` along a topological complement `M`
  of `ker V`, constructed via `Submodule.projectionOntoL` and Banach's Closed Graph Theorem.
* `Papers.arxiv_2411_10118.comp_banachRightFactorThru`,
  `Papers.arxiv_2411_10118.range_banachRightFactorThru_le`,
  `Papers.arxiv_2411_10118.ker_banachRightFactorThru`,
  `Papers.arxiv_2411_10118.existsUnique_comp_eq_and_range_le_compl`, and
  `Papers.arxiv_2411_10118.range_le_iff_exists_comp_eq_of_closedComplemented_ker`: sharp
  complemented Banach-space Douglas factorization and uniqueness API.
* `Papers.arxiv_2411_10118.hilbert_range_le_iff_exists_comp_eq` and
  `Papers.arxiv_2411_10118.hilbert_existsUnique_comp_eq_and_range_le_orthogonal_ker`:
  unconditional Douglas factorization and orthogonal-complement uniqueness when `X₂` is a Hilbert
  space, linked to `ContinuousLinearMap.rightFactorThru` via
  `Papers.arxiv_2411_10118.banachRightFactorThru_orthogonal_eq_rightFactorThru`.
* `Papers.arxiv_2411_10118.lInftyTree`, `Papers.arxiv_2411_10118.c0TreeSub`, and
  `Papers.arxiv_2411_10118.not_closedComplemented_c0TreeSub`: Phillips' theorem via Whitley's
  almost-disjoint dyadic branches on `ℕ × ℤ`, establishing intended-domain non-vacuity of
  `Y ∉ properComplementedSubspaces ℂ X`.
* `Papers.arxiv_2411_10118.c0TreeQuot`, `Papers.arxiv_2411_10118.c0TreeMkQ`,
  `Papers.arxiv_2411_10118.not_exists_right_factor_c0TreeMkQ`,
  `Papers.arxiv_2411_10118.douglas_banach_existence_counterexample`, and
  `Papers.arxiv_2411_10118.douglas_uniqueness_without_range_compl_counterexample`: genuine
  standing-assumption-compliant counterexamples for `README.md#formalization-notes`.

## Source correspondence

* `\label{rem:4}` (Theorem 2.7, "Theorem D"): complemented Banach-space Douglas factorization
  (`range_le_iff_exists_comp_eq_of_closedComplemented_ker`,
  `existsUnique_comp_eq_and_range_le_compl`) and unconditional Hilbert-space specialization
  (`hilbert_range_le_iff_exists_comp_eq`,
  `hilbert_existsUnique_comp_eq_and_range_le_orthogonal_ker`).
* `\label{tm:2.2}` (Proposition 2.1): intended-domain witness
  `c0TreeSub ∉ properComplementedSubspaces ℂ lInftyTree`
  (`exists_closed_proper_notMem_properComplementedSubspaces`).

## Formalization Notes

* `\label{rem:4}` (Theorem 2.7 in `arXiv:2411.10118v1`):
  1. For arbitrary Banach spaces `X₁, X₂, X₃`, algebraic range inclusion
     `LinearMap.range U ≤ LinearMap.range V` does not imply bounded right factorization
     `U = V ∘L W` unless `ker V` is topologically complemented in `X₂`: taking
     `X₂ = ℓ^∞(ℕ × ℤ, ℂ)`, `X₁ = X₃ = X₂ ⧸ c₀(ℕ × ℤ, ℂ)`, `V` the quotient map, and `U = id` gives
     surjective `V` with no bounded right factor (`douglas_banach_existence_counterexample`).
  2. Even on the two-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin 2)`, the conditions
     `U = V ∘L W₀` and `ker W₀ = ker U` alone do not determine `W₀` uniquely without restricting
     `range W₀` to a fixed complement such as `(ker V)ᗮ`
     (`douglas_uniqueness_without_range_compl_counterexample`).
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace lp Topology

/-! ### 1. Topological Dimension Lower Bounds for Normed Spaces -/

section TopDimLowerBound

/-- If a normed space `X` over a complete nontrivially normed field `𝕜` contains two vectors `e₁`
and `e₂` with `e₁ ≠ 0` and `∀ c : 𝕜, e₂ ≠ c • e₁`, then `2 ≤ topDim 𝕜 X`. -/
theorem two_le_topDim_of_ne_zero_of_forall_ne_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {e₁ e₂ : X} (he₁ : e₁ ≠ 0) (hlin : ∀ c : 𝕜, e₂ ≠ c • e₁) :
    2 ≤ topDim 𝕜 X := by
  obtain ⟨S, hS, hcard⟩ := exists_dense_span_card_eq_topDim 𝕜 X
  rw [← hcard]
  by_cases hsub : S.Subsingleton
  · exfalso
    have hle : ∃ v : X, S ⊆ {v} := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact ⟨0, empty_subset _⟩
      · exact ⟨v, fun x hx ↦ mem_singleton_iff.mpr (hsub hx hv)⟩
    rcases hle with ⟨v, hv⟩
    have hd : Dense ((Submodule.span 𝕜 ({v} : Set X) : Submodule 𝕜 X) : Set X) :=
      hS.mono (Submodule.span_mono hv)
    have hfin : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({v} : Set X)) :=
      FiniteDimensional.span_of_finite 𝕜 (finite_singleton v)
    have hcl : IsClosed ((Submodule.span 𝕜 ({v} : Set X) : Submodule 𝕜 X) : Set X) :=
      Submodule.isClosed_of_finiteDimensional _
    have huniv : ((Submodule.span 𝕜 ({v} : Set X) : Submodule 𝕜 X) : Set X) = Set.univ := by
      rw [← hcl.closure_eq, hd.closure_eq]
    have hm₁ : e₁ ∈ Submodule.span 𝕜 ({v} : Set X) := SetLike.mem_coe.mp (huniv ▸ mem_univ e₁)
    have hm₂ : e₂ ∈ Submodule.span 𝕜 ({v} : Set X) := SetLike.mem_coe.mp (huniv ▸ mem_univ e₂)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm₂
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact he₁ (by simpa using ha.symm)
    have hv_eq : v = a⁻¹ • e₁ := by
      rw [← ha, inv_smul_smul₀ ha0]
    exact hlin (b * a⁻¹) (by rw [← hb, hv_eq, smul_smul])
  · rw [Set.not_subsingleton_iff] at hsub
    rcases hsub with ⟨x, hx, y, hy, hxy⟩
    let f : ULift.{u} Bool → S := fun b ↦ if b.down then ⟨x, hx⟩ else ⟨y, hy⟩
    have hfinj : Function.Injective f := by
      rintro ⟨b₁⟩ ⟨b₂⟩ h
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (congrArg Subtype.val h).symm hxy
      · exact absurd (congrArg Subtype.val h) hxy
      · rfl
    have hmk : Cardinal.mk (ULift.{u} Bool) = 2 := by simp
    exact hmk ▸ Cardinal.mk_le_of_injective hfinj

/-- The two-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin 2)` has topological dimension
at least `2`. -/
theorem two_le_topDim_euclideanSpace_fin_two :
    2 ≤ topDim ℂ (EuclideanSpace ℂ (Fin 2)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  refine two_le_topDim_of_ne_zero_of_forall_ne_smul (e₁ := e₀) (e₂ := e₁) ?_ ?_
  · intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp [e₀] at h
  · intro c hc
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    simp [e₀, e₁] at h

end TopDimLowerBound

/-! ### 2. Complemented Banach-Space Douglas Factorization and Hilbert Specialization -/

section BanachDouglas

variable {𝕜 X₁ X₂ X₃ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
  [NormedAddCommGroup X₃] [NormedSpace 𝕜 X₃]

/-- Algebraic reduced right factor `X₁ →ₗ[𝕜] M` sending `x` to the projection onto `M` along
`ker V` of any `V`-preimage of `U x`. -/
private noncomputable def banachRightFactorLinear
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    X₁ →ₗ[𝕜] M where
  toFun x :=
    M.projectionOntoL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm
      (Classical.choose (hRange ⟨x, rfl⟩))
  map_add' x₁ x₂ := by
    let z₁ := Classical.choose (hRange ⟨x₁, rfl⟩)
    let z₂ := Classical.choose (hRange ⟨x₂, rfl⟩)
    let z₁₂ := Classical.choose (hRange ⟨x₁ + x₂, rfl⟩)
    have hz₁ : V z₁ = U x₁ := Classical.choose_spec (hRange ⟨x₁, rfl⟩)
    have hz₂ : V z₂ = U x₂ := Classical.choose_spec (hRange ⟨x₂, rfl⟩)
    have hz₁₂ : V z₁₂ = U (x₁ + x₂) := Classical.choose_spec (hRange ⟨x₁ + x₂, rfl⟩)
    have hdiff : z₁₂ - (z₁ + z₂) ∈ LinearMap.ker (V : X₂ →ₗ[𝕜] X₃) := by
      change V (z₁₂ - (z₁ + z₂)) = 0
      rw [map_sub, map_add, hz₁₂, map_add, hz₁, hz₂, sub_self]
    have hproj :
        M.projectionOntoL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (z₁₂ - (z₁ + z₂)) = 0 :=
      Submodule.projectionOntoL_apply_eq_zero_of_mem_right hM.symm hdiff
    rwa [map_sub, sub_eq_zero, map_add] at hproj
  map_smul' r x := by
    let z := Classical.choose (hRange ⟨x, rfl⟩)
    let zr := Classical.choose (hRange ⟨r • x, rfl⟩)
    have hz : V z = U x := Classical.choose_spec (hRange ⟨x, rfl⟩)
    have hzr : V zr = U (r • x) := Classical.choose_spec (hRange ⟨r • x, rfl⟩)
    have hdiff : zr - r • z ∈ LinearMap.ker (V : X₂ →ₗ[𝕜] X₃) := by
      change V (zr - r • z) = 0
      rw [map_sub, map_smul, hzr, map_smul, hz, sub_self]
    have hproj : M.projectionOntoL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (zr - r • z) = 0 :=
      Submodule.projectionOntoL_apply_eq_zero_of_mem_right hM.symm hdiff
    rwa [map_sub, sub_eq_zero, map_smul] at hproj

private theorem apply_banachRightFactorLinear
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) (x : X₁) :
    V (banachRightFactorLinear U V hM hRange x : X₂) = U x := by
  let z := Classical.choose (hRange ⟨x, rfl⟩)
  have hz : V z = U x := Classical.choose_spec (hRange ⟨x, rfl⟩)
  have hsum := Submodule.projectionL_add_projectionL_eq_self hM.symm z
  have hker :
      V ((LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).projectionL M hM z) = 0 :=
    LinearMap.mem_ker.mp (Submodule.projectionL_apply_mem hM z)
  calc
    V (banachRightFactorLinear U V hM hRange x : X₂)
        = V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm z) := rfl
    _ = V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm z +
          (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).projectionL M hM z) := by
        rw [map_add, hker, add_zero]
    _ = U x := by rw [hsum, hz]

private theorem isClosed_graph_banachRightFactorLinear
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    IsClosed ((banachRightFactorLinear U V hM hRange).graph : Set (X₁ × M)) := by
  have heq :
      ((banachRightFactorLinear U V hM hRange).graph : Set (X₁ × M)) =
        {p : X₁ × M | V (p.2 : X₂) = U p.1} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact apply_banachRightFactorLinear U V hM hRange x
    · intro hVy
      apply Subtype.ext
      have hdiff :
          (y : X₂) - (banachRightFactorLinear U V hM hRange x : X₂) ∈
            LinearMap.ker (V : X₂ →ₗ[𝕜] X₃) ⊓ M := by
        refine ⟨?_, Submodule.sub_mem M y.2 (banachRightFactorLinear U V hM hRange x).2⟩
        change V ((y : X₂) - (banachRightFactorLinear U V hM hRange x : X₂)) = 0
        rw [map_sub, hVy, apply_banachRightFactorLinear, sub_self]
      rw [hM.isCompl.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
      exact hdiff
  rw [heq]
  exact isClosed_eq (V.continuous.comp (continuous_subtype_val.comp continuous_snd))
    (U.continuous.comp continuous_fst)

variable [CompleteSpace X₁] [CompleteSpace X₂]

/-- Canonical reduced right Douglas factor of `U : X₁ →L[𝕜] X₃` through `V : X₂ →L[𝕜] X₃` along a
topological complement `M` of `ker V`. When `range U ≤ range V`, it maps each `x : X₁` to the
unique vector `y ∈ M` satisfying `V y = U x` (continuous by Banach's Closed Graph Theorem); when
`¬ range U ≤ range V`, it defaults to `0`. -/
noncomputable def banachRightFactorThru
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) : X₁ →L[𝕜] X₂ := by
  classical
  exact if hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) then
    have : CompleteSpace M := hM.isClosed'.completeSpace_coe
    M.subtypeL ∘L
      ContinuousLinearMap.ofIsClosedGraph
        (isClosed_graph_banachRightFactorLinear U V hM hRange)
  else 0

/-- Defining characterization of `banachRightFactorThru`: if `range U ≤ range V`, its values lie in
`M` and `V ∘L banachRightFactorThru U V hM = U`; otherwise `banachRightFactorThru U V hM = 0`. -/
theorem banachRightFactorThru_def
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) :
    (LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) →
        (∀ x : X₁, banachRightFactorThru U V hM x ∈ M) ∧
          V ∘L banachRightFactorThru U V hM = U) ∧
      (¬ LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) →
        banachRightFactorThru U V hM = 0) := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [banachRightFactorThru, dite_eq_left_of_eq_true (eq_true h)]
    exact (banachRightFactorLinear U V hM h x).2
  · ext x
    rw [comp_apply, banachRightFactorThru, dite_eq_left_of_eq_true (eq_true h)]
    exact apply_banachRightFactorLinear U V hM h x
  · rw [banachRightFactorThru, dite_eq_right_of_eq_false (eq_false h)]

/-- When `¬ range U ≤ range V`, `banachRightFactorThru U V hM` defaults to `0`. -/
theorem banachRightFactorThru_of_not_range_le
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (h : ¬ LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    banachRightFactorThru U V hM = 0 :=
  (banachRightFactorThru_def U V hM).2 h

/-- When `range U ≤ range V`, composing `V` with `banachRightFactorThru U V hM` recovers `U`. -/
theorem comp_banachRightFactorThru
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    V ∘L banachRightFactorThru U V hM = U :=
  ((banachRightFactorThru_def U V hM).1 hRange).2

/-- Pointwise evaluation identity `V (banachRightFactorThru U V hM x) = U x` under
`range U ≤ range V`. -/
@[simp, grind =]
theorem apply_banachRightFactorThru
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) (x : X₁) :
    V (banachRightFactorThru U V hM x) = U x :=
  DFunLike.congr_fun (comp_banachRightFactorThru hM hRange) x

/-- Every value of `banachRightFactorThru U V hM` belongs to the complement `M`. -/
@[simp]
theorem banachRightFactorThru_apply_mem
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) (x : X₁) :
    banachRightFactorThru U V hM x ∈ M := by
  by_cases h : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)
  · exact ((banachRightFactorThru_def U V hM).1 h).1 x
  · rw [banachRightFactorThru_of_not_range_le hM h, zero_apply]
    exact Submodule.zero_mem M

/-- The range of `banachRightFactorThru U V hM` is contained in `M`. -/
theorem range_banachRightFactorThru_le
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) :
    LinearMap.range (banachRightFactorThru U V hM : X₁ →ₗ[𝕜] X₂) ≤ M := by
  rintro _ ⟨x, rfl⟩
  exact banachRightFactorThru_apply_mem U V hM x

/-- Under `range U ≤ range V`, the kernel of `banachRightFactorThru U V hM` equals `ker U`. -/
theorem ker_banachRightFactorThru
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    LinearMap.ker (banachRightFactorThru U V hM : X₁ →ₗ[𝕜] X₂) =
      LinearMap.ker (U : X₁ →ₗ[𝕜] X₃) := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← apply_banachRightFactorThru hM hRange x, hx, map_zero]
  · have hmem : banachRightFactorThru U V hM x ∈ LinearMap.ker (V : X₂ →ₗ[𝕜] X₃) ⊓ M := by
      refine ⟨?_, banachRightFactorThru_apply_mem U V hM x⟩
      change V (banachRightFactorThru U V hM x) = 0
      rw [apply_banachRightFactorThru hM hRange x, hx]
    rwa [hM.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem

/-- Projecting any right factor `W` satisfying `U = V ∘L W` onto `M` along `ker V` recovers
`banachRightFactorThru U V hM`. -/
theorem projectionL_comp_eq_banachRightFactorThru
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    {W : X₁ →L[𝕜] X₂} (hW : U = V ∘L W) :
    M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm ∘L W =
      banachRightFactorThru U V hM := by
  have hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) := by
    rw [hW]
    rintro _ ⟨x, rfl⟩
    exact ⟨W x, rfl⟩
  ext x
  rw [comp_apply]
  have hsum := Submodule.projectionL_add_projectionL_eq_self hM.symm (W x)
  have hkerV :
      V ((LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).projectionL M hM (W x)) = 0 :=
    LinearMap.mem_ker.mp (Submodule.projectionL_apply_mem hM (W x))
  have hVproj : V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (W x)) = U x := by
    calc
      V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (W x))
          = V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (W x) +
              (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).projectionL M hM (W x)) := by
            rw [map_add, hkerV, add_zero]
      _ = V (W x) := by rw [hsum]
      _ = U x := (DFunLike.congr_fun hW x).symm
  have hdiff :
      M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (W x) -
          banachRightFactorThru U V hM x ∈
        LinearMap.ker (V : X₂ →ₗ[𝕜] X₃) ⊓ M := by
    refine ⟨?_, Submodule.sub_mem M (Submodule.projectionL_apply_mem hM.symm (W x))
      (banachRightFactorThru_apply_mem U V hM x)⟩
    change V (M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm (W x) -
      banachRightFactorThru U V hM x) = 0
    rw [map_sub, hVproj, apply_banachRightFactorThru hM hRange x, sub_self]
  rwa [hM.isCompl.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff

/-- Under `range U ≤ range V`, an operator `W₀ : X₁ →L[𝕜] X₂` equals
`banachRightFactorThru U V hM` if and only if `U = V ∘L W₀` and `range W₀ ≤ M`. -/
theorem eq_banachRightFactorThru_iff
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃))
    {W₀ : X₁ →L[𝕜] X₂} :
    W₀ = banachRightFactorThru U V hM ↔
      U = V ∘L W₀ ∧ LinearMap.range (W₀ : X₁ →ₗ[𝕜] X₂) ≤ M := by
  refine ⟨?_, fun ⟨hVW, hWM⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨(comp_banachRightFactorThru hM hRange).symm, range_banachRightFactorThru_le U V hM⟩
  · rw [← projectionL_comp_eq_banachRightFactorThru hM hVW]
    ext x
    exact ((Submodule.projectionL_eq_self_iff hM.symm (W₀ x)).mpr (hWM ⟨x, rfl⟩)).symm

/-- Any right factor `W₀ : X₁ →L[𝕜] X₂` satisfying `U = V ∘L W₀` and `range W₀ ≤ M` has
`ker W₀ = ker U`. -/
theorem ker_eq_of_comp_eq_of_range_le_compl
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    {W₀ : X₁ →L[𝕜] X₂} (hVW : U = V ∘L W₀) (hWM : LinearMap.range (W₀ : X₁ →ₗ[𝕜] X₂) ≤ M) :
    LinearMap.ker (W₀ : X₁ →ₗ[𝕜] X₂) = LinearMap.ker (U : X₁ →ₗ[𝕜] X₃) := by
  have hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) := by
    rw [hVW]
    rintro _ ⟨x, rfl⟩
    exact ⟨W₀ x, rfl⟩
  rw [(eq_banachRightFactorThru_iff hM hRange).mpr ⟨hVW, hWM⟩]
  exact ker_banachRightFactorThru hM hRange

/-- **Sharp Complemented Banach Douglas Uniqueness.** Given a topological complement `M` of
`ker V` and `range U ≤ range V`, there exists a unique bounded operator `W₀ : X₁ →L[𝕜] X₂`
satisfying `U = V ∘L W₀` and `range W₀ ≤ M`. -/
theorem existsUnique_comp_eq_and_range_le_compl
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    ∃! W₀ : X₁ →L[𝕜] X₂, U = V ∘L W₀ ∧ LinearMap.range (W₀ : X₁ →ₗ[𝕜] X₂) ≤ M :=
  ⟨banachRightFactorThru U V hM,
    ⟨(comp_banachRightFactorThru hM hRange).symm, range_banachRightFactorThru_le U V hM⟩,
    fun _ hW ↦ (eq_banachRightFactorThru_iff hM hRange).mpr hW⟩

@[simp, grind =]
theorem banachRightFactorThru_zero_left
    (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) :
    banachRightFactorThru (0 : X₁ →L[𝕜] X₃) V hM = 0 := by
  have h0 : LinearMap.range ((0 : X₁ →L[𝕜] X₃) : X₁ →ₗ[𝕜] X₃) ≤
      LinearMap.range (V : X₂ →ₗ[𝕜] X₃) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨0, by simp⟩
  exact ((eq_banachRightFactorThru_iff hM h0).mpr ⟨(comp_zero V).symm, by simp⟩).symm

@[simp, grind =]
theorem banachRightFactorThru_self
    (V : X₂ →L[𝕜] X₃) {M : Submodule 𝕜 X₂}
    (hM : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl M) :
    banachRightFactorThru V V hM =
      M.projectionL (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) hM.symm := by
  simpa only [comp_id] using
    (projectionL_comp_eq_banachRightFactorThru hM (W := .id 𝕜 X₂) (comp_id V).symm).symm

/-- **Complemented Banach Douglas Range-Inclusion Equivalence.** When `ker V` is topologically
complemented in `X₂`, algebraic range inclusion `range U ≤ range V` holds if and only if
`U = V ∘L W` for some bounded operator `W : X₁ →L[𝕜] X₂`. -/
theorem range_le_iff_exists_comp_eq_of_closedComplemented_ker
    (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃)
    (hCompl : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).ClosedComplemented) :
    LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) ↔
      ∃ W : X₁ →L[𝕜] X₂, U = V ∘L W := by
  constructor
  · intro hRange
    obtain ⟨M, hM⟩ := hCompl.exists_isTopCompl
    exact ⟨banachRightFactorThru U V hM, (comp_banachRightFactorThru hM hRange).symm⟩
  · rintro ⟨W, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨W x, rfl⟩

/-- When `ker V` is topologically complemented in `X₂` and `range U ≤ range V`, there exists a
bounded right factor `W₀ : X₁ →L[𝕜] X₂` satisfying both `U = V ∘L W₀` and `ker W₀ = ker U`. -/
theorem exists_comp_eq_and_ker_eq_of_closedComplemented_ker
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃}
    (hCompl : (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).ClosedComplemented)
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    ∃ W₀ : X₁ →L[𝕜] X₂,
      U = V ∘L W₀ ∧ LinearMap.ker (W₀ : X₁ →ₗ[𝕜] X₂) = LinearMap.ker (U : X₁ →ₗ[𝕜] X₃) := by
  obtain ⟨M, hM⟩ := hCompl.exists_isTopCompl
  exact ⟨banachRightFactorThru U V hM,
    (comp_banachRightFactorThru hM hRange).symm, ker_banachRightFactorThru hM hRange⟩

end BanachDouglas

section HilbertDouglas

variable {𝕜 X₁ X₂ X₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace 𝕜 X₂] [CompleteSpace X₂]
  [NormedAddCommGroup X₃] [NormedSpace 𝕜 X₃]

/-- For any continuous linear operator `V : X₂ →L[𝕜] X₃` out of a Hilbert space `X₂`, `ker V` and
`(ker V)ᗮ` form a topological direct sum in `X₂`. -/
theorem isTopCompl_ker_orthogonal (V : X₂ →L[𝕜] X₃) :
    (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).IsTopCompl (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃))ᗮ := by
  have : CompleteSpace ↥(LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)) := V.isClosed_ker.completeSpace_coe
  exact (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).isTopCompl_orthogonal

/-- Every continuous linear operator out of a Hilbert space has a topologically complemented
kernel. -/
theorem closedComplemented_ker_of_hilbert (V : X₂ →L[𝕜] X₃) :
    (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃)).ClosedComplemented :=
  (isTopCompl_ker_orthogonal V).closedComplemented

/-- **Unconditional Hilbert-Codomain-Factor Douglas Equivalence.** When `X₁` is a Banach space,
`X₂` is a Hilbert space, and `X₃` is a normed space over `𝕜`, `range U ≤ range V` holds if and
only if `U = V ∘L W` for some bounded operator `W : X₁ →L[𝕜] X₂`. -/
theorem hilbert_range_le_iff_exists_comp_eq (U : X₁ →L[𝕜] X₃) (V : X₂ →L[𝕜] X₃) :
    LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃) ↔
      ∃ W : X₁ →L[𝕜] X₂, U = V ∘L W :=
  range_le_iff_exists_comp_eq_of_closedComplemented_ker U V (closedComplemented_ker_of_hilbert V)

/-- **Unconditional Hilbert Douglas Uniqueness.** When `X₂` is a Hilbert space and
`range U ≤ range V`, there exists a unique bounded operator `W₀ : X₁ →L[𝕜] X₂` satisfying
`U = V ∘L W₀` and `range W₀ ≤ (ker V)ᗮ`. -/
theorem hilbert_existsUnique_comp_eq_and_range_le_orthogonal_ker
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃}
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    ∃! W₀ : X₁ →L[𝕜] X₂,
      U = V ∘L W₀ ∧ LinearMap.range (W₀ : X₁ →ₗ[𝕜] X₂) ≤ (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃))ᗮ :=
  existsUnique_comp_eq_and_range_le_compl (isTopCompl_ker_orthogonal V) hRange

/-- On a Hilbert space `X₂`, any bounded right factor `W₀` satisfying `U = V ∘L W₀` and
`range W₀ ≤ (ker V)ᗮ` satisfies `ker W₀ = ker U`. -/
theorem hilbert_ker_eq_of_comp_eq_of_range_le_orthogonal_ker
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃} {W₀ : X₁ →L[𝕜] X₂}
    (hVW : U = V ∘L W₀)
    (hWM : LinearMap.range (W₀ : X₁ →ₗ[𝕜] X₂) ≤ (LinearMap.ker (V : X₂ →ₗ[𝕜] X₃))ᗮ) :
    LinearMap.ker (W₀ : X₁ →ₗ[𝕜] X₂) = LinearMap.ker (U : X₁ →ₗ[𝕜] X₃) :=
  ker_eq_of_comp_eq_of_range_le_compl (isTopCompl_ker_orthogonal V) hVW hWM

/-- When `X₂` is a Hilbert space and `range U ≤ range V`, there exists `W₀ : X₁ →L[𝕜] X₂`
satisfying `U = V ∘L W₀`, `range W₀ ≤ (ker V)ᗮ`, and `ker W₀ = ker U`. -/
theorem hilbert_exists_comp_eq_and_ker_eq
    {U : X₁ →L[𝕜] X₃} {V : X₂ →L[𝕜] X₃}
    (hRange : LinearMap.range (U : X₁ →ₗ[𝕜] X₃) ≤ LinearMap.range (V : X₂ →ₗ[𝕜] X₃)) :
    ∃ W₀ : X₁ →L[𝕜] X₂,
      U = V ∘L W₀ ∧ LinearMap.ker (W₀ : X₁ →ₗ[𝕜] X₂) = LinearMap.ker (U : X₁ →ₗ[𝕜] X₃) :=
  exists_comp_eq_and_ker_eq_of_closedComplemented_ker
    (closedComplemented_ker_of_hilbert V) hRange

end HilbertDouglas

section HilbertComparison

variable {𝕜 H₁ H₂ H₃ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]

/-- When all three spaces are inner product spaces (with `H₁` and `H₂` complete), the Banach
reduced right factor along `(ker V)ᗮ` coincides unconditionally with
`ContinuousLinearMap.rightFactorThru`. -/
theorem banachRightFactorThru_orthogonal_eq_rightFactorThru
    (U : H₁ →L[𝕜] H₃) (V : H₂ →L[𝕜] H₃) :
    banachRightFactorThru U V (isTopCompl_ker_orthogonal V) = U.rightFactorThru V := by
  by_cases hRange : LinearMap.range (U : H₁ →ₗ[𝕜] H₃) ≤ LinearMap.range (V : H₂ →ₗ[𝕜] H₃)
  · exact (ContinuousLinearMap.eq_rightFactorThru_iff hRange).mpr
      ⟨comp_banachRightFactorThru (isTopCompl_ker_orthogonal V) hRange,
        range_banachRightFactorThru_le U V (isTopCompl_ker_orthogonal V)⟩
  · rw [banachRightFactorThru_of_not_range_le (isTopCompl_ker_orthogonal V) hRange,
      ContinuousLinearMap.rightFactorThru_of_not_range_le hRange]

variable [CompleteSpace H₃]

/-- Complete Hilbert-space Douglas factorization and orthogonal-complement uniqueness via
`ContinuousLinearMap.rightFactorThru`. -/
theorem hilbert_douglas_factorization (U : H₁ →L[𝕜] H₃) (V : H₂ →L[𝕜] H₃) :
    (LinearMap.range (U : H₁ →ₗ[𝕜] H₃) ≤ LinearMap.range (V : H₂ →ₗ[𝕜] H₃) ↔
        ∃ W : H₁ →L[𝕜] H₂, U = V ∘L W) ∧
      (LinearMap.range (U : H₁ →ₗ[𝕜] H₃) ≤ LinearMap.range (V : H₂ →ₗ[𝕜] H₃) →
        (∃! W₀ : H₁ →L[𝕜] H₂,
            U = V ∘L W₀ ∧
              LinearMap.range (W₀ : H₁ →ₗ[𝕜] H₂) ≤ (LinearMap.ker (V : H₂ →ₗ[𝕜] H₃))ᗮ) ∧
          LinearMap.ker (U.rightFactorThru V : H₁ →ₗ[𝕜] H₂) =
            LinearMap.ker (U : H₁ →ₗ[𝕜] H₃)) := by
  refine ⟨(ContinuousLinearMap.range_le_iff_exists_comp_eq U V).trans
      (exists_congr fun _ ↦ eq_comm), fun hRange ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨W₀, ⟨hVW₀, hW₀range⟩, huniq⟩ :=
      ContinuousLinearMap.existsUnique_comp_eq_and_range_le_orthogonal_ker hRange
    exact ⟨W₀, ⟨hVW₀.symm, hW₀range⟩, fun D ⟨hVD, hDrange⟩ ↦ huniq D ⟨hVD.symm, hDrange⟩⟩
  · exact ContinuousLinearMap.ker_rightFactorThru hRange

end HilbertComparison

/-! ### 3. Whitley's Proof of Phillips' Theorem (`c₀` Uncomplemented in `ℓ^∞`) -/

/-- The complex Banach space $\ell^\infty(\mathbb{N} \times \mathbb{Z}, \mathbb{C})$ of bounded
complex functions on the dyadic index set $\mathbb{N} \times \mathbb{Z}$. -/
abbrev lInftyTree : Type := lp (fun _ : ℕ × ℤ ↦ ℂ) ⊤

/-- `lInftyTree` has topological dimension at least `2` over `ℂ`. -/
theorem two_le_topDim_lInftyTree : 2 ≤ topDim ℂ lInftyTree := by
  let e₀ : lInftyTree := lp.single ⊤ (0, 0) 1
  let e₁ : lInftyTree := lp.single ⊤ (1, 0) 1
  refine two_le_topDim_of_ne_zero_of_forall_ne_smul (e₁ := e₀) (e₂ := e₁) ?_ ?_
  · intro h0
    have h := congrArg (fun v : lInftyTree ↦ (v : ℕ × ℤ → ℂ) (0, 0)) h0
    simp [e₀] at h
  · intro c hc
    have h := congrArg (fun v : lInftyTree ↦ (v : ℕ × ℤ → ℂ) (1, 0)) hc
    simp [e₀, e₁] at h

/-- The closed subspace $c_0(\mathbb{N} \times \mathbb{Z}, \mathbb{C}) \subseteq \ell^\infty$
consisting of bounded sequences tending to `0` along the cofinite filter on `ℕ × ℤ`. -/
def c0TreeSub : Submodule ℂ lInftyTree where
  carrier :=
    {x : lInftyTree |
      Filter.Tendsto (fun i : ℕ × ℤ ↦ (x : ℕ × ℤ → ℂ) i) Filter.cofinite (nhds 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simpa using hx.add hy
  smul_mem' c {x} hx := by simpa using hx.const_smul c

theorem c0TreeSub_def :
    (c0TreeSub : Set lInftyTree) =
      {x : lInftyTree |
        Filter.Tendsto (fun i : ℕ × ℤ ↦ (x : ℕ × ℤ → ℂ) i) Filter.cofinite (nhds 0)} := by
  rfl

@[simp, grind =]
theorem mem_c0TreeSub_iff {x : lInftyTree} :
    x ∈ c0TreeSub ↔
      Filter.Tendsto (fun i : ℕ × ℤ ↦ (x : ℕ × ℤ → ℂ) i) Filter.cofinite (nhds 0) := by
  rfl

/-- `c0TreeSub` is a closed subspace of `lInftyTree` (providing `NormedAddCommGroup` on
`lInftyTree ⧸ c0TreeSub`). -/
instance isClosed_c0TreeSub : IsClosed (c0TreeSub : Set lInftyTree) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_c0TreeSub_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, mem_c0TreeSub_iff, Metric.tendsto_nhds] at hy
  filter_upwards [hy (ε / 2) (half_pos hε)] with i hi
  rw [dist_zero_right] at hi ⊢
  rw [dist_eq_norm] at hxy
  have hcoord : ‖(x - y : lInftyTree) i‖ < ε / 2 :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i).trans_lt hxy
  have hsum : (x : ℕ × ℤ → ℂ) i = (x - y : lInftyTree) i + (y : ℕ × ℤ → ℂ) i := by
    simp
  rw [hsum]
  calc
    ‖(x - y : lInftyTree) i + (y : ℕ × ℤ → ℂ) i‖
        ≤ ‖(x - y : lInftyTree) i‖ + ‖(y : ℕ × ℤ → ℂ) i‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hcoord hi
    _ = ε := add_halves ε

theorem c0TreeSub_mem_closedSubspaces : c0TreeSub ∈ closedSubspaces ℂ lInftyTree :=
  mem_closedSubspaces_iff.mpr isClosed_c0TreeSub

private theorem mem_c0TreeSub_of_finite_support {x : lInftyTree}
    (hfin : {i : ℕ × ℤ | (x : ℕ × ℤ → ℂ) i ≠ 0}.Finite) :
    x ∈ c0TreeSub := by
  rw [mem_c0TreeSub_iff]
  exact tendsto_const_nhds.congr'
    (Filter.eventually_cofinite.mpr (hfin.subset fun i hi h0 ↦ hi h0.symm))

/-- `c0TreeSub` is nontrivial (`c0TreeSub ≠ ⊥`). -/
theorem c0TreeSub_ne_bot : c0TreeSub ≠ ⊥ := by
  intro hbot
  let e₀ : lInftyTree := lp.single ⊤ (0, 0) 1
  have he₀_mem : e₀ ∈ c0TreeSub := by
    refine mem_c0TreeSub_of_finite_support ((finite_singleton ((0 : ℕ), (0 : ℤ))).subset ?_)
    intro i hi
    rw [Set.mem_singleton_iff]
    by_contra hne
    apply hi
    simp [e₀, hne]
  rw [hbot, Submodule.mem_bot] at he₀_mem
  have h := congrArg (fun v : lInftyTree ↦ (v : ℕ × ℤ → ℂ) (0, 0)) he₀_mem
  simp [e₀] at h

/-- Bounded `1`-indicator of a subset `A ⊆ ℕ × ℤ` as an element of `lInftyTree`. -/
private noncomputable def indSet (A : Set (ℕ × ℤ)) : lInftyTree :=
  ⟨Set.indicator A (fun _ ↦ (1 : ℂ)),
    memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ A
      · simp [Set.indicator_of_mem hi]
      · simp [Set.indicator_of_notMem hi]⟩⟩

private theorem indSet_apply_of_mem {A : Set (ℕ × ℤ)} {i : ℕ × ℤ} (hi : i ∈ A) :
    (indSet A : ℕ × ℤ → ℂ) i = 1 := by
  change Set.indicator A (fun _ : ℕ × ℤ ↦ (1 : ℂ)) i = 1
  exact Set.indicator_of_mem hi _

private theorem indSet_apply_of_notMem {A : Set (ℕ × ℤ)} {i : ℕ × ℤ} (hi : i ∉ A) :
    (indSet A : ℕ × ℤ → ℂ) i = 0 := by
  change Set.indicator A (fun _ : ℕ × ℤ ↦ (1 : ℂ)) i = 0
  exact Set.indicator_of_notMem hi _

private theorem indSet_sub_diff_mem_c0TreeSub (A : Set (ℕ × ℤ)) {B : Set (ℕ × ℤ)}
    (hB : B.Finite) : indSet A - indSet (A \ B) ∈ c0TreeSub := by
  refine mem_c0TreeSub_of_finite_support (hB.subset fun i hi ↦ ?_)
  by_contra hiB
  apply hi
  simp only [lp.coeFn_sub, Pi.sub_apply]
  by_cases hiA : i ∈ A
  · have hiAB : i ∈ A \ B := ⟨hiA, hiB⟩
    rw [indSet_apply_of_mem hiA, indSet_apply_of_mem hiAB, sub_self]
  · have hiAB : i ∉ A \ B := fun h ↦ hiA h.1
    rw [indSet_apply_of_notMem hiA, indSet_apply_of_notMem hiAB, sub_self]

private theorem indSet_notMem_c0TreeSub_of_infinite {A : Set (ℕ × ℤ)} (hA : A.Infinite) :
    indSet A ∉ c0TreeSub := by
  intro hmem
  rw [mem_c0TreeSub_iff, Metric.tendsto_nhds] at hmem
  have hfin : {i : ℕ × ℤ | ¬ dist ((indSet A : ℕ × ℤ → ℂ) i) 0 < (1 / 2 : ℝ)}.Finite :=
    Filter.mem_cofinite.mp (hmem (1 / 2) (by norm_num))
  refine hA (hfin.subset fun i hi hlt ↦ ?_)
  rw [indSet_apply_of_mem hi, dist_zero_right, norm_one] at hlt
  linarith

private theorem norm_sum_smul_indSet_le_one {F : Finset ℝ} {clean : ℝ → Set (ℕ × ℤ)}
    (hdisj : (F : Set ℝ).PairwiseDisjoint clean) {c : ℝ → ℂ} (hc : ∀ r ∈ F, ‖c r‖ ≤ 1) :
    ‖∑ r ∈ F, c r • indSet (clean r)‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hex : ∃ r₀ ∈ F, i ∈ clean r₀
  · rcases hex with ⟨r₀, hr₀F, hi₀⟩
    have hsum :
        (∑ r ∈ F, c r * (indSet (clean r) : ℕ × ℤ → ℂ) i) = c r₀ := by
      rw [Finset.sum_eq_single r₀]
      · rw [indSet_apply_of_mem hi₀, mul_one]
      · intro r hrF hne
        have hdis := hdisj hr₀F hrF hne.symm
        have hnot : i ∉ clean r := Set.disjoint_left.mp hdis hi₀
        rw [indSet_apply_of_notMem hnot, mul_zero]
      · intro hnot
        exact False.elim (hnot hr₀F)
    rw [hsum]
    exact hc r₀ hr₀F
  · push Not at hex
    have hsum : (∑ r ∈ F, c r * (indSet (clean r) : ℕ × ℤ → ℂ) i) = 0 :=
      Finset.sum_eq_zero fun r hrF ↦ by rw [indSet_apply_of_notMem (hex r hrF), mul_zero]
    rw [hsum, norm_zero]
    exact zero_le_one

/-- Whitley's dyadic branch $B_r = \{(k, \lfloor 2^k r \rfloor) : k \in \mathbb{N}\}$ in
$\mathbb{N} \times \mathbb{Z}$ for $r \in \mathbb{R}$. -/
private noncomputable def branch (r : ℝ) : Set (ℕ × ℤ) :=
  Set.range (fun k : ℕ ↦ (k, ⌊(2 : ℝ) ^ k * r⌋))

private theorem infinite_branch (r : ℝ) : (branch r).Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).1

private theorem indBranch_notMem_c0TreeSub (r : ℝ) : indSet (branch r) ∉ c0TreeSub :=
  indSet_notMem_c0TreeSub_of_infinite (infinite_branch r)

/-- `c0TreeSub` is a proper subspace (`c0TreeSub ≠ ⊤`). -/
theorem c0TreeSub_ne_top : c0TreeSub ≠ ⊤ := by
  intro htop
  exact indBranch_notMem_c0TreeSub 0 (htop ▸ Submodule.mem_top)

private theorem finite_branch_inter {r s : ℝ} (hrs : r ≠ s) :
    (branch r ∩ branch s).Finite := by
  have hpos : 0 < |r - s| := abs_sub_pos.mpr hrs
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / |r - s|)
  refine ((Finset.finite_toSet (Finset.range K)).image
    (fun k : ℕ ↦ (k, ⌊(2 : ℝ) ^ k * r⌋))).subset ?_
  rintro ⟨k, m⟩ ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk₁.symm
  obtain ⟨rfl, hm₂⟩ := Prod.mk.inj hk₂.symm
  refine ⟨k, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hkK
  have hpow_nat : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hpow : (K : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkK
      _ ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hpow_nat
      _ = (2 : ℝ) ^ k := by push_cast; rfl
  have h2lt : 2 < (2 : ℝ) ^ k * |r - s| := by
    have hdiv := (div_lt_iff₀ hpos).mp (hK.trans_le hpow)
    linarith
  have hdiff_gt : 2 < |(2 : ℝ) ^ k * r - (2 : ℝ) ^ k * s| := by
    have hmul :
        |(2 : ℝ) ^ k * r - (2 : ℝ) ^ k * s| = (2 : ℝ) ^ k * |r - s| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    linarith
  let a := (2 : ℝ) ^ k * r
  let b := (2 : ℝ) ^ k * s
  have ha₁ : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have ha₂ : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
  have hb₁ : (⌊a⌋ : ℝ) ≤ b := hm₂ ▸ Int.floor_le b
  have hb₂ : b < (⌊a⌋ : ℝ) + 1 := hm₂ ▸ Int.lt_floor_add_one b
  have hab : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem countable_support_of_finset_sum_norm_le {g : ℝ → ℂ} {C : ℝ}
    (hbound : ∀ F : Finset ℝ, ∑ r ∈ F, ‖g r‖ ≤ C) :
    {r : ℝ | g r ≠ 0}.Countable := by
  have hC : 0 ≤ C := by simpa using hbound ∅
  have hsub :
      {r : ℝ | g r ≠ 0} ⊆ ⋃ n : ℕ, {r : ℝ | ((n : ℝ) + 1)⁻¹ ≤ ‖g r‖} := by
    intro r hr
    have hpos : 0 < ‖g r‖ := norm_pos_iff.mpr hr
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖g r‖)
    rw [Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.mem_ofPred_eq]
    have hn' : 1 / ‖g r‖ < (n : ℝ) + 1 := by linarith
    have hmul : 1 < ((n : ℝ) + 1) * ‖g r‖ := (div_lt_iff₀ hpos).mp hn'
    exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr hmul.le
  refine (Set.countable_iUnion fun n ↦ ?_).mono hsub
  refine Set.Finite.countable ?_
  by_contra hinf
  rw [← Set.Infinite] at hinf
  let m : ℕ := Nat.floor (C * ((n : ℝ) + 1)) + 1
  obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq m
  have hsum_ge : (m : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ ∑ r ∈ F, ‖g r‖ := by
    calc
      (m : ℝ) * ((n : ℝ) + 1)⁻¹
          = ∑ _r ∈ F, ((n : ℝ) + 1)⁻¹ := by simp [hFcard]
      _ ≤ ∑ r ∈ F, ‖g r‖ := Finset.sum_le_sum fun r hrF ↦ hFS hrF
  have hsum_le : (m : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ C := hsum_ge.trans (hbound F)
  have hm_le : (m : ℝ) ≤ C * ((n : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_right hsum_le hn_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at this
  have hm_gt : C * ((n : ℝ) + 1) < (m : ℝ) := by
    change C * ((n : ℝ) + 1) < ((Nat.floor (C * ((n : ℝ) + 1)) + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- **Phillips' Theorem (via Whitley, 1966).** The subspace `c0TreeSub` of sequences vanishing at
infinity is not topologically complemented in `lInftyTree`. -/
theorem not_closedComplemented_c0TreeSub : ¬ c0TreeSub.ClosedComplemented := by
  classical
  rintro ⟨P, hP⟩
  let Q : lInftyTree →L[ℂ] lInftyTree := c0TreeSub.subtypeL ∘L P - .id ℂ lInftyTree
  have hQ_zero_of_mem : ∀ {y : lInftyTree}, y ∈ c0TreeSub → Q y = 0 := by
    intro y hy
    let ySub : c0TreeSub := ⟨y, hy⟩
    have hPy : P ySub = ySub := hP ySub
    change (P y : lInftyTree) - y = 0
    have hval : (P y : lInftyTree) = y := congrArg Subtype.val hPy
    rw [hval, sub_self]
  have hmem_of_Q_zero : ∀ {x : lInftyTree}, Q x = 0 → x ∈ c0TreeSub := by
    intro x hx
    change (P x : lInftyTree) - x = 0 at hx
    rw [← sub_eq_zero.mp hx]
    exact (P x).2
  let φ : ℕ × ℤ → (lInftyTree →L[ℂ] ℂ) :=
    fun i ↦ (lp.evalCLM ℂ (fun _ : ℕ × ℤ ↦ ℂ) ⊤ i) ∘L Q
  have hcount : ∀ i : ℕ × ℤ, {r : ℝ | φ i (indSet (branch r)) ≠ 0}.Countable := by
    intro i
    refine countable_support_of_finset_sum_norm_le (C := ‖Q‖) fun F ↦ ?_
    let bad : Set (ℕ × ℤ) := ⋃ r ∈ F, ⋃ s ∈ F.erase r, (branch r ∩ branch s)
    have hbad_fin : bad.Finite :=
      F.finite_toSet.biUnion fun r _ ↦
        (F.erase r).finite_toSet.biUnion fun s hs ↦
          finite_branch_inter (Finset.ne_of_mem_erase hs).symm
    let clean : ℝ → Set (ℕ × ℤ) := fun r ↦ branch r \ bad
    have hdisj : (F : Set ℝ).PairwiseDisjoint clean := by
      intro r hrF s hsF hrs
      refine Set.disjoint_left.mpr fun p hpr hps ↦ hpr.2 ?_
      refine Set.mem_biUnion hrF (Set.mem_biUnion ?_ ⟨hpr.1, hps.1⟩)
      exact Finset.mem_erase.mpr ⟨hrs.symm, hsF⟩
    have hφ_eq : ∀ r : ℝ, φ i (indSet (branch r)) = φ i (indSet (clean r)) := by
      intro r
      rw [← sub_eq_zero, ← map_sub]
      change (Q (indSet (branch r) - indSet (clean r)) : ℕ × ℤ → ℂ) i = 0
      rw [hQ_zero_of_mem (indSet_sub_diff_mem_c0TreeSub (branch r) hbad_fin)]
      rfl
    let w : ℝ → ℂ := fun r ↦ φ i (indSet (clean r))
    let c : ℝ → ℂ := fun r ↦ if w r = 0 then 0 else ((‖w r‖ : ℝ) : ℂ) / w r
    have hc_norm : ∀ r ∈ F, ‖c r‖ ≤ 1 := by
      intro r _
      by_cases hw : w r = 0
      · simp [c, hw]
      · simp only [c, hw, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
        rw [div_self (norm_ne_zero_iff.mpr hw)]
    have hc_mul : ∀ r : ℝ, c r * w r = ((‖w r‖ : ℝ) : ℂ) := by
      intro r
      by_cases hw : w r = 0
      · simp [c, hw]
      · simp only [c, hw, ↓reduceIte]
        exact div_mul_cancel₀ _ hw
    let u : lInftyTree := ∑ r ∈ F, c r • indSet (clean r)
    have hu_norm : ‖u‖ ≤ 1 := norm_sum_smul_indSet_le_one hdisj hc_norm
    have hφu : φ i u = ((∑ r ∈ F, ‖w r‖ : ℝ) : ℂ) := by
      simp only [u, map_sum, map_smul, smul_eq_mul]
      calc
        ∑ r ∈ F, c r * φ i (indSet (clean r))
            = ∑ r ∈ F, ((‖w r‖ : ℝ) : ℂ) := Finset.sum_congr rfl fun r _ ↦ hc_mul r
        _ = ((∑ r ∈ F, ‖w r‖ : ℝ) : ℂ) := by push_cast; rfl
    have hsum_nonneg : 0 ≤ ∑ r ∈ F, ‖w r‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnorm_φu : ∑ r ∈ F, ‖w r‖ = ‖φ i u‖ := by
      rw [hφu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
    have hle_Qu : ‖φ i u‖ ≤ ‖Q‖ := by
      calc
        ‖φ i u‖ = ‖(Q u : ℕ × ℤ → ℂ) i‖ := rfl
        _ ≤ ‖Q u‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (Q u) i
        _ ≤ ‖Q‖ * ‖u‖ := Q.le_opNorm u
        _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg Q)
        _ = ‖Q‖ := mul_one ‖Q‖
    calc
      ∑ r ∈ F, ‖φ i (indSet (branch r))‖
          = ∑ r ∈ F, ‖w r‖ := Finset.sum_congr rfl fun r _ ↦ by rw [hφ_eq r]
      _ = ‖φ i u‖ := hnorm_φu
      _ ≤ ‖Q‖ := hle_Qu
  let S : Set ℝ := ⋃ i : ℕ × ℤ, {r : ℝ | φ i (indSet (branch r)) ≠ 0}
  have hS_count : S.Countable := Set.countable_iUnion hcount
  have hS_ne_univ : S ≠ Set.univ := fun heq ↦
    Cardinal.not_countable_real (heq ▸ hS_count)
  obtain ⟨r₀, hr₀⟩ := Set.nonempty_compl.mpr hS_ne_univ
  have hQr₀ : Q (indSet (branch r₀)) = 0 := by
    ext i
    change φ i (indSet (branch r₀)) = 0
    by_contra hne
    exact hr₀ (Set.mem_iUnion.mpr ⟨i, hne⟩)
  exact indBranch_notMem_c0TreeSub r₀ (hmem_of_Q_zero hQr₀)

/-- `c0TreeSub` does not belong to `properComplementedSubspaces ℂ lInftyTree`. -/
theorem c0TreeSub_notMem_properComplementedSubspaces :
    c0TreeSub ∉ properComplementedSubspaces ℂ lInftyTree := by
  rw [mem_properComplementedSubspaces_iff]
  rintro ⟨-, -, hCompl⟩
  exact not_closedComplemented_c0TreeSub hCompl

/-- Intended-domain non-vacuity witness: `lInftyTree` is a complex Banach space of topological
dimension at least `2` containing a proper non-zero closed subspace `c0TreeSub` that is not
topologically complemented. -/
theorem exists_closed_proper_notMem_properComplementedSubspaces :
    2 ≤ topDim ℂ lInftyTree ∧
      c0TreeSub ∈ closedSubspaces ℂ lInftyTree ∧
      c0TreeSub ≠ ⊥ ∧ c0TreeSub ≠ ⊤ ∧
      c0TreeSub ∉ properComplementedSubspaces ℂ lInftyTree :=
  ⟨two_le_topDim_lInftyTree, c0TreeSub_mem_closedSubspaces,
    c0TreeSub_ne_bot, c0TreeSub_ne_top, c0TreeSub_notMem_properComplementedSubspaces⟩

/-! ### 4. Counterexamples to Unqualified Banach Existence and Kernel-Only Uniqueness -/

/-- The quotient complex Banach space
$\ell^\infty(\mathbb{N} \times \mathbb{Z}, \mathbb{C}) \mathbin{/}
c_0(\mathbb{N} \times \mathbb{Z}, \mathbb{C})$. -/
abbrev c0TreeQuot : Type := lInftyTree ⧸ c0TreeSub

instance nontrivial_c0TreeQuot : Nontrivial c0TreeQuot :=
  Submodule.Quotient.nontrivial_iff.mpr c0TreeSub_ne_top

/-- `c0TreeQuot` is a complete complex Banach space. -/
theorem completeSpace_c0TreeQuot : CompleteSpace c0TreeQuot :=
  inferInstance

/-- `c0TreeQuot` has topological dimension at least `2` over `ℂ`. -/
theorem two_le_topDim_c0TreeQuot : 2 ≤ topDim ℂ c0TreeQuot := by
  let q₀ : c0TreeQuot := Submodule.Quotient.mk (indSet (branch 0))
  let q₁ : c0TreeQuot := Submodule.Quotient.mk (indSet (branch 1))
  refine two_le_topDim_of_ne_zero_of_forall_ne_smul (e₁ := q₀) (e₂ := q₁) ?_ ?_
  · intro h0
    exact indBranch_notMem_c0TreeSub 0 ((Submodule.Quotient.mk_eq_zero c0TreeSub).mp h0)
  · intro c hc
    have hdiff_zero : q₁ - c • q₀ = 0 := sub_eq_zero.mpr hc
    have hmem : indSet (branch 1) - c • indSet (branch 0) ∈ c0TreeSub :=
      (Submodule.Quotient.mk_eq_zero c0TreeSub).mp hdiff_zero
    let A : Set (ℕ × ℤ) := Set.range (fun k : ℕ ↦ (k + 1, (2 : ℤ) ^ (k + 1)))
    have hA_inf : A.Infinite :=
      Set.infinite_range_of_injective fun _ _ h ↦ Nat.succ.inj (Prod.mk.inj h).1
    rw [mem_c0TreeSub_iff, Metric.tendsto_nhds] at hmem
    let diffSeq : lInftyTree := indSet (branch 1) - c • indSet (branch 0)
    have hfin : {i : ℕ × ℤ | ¬ dist ((diffSeq : ℕ × ℤ → ℂ) i) 0 < (1 / 2 : ℝ)}.Finite :=
      Filter.mem_cofinite.mp (hmem (1 / 2) (by norm_num))
    refine hA_inf (hfin.subset fun i hi hlt ↦ ?_)
    rcases hi with ⟨k, rfl⟩
    have hmem1 : (k + 1, (2 : ℤ) ^ (k + 1)) ∈ branch 1 := by
      refine ⟨k + 1, ?_⟩
      have hfloor : ⌊(2 : ℝ) ^ (k + 1) * 1⌋ = (2 : ℤ) ^ (k + 1) := by
        rw [mul_one]
        exact_mod_cast Int.floor_intCast ((2 : ℤ) ^ (k + 1))
      exact Prod.ext rfl hfloor
    have hnot0 : (k + 1, (2 : ℤ) ^ (k + 1)) ∉ branch 0 := by
      rintro ⟨k', hk'⟩
      obtain ⟨rfl, hm⟩ := Prod.mk.inj hk'
      simp only [mul_zero, Int.floor_zero] at hm
      exact absurd hm.symm (pow_ne_zero (k + 1) (by decide))
    have hval : (diffSeq : ℕ × ℤ → ℂ) (k + 1, (2 : ℤ) ^ (k + 1)) = 1 := by
      simp only [diffSeq, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [indSet_apply_of_mem hmem1, indSet_apply_of_notMem hnot0, mul_zero, sub_zero]
    rw [hval, dist_zero_right, norm_one] at hlt
    linarith

/-- The bounded quotient operator `lInftyTree →L[ℂ] c0TreeQuot` with uncomplemented kernel
`c0TreeSub`. -/
noncomputable def c0TreeMkQ : lInftyTree →L[ℂ] c0TreeQuot := c0TreeSub.mkQL

theorem c0TreeMkQ_def : c0TreeMkQ = c0TreeSub.mkQL := by rfl

@[simp, grind =]
theorem c0TreeMkQ_apply (x : lInftyTree) :
    c0TreeMkQ x = Submodule.Quotient.mk x := by rfl

theorem surjective_c0TreeMkQ : Function.Surjective c0TreeMkQ :=
  c0TreeSub.mkQ_surjective

@[simp]
theorem range_c0TreeMkQ :
    LinearMap.range (c0TreeMkQ : lInftyTree →ₗ[ℂ] c0TreeQuot) = ⊤ :=
  LinearMap.range_eq_top.mpr surjective_c0TreeMkQ

@[simp]
theorem ker_c0TreeMkQ :
    LinearMap.ker (c0TreeMkQ : lInftyTree →ₗ[ℂ] c0TreeQuot) = c0TreeSub :=
  c0TreeSub.ker_mkQ

theorem ker_c0TreeMkQ_ne_bot :
    LinearMap.ker (c0TreeMkQ : lInftyTree →ₗ[ℂ] c0TreeQuot) ≠ ⊥ := by
  rw [ker_c0TreeMkQ]
  exact c0TreeSub_ne_bot

theorem c0TreeMkQ_ne_zero : c0TreeMkQ ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := exists_ne (0 : c0TreeQuot)
  obtain ⟨x, rfl⟩ := surjective_c0TreeMkQ q
  exact hq (by rw [h0, zero_apply])

/-- Every scalar multiple of the identity on `c0TreeQuot` has range contained in
`range c0TreeMkQ`. -/
theorem range_smul_id_le_range_c0TreeMkQ (c : ℂ) :
    LinearMap.range
        ((c • ContinuousLinearMap.id ℂ c0TreeQuot : c0TreeQuot →L[ℂ] c0TreeQuot) :
          c0TreeQuot →ₗ[ℂ] c0TreeQuot) ≤
      LinearMap.range (c0TreeMkQ : lInftyTree →ₗ[ℂ] c0TreeQuot) := by
  rw [range_c0TreeMkQ]
  exact le_top

/-- For every nonzero scalar `c : ℂ`, `c • id` on `c0TreeQuot` admits no bounded right factor
through `c0TreeMkQ`, even though `range (c • id) ≤ range c0TreeMkQ`. -/
theorem not_exists_right_factor_c0TreeMkQ {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ W : c0TreeQuot →L[ℂ] lInftyTree,
      c • ContinuousLinearMap.id ℂ c0TreeQuot = c0TreeMkQ ∘L W := by
  rintro ⟨W, hW⟩
  have hRightInv : Function.RightInverse (c⁻¹ • W) c0TreeMkQ := by
    intro q
    calc
      c0TreeMkQ ((c⁻¹ • W) q)
          = c⁻¹ • (c0TreeMkQ ∘L W) q := by simp
      _ = c⁻¹ • (c • ContinuousLinearMap.id ℂ c0TreeQuot) q := by rw [← hW]
      _ = q := by simp [smul_smul, inv_mul_cancel₀ hc]
  have hCompl : (LinearMap.ker (c0TreeMkQ : lInftyTree →ₗ[ℂ] c0TreeQuot)).ClosedComplemented :=
    c0TreeMkQ.closedComplemented_ker_of_rightInverse (c⁻¹ • W) hRightInv
  rw [ker_c0TreeMkQ] at hCompl
  exact not_closedComplemented_c0TreeSub hCompl

theorem not_exists_right_inverse_c0TreeMkQ :
    ¬ ∃ W : c0TreeQuot →L[ℂ] lInftyTree,
      ContinuousLinearMap.id ℂ c0TreeQuot = c0TreeMkQ ∘L W := by
  simpa only [one_smul] using not_exists_right_factor_c0TreeMkQ one_ne_zero

/-- **Counterexample to Unqualified Banach Douglas Existence.** On the complex Banach spaces
`X₁ = X₃ = c0TreeQuot` and `X₂ = lInftyTree` (all complete and of topological dimension at least
`2`), `U = id` and `V = c0TreeMkQ` are nonzero bounded operators satisfying
`range U ≤ range V`, yet there is no bounded operator `W : X₁ →L[ℂ] X₂` with `U = V ∘L W`. -/
theorem douglas_banach_existence_counterexample :
    2 ≤ topDim ℂ c0TreeQuot ∧ 2 ≤ topDim ℂ lInftyTree ∧
      ∃ (U : c0TreeQuot →L[ℂ] c0TreeQuot) (V : lInftyTree →L[ℂ] c0TreeQuot),
        U ≠ 0 ∧ V ≠ 0 ∧
        LinearMap.range (U : c0TreeQuot →ₗ[ℂ] c0TreeQuot) ≤
          LinearMap.range (V : lInftyTree →ₗ[ℂ] c0TreeQuot) ∧
        ¬ ∃ W : c0TreeQuot →L[ℂ] lInftyTree, U = V ∘L W :=
  ⟨two_le_topDim_c0TreeQuot, two_le_topDim_lInftyTree,
    .id ℂ c0TreeQuot, c0TreeMkQ,
    by
      intro h0
      obtain ⟨q, hq⟩ := exists_ne (0 : c0TreeQuot)
      exact hq (by simpa using DFunLike.congr_fun h0 q),
    c0TreeMkQ_ne_zero,
    by simpa only [one_smul] using range_smul_id_le_range_c0TreeMkQ 1,
    not_exists_right_inverse_c0TreeMkQ⟩

/-- Orthogonal projection onto coordinate `0` on `EuclideanSpace ℂ (Fin 2)`, mapping `v` to
`EuclideanSpace.single 0 (v 0)`. -/
noncomputable def coordZeroProj :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)).smulRight (EuclideanSpace.single 0 (1 : ℂ))

theorem coordZeroProj_def :
    coordZeroProj =
      (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)).smulRight
        (EuclideanSpace.single 0 (1 : ℂ)) := by
  rfl

@[simp, grind =]
theorem coordZeroProj_apply (v : EuclideanSpace ℂ (Fin 2)) :
    coordZeroProj v = EuclideanSpace.single 0 (v 0) := by
  rw [coordZeroProj_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_inner]
  ext i
  fin_cases i <;> simp

/-- Operator on `EuclideanSpace ℂ (Fin 2)` duplicating coordinate `0` into both coordinates:
`v ↦ (v 0) • (e₀ + e₁)`. -/
noncomputable def coordZeroDup :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)).smulRight
    (EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ))

theorem coordZeroDup_def :
    coordZeroDup =
      (innerSL ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)).smulRight
        (EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ)) := by
  rfl

@[simp, grind =]
theorem coordZeroDup_apply (v : EuclideanSpace ℂ (Fin 2)) :
    coordZeroDup v =
      v 0 • (EuclideanSpace.single 0 (1 : ℂ) + EuclideanSpace.single 1 (1 : ℂ)) := by
  rw [coordZeroDup_def, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_inner]

/-- **Counterexample to Kernel-Only Uniqueness in Douglas Factorization.** On the two-dimensional
complex Hilbert space `H = EuclideanSpace ℂ (Fin 2)`, `U = V = coordZeroProj` satisfies
`range U ≤ range V`, yet the two distinct bounded operators `W₀ = coordZeroProj` and
`W₀' = coordZeroDup` both satisfy `U = V ∘L W₀`, `U = V ∘L W₀'`, `ker W₀ = ker U`, and
`ker W₀' = ker U`; hence `U = V ∘L W₀ ∧ ker W₀ = ker U` does not uniquely determine `W₀`. -/
theorem douglas_uniqueness_without_range_compl_counterexample :
    let H := EuclideanSpace ℂ (Fin 2)
    2 ≤ topDim ℂ H ∧
      ∃ (U V W₀ W₀' : H →L[ℂ] H),
        U ≠ 0 ∧ V ≠ 0 ∧ LinearMap.range (U : H →ₗ[ℂ] H) ≤ LinearMap.range (V : H →ₗ[ℂ] H) ∧
        W₀ ≠ W₀' ∧
        U = V ∘L W₀ ∧ LinearMap.ker (W₀ : H →ₗ[ℂ] H) = LinearMap.ker (U : H →ₗ[ℂ] H) ∧
        U = V ∘L W₀' ∧ LinearMap.ker (W₀' : H →ₗ[ℂ] H) = LinearMap.ker (U : H →ₗ[ℂ] H) ∧
        ¬ ∃! D : H →L[ℂ] H,
            U = V ∘L D ∧ LinearMap.ker (D : H →ₗ[ℂ] H) = LinearMap.ker (U : H →ₗ[ℂ] H) := by
  refine ⟨two_le_topDim_euclideanSpace_fin_two,
    coordZeroProj, coordZeroProj, coordZeroProj, coordZeroDup,
    ?_, ?_, le_rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro h0
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (DFunLike.congr_fun h0 e₀)
    simp [e₀] at h
  · intro h0
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (DFunLike.congr_fun h0 e₀)
    simp [e₀] at h
  · intro heq
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) (DFunLike.congr_fun heq e₀)
    simp [e₀] at h
  · ext v i
    fin_cases i <;> simp
  · ext v i
    fin_cases i <;> simp
  · ext v
    simp only [LinearMap.mem_ker, coe_coe, coordZeroProj_apply, coordZeroDup_apply]
    constructor
    · intro hv
      have h0 : v 0 = 0 := by
        have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
        simpa using h
      simp [h0]
    · intro hv
      have h0 : v 0 = 0 := by
        have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
        simpa using h
      simp [h0]
  · rintro ⟨D, -, huniq⟩
    have h1 : coordZeroProj = D := huniq coordZeroProj ⟨by ext v i; fin_cases i <;> simp, rfl⟩
    have h2 : coordZeroDup = D := by
      refine huniq coordZeroDup ⟨by ext v i; fin_cases i <;> simp, ?_⟩
      ext v
      simp only [LinearMap.mem_ker, coe_coe, coordZeroProj_apply, coordZeroDup_apply]
      refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · have h0 : v 0 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
        simp [h0]
      · have h0 : v 0 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
        simp [h0]
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
      (DFunLike.congr_fun (h1.trans h2.symm) e₀)
    simp [e₀] at h

end Papers.arxiv_2411_10118
