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

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Papers.arxiv_2403_02843.TopologicalStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Topological Stability of Generalized Hyperbolic Operators on Locally Convex Spaces

This module formalizes spaces of bounded, bounded continuous, and bounded uniformly continuous maps
between topological vector spaces, the closed range subspace $Y = M + T^{-1}(N)$ associated to a
generalized hyperbolic splitting, the cohomological linear bijection
$\Psi(\varphi) = \varphi \circ R - T \circ \varphi$ and its explicit Neumann-type series inverse,
bounded-perturbation topological and uniform topological stability of invertible generalized
hyperbolic operators on Hausdorff sequentially complete locally convex spaces, unconditional
topological stability on Banach spaces, and uniqueness versus non-uniqueness of bounded
semiconjugacies under standard Lean axioms, following Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

## Main declarations

- **Bounded map spaces**: `IsBoundedMap`, `WithSeminorms.isBoundedMap_iff`,
  `WithSeminorms.isBoundedMap_iff_bddAbove`, `isBoundedMap_subtype_iff`, `boundedMapSubmodule`,
  `boundedContinuousMapSubmodule`, `boundedUniformContinuousMapSubmodule`.
- **Closed subspace $Y = M + T^{-1}(N)$**: `genHypRangeSubmodule`, `mem_genHypRangeSubmodule_iff`,
  `mem_genHypRangeSubmodule_iff_apply_pN_mem`, `isClosed_genHypRangeSubmodule`,
  `genHypRangeSubmodule_eq_top_of_isHyperbolicSplitting`.
- **Cohomological linear equivalence $\Psi$ and series inverse**: `step1Psi`,
  `summable_step1Psi_symm_left`, `summable_step1Psi_symm_right`, `step1Psi_symm_apply`,
  `continuous_iff_continuous_step1Psi`, `step1PsiContinuous`,
  `uniformContinuous_iff_uniformContinuous_step1Psi`, `step1PsiUniformContinuous`.
- **Topological stability of generalized hyperbolic operators**:
  `IsGenHyperbolic.bounded_topological_stability`,
  `IsGenHyperbolic.bounded_uniform_topological_stability`,
  `IsGenHyperbolic.isTopologicallyStableTVS_banach`.
- **Uniqueness and non-uniqueness of bounded semiconjugacies**:
  `IsGenHyperbolicSplitting.existsUnique_semiconj_bounded_in_range`,
  `IsHyperbolic.existsUnique_semiconj_bounded`,
  `IsGenHyperbolic.exists_nontrivial_fixedPt_of_not_isHyperbolic`,
  `IsGenHyperbolic.exists_nontrivial_fixedPt_and_nonunique_semiconj_of_not_isHyperbolic`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 3, lines 1390–1592 and
1621–1641):
- Bounded sets and vector spaces $F_b(X; Y)$, $C_b(X; Y)$, $U_b(X; Y)$ (lines 1391–1397):
  `IsBoundedMap`, `WithSeminorms.isBoundedMap_iff`, `WithSeminorms.isBoundedMap_iff_bddAbove`,
  `boundedMapSubmodule`, `boundedContinuousMapSubmodule`, `boundedUniformContinuousMapSubmodule`.
- Closed subspace $Y := M + T^{-1}(N)$ (line 1408): `genHypRangeSubmodule`,
  `mem_genHypRangeSubmodule_iff`, `isClosed_genHypRangeSubmodule`,
  `genHypRangeSubmodule_eq_top_of_isHyperbolicSplitting`.
- Lemma 25 (`\label{Step1}`, `\eqref{Step1-1}`, lines 1401–1520): `step1Psi`,
  `summable_step1Psi_symm_left`, `summable_step1Psi_symm_right`, `step1Psi_symm_apply`,
  `continuous_iff_continuous_step1Psi`, `step1PsiContinuous`,
  `uniformContinuous_iff_uniformContinuous_step1Psi`, `step1PsiUniformContinuous`.
- Theorem 26 (`\label{GH-TS}`, lines 1522–1585):
  `IsGenHyperbolic.bounded_topological_stability`,
  `IsGenHyperbolic.bounded_uniform_topological_stability`.
- Corollary 27 (`\label{GH-TS-Cor}`, lines 1589–1591):
  `IsGenHyperbolic.isTopologicallyStableTVS_banach`.
- Remark 30 (`\eqref{Unique}`, lines 1621–1640):
  `IsGenHyperbolicSplitting.existsUnique_semiconj_bounded_in_range`,
  `IsHyperbolic.existsUnique_semiconj_bounded`,
  `IsGenHyperbolic.exists_nontrivial_fixedPt_of_not_isHyperbolic`,
  `IsGenHyperbolic.exists_nontrivial_fixedPt_and_nonunique_semiconj_of_not_isHyperbolic`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped Pointwise Uniformity

namespace Papers.arxiv_2403_02843

/-! ### 1. Bounded map spaces $F_b(X; Y)$, $C_b(X; Y)$, and $U_b(X; Y)$ -/

section BoundedMapSpaces

/-- Every submodule of a uniform additive group inherits `IsUniformAddGroup`. -/
scoped instance instIsUniformAddGroupSubmodule {𝕜 Y : Type*} [Ring 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y] (S : Submodule 𝕜 Y) :
    IsUniformAddGroup S :=
  IsUniformAddGroup.comap S.toAddSubgroup.subtype

/-- A map $\varphi : X \to Y$ into a topological module over $\mathbb{K}$ is **bounded** if its
range $\varphi(X)$ is von Neumann bounded in $Y$. -/
def IsBoundedMap (𝕜 : Type*) {X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] (φ : X → Y) : Prop :=
  Bornology.IsVonNBounded 𝕜 (Set.range φ)

/-- Propositional equality unfolding `IsBoundedMap`. -/
theorem isBoundedMap_def (𝕜 : Type*) {X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] (φ : X → Y) :
    IsBoundedMap 𝕜 φ = Bornology.IsVonNBounded 𝕜 (Set.range φ) := by rfl

/-- Equivalence characterizing `IsBoundedMap` via `Bornology.IsVonNBounded` of `Set.range φ`. -/
@[simp, grind =]
theorem isBoundedMap_iff {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {φ : X → Y} :
    IsBoundedMap 𝕜 φ ↔ Bornology.IsVonNBounded 𝕜 (Set.range φ) := by rfl

/-- For a topology on $Y$ induced by a family of seminorms $p$, a map $\varphi : X \to Y$ is
bounded if and only if $\varphi(X)$ is bounded in every seminorm $p_i$. -/
theorem WithSeminorms.isBoundedMap_iff {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] {p : SeminormFamily 𝕜 Y ι}
    (hp : WithSeminorms p) {φ : X → Y} :
    IsBoundedMap 𝕜 φ ↔ ∀ i : ι, ∃ r > 0, ∀ x : X, p i (φ x) < r := by
  rw [isBoundedMap_def, hp.isVonNBounded_iff_seminorm_bounded]
  simp only [Set.forall_mem_range]

/-- Order-boundedness formulation of `WithSeminorms.isBoundedMap_iff` in terms of `BddAbove`. -/
theorem WithSeminorms.isBoundedMap_iff_bddAbove {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] {p : SeminormFamily 𝕜 Y ι}
    (hp : WithSeminorms p) {φ : X → Y} :
    IsBoundedMap 𝕜 φ ↔ ∀ i : ι, BddAbove (Set.range fun x : X ↦ p i (φ x)) := by
  rw [isBoundedMap_def, hp.isVonNBounded_iff_seminorm_bddAbove]
  refine forall_congr' fun i ↦ ?_
  rw [← Set.range_comp]
  rfl

private lemma isBoundedMap_zero (𝕜 : Type*) {X Y : Type*} [NormedField 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] [TopologicalSpace Y] : IsBoundedMap 𝕜 (0 : X → Y) := by
  rw [isBoundedMap_iff]
  intro V hV
  refine Filter.Eventually.of_forall fun a ↦ ?_
  rintro _ ⟨_, rfl⟩
  exact ⟨0, mem_of_mem_nhds hV, smul_zero a⟩

private lemma isBoundedMap_add {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {φ ψ : X → Y}
    (hφ : IsBoundedMap 𝕜 φ) (hψ : IsBoundedMap 𝕜 ψ) : IsBoundedMap 𝕜 (φ + ψ) := by
  rw [isBoundedMap_iff] at hφ hψ ⊢
  refine (hφ.add hψ).subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.add_mem_add (Set.mem_range_self x) (Set.mem_range_self x)

private lemma isBoundedMap_smul {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [ContinuousConstSMul 𝕜 Y] (c : 𝕜) {φ : X → Y}
    (hφ : IsBoundedMap 𝕜 φ) : IsBoundedMap 𝕜 (c • φ) := by
  rw [isBoundedMap_iff] at hφ ⊢
  refine (hφ.image (c • ContinuousLinearMap.id 𝕜 Y)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, Set.mem_range_self x, rfl⟩

private lemma isBoundedMap_comp_right {𝕜 X X' Y : Type*} [NormedField 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] [TopologicalSpace Y] {φ : X → Y} (hφ : IsBoundedMap 𝕜 φ) (g : X' → X) :
    IsBoundedMap 𝕜 (fun x ↦ φ (g x)) :=
  hφ.subset (Set.range_comp_subset_range g φ)

private lemma isBoundedMap_comp_clm {𝕜 X Y Z : Type*} [NormedField 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] [TopologicalSpace Y] [AddCommGroup Z] [Module 𝕜 Z] [TopologicalSpace Z]
    (L : Y →L[𝕜] Z) {φ : X → Y} (hφ : IsBoundedMap 𝕜 φ) :
    IsBoundedMap 𝕜 (fun x ↦ L (φ x)) := by
  rw [isBoundedMap_iff] at hφ ⊢
  refine (hφ.image L).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, Set.mem_range_self x, rfl⟩

/-- A map $\varphi : X \to S$ into a submodule $S \le Y$ is bounded in the subspace topology if
and only if its ambient coercion $x \mapsto (\varphi(x) : Y)$ is bounded in $Y$. -/
theorem isBoundedMap_subtype_iff {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] {S : Submodule 𝕜 Y} {φ : X → S} :
    IsBoundedMap 𝕜 φ ↔ IsBoundedMap 𝕜 (fun x : X ↦ (φ x : Y)) := by
  refine ⟨isBoundedMap_comp_clm S.subtypeL, fun h V hV ↦ ?_⟩
  rw [nhds_induced, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨r, hr, hW_abs⟩ := (h hW).exists_pos
  rw [absorbs_iff_norm]
  refine ⟨r, fun a ha ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr ha)
  rintro _ ⟨x, rfl⟩
  obtain ⟨w, hwW, haw⟩ := hW_abs a ha (Set.mem_range_self x)
  have hmemV : a⁻¹ • φ x ∈ V := by
    apply hWV
    change a⁻¹ • (φ x : Y) ∈ W
    rw [← haw, inv_smul_smul₀ ha0]
    exact hwW
  exact ⟨a⁻¹ • φ x, hmemV, smul_inv_smul₀ ha0 (φ x)⟩

/-- The $\mathbb{K}$-submodule $F_b(X; Y)$ of all bounded maps from $X$ into $Y$. -/
def boundedMapSubmodule (𝕜 X Y : Type*) [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul 𝕜 Y] :
    Submodule 𝕜 (X → Y) where
  carrier := {φ : X → Y | IsBoundedMap 𝕜 φ}
  zero_mem' := isBoundedMap_zero 𝕜
  add_mem' hφ hψ := isBoundedMap_add hφ hψ
  smul_mem' c _ hφ := isBoundedMap_smul c hφ

/-- Carrier equality unfolding `boundedMapSubmodule`. -/
theorem boundedMapSubmodule_def (𝕜 X Y : Type*) [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul 𝕜 Y] :
    (boundedMapSubmodule 𝕜 X Y : Set (X → Y)) = {φ : X → Y | IsBoundedMap 𝕜 φ} := by rfl

@[simp, grind =]
theorem mem_boundedMapSubmodule {𝕜 X Y : Type*} [NormedField 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul 𝕜 Y] {φ : X → Y} :
    φ ∈ boundedMapSubmodule 𝕜 X Y ↔ IsBoundedMap 𝕜 φ := by rfl

/-- The $\mathbb{K}$-submodule $C_b(X; Y)$ of all bounded continuous maps from $X$ into $Y$. -/
def boundedContinuousMapSubmodule (𝕜 X Y : Type*) [NormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] : Submodule 𝕜 (X → Y) where
  carrier := {φ : X → Y | Continuous φ ∧ IsBoundedMap 𝕜 φ}
  zero_mem' := ⟨continuous_zero, isBoundedMap_zero 𝕜⟩
  add_mem' hφ hψ := ⟨hφ.1.add hψ.1, isBoundedMap_add hφ.2 hψ.2⟩
  smul_mem' c _ hφ := ⟨hφ.1.const_smul c, isBoundedMap_smul c hφ.2⟩

/-- Carrier equality unfolding `boundedContinuousMapSubmodule`. -/
theorem boundedContinuousMapSubmodule_def (𝕜 X Y : Type*) [NormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] :
    (boundedContinuousMapSubmodule 𝕜 X Y : Set (X → Y)) =
      {φ : X → Y | Continuous φ ∧ IsBoundedMap 𝕜 φ} := by rfl

@[simp, grind =]
theorem mem_boundedContinuousMapSubmodule {𝕜 X Y : Type*} [NormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] {φ : X → Y} :
    φ ∈ boundedContinuousMapSubmodule 𝕜 X Y ↔ Continuous φ ∧ IsBoundedMap 𝕜 φ := by rfl

/-- The $\mathbb{K}$-submodule $U_b(X; Y)$ of all bounded uniformly continuous maps from $X$ into
$Y$. -/
def boundedUniformContinuousMapSubmodule (𝕜 X Y : Type*) [NormedField 𝕜] [UniformSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] : Submodule 𝕜 (X → Y) where
  carrier := {φ : X → Y | UniformContinuous φ ∧ IsBoundedMap 𝕜 φ}
  zero_mem' := ⟨uniformContinuous_const, isBoundedMap_zero 𝕜⟩
  add_mem' hφ hψ := ⟨hφ.1.add hψ.1, isBoundedMap_add hφ.2 hψ.2⟩
  smul_mem' c _ hφ :=
    ⟨((c • ContinuousLinearMap.id 𝕜 Y).uniformContinuous).comp hφ.1, isBoundedMap_smul c hφ.2⟩

/-- Carrier equality unfolding `boundedUniformContinuousMapSubmodule`. -/
theorem boundedUniformContinuousMapSubmodule_def (𝕜 X Y : Type*) [NormedField 𝕜] [UniformSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] :
    (boundedUniformContinuousMapSubmodule 𝕜 X Y : Set (X → Y)) =
      {φ : X → Y | UniformContinuous φ ∧ IsBoundedMap 𝕜 φ} := by rfl

@[simp, grind =]
theorem mem_boundedUniformContinuousMapSubmodule {𝕜 X Y : Type*} [NormedField 𝕜] [UniformSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousConstSMul 𝕜 Y] {φ : X → Y} :
    φ ∈ boundedUniformContinuousMapSubmodule 𝕜 X Y ↔
      UniformContinuous φ ∧ IsBoundedMap 𝕜 φ := by rfl

end BoundedMapSpaces

/-! ### 2. The closed range subspace $Y = M + T^{-1}(N)$ -/

section GenHypRangeSubmodule

/-- Underlying binary topological direct sum $X = M \oplus N$ of a generalized hyperbolic
splitting. -/
theorem IsGenHyperbolicSplitting.topDirectSum {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting T M N) : IsTopDirectSum2 M N :=
  hsplit.1

/-- For an invertible operator $T : X \simeq_L[\mathbb{K}] X$ and submodules $M, N \le X$, the
subspace $Y := M + T^{-1}(N)$ represented as $M \sqcup T^{-1}(N)$. -/
def genHypRangeSubmodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) : Submodule 𝕜 X :=
  M ⊔ N.map (T.symm : X →L[𝕜] X).toLinearMap

/-- Definitional equality unfolding `genHypRangeSubmodule`. -/
theorem genHypRangeSubmodule_def {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (M N : Submodule 𝕜 X) :
    genHypRangeSubmodule T M N = M ⊔ N.map (T.symm : X →L[𝕜] X).toLinearMap := by rfl

private lemma mem_map_symm_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (N : Submodule 𝕜 X) (w : X) :
    w ∈ N.map (T.symm : X →L[𝕜] X).toLinearMap ↔ T w ∈ N := by
  rw [Submodule.mem_map]
  refine ⟨fun ⟨z, hzN, hzw⟩ ↦ ?_, fun hTw ↦ ⟨T w, hTw, T.symm_apply_apply w⟩⟩
  have hzw' : T.symm z = w := hzw
  rw [← hzw', T.apply_symm_apply]
  exact hzN

/-- Under a generalized hyperbolic splitting $X = M \oplus N$ for $T : X \simeq_L[\mathbb{K}] X$,
a vector $x \in X$ lies in $M + T^{-1}(N)$ if and only if $T(P_N x) \in N$. -/
theorem mem_genHypRangeSubmodule_iff_apply_pN_mem {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) {x : X} :
    x ∈ genHypRangeSubmodule T M N ↔ T (hsplit.topDirectSum.pN x) ∈ N := by
  let hsum := hsplit.topDirectSum
  obtain ⟨_, _, hNsymm, _⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  change x ∈ M ⊔ N.map (T.symm : X →L[𝕜] X).toLinearMap ↔ T (hsum.pN x) ∈ N
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨y, hyM, w, hw, hywx⟩ ↦ ?_, fun hTpN ↦ ?_⟩
  · obtain ⟨z, hzN, rfl⟩ := Submodule.mem_map.mp hw
    have hwN : T.symm z ∈ N := hNsymm z hzN
    have hdec := hsum.unique_decomposition hyM (hsum.pM_mem x) hwN (hsum.pN_mem x)
      (hywx.trans (hsum.pM_add_pN x).symm)
    rw [← hdec.2, T.apply_symm_apply]
    exact hzN
  · refine ⟨hsum.pM x, hsum.pM_mem x, hsum.pN x, ?_, hsum.pM_add_pN x⟩
    rwa [mem_map_symm_iff]

/-- Under a generalized hyperbolic splitting $X = M \oplus N$ for $T : X \simeq_L[\mathbb{K}] X$,
a vector $x \in X$ lies in $M + T^{-1}(N)$ if and only if $P_M(T(P_N x)) = 0$. -/
theorem mem_genHypRangeSubmodule_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) {x : X} :
    x ∈ genHypRangeSubmodule T M N ↔ hsplit.topDirectSum.pM (T (hsplit.topDirectSum.pN x)) = 0 := by
  rw [mem_genHypRangeSubmodule_iff_apply_pN_mem hsplit]
  refine ⟨fun h ↦ hsplit.topDirectSum.pM_eq_zero_of_mem h, fun h0 ↦ ?_⟩
  have hsum_eq := hsplit.topDirectSum.pM_add_pN (T (hsplit.topDirectSum.pN x))
  rw [h0, zero_add] at hsum_eq
  rw [← hsum_eq]
  exact hsplit.topDirectSum.pN_mem _

/-- For a generalized hyperbolic splitting $X = M \oplus N$ on a Hausdorff space $X$, the subspace
$Y = M + T^{-1}(N)$ is closed in $X$. -/
theorem isClosed_genHypRangeSubmodule {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    IsClosed (genHypRangeSubmodule T M N : Set X) := by
  have heq : (genHypRangeSubmodule T M N : Set X) =
      (fun x : X ↦ hsplit.topDirectSum.pM (T (hsplit.topDirectSum.pN x))) ⁻¹' ({0} : Set X) := by
    ext x
    simp only [SetLike.mem_coe, mem_genHypRangeSubmodule_iff hsplit, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [heq]
  exact isClosed_singleton.preimage
    (hsplit.topDirectSum.pM.continuous.comp (T.continuous.comp hsplit.topDirectSum.pN.continuous))

/-- If $X = M \oplus N$ is a hyperbolic splitting for $T : X \simeq_L[\mathbb{K}] X$, then
$M + T^{-1}(N) = X$. -/
theorem genHypRangeSubmodule_eq_top_of_isHyperbolicSplitting {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hhyp : IsHyperbolicSplitting (T : X →L[𝕜] X) M N) :
    genHypRangeSubmodule T M N = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_genHypRangeSubmodule_iff_apply_pN_mem hhyp.1]
  exact hhyp.2 _ (hhyp.1.topDirectSum.pN_mem x)

end GenHypRangeSubmodule

/-! ### 3. Cohomological bijection $\Psi$ and series inverse on bounded maps -/

section Step1Helpers

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (U V : X ≃L[𝕜] X) (x : X) : (U * V) x = U (V x) := rfl

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma perm_mul_apply {X : Type*} (R₁ R₂ : X ≃ X) (x : X) : (R₁ * R₂) x = R₁ (R₂ x) := rfl

private lemma perm_one_apply {X : Type*} (x : X) : (1 : X ≃ X) x = x := rfl

private lemma cle_map_tsum {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [T2Space X] (U : X ≃L[𝕜] X) {f : ℕ → X}
    (hf : Summable f) : U (∑' k : ℕ, f k) = ∑' k : ℕ, U (f k) :=
  ((hf.hasSum.mapL U.toContinuousLinearMap).tsum_eq).symm

private lemma eq_zero_of_forall_continuous_seminorm (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X] {x : X}
    (hx : ∀ q : Seminorm 𝕜 X, Continuous q → q x = 0) : x = 0 := by
  by_contra hne
  have hcompl : ({x} : Set X)ᶜ ∈ 𝓝 (0 : X) := isClosed_singleton.compl_mem_nhds (Ne.symm hne)
  obtain ⟨q, hq_cont, hsub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 X).mem_iff.mp hcompl
  have hx_ball : x ∈ q.ball 0 1 := by simp [hx q hq_cont]
  exact hsub hx_ball rfl

private lemma isClosed_left_of_isTopDirectSum2 {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] {M N : Submodule 𝕜 X}
    (hsum : IsTopDirectSum2 M N) : IsClosed (M : Set X) := by
  have heq : (M : Set X) = hsum.pN ⁻¹' ({0} : Set X) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ hsum.pN_eq_zero_of_mem hx, fun h0 ↦ ?_⟩
    have h1 := hsum.pM_add_pN x
    rw [h0, add_zero] at h1
    rw [← h1]
    exact hsum.pM_mem x
  rw [heq]
  exact isClosed_singleton.preimage hsum.pN.continuous

private lemma isClosed_right_of_isTopDirectSum2 {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] {M N : Submodule 𝕜 X}
    (hsum : IsTopDirectSum2 M N) : IsClosed (N : Set X) := by
  have heq : (N : Set X) = hsum.pM ⁻¹' ({0} : Set X) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ hsum.pM_eq_zero_of_mem hx, fun h0 ↦ ?_⟩
    have h1 := hsum.pM_add_pN x
    rw [h0, zero_add] at h1
    rw [← h1]
    exact hsum.pN_mem x
  rw [heq]
  exact isClosed_singleton.preimage hsum.pM.continuous

private lemma pow_mem_of_forall_mem {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {U : X ≃L[𝕜] X} {S : Submodule 𝕜 X} (hS : ∀ y ∈ S, U y ∈ S) :
    ∀ (n : ℕ) {y : X}, y ∈ S → (U ^ n) y ∈ S
  | 0, _, hy => by simpa [cle_one_apply] using hy
  | n + 1, _, hy => by
    rw [pow_succ', cle_mul_apply]
    exact hS _ (pow_mem_of_forall_mem hS n hy)

private lemma continuous_finset_sup_seminorm {𝕜 X ι : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι)
    (hp : ∀ i, Continuous (p i)) (s : Finset ι) : Continuous ⇑(s.sup p) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]; exact continuous_zero
  | insert a t _ ih => rw [Finset.sup_insert]; exact (hp a).max ih

private lemma tsum_mem_of_isClosed_submodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] {S : Submodule 𝕜 X} (hS : IsClosed (S : Set X))
    {f : ℕ → X} (hf : Summable f) (hmem : ∀ k : ℕ, f k ∈ S) : (∑' k : ℕ, f k) ∈ S :=
  hS.mem_of_tendsto hf.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ sum_mem fun k _ ↦ hmem k)

private lemma continuous_homeomorph_pow {X : Type*} [TopologicalSpace X] (H : X ≃ₜ X) :
    ∀ n : ℕ, Continuous fun x : X ↦ (H.toEquiv ^ n) x
  | 0 => continuous_id'
  | n + 1 => by
    have hfun : (fun x : X ↦ (H.toEquiv ^ (n + 1)) x) =
        fun x : X ↦ H ((H.toEquiv ^ n) x) := by
      ext x; rw [pow_succ', perm_mul_apply]; rfl
    rw [hfun]
    exact H.continuous.comp (continuous_homeomorph_pow H n)

private lemma uniformContinuous_uniformEquiv_pow {X : Type*} [UniformSpace X] (H : X ≃ᵤ X) :
    ∀ n : ℕ, UniformContinuous fun x : X ↦ (H.toEquiv ^ n) x
  | 0 => uniformContinuous_id
  | n + 1 => by
    have hfun : (fun x : X ↦ (H.toEquiv ^ (n + 1)) x) =
        fun x : X ↦ H ((H.toEquiv ^ n) x) := by
      ext x; rw [pow_succ', perm_mul_apply]; rfl
    rw [hfun]
    exact H.uniformContinuous.comp (uniformContinuous_uniformEquiv_pow H n)

private lemma continuous_finset_sum_apply {α β ι : Type*} [TopologicalSpace α] [AddCommGroup β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hfun : (fun x : α ↦ ∑ i ∈ insert a t, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma uniformContinuous_finset_sum {α β ι : Type*} [UniformSpace α] [AddCommGroup β]
    [UniformSpace β] [IsUniformAddGroup β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, UniformContinuous (f i)) :
    UniformContinuous (fun x : α ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformContinuous_const
  | insert a t ha ih =>
    have hfun : (fun x : α ↦ ∑ i ∈ insert a t, f i x) =
        fun x : α ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma seminorm_eq_zero_of_geometric {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {q : Seminorm 𝕜 X} {x : X} {C t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ n : ℕ, q x ≤ C * t ^ n) : q x = 0 := by
  have htend : Tendsto (fun n : ℕ ↦ C * t ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul C
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle))
    (apply_nonneg q x)

private lemma step1Psi_injective {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X]
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    {f : X → X} (hf_bdd : IsBoundedMap 𝕜 f)
    (hf_range : ∀ x : X, f x ∈ genHypRangeSubmodule T M N)
    (hzero : ∀ x : X, f (R x) - T (f x) = 0) :
    ∀ x : X, f x = 0 := by
  let hsum := hsplit.topDirectSum
  obtain ⟨_, hM, hNsymm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  have hcomm : ∀ x : X, f (R x) = T (f x) := fun x ↦ sub_eq_zero.mp (hzero x)
  have hiter_fwd : ∀ (n : ℕ) (x : X), f ((R ^ n) x) = (T ^ n) (f x) := by
    intro n; induction n with
    | zero => intro x; simp [perm_one_apply, cle_one_apply]
    | succ n ih => intro x; rw [pow_succ', perm_mul_apply, hcomm, ih, pow_succ', cle_mul_apply]
  have hiter_symm : ∀ (n : ℕ) (x : X), f x = (T.symm ^ n) (f ((R ^ n) x)) := fun n x ↦ by
    have hcancel : ∀ (k : ℕ) (w : X), (T.symm ^ k) ((T ^ k) w) = w := by
      intro k; induction k with
      | zero => intro _; simp [cle_one_apply]
      | succ k ih =>
        intro w; rw [pow_succ, cle_mul_apply, pow_succ', cle_mul_apply, T.symm_apply_apply, ih]
    have h1 := congrArg (T.symm ^ n) (hiter_fwd n x)
    rw [hcancel] at h1; exact h1.symm
  have hiter_back : ∀ (n : ℕ) (x : X), f x = (T ^ n) (f ((R.symm ^ n) x)) := fun n x ↦ by
    have hrcancel : ∀ (k : ℕ) (w : X), (R ^ k) ((R.symm ^ k) w) = w := by
      intro k; induction k with
      | zero => intro _; simp [perm_one_apply]
      | succ k ih =>
        intro w; rw [pow_succ, perm_mul_apply, pow_succ', perm_mul_apply, R.apply_symm_apply, ih]
    have h1 := hiter_fwd n ((R.symm ^ n) x)
    rwa [hrcancel] at h1
  let ySeq : ℕ → X → X := fun n x ↦ (T.symm ^ n) (hsum.pM (f ((R ^ n) x)))
  let zSeq : ℕ → X → X := fun n x ↦ (T.symm ^ n) (hsum.pN (f ((R ^ n) x)))
  have hz_mem : ∀ (n : ℕ) (x : X), zSeq n x ∈ N := fun n _ ↦
    pow_mem_of_forall_mem hNsymm n (hsum.pN_mem _)
  have hy_mem : ∀ (n : ℕ) (x : X), ySeq n x ∈ M := by
    intro n; induction n with
    | zero => intro x; simp [ySeq, perm_one_apply, cle_one_apply, hsum.pM_mem]
    | succ n ih =>
      intro x
      let a : X := hsum.pM (ySeq (n + 1) x)
      let b : X := hsum.pN (ySeq (n + 1) x)
      have hy_step : ySeq (n + 1) x = T.symm (ySeq n (R x)) := by
        dsimp [ySeq]; rw [pow_succ', cle_mul_apply, pow_succ, perm_mul_apply]
      have hz_step : zSeq (n + 1) x = T.symm (zSeq n (R x)) := by
        dsimp [zSeq]; rw [pow_succ', cle_mul_apply, pow_succ, perm_mul_apply]
      have hTb_M : T b ∈ M := by
        have hTy : T (ySeq (n + 1) x) = ySeq n (R x) := by rw [hy_step, T.apply_symm_apply]
        have hab : ySeq (n + 1) x = a + b := (hsum.pM_add_pN _).symm
        rw [show T b = ySeq n (R x) - T a by rw [← hTy, hab, map_add, add_sub_cancel_left]]
        exact sub_mem (ih (R x)) (hM a (hsum.pM_mem _))
      have hTb_N : T b ∈ N := by
        have hfx : f x = a + (b + zSeq (n + 1) x) := by
          calc f x = (T.symm ^ (n + 1)) (f ((R ^ (n + 1)) x)) := hiter_symm (n + 1) x
            _ = (T.symm ^ (n + 1))
                (hsum.pM (f ((R ^ (n + 1)) x)) + hsum.pN (f ((R ^ (n + 1)) x))) := by
                rw [hsum.pM_add_pN]
            _ = ySeq (n + 1) x + zSeq (n + 1) x := map_add _ _ _
            _ = a + (b + zSeq (n + 1) x) := by rw [← hsum.pM_add_pN (ySeq (n + 1) x), add_assoc]
        have hpN_fx : hsum.pN (f x) = b + zSeq (n + 1) x :=
          (hsum.unique_decomposition (hsum.pM_mem (f x)) (hsum.pM_mem _) (hsum.pN_mem (f x))
            (add_mem (hsum.pN_mem _) (hz_mem (n + 1) x))
            ((hsum.pM_add_pN (f x)).trans hfx)).2
        have hTpN_N : T (hsum.pN (f x)) ∈ N :=
          (mem_genHypRangeSubmodule_iff_apply_pN_mem hsplit).mp (hf_range x)
        have hTz_N : T (zSeq (n + 1) x) ∈ N := by
          rw [hz_step, T.apply_symm_apply]; exact hz_mem n (R x)
        rw [show T b = T (hsum.pN (f x)) - T (zSeq (n + 1) x) by
          rw [hpN_fx, map_add, add_sub_cancel_right]]
        exact sub_mem hTpN_N hTz_N
      have hTb_zero : T b = 0 :=
        (hsum.pM_eq_self_of_mem hTb_M).symm.trans (hsum.pM_eq_zero_of_mem hTb_N)
      have hb_zero : b = 0 := T.injective (hTb_zero.trans (map_zero T).symm)
      rw [← hsum.pM_add_pN (ySeq (n + 1) x), show hsum.pN (ySeq (n + 1) x) = 0 from hb_zero,
        add_zero]
      exact hsum.pM_mem _
  have hpN_zero : ∀ x : X, hsum.pN (f x) = 0 := fun x ↦
    eq_zero_of_forall_continuous_seminorm 𝕜 fun q hq ↦ by
      obtain ⟨r, hr, c, hc_pos, t, ht, hbound⟩ := hdec q hq
      obtain ⟨B, _, hB⟩ := (WithSeminorms.isBoundedMap_iff hp).mp
        (isBoundedMap_comp_clm hsum.pN hf_bdd) ⟨r, hr⟩
      refine seminorm_eq_zero_of_geometric (C := c * B) ht fun n ↦ ?_
      have hfx : f x = ySeq n x + zSeq n x := by
        calc f x = (T.symm ^ n) (f ((R ^ n) x)) := hiter_symm n x
          _ = (T.symm ^ n) (hsum.pM (f ((R ^ n) x)) + hsum.pN (f ((R ^ n) x))) := by
              rw [hsum.pM_add_pN]
          _ = ySeq n x + zSeq n x := map_add _ _ _
      have hpN_eq : hsum.pN (f x) = zSeq n x :=
        (hsum.unique_decomposition (hsum.pM_mem (f x)) (hy_mem n x) (hsum.pN_mem (f x))
          (hz_mem n x) ((hsum.pM_add_pN (f x)).trans hfx)).2
      rw [hpN_eq]
      calc q (zSeq n x)
          ≤ c * t ^ n * r (hsum.pN (f ((R ^ n) x))) :=
            (hbound n).2 ⟨hsum.pN (f ((R ^ n) x)), hsum.pN_mem _⟩
        _ ≤ c * t ^ n * B := mul_le_mul_of_nonneg_left (le_of_lt (hB _))
            (mul_nonneg hc_pos.le (pow_nonneg ht.1.le n))
        _ = (c * B) * t ^ n := by ring
  have hf_mem_M : ∀ w : X, f w ∈ M := fun w ↦ by
    have h1 := hsum.pM_add_pN (f w)
    rw [hpN_zero w, add_zero] at h1; rw [← h1]; exact hsum.pM_mem _
  exact fun x ↦ eq_zero_of_forall_continuous_seminorm 𝕜 fun q hq ↦ by
    obtain ⟨r, hr, c, hc_pos, t, ht, hbound⟩ := hdec q hq
    obtain ⟨B, _, hB⟩ := (WithSeminorms.isBoundedMap_iff hp).mp hf_bdd ⟨r, hr⟩
    refine seminorm_eq_zero_of_geometric (C := c * B) ht fun n ↦ ?_
    calc q (f x) = q ((T ^ n) (f ((R.symm ^ n) x))) := by rw [← hiter_back n x]
      _ ≤ c * t ^ n * r (f ((R.symm ^ n) x)) := (hbound n).1 ⟨f ((R.symm ^ n) x), hf_mem_M _⟩
      _ ≤ c * t ^ n * B := mul_le_mul_of_nonneg_left (le_of_lt (hB _))
          (mul_nonneg hc_pos.le (pow_nonneg ht.1.le n))
      _ = (c * B) * t ^ n := by ring

private lemma step1_series_geometric_bound_left {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    {ϕ : X → X} (hϕ : IsBoundedMap 𝕜 ϕ) (q : Seminorm 𝕜 X) (hq : Continuous q) :
    ∃ C > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : X),
      q ((T ^ k) (hsplit.topDirectSum.pM (ϕ ((R.symm ^ (k + 1)) x)))) ≤ C * t ^ k := by
  let hsum := hsplit.topDirectSum
  obtain ⟨_, _, _, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨r, hr, c, hc_pos, t, ht, hbound⟩ := hdec q hq
  obtain ⟨B, hB_pos, hB⟩ :=
    (WithSeminorms.isBoundedMap_iff hp).mp (isBoundedMap_comp_clm hsum.pM hϕ) ⟨r, hr⟩
  refine ⟨c * B, mul_pos hc_pos hB_pos, t, ht, fun k x ↦ ?_⟩
  calc q ((T ^ k) (hsum.pM (ϕ ((R.symm ^ (k + 1)) x))))
      ≤ c * t ^ k * r (hsum.pM (ϕ ((R.symm ^ (k + 1)) x))) :=
        (hbound k).1 ⟨hsum.pM (ϕ ((R.symm ^ (k + 1)) x)), hsum.pM_mem _⟩
    _ ≤ c * t ^ k * B :=
        mul_le_mul_of_nonneg_left (le_of_lt (hB _))
          (mul_nonneg hc_pos.le (pow_nonneg ht.1.le k))
    _ = (c * B) * t ^ k := by ring

private lemma step1_series_geometric_bound_right {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    {ϕ : X → X} (hϕ : IsBoundedMap 𝕜 ϕ) (q : Seminorm 𝕜 X) (hq : Continuous q) :
    ∃ C > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : X),
      q ((T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ ((R ^ k) x)))) ≤ C * t ^ k := by
  let hsum := hsplit.topDirectSum
  obtain ⟨_, _, _, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨r, hr, c, hc_pos, t, ht, hbound⟩ := hdec q hq
  obtain ⟨B, hB_pos, hB⟩ :=
    (WithSeminorms.isBoundedMap_iff hp).mp (isBoundedMap_comp_clm hsum.pN hϕ) ⟨r, hr⟩
  refine ⟨c * B * t, mul_pos (mul_pos hc_pos hB_pos) ht.1, t, ht, fun k x ↦ ?_⟩
  calc q ((T.symm ^ (k + 1)) (hsum.pN (ϕ ((R ^ k) x))))
      ≤ c * t ^ (k + 1) * r (hsum.pN (ϕ ((R ^ k) x))) :=
        (hbound (k + 1)).2 ⟨hsum.pN (ϕ ((R ^ k) x)), hsum.pN_mem _⟩
    _ ≤ c * t ^ (k + 1) * B :=
        mul_le_mul_of_nonneg_left (le_of_lt (hB _))
          (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (k + 1)))
    _ = (c * B * t) * t ^ k := by rw [pow_succ]; ring

private lemma summable_and_isBoundedMap_tsum_of_geometric {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X]
    [IsSeqComplete X] {g : ℕ → X → X}
    (hgeo : ∀ q : Seminorm 𝕜 X, Continuous q →
      ∃ C > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : X), q (g k x) ≤ C * t ^ k) :
    (∀ x : X, Summable fun k : ℕ ↦ g k x) ∧ IsBoundedMap 𝕜 (fun x : X ↦ ∑' k : ℕ, g k x) := by
  have hsum_all : ∀ x : X,
      (Summable fun k : ℕ ↦ g k x) ∧
        ∀ q : Seminorm 𝕜 X, Continuous q → q (∑' k : ℕ, g k x) ≤ ∑' k : ℕ, q (g k x) := by
    intro x
    refine summable_and_seminorm_tsum_le fun q hq ↦ ?_
    obtain ⟨C, _, t, ht, hb⟩ := hgeo q hq
    exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q _) (fun k ↦ hb k x)
      ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left C)
  refine ⟨fun x ↦ (hsum_all x).1, ?_⟩
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  rw [WithSeminorms.isBoundedMap_iff hp]
  rintro ⟨q, hq⟩
  obtain ⟨C, hC_pos, t, ht, hb⟩ := hgeo q hq
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  refine ⟨C * (1 - t)⁻¹ + 1, by positivity, fun x ↦ ?_⟩
  have hgeom : Summable fun k : ℕ ↦ C * t ^ k :=
    (summable_geometric_of_lt_one ht.1.le ht.2).mul_left C
  have hsum_q : Summable fun k : ℕ ↦ q (g k x) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q _) (fun k ↦ hb k x) hgeom
  have hle : q (∑' k : ℕ, g k x) ≤ C * (1 - t)⁻¹ :=
    calc q (∑' k : ℕ, g k x)
        ≤ ∑' k : ℕ, q (g k x) := (hsum_all x).2 q hq
      _ ≤ ∑' k : ℕ, C * t ^ k := hsum_q.tsum_le_tsum (fun k ↦ hb k x) hgeom
      _ = C * ∑' k : ℕ, t ^ k := tsum_mul_left
      _ = C * (1 - t)⁻¹ := by rw [tsum_geometric_of_lt_one ht.1.le ht.2]
  linarith

private lemma tendstoUniformly_partialSum_of_geometric {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X] [T2Space X]
    [IsSeqComplete X] {g : ℕ → X → X}
    (hgeo : ∀ q : Seminorm 𝕜 X, Continuous q →
      ∃ C > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x : X), q (g k x) ≤ C * t ^ k) :
    TendstoUniformly (fun N_cut x ↦ ∑ k ∈ Finset.range N_cut, g k x)
      (fun x ↦ ∑' k : ℕ, g k x) atTop := by
  have hsum_x : ∀ x : X, Summable fun k : ℕ ↦ g k x :=
    (summable_and_isBoundedMap_tsum_of_geometric hgeo).1
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  intro u hu
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hu
  obtain ⟨V, hV, hVu⟩ := hu
  obtain ⟨s, ε, hε, hballV⟩ := (hp.mem_nhds_iff 0 V).mp hV
  let q : Seminorm 𝕜 X := s.sup fun r ↦ r.1
  have hq : Continuous q := continuous_finset_sup_seminorm (fun r ↦ r.1) (fun r ↦ r.2) s
  obtain ⟨C, _, t, ht, hb⟩ := hgeo q hq
  have htend : Tendsto (fun N_cut : ℕ ↦ (C * (1 - t)⁻¹) * t ^ N_cut) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul (C * (1 - t)⁻¹)
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with N_cut hN_lt x
  apply hVu
  apply hballV
  rw [Seminorm.mem_ball_zero]
  change q ((∑ k ∈ Finset.range N_cut, g k x) - ∑' k : ℕ, g k x) < ε
  have htail_eq : (∑ k ∈ Finset.range N_cut, g k x) - (∑' k : ℕ, g k x) =
      -(∑' k : ℕ, g (k + N_cut) x) := by
    have hsplit_sum := (hsum_x x).sum_add_tsum_nat_add N_cut
    rw [← hsplit_sum]
    abel
  have htail_le : ∀ k : ℕ, q (g (k + N_cut) x) ≤ (C * t ^ N_cut) * t ^ k := fun k ↦ by
    calc q (g (k + N_cut) x) ≤ C * t ^ (k + N_cut) := hb (k + N_cut) x
      _ = (C * t ^ N_cut) * t ^ k := by rw [pow_add]; ring
  have htail_geom : Summable fun k : ℕ ↦ (C * t ^ N_cut) * t ^ k :=
    (summable_geometric_of_lt_one ht.1.le ht.2).mul_left (C * t ^ N_cut)
  have htail_q_sum : Summable fun k : ℕ ↦ q (g (k + N_cut) x) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q _) htail_le htail_geom
  have htsum_bound :=
    (summable_and_seminorm_tsum_le (f := fun k : ℕ ↦ g (k + N_cut) x) fun q' hq' ↦ by
      obtain ⟨C', _, t', ht', hb'⟩ := hgeo q' hq'
      exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q' _)
        (fun k ↦ (hb' (k + N_cut) x).trans_eq (by rw [pow_add]; ring))
        ((summable_geometric_of_lt_one ht'.1.le ht'.2).mul_left (C' * t' ^ N_cut))).2 q hq
  calc q ((∑ k ∈ Finset.range N_cut, g k x) - ∑' k : ℕ, g k x)
      = q (∑' k : ℕ, g (k + N_cut) x) := by rw [htail_eq, map_neg_eq_map]
    _ ≤ ∑' k : ℕ, q (g (k + N_cut) x) := htsum_bound
    _ ≤ ∑' k : ℕ, (C * t ^ N_cut) * t ^ k := htail_q_sum.tsum_le_tsum htail_le htail_geom
    _ = (C * t ^ N_cut) * ∑' k : ℕ, t ^ k := tsum_mul_left
    _ = (C * (1 - t)⁻¹) * t ^ N_cut := by
        rw [tsum_geometric_of_lt_one ht.1.le ht.2]; ring
    _ < ε := hN_lt

private lemma seminorm_tsum_le_geometric {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]
    {q : Seminorm 𝕜 X} (hq : Continuous q) {f : ℕ → X}
    (hsum : ∀ r : Seminorm 𝕜 X, Continuous r → Summable fun k ↦ r (f k))
    {C t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ k : ℕ, q (f k) ≤ C * t ^ k) :
    q (∑' k : ℕ, f k) ≤ C * (1 - t)⁻¹ := by
  have hgeom : Summable fun k : ℕ ↦ C * t ^ k :=
    (summable_geometric_of_lt_one ht.1.le ht.2).mul_left C
  calc q (∑' k : ℕ, f k)
      ≤ ∑' k : ℕ, q (f k) := (summable_and_seminorm_tsum_le hsum).2 q hq
    _ ≤ ∑' k : ℕ, C * t ^ k := (hsum q hq).tsum_le_tsum hb hgeom
    _ = C * ∑' k : ℕ, t ^ k := tsum_mul_left
    _ = C * (1 - t)⁻¹ := by rw [tsum_geometric_of_lt_one ht.1.le ht.2]

end Step1Helpers

section Step1Cohomology

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]

/-- For any bounded map $\phi \in F_b(X; X)$ and bijection $R : X \simeq X$, the forward series
$\sum_{k=0}^\infty T^k P_M(\phi(R^{-k-1} x))$ converges in $X$ for every $x \in X$. -/
theorem summable_step1Psi_symm_left {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) :
    Summable fun k : ℕ ↦
      (T ^ k) (hsplit.topDirectSum.pM ((ϕ : X → X) ((R.symm ^ (k + 1)) x))) :=
  (summable_and_isBoundedMap_tsum_of_geometric
    (step1_series_geometric_bound_left hsplit R ϕ.2)).1 x

/-- For any bounded map $\phi \in F_b(X; X)$ and bijection $R : X \simeq X$, the backward series
$\sum_{k=0}^\infty T^{-(k+1)} P_N(\phi(R^k x))$ converges in $X$ for every $x \in X$. -/
theorem summable_step1Psi_symm_right {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) :
    Summable fun k : ℕ ↦
      (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN ((ϕ : X → X) ((R ^ k) x))) :=
  (summable_and_isBoundedMap_tsum_of_geometric
    (step1_series_geometric_bound_right hsplit R ϕ.2)).1 x

private noncomputable def step1InvVal {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) : X :=
  (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ (k + 1)) x)))) -
    (∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x))))

private lemma step1InvVal_mem_range {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) :
    step1InvVal hsplit R ϕ x ∈ genHypRangeSubmodule T M N := by
  let hsum := hsplit.topDirectSum
  obtain ⟨_, hM, hNsymm, _⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  have hM_closed : IsClosed (M : Set X) := isClosed_left_of_isTopDirectSum2 hsum
  have hTN_closed :
      IsClosed ((N.map (T.symm : X →L[𝕜] X).toLinearMap : Submodule 𝕜 X) : Set X) := by
    have heq : ((N.map (T.symm : X →L[𝕜] X).toLinearMap : Submodule 𝕜 X) : Set X) =
        (⇑T) ⁻¹' (N : Set X) := by
      ext w; exact mem_map_symm_iff T N w
    rw [heq]
    exact (isClosed_right_of_isTopDirectSum2 hsum).preimage T.continuous
  have hleft_M :
      (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ (k + 1)) x)))) ∈ M :=
    tsum_mem_of_isClosed_submodule hM_closed (summable_step1Psi_symm_left hsplit R ϕ x)
      fun k ↦ pow_mem_of_forall_mem hM k (hsum.pM_mem _)
  have hright_TN :
      (∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x)))) ∈
        N.map (T.symm : X →L[𝕜] X).toLinearMap := by
    refine tsum_mem_of_isClosed_submodule hTN_closed (summable_step1Psi_symm_right hsplit R ϕ x)
      fun k ↦ ?_
    rw [mem_map_symm_iff, pow_succ', cle_mul_apply, T.apply_symm_apply]
    exact pow_mem_of_forall_mem hNsymm k (hsum.pN_mem _)
  exact sub_mem (Submodule.mem_sup_left hleft_M) (Submodule.mem_sup_right hright_TN)

private lemma step1InvVal_isBoundedMap {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) :
    IsBoundedMap 𝕜 (step1InvVal hsplit R ϕ) :=
  (boundedMapSubmodule 𝕜 X X).sub_mem
    (summable_and_isBoundedMap_tsum_of_geometric
      (step1_series_geometric_bound_left hsplit R ϕ.2)).2
    (summable_and_isBoundedMap_tsum_of_geometric
      (step1_series_geometric_bound_right hsplit R ϕ.2)).2

private lemma step1InvVal_right_inv {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) :
    step1InvVal hsplit R ϕ (R x) - T (step1InvVal hsplit R ϕ x) = ϕ.1 x := by
  let fM : X → X := fun y ↦
    ∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ (k + 1)) y)))
  let fN : X → X := fun y ↦
    ∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) y)))
  have hfM_Rx : fM (R x) = hsplit.topDirectSum.pM (ϕ.1 x) + T (fM x) := by
    have hshift : ∀ k : ℕ, (R.symm ^ (k + 1)) (R x) = (R.symm ^ k) x := fun k ↦ by
      rw [pow_succ, perm_mul_apply, R.symm_apply_apply]
    have hsum0 : Summable fun k : ℕ ↦
        (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ k) x))) := by
      simpa only [hshift] using summable_step1Psi_symm_left hsplit R ϕ (R x)
    have hTfM : T (fM x) =
        ∑' k : ℕ, (T ^ (k + 1)) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ (k + 1)) x))) := by
      rw [cle_map_tsum T (summable_step1Psi_symm_left hsplit R ϕ x)]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ' T, cle_mul_apply]
    calc fM (R x)
        = ∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ k) x))) :=
          tsum_congr fun k ↦ by rw [hshift]
      _ = (T ^ 0) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ 0) x))) +
            ∑' k : ℕ, (T ^ (k + 1)) (hsplit.topDirectSum.pM (ϕ.1 ((R.symm ^ (k + 1)) x))) :=
          hsum0.tsum_eq_zero_add
      _ = hsplit.topDirectSum.pM (ϕ.1 x) + T (fM x) := by
          rw [pow_zero, cle_one_apply, pow_zero, perm_one_apply, hTfM]
  have hTfN : T (fN x) = hsplit.topDirectSum.pN (ϕ.1 x) + fN (R x) := by
    have hterm : ∀ k : ℕ,
        T ((T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x)))) =
          (T.symm ^ k) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x))) := fun k ↦ by
      rw [pow_succ' T.symm, cle_mul_apply, T.apply_symm_apply]
    have hsum0 : Summable fun k : ℕ ↦
        (T.symm ^ k) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x))) := by
      have hs := (summable_step1Psi_symm_right hsplit R ϕ x).hasSum.mapL T.toContinuousLinearMap
      have hterm' : ∀ k : ℕ,
          (T : X →L[𝕜] X) ((T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x)))) =
            (T.symm ^ k) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x))) := hterm
      simpa only [hterm'] using hs.summable
    calc T (fN x)
        = ∑' k : ℕ, (T.symm ^ k) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ k) x))) := by
          rw [cle_map_tsum T (summable_step1Psi_symm_right hsplit R ϕ x)]
          exact tsum_congr hterm
      _ = (T.symm ^ 0) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ 0) x))) +
            ∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R ^ (k + 1)) x))) :=
          hsum0.tsum_eq_zero_add
      _ = hsplit.topDirectSum.pN (ϕ.1 x) + fN (R x) := by
          rw [pow_zero, cle_one_apply, pow_zero, perm_one_apply]; rfl
  change (fM (R x) - fN (R x)) - T (fM x - fN x) = ϕ.1 x
  rw [map_sub, hfM_Rx, hTfN]
  calc (hsplit.topDirectSum.pM (ϕ.1 x) + T (fM x) - fN (R x)) -
        (T (fM x) - (hsplit.topDirectSum.pN (ϕ.1 x) + fN (R x)))
      = hsplit.topDirectSum.pM (ϕ.1 x) + hsplit.topDirectSum.pN (ϕ.1 x) := by abel
    _ = ϕ.1 x := hsplit.topDirectSum.pM_add_pN _

private lemma step1InvVal_left_inv {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (φ : boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) :
    let ϕ : boundedMapSubmodule 𝕜 X X :=
      ⟨fun x ↦ (φ.1 (R x)).1 - T (φ.1 x).1,
        (boundedMapSubmodule 𝕜 X X).sub_mem
          (isBoundedMap_comp_right (isBoundedMap_subtype_iff.mp φ.2) R)
          (isBoundedMap_comp_clm T.toContinuousLinearMap (isBoundedMap_subtype_iff.mp φ.2))⟩
    ∀ x : X, step1InvVal hsplit R ϕ x = (φ.1 x).1 := by
  intro ϕ
  let diff : X → X := fun x ↦ step1InvVal hsplit R ϕ x - (φ.1 x).1
  have hdiff_bdd : IsBoundedMap 𝕜 diff :=
    (boundedMapSubmodule 𝕜 X X).sub_mem (step1InvVal_isBoundedMap hsplit R ϕ)
      (isBoundedMap_subtype_iff.mp φ.2)
  have hdiff_mem : ∀ x : X, diff x ∈ genHypRangeSubmodule T M N := fun x ↦
    sub_mem (step1InvVal_mem_range hsplit R ϕ x) (φ.1 x).2
  have hdiff_zero : ∀ x : X, diff (R x) - T (diff x) = 0 := fun x ↦ by
    have hr := step1InvVal_right_inv hsplit R ϕ x
    have hϕx : ϕ.1 x = (φ.1 (R x)).1 - T (φ.1 x).1 := rfl
    rw [hϕx] at hr
    calc diff (R x) - T (diff x)
        = (step1InvVal hsplit R ϕ (R x) - (φ.1 (R x)).1) -
            (T (step1InvVal hsplit R ϕ x) - T (φ.1 x).1) := by dsimp [diff]; rw [map_sub]
      _ = (step1InvVal hsplit R ϕ (R x) - T (step1InvVal hsplit R ϕ x)) -
            ((φ.1 (R x)).1 - T (φ.1 x).1) := by abel
      _ = 0 := sub_eq_zero.mpr hr
  have h0 := step1Psi_injective hsplit R hdiff_bdd hdiff_mem hdiff_zero
  exact fun x ↦ sub_eq_zero.mp (h0 x)

/-- The cohomological linear equivalence
$\Psi : F_b(X; M + T^{-1}(N)) \simeq_{\mathbb{K}} F_b(X; X)$ sending $\varphi$ to
$x \mapsto \varphi(R x) - T(\varphi(x))$ for any bijection $R : X \simeq X$ and generalized
hyperbolic splitting $X = M \oplus N$ on a Hausdorff sequentially complete locally convex space. -/
noncomputable def step1Psi {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X) :
    boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N) ≃ₗ[𝕜] boundedMapSubmodule 𝕜 X X where
  toFun φ :=
    ⟨fun x ↦ (φ.1 (R x)).1 - T (φ.1 x).1,
      (boundedMapSubmodule 𝕜 X X).sub_mem
        (isBoundedMap_comp_right (isBoundedMap_subtype_iff.mp φ.2) R)
        (isBoundedMap_comp_clm T.toContinuousLinearMap (isBoundedMap_subtype_iff.mp φ.2))⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun x ↦ by
    change ((φ₁.1 (R x)).1 + (φ₂.1 (R x)).1) - T ((φ₁.1 x).1 + (φ₂.1 x).1) =
      ((φ₁.1 (R x)).1 - T (φ₁.1 x).1) + ((φ₂.1 (R x)).1 - T (φ₂.1 x).1)
    rw [map_add]; abel
  map_smul' c φ := Subtype.ext <| funext fun x ↦ by
    change c • (φ.1 (R x)).1 - T (c • (φ.1 x).1) = c • ((φ.1 (R x)).1 - T (φ.1 x).1)
    rw [map_smul, smul_sub]
  invFun ϕ :=
    ⟨fun x ↦ ⟨step1InvVal hsplit R ϕ x, step1InvVal_mem_range hsplit R ϕ x⟩,
      isBoundedMap_subtype_iff.mpr (step1InvVal_isBoundedMap hsplit R ϕ)⟩
  left_inv φ := Subtype.ext <| funext fun x ↦ Subtype.ext (step1InvVal_left_inv hsplit R φ x)
  right_inv ϕ := Subtype.ext <| funext fun x ↦ step1InvVal_right_inv hsplit R ϕ x

@[simp, grind =]
theorem step1Psi_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (φ : boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) (x : X) :
    (step1Psi hsplit R φ : X → X) x =
      ((φ : X → genHypRangeSubmodule T M N) (R x) : X) -
        T ((φ : X → genHypRangeSubmodule T M N) x : X) := by rfl

/-- Explicit Neumann-type series formula for the inverse $\Psi^{-1}(\phi)(x)$ on $F_b(X; X)$. -/
theorem step1Psi_symm_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ X)
    (ϕ : boundedMapSubmodule 𝕜 X X) (x : X) :
    (((step1Psi hsplit R).symm ϕ : X → genHypRangeSubmodule T M N) x : X) =
      (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM ((ϕ : X → X) ((R.symm ^ (k + 1)) x)))) -
        (∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN ((ϕ : X → X) ((R ^ k) x)))) := by rfl

/-- When $R : X \simeq_t X$ is a homeomorphism, a bounded map $\varphi \in F_b(X; M + T^{-1}(N))$
is continuous if and only if $\Psi(\varphi) \in F_b(X; X)$ is continuous. -/
theorem continuous_iff_continuous_step1Psi {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ₜ X)
    (φ : boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) :
    Continuous (φ : X → genHypRangeSubmodule T M N) ↔
      Continuous (step1Psi hsplit R.toEquiv φ : X → X) := by
  refine ⟨fun hφ ↦ ?_, fun hϕ ↦ ?_⟩
  · have hcoe : Continuous fun x : X ↦ (φ.1 x).1 := continuous_subtype_val.comp hφ
    exact (hcoe.comp R.continuous).sub (T.continuous.comp hcoe)
  · let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
    have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    let ϕ : boundedMapSubmodule 𝕜 X X := step1Psi hsplit R.toEquiv φ
    have hφ_eq : φ = (step1Psi hsplit R.toEquiv).symm ϕ :=
      ((step1Psi hsplit R.toEquiv).symm_apply_apply φ).symm
    have hsymm_eq : (R.toEquiv).symm = R.symm.toEquiv := rfl
    have hunif_M := tendstoUniformly_partialSum_of_geometric
      (step1_series_geometric_bound_left hsplit R.toEquiv ϕ.2)
    have hcont_M : Continuous fun x : X ↦
        ∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.toEquiv.symm ^ (k + 1)) x))) := by
      refine hunif_M.continuous (Eventually.of_forall fun N_cut ↦ ?_).frequently
      refine continuous_finset_sum_apply (Finset.range N_cut) fun k _ ↦ ?_
      rw [hsymm_eq]
      exact (T ^ k).continuous.comp
        (hsplit.topDirectSum.pM.continuous.comp
          (hϕ.comp (continuous_homeomorph_pow R.symm (k + 1))))
    have hunif_N := tendstoUniformly_partialSum_of_geometric
      (step1_series_geometric_bound_right hsplit R.toEquiv ϕ.2)
    have hcont_N : Continuous fun x : X ↦
        ∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R.toEquiv ^ k) x))) := by
      refine hunif_N.continuous (Eventually.of_forall fun N_cut ↦ ?_).frequently
      refine continuous_finset_sum_apply (Finset.range N_cut) fun k _ ↦ ?_
      exact (T.symm ^ (k + 1)).continuous.comp
        (hsplit.topDirectSum.pN.continuous.comp (hϕ.comp (continuous_homeomorph_pow R k)))
    have hval_cont : Continuous fun x : X ↦ (φ.1 x).1 := by
      have hfun : (fun x : X ↦ (φ.1 x).1) = fun x : X ↦
          (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.toEquiv.symm ^ (k + 1)) x)))) -
            (∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R.toEquiv ^ k) x)))) := by
        ext x
        calc (φ.1 x).1 = ((((step1Psi hsplit R.toEquiv).symm ϕ).1 x) : X) := by rw [← hφ_eq]
          _ = _ := step1Psi_symm_apply hsplit R.toEquiv ϕ x
      rw [hfun]
      exact hcont_M.sub hcont_N
    exact hval_cont.subtype_mk fun x ↦ (φ.1 x).2

/-- Induced cohomological linear equivalence
$\Psi : C_b(X; M + T^{-1}(N)) \simeq_{\mathbb{K}} C_b(X; X)$ for any homeomorphism
$R : X \simeq_t X$. -/
noncomputable def step1PsiContinuous {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ₜ X) :
    boundedContinuousMapSubmodule 𝕜 X (genHypRangeSubmodule T M N) ≃ₗ[𝕜]
      boundedContinuousMapSubmodule 𝕜 X X where
  toFun φ :=
    ⟨(step1Psi hsplit R.toEquiv ⟨φ.1, φ.2.2⟩).1,
      (continuous_iff_continuous_step1Psi hsplit R ⟨φ.1, φ.2.2⟩).mp φ.2.1,
      (step1Psi hsplit R.toEquiv ⟨φ.1, φ.2.2⟩).2⟩
  invFun ϕ :=
    ⟨((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩).1,
      (continuous_iff_continuous_step1Psi hsplit R
        ((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩)).mpr
        (by simpa [LinearEquiv.apply_symm_apply] using ϕ.2.1),
      ((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩).2⟩
  map_add' φ₁ φ₂ := by
    have h := congrArg Subtype.val
      (map_add (step1Psi hsplit R.toEquiv) ⟨φ₁.1, φ₁.2.2⟩ ⟨φ₂.1, φ₂.2.2⟩)
    exact Subtype.ext h
  map_smul' c φ := by
    have h := congrArg Subtype.val (map_smul (step1Psi hsplit R.toEquiv) c ⟨φ.1, φ.2.2⟩)
    exact Subtype.ext h
  left_inv φ := by
    have h := congrArg Subtype.val ((step1Psi hsplit R.toEquiv).symm_apply_apply ⟨φ.1, φ.2.2⟩)
    exact Subtype.ext h
  right_inv ϕ := by
    have h := congrArg Subtype.val ((step1Psi hsplit R.toEquiv).apply_symm_apply ⟨ϕ.1, ϕ.2.2⟩)
    exact Subtype.ext h

@[simp, grind =]
theorem step1PsiContinuous_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ₜ X)
    (φ : boundedContinuousMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) (x : X) :
    (step1PsiContinuous hsplit R φ : X → X) x =
      ((φ : X → genHypRangeSubmodule T M N) (R x) : X) -
        T ((φ : X → genHypRangeSubmodule T M N) x : X) := by rfl

theorem step1PsiContinuous_symm_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ₜ X)
    (ϕ : boundedContinuousMapSubmodule 𝕜 X X) (x : X) :
    (((step1PsiContinuous hsplit R).symm ϕ : X → genHypRangeSubmodule T M N) x : X) =
      (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM ((ϕ : X → X) ((R.toEquiv.symm ^ (k + 1)) x)))) -
        (∑' k : ℕ,
          (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN ((ϕ : X → X) ((R.toEquiv ^ k) x)))) := by rfl

end Step1Cohomology

section Step1CohomologyUniform

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]

/-- When $R : X \simeq_u X$ is a uniform homeomorphism, a bounded map
$\varphi \in F_b(X; M + T^{-1}(N))$ is uniformly continuous if and only if
$\Psi(\varphi) \in F_b(X; X)$ is uniformly continuous. -/
theorem uniformContinuous_iff_uniformContinuous_step1Psi {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ᵤ X)
    (φ : boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) :
    UniformContinuous (φ : X → genHypRangeSubmodule T M N) ↔
      UniformContinuous (step1Psi hsplit R.toEquiv φ : X → X) := by
  refine ⟨fun hφ ↦ ?_, fun hϕ ↦ ?_⟩
  · have hcoe : UniformContinuous fun x : X ↦ (φ.1 x).1 := uniformContinuous_subtype_val.comp hφ
    exact (hcoe.comp R.uniformContinuous).sub (T.toContinuousLinearMap.uniformContinuous.comp hcoe)
  · let ϕ : boundedMapSubmodule 𝕜 X X := step1Psi hsplit R.toEquiv φ
    have hφ_eq : φ = (step1Psi hsplit R.toEquiv).symm ϕ :=
      ((step1Psi hsplit R.toEquiv).symm_apply_apply φ).symm
    have hsymm_eq : (R.toEquiv).symm = R.symm.toEquiv := rfl
    have hunif_M := tendstoUniformly_partialSum_of_geometric
      (step1_series_geometric_bound_left hsplit R.toEquiv ϕ.2)
    have hucont_M : UniformContinuous fun x : X ↦
        ∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.toEquiv.symm ^ (k + 1)) x))) := by
      refine hunif_M.uniformContinuous (Eventually.of_forall fun N_cut ↦ ?_).frequently
      refine uniformContinuous_finset_sum (Finset.range N_cut) fun k _ ↦ ?_
      rw [hsymm_eq]
      exact (T ^ k).toContinuousLinearMap.uniformContinuous.comp
        (hsplit.topDirectSum.pM.uniformContinuous.comp
          (hϕ.comp (uniformContinuous_uniformEquiv_pow R.symm (k + 1))))
    have hunif_N := tendstoUniformly_partialSum_of_geometric
      (step1_series_geometric_bound_right hsplit R.toEquiv ϕ.2)
    have hucont_N : UniformContinuous fun x : X ↦
        ∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R.toEquiv ^ k) x))) := by
      refine hunif_N.uniformContinuous (Eventually.of_forall fun N_cut ↦ ?_).frequently
      refine uniformContinuous_finset_sum (Finset.range N_cut) fun k _ ↦ ?_
      exact (T.symm ^ (k + 1)).toContinuousLinearMap.uniformContinuous.comp
        (hsplit.topDirectSum.pN.uniformContinuous.comp
          (hϕ.comp (uniformContinuous_uniformEquiv_pow R k)))
    have hval_ucont : UniformContinuous fun x : X ↦ (φ.1 x).1 := by
      have hfun : (fun x : X ↦ (φ.1 x).1) = fun x : X ↦
          (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM (ϕ.1 ((R.toEquiv.symm ^ (k + 1)) x)))) -
            (∑' k : ℕ, (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN (ϕ.1 ((R.toEquiv ^ k) x)))) := by
        ext x
        calc (φ.1 x).1 = ((((step1Psi hsplit R.toEquiv).symm ϕ).1 x) : X) := by rw [← hφ_eq]
          _ = _ := step1Psi_symm_apply hsplit R.toEquiv ϕ x
      rw [hfun]
      exact hucont_M.sub hucont_N
    exact hval_ucont.subtype_mk fun x ↦ (φ.1 x).2

/-- Induced cohomological linear equivalence
$\Psi : U_b(X; M + T^{-1}(N)) \simeq_{\mathbb{K}} U_b(X; X)$ for any uniform homeomorphism
$R : X \simeq_u X$. -/
noncomputable def step1PsiUniformContinuous {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ᵤ X) :
    boundedUniformContinuousMapSubmodule 𝕜 X (genHypRangeSubmodule T M N) ≃ₗ[𝕜]
      boundedUniformContinuousMapSubmodule 𝕜 X X where
  toFun φ :=
    ⟨(step1Psi hsplit R.toEquiv ⟨φ.1, φ.2.2⟩).1,
      (uniformContinuous_iff_uniformContinuous_step1Psi hsplit R ⟨φ.1, φ.2.2⟩).mp φ.2.1,
      (step1Psi hsplit R.toEquiv ⟨φ.1, φ.2.2⟩).2⟩
  invFun ϕ :=
    ⟨((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩).1,
      (uniformContinuous_iff_uniformContinuous_step1Psi hsplit R
        ((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩)).mpr
        (by simpa [LinearEquiv.apply_symm_apply] using ϕ.2.1),
      ((step1Psi hsplit R.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩).2⟩
  map_add' φ₁ φ₂ := by
    have h := congrArg Subtype.val
      (map_add (step1Psi hsplit R.toEquiv) ⟨φ₁.1, φ₁.2.2⟩ ⟨φ₂.1, φ₂.2.2⟩)
    exact Subtype.ext h
  map_smul' c φ := by
    have h := congrArg Subtype.val (map_smul (step1Psi hsplit R.toEquiv) c ⟨φ.1, φ.2.2⟩)
    exact Subtype.ext h
  left_inv φ := by
    have h := congrArg Subtype.val ((step1Psi hsplit R.toEquiv).symm_apply_apply ⟨φ.1, φ.2.2⟩)
    exact Subtype.ext h
  right_inv ϕ := by
    have h := congrArg Subtype.val ((step1Psi hsplit R.toEquiv).apply_symm_apply ⟨ϕ.1, ϕ.2.2⟩)
    exact Subtype.ext h

@[simp, grind =]
theorem step1PsiUniformContinuous_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ᵤ X)
    (φ : boundedUniformContinuousMapSubmodule 𝕜 X (genHypRangeSubmodule T M N)) (x : X) :
    (step1PsiUniformContinuous hsplit R φ : X → X) x =
      ((φ : X → genHypRangeSubmodule T M N) (R x) : X) -
        T ((φ : X → genHypRangeSubmodule T M N) x : X) := by rfl

theorem step1PsiUniformContinuous_symm_apply {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (R : X ≃ᵤ X)
    (ϕ : boundedUniformContinuousMapSubmodule 𝕜 X X) (x : X) :
    (((step1PsiUniformContinuous hsplit R).symm ϕ : X → genHypRangeSubmodule T M N) x : X) =
      (∑' k : ℕ, (T ^ k) (hsplit.topDirectSum.pM ((ϕ : X → X) ((R.toEquiv.symm ^ (k + 1)) x)))) -
        (∑' k : ℕ,
          (T.symm ^ (k + 1)) (hsplit.topDirectSum.pN ((ϕ : X → X) ((R.toEquiv ^ k) x)))) := by rfl

end Step1CohomologyUniform

/-! ### 4. Topological stability of generalized hyperbolic operators -/

section GeneralizedHyperbolicTopologicalStability

private lemma semiconj_of_sub_eq {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : b - c = d - a) : d + c = a + b :=
  calc d + c = (d - (b - c)) + b := by abel
    _ = (d - (d - a)) + b := by rw [h]
    _ = a + b := by abel

private lemma step1_perturbation_neighborhood {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace 𝕜 X]
    [T2Space X] [IsSeqComplete X] {T : X ≃L[𝕜] X} {M N : Submodule 𝕜 X}
    (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) {V : Set X} (hV : V ∈ 𝓝 (0 : X)) :
    ∃ U ∈ 𝓝 (0 : X), ∀ (R : X ≃ X) (ϕ : boundedMapSubmodule 𝕜 X X),
      (∀ x : X, ϕ.1 x ∈ U) → ∀ x : X, (((step1Psi hsplit R).symm ϕ).1 x).1 ∈ V := by
  have hp : WithSeminorms (fun q : {q : Seminorm 𝕜 X // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 X
  obtain ⟨s, ε, hε, hballV⟩ := (hp.mem_nhds_iff 0 V).mp hV
  let q_α : Seminorm 𝕜 X := s.sup fun r ↦ r.1
  have hq_α : Continuous q_α := continuous_finset_sup_seminorm (fun r ↦ r.1) (fun r ↦ r.2) s
  let hsum := hsplit.topDirectSum
  obtain ⟨_, _, _, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  obtain ⟨q_β, hq_β, c, hc_pos, t, ht, hbound⟩ := hdec q_α hq_α
  let q_γ : Seminorm 𝕜 X := (q_β.comp hsum.pM.toLinearMap) ⊔ (q_β.comp hsum.pN.toLinearMap)
  have hq_γ : Continuous q_γ := by
    rw [Seminorm.coe_sup]
    exact (hq_β.comp hsum.pM.continuous).max (hq_β.comp hsum.pN.continuous)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  let δ : ℝ := (1 - t) * ε / (2 * c)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨q_γ.ball 0 δ, Seminorm.ball_mem_nhds hq_γ hδ_pos, fun R ϕ hϕU x ↦ ?_⟩
  apply hballV
  rw [Seminorm.mem_ball_zero]
  change q_α ((((step1Psi hsplit R).symm ϕ).1 x).1) < ε
  rw [step1Psi_symm_apply]
  have hϕ_γ : ∀ y : X, q_γ (ϕ.1 y) ≤ δ := fun y ↦ le_of_lt (by simpa using hϕU y)
  have htsum1_le :
      q_α (∑' k : ℕ, (T ^ k) (hsum.pM (ϕ.1 ((R.symm ^ (k + 1)) x)))) ≤ c * δ * (1 - t)⁻¹ := by
    refine seminorm_tsum_le_geometric hq_α (fun q' hq' ↦ ?_) ht fun k ↦ ?_
    · obtain ⟨C', _, t', ht', hb'⟩ := step1_series_geometric_bound_left hsplit R ϕ.2 q' hq'
      exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q' _) (fun k ↦ hb' k x)
        ((summable_geometric_of_lt_one ht'.1.le ht'.2).mul_left C')
    · calc q_α ((T ^ k) (hsum.pM (ϕ.1 ((R.symm ^ (k + 1)) x))))
          ≤ c * t ^ k * q_β (hsum.pM (ϕ.1 ((R.symm ^ (k + 1)) x))) :=
            (hbound k).1 ⟨hsum.pM _, hsum.pM_mem _⟩
        _ ≤ c * t ^ k * δ :=
            mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (hϕ_γ _))
              (mul_nonneg hc_pos.le (pow_nonneg ht.1.le k))
        _ = (c * δ) * t ^ k := by ring
  have htsum2_le :
      q_α (∑' k : ℕ, (T.symm ^ (k + 1)) (hsum.pN (ϕ.1 ((R ^ k) x)))) ≤
        (c * δ * t) * (1 - t)⁻¹ := by
    refine seminorm_tsum_le_geometric hq_α (fun q' hq' ↦ ?_) ht fun k ↦ ?_
    · obtain ⟨C', _, t', ht', hb'⟩ := step1_series_geometric_bound_right hsplit R ϕ.2 q' hq'
      exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q' _) (fun k ↦ hb' k x)
        ((summable_geometric_of_lt_one ht'.1.le ht'.2).mul_left C')
    · calc q_α ((T.symm ^ (k + 1)) (hsum.pN (ϕ.1 ((R ^ k) x))))
          ≤ c * t ^ (k + 1) * q_β (hsum.pN (ϕ.1 ((R ^ k) x))) :=
            (hbound (k + 1)).2 ⟨hsum.pN _, hsum.pN_mem _⟩
        _ ≤ c * t ^ (k + 1) * δ :=
            mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (hϕ_γ _))
              (mul_nonneg hc_pos.le (pow_nonneg ht.1.le (k + 1)))
        _ = (c * δ * t) * t ^ k := by rw [pow_succ]; ring
  have hlt_ε : c * δ * (1 - t)⁻¹ + (c * δ * t) * (1 - t)⁻¹ < ε := by
    have heq : c * δ * (1 - t)⁻¹ + (c * δ * t) * (1 - t)⁻¹ = (1 + t) / 2 * ε := by
      dsimp [δ]; field_simp [hc_pos.ne', h1t_pos.ne']
    rw [heq]; nlinarith [ht.2, hε]
  exact lt_of_le_of_lt
    (le_trans (map_sub_le_add q_α _ _) (add_le_add htsum1_le htsum2_le)) hlt_ε

/-- **Bounded-perturbation topological stability of generalized hyperbolic operators**: on any
Hausdorff sequentially complete locally convex space $X$, if $T : X \simeq_L[\mathbb{K}] X$ is
generalized hyperbolic, then for every $0$-neighborhood $V \in \mathcal{N}(0)$ there exists
$U \in \mathcal{N}(0)$ such that every homeomorphism $S : X \simeq_t X$ with $T - S$ bounded and
$(T - S)(X) \subseteq U$ admits a continuous semiconjugacy $\varphi : C(X, X)$ satisfying
$T \circ \varphi = \varphi \circ S$ and $\varphi(x) - x \in V$ for all $x \in X$. -/
theorem IsGenHyperbolic.bounded_topological_stability {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]
    {T : X ≃L[𝕜] X} (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ S : X ≃ₜ X,
      IsBoundedMap 𝕜 (fun x : X ↦ T x - S x) → (∀ x : X, T x - S x ∈ U) →
        ∃ φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧ (∀ x : X, φ x - x ∈ V) := by
  let _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  obtain ⟨M, N, hsplit⟩ := hgh
  intro V hV
  obtain ⟨U, hU, hpert⟩ := step1_perturbation_neighborhood hsplit hV
  refine ⟨U, hU, fun S hbdd hSU ↦ ?_⟩
  let ϕ : boundedContinuousMapSubmodule 𝕜 X X :=
    ⟨fun x ↦ T x - S x, T.continuous.sub S.continuous, hbdd⟩
  let ψ := (step1PsiContinuous hsplit S).symm ϕ
  let φ : C(X, X) :=
    ⟨fun x ↦ x + (ψ.1 x).1, continuous_id.add (continuous_subtype_val.comp ψ.2.1)⟩
  refine ⟨φ, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hpsi_eq : (step1PsiContinuous hsplit S ψ).1 x = ϕ.1 x :=
      congrFun (congrArg Subtype.val ((step1PsiContinuous hsplit S).apply_symm_apply ϕ)) x
    change T (x + (ψ.1 x).1) = S x + (ψ.1 (S x)).1
    rw [map_add]
    exact semiconj_of_sub_eq hpsi_eq
  · change (x + (ψ.1 x).1) - x ∈ V
    rw [add_sub_cancel_left]
    exact hpert S.toEquiv ⟨ϕ.1, ϕ.2.2⟩ hSU x

/-- **Bounded-perturbation uniform topological stability of generalized hyperbolic operators**: on
any Hausdorff sequentially complete locally convex space $X$, if $T : X \simeq_L[\mathbb{K}] X$ is
generalized hyperbolic, then for every $0$-neighborhood $V \in \mathcal{N}(0)$ there exists
$U \in \mathcal{N}(0)$ such that every uniform homeomorphism $S : X \simeq_u X$ with $T - S$
bounded and $(T - S)(X) \subseteq U$ admits a uniformly continuous map $\varphi : X \to X$
satisfying $T \circ \varphi = \varphi \circ S$ and $\varphi(x) - x \in V$ for all $x \in X$. -/
theorem IsGenHyperbolic.bounded_uniform_topological_stability {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace 𝕜 X]
    [T2Space X] [IsSeqComplete X] {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    ∀ V ∈ 𝓝 (0 : X), ∃ U ∈ 𝓝 (0 : X), ∀ S : X ≃ᵤ X,
      IsBoundedMap 𝕜 (fun x : X ↦ T x - S x) → (∀ x : X, T x - S x ∈ U) →
        ∃ φ : X → X, UniformContinuous φ ∧ (∀ x : X, T (φ x) = φ (S x)) ∧
          (∀ x : X, φ x - x ∈ V) := by
  obtain ⟨M, N, hsplit⟩ := hgh
  intro V hV
  obtain ⟨U, hU, hpert⟩ := step1_perturbation_neighborhood hsplit hV
  refine ⟨U, hU, fun S hbdd hSU ↦ ?_⟩
  let ϕ : boundedUniformContinuousMapSubmodule 𝕜 X X :=
    ⟨fun x ↦ T x - S x, T.toContinuousLinearMap.uniformContinuous.sub S.uniformContinuous, hbdd⟩
  let ψ := (step1PsiUniformContinuous hsplit S).symm ϕ
  refine ⟨fun x ↦ x + (ψ.1 x).1,
    uniformContinuous_id.add (uniformContinuous_subtype_val.comp ψ.2.1), fun x ↦ ?_, fun x ↦ ?_⟩
  · have hpsi_eq : (step1PsiUniformContinuous hsplit S ψ).1 x = ϕ.1 x :=
      congrFun (congrArg Subtype.val ((step1PsiUniformContinuous hsplit S).apply_symm_apply ϕ)) x
    rw [map_add]
    exact semiconj_of_sub_eq hpsi_eq
  · rw [add_sub_cancel_left]
    exact hpert S.toEquiv ⟨ϕ.1, ϕ.2.2⟩ hSU x

end GeneralizedHyperbolicTopologicalStability

section BanachTopologicalStability

/-- **Banach-space topological stability of generalized hyperbolic operators**: every invertible
generalized hyperbolic operator $T : X \simeq_L[\mathbb{K}] X$ on a Banach space $X$ is
topologically stable (`IsTopologicallyStableTVS T`). -/
theorem IsGenHyperbolic.isTopologicallyStableTVS_banach {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) :
    IsTopologicallyStableTVS T := by
  rw [isTopologicallyStableTVS_iff]
  intro V hV
  obtain ⟨U₀, hU₀, hstab⟩ := hgh.bounded_topological_stability V hV
  refine ⟨U₀ ∩ Metric.ball 0 1, Filter.inter_mem hU₀ (Metric.ball_mem_nhds 0 zero_lt_one),
    fun S hS ↦ hstab S ?_ fun x ↦ (hS x).1⟩
  rw [isBoundedMap_iff]
  refine (NormedSpace.isVonNBounded_ball 𝕜 X 1).subset ?_
  rintro _ ⟨x, rfl⟩
  exact (hS x).2

end BanachTopologicalStability

/-! ### 5. Uniqueness and non-uniqueness of bounded semiconjugacies -/

section SemiconjugacyUniqueness

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X]

/-- For a generalized hyperbolic splitting $X = M \oplus N$ on a Hausdorff sequentially complete
locally convex space $X$ and any homeomorphism $S : X \simeq_t X$ with $T - S$ bounded, there
exists a unique continuous map $\varphi : C(X, X)$ such that $T \circ \varphi = \varphi \circ S$,
$\varphi - I$ is bounded, and $(\varphi - I)(X) \subseteq M + T^{-1}(N)$. -/
theorem IsGenHyperbolicSplitting.existsUnique_semiconj_bounded_in_range {T : X ≃L[𝕜] X}
    {M N : Submodule 𝕜 X} (hsplit : IsGenHyperbolicSplitting (T : X →L[𝕜] X) M N) (S : X ≃ₜ X)
    (hbdd : IsBoundedMap 𝕜 (fun x : X ↦ T x - S x)) :
    ∃! φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧
      IsBoundedMap 𝕜 (fun x : X ↦ φ x - x) ∧
      ∀ x : X, φ x - x ∈ genHypRangeSubmodule T M N := by
  let _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  let ϕ : boundedContinuousMapSubmodule 𝕜 X X :=
    ⟨fun x ↦ T x - S x, T.continuous.sub S.continuous, hbdd⟩
  let ψ := (step1PsiContinuous hsplit S).symm ϕ
  let φ₀ : C(X, X) :=
    ⟨fun x ↦ x + (ψ.1 x).1, continuous_id.add (continuous_subtype_val.comp ψ.2.1)⟩
  have hφ₀_sub : (fun x : X ↦ φ₀ x - x) = fun x : X ↦ (ψ.1 x).1 := by
    ext x; exact add_sub_cancel_left x _
  refine ⟨φ₀, ⟨fun x ↦ ?_, ?_, fun x ↦ ?_⟩, fun φ' ⟨hcomm', hbdd', hmem'⟩ ↦ ?_⟩
  · have hpsi_eq : (step1PsiContinuous hsplit S ψ).1 x = ϕ.1 x :=
      congrFun (congrArg Subtype.val ((step1PsiContinuous hsplit S).apply_symm_apply ϕ)) x
    change T (x + (ψ.1 x).1) = S x + (ψ.1 (S x)).1
    rw [map_add]
    exact semiconj_of_sub_eq hpsi_eq
  · rw [hφ₀_sub]
    exact isBoundedMap_subtype_iff.mp ψ.2.2
  · change (x + (ψ.1 x).1) - x ∈ genHypRangeSubmodule T M N
    rw [add_sub_cancel_left]
    exact (ψ.1 x).2
  · let ψ' : boundedMapSubmodule 𝕜 X (genHypRangeSubmodule T M N) :=
      ⟨fun x ↦ ⟨φ' x - x, hmem' x⟩, isBoundedMap_subtype_iff.mpr hbdd'⟩
    have himage : step1Psi hsplit S.toEquiv ψ' = ⟨ϕ.1, ϕ.2.2⟩ := by
      refine Subtype.ext <| funext fun x ↦ ?_
      change (φ' (S x) - S x) - T (φ' x - x) = T x - S x
      rw [map_sub, hcomm' x]
      abel
    have hψ'_eq : ψ' = (step1Psi hsplit S.toEquiv).symm ⟨ϕ.1, ϕ.2.2⟩ := by
      rw [← himage, LinearEquiv.symm_apply_apply]
    ext x
    have hx_sub : φ' x - x = (ψ.1 x).1 :=
      congrArg Subtype.val (congrFun (congrArg Subtype.val hψ'_eq) x)
    change φ' x = x + (ψ.1 x).1
    rw [← hx_sub, add_sub_cancel]

/-- For an invertible hyperbolic operator $T : X \simeq_L[\mathbb{K}] X$ on a Hausdorff
sequentially complete locally convex space $X$ and any homeomorphism $S : X \simeq_t X$ with
$T - S$ bounded, there exists a unique continuous map $\varphi : C(X, X)$ such that
$T \circ \varphi = \varphi \circ S$ and $\varphi - I$ is bounded. -/
theorem IsHyperbolic.existsUnique_semiconj_bounded {T : X ≃L[𝕜] X}
    (hhyp : IsHyperbolic (T : X →L[𝕜] X)) (S : X ≃ₜ X)
    (hbdd : IsBoundedMap 𝕜 (fun x : X ↦ T x - S x)) :
    ∃! φ : C(X, X), (∀ x : X, T (φ x) = φ (S x)) ∧ IsBoundedMap 𝕜 (fun x : X ↦ φ x - x) := by
  obtain ⟨M, N, hsplit_hyp⟩ := hhyp
  have htop : genHypRangeSubmodule T M N = ⊤ :=
    genHypRangeSubmodule_eq_top_of_isHyperbolicSplitting hsplit_hyp
  obtain ⟨φ, ⟨hcomm, hbdd_φ, _⟩, hunique⟩ :=
    hsplit_hyp.1.existsUnique_semiconj_bounded_in_range S hbdd
  refine ⟨φ, ⟨hcomm, hbdd_φ⟩, fun φ' ⟨hcomm', hbdd'⟩ ↦
    hunique φ' ⟨hcomm', hbdd', fun x ↦ ?_⟩⟩
  rw [htop]
  exact Submodule.mem_top

/-- If an invertible generalized hyperbolic operator $T : X \simeq_L[\mathbb{K}] X$ on a Hausdorff
sequentially complete locally convex space $X$ is **not** hyperbolic, then $T$ admits a nonzero
fixed point $z \in X$ ($z \ne 0$ and $T z = z$). -/
theorem IsGenHyperbolic.exists_nontrivial_fixedPt_of_not_isHyperbolic {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) (hnot : ¬ IsHyperbolic (T : X →L[𝕜] X)) :
    ∃ z : X, z ≠ 0 ∧ T z = z := by
  let _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  obtain ⟨M, N, hsplit⟩ := hgh
  have hnot_N : ¬ ∀ w ∈ N, T w ∈ N := fun hN_inv ↦ hnot ⟨M, N, hsplit, hN_inv⟩
  push Not at hnot_N
  obtain ⟨w, hwN, hTw_not⟩ := hnot_N
  let hsum := hsplit.topDirectSum
  obtain ⟨_, hM, hNsymm, hdec⟩ := (isGenHyperbolicSplitting_cle_iff T M N).mp hsplit
  let y : X := w - T.symm (hsum.pN (T w))
  have hyN : y ∈ N := sub_mem hwN (hNsymm _ (hsum.pN_mem (T w)))
  have hTy_eq : T y = hsum.pM (T w) := by
    dsimp [y]
    rw [map_sub, T.apply_symm_apply]
    exact (eq_sub_of_add_eq (hsum.pM_add_pN (T w))).symm
  have hTyM : T y ∈ M := by
    rw [hTy_eq]
    exact hsum.pM_mem (T w)
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hpM0 : hsum.pM (T w) = 0 := by rw [← hTy_eq, hy0, map_zero]
    have hTw_eq := hsum.pM_add_pN (T w)
    rw [hpM0, zero_add] at hTw_eq
    rw [← hTw_eq] at hTw_not
    exact hTw_not (hsum.pN_mem (T w))
  have hzM_sum : Summable fun n : ℕ ↦ (T ^ n) (T y) :=
    (summable_and_seminorm_tsum_le fun q hq ↦ by
      obtain ⟨r, _, c, _, t, ht, hb⟩ := hdec q hq
      exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q _)
        (fun n ↦ ((hb n).1 ⟨T y, hTyM⟩).trans_eq (by ring))
        ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left (c * r (T y)))).1
  have hzN_sum : Summable fun n : ℕ ↦ (T.symm ^ n) y :=
    (summable_and_seminorm_tsum_le fun q hq ↦ by
      obtain ⟨r, _, c, _, t, ht, hb⟩ := hdec q hq
      exact Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg q _)
        (fun n ↦ ((hb n).2 ⟨y, hyN⟩).trans_eq (by ring))
        ((summable_geometric_of_lt_one ht.1.le ht.2).mul_left (c * r y))).1
  let zM : X := ∑' n : ℕ, (T ^ n) (T y)
  let zN : X := ∑' n : ℕ, (T.symm ^ n) y
  have hzM_mem : zM ∈ M :=
    tsum_mem_of_isClosed_submodule (isClosed_left_of_isTopDirectSum2 hsum) hzM_sum
      fun n ↦ pow_mem_of_forall_mem hM n hTyM
  have hzN_mem : zN ∈ N :=
    tsum_mem_of_isClosed_submodule (isClosed_right_of_isTopDirectSum2 hsum) hzN_sum
      fun n ↦ pow_mem_of_forall_mem hNsymm n hyN
  have hzM_eq : zM = T y + T zM := by
    calc zM = (T ^ 0) (T y) + ∑' n : ℕ, (T ^ (n + 1)) (T y) := hzM_sum.tsum_eq_zero_add
      _ = T y + ∑' n : ℕ, T ((T ^ n) (T y)) := by
          rw [pow_zero, cle_one_apply]; congr 1
          exact tsum_congr fun n ↦ by rw [pow_succ', cle_mul_apply]
      _ = T y + T zM := by rw [← cle_map_tsum T hzM_sum]
  have hzN_eq : T zN = T y + zN := by
    have hzN_split : zN = y + T.symm zN := by
      calc zN = (T.symm ^ 0) y + ∑' n : ℕ, (T.symm ^ (n + 1)) y := hzN_sum.tsum_eq_zero_add
        _ = y + ∑' n : ℕ, T.symm ((T.symm ^ n) y) := by
            rw [pow_zero, cle_one_apply]; congr 1
            exact tsum_congr fun n ↦ by rw [pow_succ', cle_mul_apply]
        _ = y + T.symm zN := by rw [← cle_map_tsum T.symm hzN_sum]
    calc T zN = T (y + T.symm zN) := congrArg T hzN_split
      _ = T y + zN := by rw [map_add, T.apply_symm_apply]
  refine ⟨zM + zN, fun h0 ↦ ?_, ?_⟩
  · have hzN0 : zN = 0 :=
      (hsum.unique_decomposition hzM_mem (zero_mem M) hzN_mem (zero_mem N)
        (h0.trans (add_zero 0).symm)).2
    have hTy0 : T y = 0 := by have h1 := hzN_eq; rw [hzN0, map_zero, add_zero] at h1; exact h1.symm
    exact hy_ne (T.injective (hTy0.trans (map_zero T).symm))
  · calc T (zM + zN) = T zM + T zN := map_add T zM zN
      _ = T zM + (T y + zN) := by rw [hzN_eq]
      _ = (T y + T zM) + zN := by abel
      _ = zM + zN := by rw [← hzM_eq]

/-- **Non-uniqueness of bounded semiconjugacies in the non-hyperbolic case**: if
$T : X \simeq_L[\mathbb{K}] X$ on a Hausdorff sequentially complete locally convex space $X$ is
generalized hyperbolic but not hyperbolic, then there exists a nonzero fixed point $z \in X$ of $T$
such that for every homeomorphism $S : X \simeq_t X$ and every continuous map $\varphi : C(X, X)$
satisfying $T \circ \varphi = \varphi \circ S$ and $\varphi - I$ bounded, the translated continuous
map $\psi(x) = \varphi(x) + z$ satisfies $\psi \ne \varphi$, $T \circ \psi = \psi \circ S$, and
$\psi - I$ bounded. -/
theorem IsGenHyperbolic.exists_nontrivial_fixedPt_and_nonunique_semiconj_of_not_isHyperbolic
    {T : X ≃L[𝕜] X}
    (hgh : IsGenHyperbolic (T : X →L[𝕜] X)) (hnot : ¬ IsHyperbolic (T : X →L[𝕜] X)) :
    ∃ z : X, z ≠ 0 ∧ T z = z ∧
      ∀ (S : X ≃ₜ X) (φ : C(X, X)),
        (∀ x : X, T (φ x) = φ (S x)) → IsBoundedMap 𝕜 (fun x : X ↦ φ x - x) →
        let ψ : C(X, X) := ⟨fun x ↦ φ x + z, by
          have := PolynormableSpace.isTopologicalAddGroup 𝕜 X
          exact φ.continuous.add continuous_const⟩
        ψ ≠ φ ∧ (∀ x : X, T (ψ x) = ψ (S x)) ∧ IsBoundedMap 𝕜 (fun x : X ↦ ψ x - x) := by
  let _ : IsTopologicalAddGroup X := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  obtain ⟨z, hz_ne, hTz⟩ := hgh.exists_nontrivial_fixedPt_of_not_isHyperbolic hnot
  refine ⟨z, hz_ne, hTz, fun S φ hcomm hbdd ↦ ?_⟩
  dsimp only
  let ψ : C(X, X) := ⟨fun x ↦ φ x + z, φ.continuous.add continuous_const⟩
  refine ⟨fun h_eq ↦ hz_ne (add_eq_left.mp (DFunLike.congr_fun h_eq 0)), fun x ↦ ?_, ?_⟩
  · change T (φ x + z) = φ (S x) + z; rw [map_add, hcomm x, hTz]
  · have hconst_bdd : IsBoundedMap 𝕜 (fun _ : X ↦ z) := by
      rw [isBoundedMap_iff]
      exact (Bornology.isVonNBounded_singleton z).subset fun _ ⟨_, h⟩ ↦ h ▸ Set.mem_singleton z
    have hfun : (fun x : X ↦ ψ x - x) = (fun x : X ↦ φ x - x) + fun _ : X ↦ z := by
      ext x; change (φ x + z) - x = (φ x - x) + z; abel
    rw [hfun]; exact (boundedMapSubmodule 𝕜 X X).add_mem hbdd hconst_bdd

end SemiconjugacyUniqueness

end Papers.arxiv_2403_02843
