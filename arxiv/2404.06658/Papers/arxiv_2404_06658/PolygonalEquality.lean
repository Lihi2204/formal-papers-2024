module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Polygonal
   equalities and $p$-negative type", arXiv:2404.06658, https://arxiv.org/abs/2404.06658, DOI:
   https://doi.org/10.1090/bproc/263. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.NegativeType.Ultrametric
public import Papers.arxiv_2404_06658.SignedSimplex

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg

/-!
# Polygonal Equalities, Strict $p$-Negative Type, and the Set $P_X$

This module formalizes the main theorems and applications of Doust and Weston,
*Polygonal equalities and $p$-negative type*:

1. **Kelleher–Miller–Osborn–Weston equivalence under $p$-negative type**: on any pseudometric
   space $(X, d)$ of $p$-negative type ($p \in \mathbb{R}$), strict $p$-negative type is equivalent
   to admitting no nontrivial $p$-polygonal equality
   (`Metric.IsPNegativeType.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`).
2. **Main theorem on finite and arbitrary pseudometric spaces**: on any finite pseudometric space
   $(X, d)$ and any $p \in \mathbb{R}$, strict $p$-negative type, nonexistence of nontrivial
   $p$-polygonal equalities, and nonvanishing of $\langle D_p \xi, \xi \rangle$ on
   $F_0(X) \setminus \{0\}$ are equivalent (`Metric.isStrictPNegativeType_tfae_of_fintype`,
   `Metric.isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero`), proved via the intermediate
   value theorem along the segment joining a pair-difference vector $e_{x_1} - e_{x_2}$ to a
   positive-energy zero-sum vector. Passing over finite subsets removes both finiteness and the
   $p$-negative type hypothesis on arbitrary pseudometric spaces
   (`Metric.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`,
   `Metric.polygonalEqualitySet_eq`).
3. **Interval structure of $P_X$**: on any metric space with $\wp(X) < \infty$, $P_X$ is either
   $[\wp(X), \infty)$ or $(\wp(X), \infty)$ depending on strict $\wp(X)$-negative type
   (`Metric.polygonalEqualitySet_eq_Ici_or_Ioi`); when $\wp(X) = 0$, $P_X = (0, \infty)$
   (`Metric.polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`); on any finite
   metric space with $\wp(X) < \infty$, openness of strict negative type forces
   $P_X = [\wp(X), \infty)$ (`Metric.polygonalEqualitySet_eq_Ici_of_finite`), so every finite
   metric space satisfies $P_X = [\wp, \infty)$ for some $\wp > 0$ or $P_X = \emptyset$
   (`Metric.polygonalEqualitySet_eq_Ici_or_empty_of_finite`).
4. **Ultrametric characterization and concrete spaces**: $P_X = \emptyset$ holds if and only if
   $(X, d)$ is an ultrametric space (`Metric.polygonalEqualitySet_eq_empty_iff_isUltrametricDist`),
   with explicit evaluations on the two-point discrete space
   (`Metric.polygonalEqualitySet_fin_two`), $C([0, 1], \mathbb{R})$
   (`Metric.polygonalEqualitySet_continuousMap_Icc`), the collinear
   three-point space $\{0, 1, 2\} \subset \mathbb{R}$
   (`Metric.polygonalEqualitySet_collinear_three`), nontrivial real inner-product spaces including
   $\mathbb{R}$ (`Metric.polygonalEqualitySet_of_innerProductSpace`,
   `Metric.polygonalEqualitySet_real`), and the complete bipartite spaces $K_{n,n}$
   (`Metric.polygonalEqualitySet_completeBipartite`).

## Main declarations

* `Metric.IsPNegativeType.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`.
* `Metric.isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero`,
  `Metric.isStrictPNegativeType_tfae_of_fintype`,
  `Metric.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`,
  `Metric.admitsNontrivialPolygonalEquality_iff_not_isStrictPNegativeType`,
  `Metric.polygonalEqualitySet_eq`.
* `Metric.polygonalEqualitySet_eq_Ici_of_not_isStrictPNegativeType_supremal`,
  `Metric.polygonalEqualitySet_eq_Ioi_of_isStrictPNegativeType_supremal`,
  `Metric.polygonalEqualitySet_eq_Ici_or_Ioi`,
  `Metric.polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`,
  `Metric.polygonalEqualitySet_eq_Ici_of_finite`,
  `Metric.polygonalEqualitySet_eq_empty_iff_supremalPNegativeType_eq_top`,
  `Metric.polygonalEqualitySet_eq_Ici_or_empty_of_finite`,
  `Metric.polygonalEqualitySet_trichotomy`.
* `Metric.polygonalEqualitySet_eq_empty_iff_isUltrametricDist`,
  `Metric.polygonalEqualitySet_fin_two`, `Metric.polygonalEqualitySet_of_card_le_two`,
  `Metric.polygonalEqualitySet_continuousMap_Icc`,
  `Metric.admitsNontrivialPolygonalEquality_continuousMap_Icc`,
  `Metric.polygonalEqualitySet_collinear_three`,
  `Metric.polygonalEqualitySet_of_innerProductSpace`, `Metric.polygonalEqualitySet_real`,
  `Metric.polygonalEqualitySet_completeBipartite`,
  `Metric.Ici_logb_subset_polygonalEqualitySet_completeBipartite`.

## Source correspondence

Corresponds to `main.tex` Abstract, Section 1, and Section 3:
* `\label{str-iff-poly}`:
  `Metric.IsPNegativeType.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`.
* `\label{main2}`: `Metric.isStrictPNegativeType_tfae_of_fintype`,
  `Metric.isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero`.
* `\label{main}`: `Metric.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality`,
  `Metric.admitsNontrivialPolygonalEquality_iff_not_isStrictPNegativeType`,
  `Metric.polygonalEqualitySet_eq`.
* `\label{poly-int}` and Abstract/Introduction finite-space interval claim (lines 141–144,
  217–219, 372–382): `Metric.polygonalEqualitySet_eq_Ici_of_finite`,
  `Metric.polygonalEqualitySet_eq_Ici_or_empty_of_finite`.
* Remark 3.3 (lines 384–404) and Abstract $C[0, 1]$ application (lines 146–148):
  `Metric.polygonalEqualitySet_eq_Ici_or_Ioi`,
  `Metric.polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero`,
  `Metric.polygonalEqualitySet_continuousMap_Icc`,
  `Metric.admitsNontrivialPolygonalEquality_continuousMap_Icc`.
* Remark 3.4 (lines 406–413): `Metric.polygonalEqualitySet_fin_two`,
  `Metric.polygonalEqualitySet_of_card_le_two`,
  `Metric.polygonalEqualitySet_eq_empty_iff_isUltrametricDist`.

-/

public section

open Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2404_06658

namespace Metric

open _root_.Metric

/-! ### Kelleher–Miller–Osborn–Weston Equivalence under $p$-Negative Type -/

section UnderNegativeType

/-- Under the assumption that a pseudometric space $(X, d)$ has $p$-negative type ($p \in
\mathbb{R}$), $(X, d)$ has strict $p$-negative type if and only if it admits no nontrivial
$p$-polygonal equality. -/
theorem IsPNegativeType.isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality
    {X : Type*} [PseudoMetricSpace X] {p : ℝ} (h : IsPNegativeType p X) :
    IsStrictPNegativeType p X ↔ ¬ AdmitsNontrivialPolygonalEquality p X := by
  rw [isStrictPNegativeType_iff, admitsNontrivialPolygonalEquality_iff_exists_finset_zeroSumVec]
  push Not
  exact ⟨fun hstrict s ξ hξ hne ↦ (hstrict s ξ hξ hne).ne,
    fun hne0 s ξ hξ hne ↦ lt_of_le_of_ne (isPNegativeType_iff.mp h s ξ hξ) (hne0 s ξ hξ hne)⟩

end UnderNegativeType

/-! ### Main Equivalence on Finite and General Pseudometric Spaces -/

section MainEquivalence

/-- On any finite pseudometric space $(X, d)$ and any $p \in \mathbb{R}$, $(X, d)$ has strict
$p$-negative type if and only if $\langle D_p \xi, \xi \rangle \neq 0$ for every nonzero
$\xi \in F_0(X)$. -/
theorem isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero
    {X : Type*} [PseudoMetricSpace X] [Fintype X] {p : ℝ} :
    IsStrictPNegativeType p X ↔
      ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 → ⟪pDistLin p X ξ, ξ⟫_ℝ ≠ 0 := by
  rw [isStrictPNegativeType_fintype_iff]
  refine ⟨fun hstrict ξ hξ hne ↦ (hstrict ξ hξ hne).ne, fun hne0 ξ₁ hξ₁ hξ₁_ne ↦ ?_⟩
  by_contra hnotlt
  have hpos₁ : 0 < ⟪pDistLin p X ξ₁, ξ₁⟫_ℝ :=
    lt_of_le_of_ne (not_lt.mp hnotlt) (hne0 ξ₁ hξ₁ hξ₁_ne).symm
  have hnt : Nontrivial X := by
    by_contra hnotnt
    have _ : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnotnt
    rw [EuclideanSpace.zeroSumSubmodule_eq_bot_of_subsingleton, Submodule.mem_bot] at hξ₁
    exact hξ₁_ne hξ₁
  obtain ⟨x₁, x₂, hxne⟩ := exists_pair_ne X
  let ξ₀ : EuclideanSpace ℝ X := pairZeroSumVec x₁ x₂
  have hξ₀ : ξ₀ ∈ EuclideanSpace.zeroSumSubmodule X := pairZeroSumVec_mem_zeroSumSubmodule x₁ x₂
  have hξ₀_ne : ξ₀ ≠ 0 := pairZeroSumVec_ne_zero hxne
  have hle₀ : ⟪pDistLin p X ξ₀, ξ₀⟫_ℝ ≤ 0 := by
    rw [inner_pDistLin_pairZeroSumVec]
    linarith [distPow_nonneg p x₁ x₂]
  have hneg₀ : ⟪pDistLin p X ξ₀, ξ₀⟫_ℝ < 0 := lt_of_le_of_ne hle₀ (hne0 ξ₀ hξ₀ hξ₀_ne)
  let γ : ℝ → EuclideanSpace ℝ X := fun t ↦ (1 - t) • ξ₀ + t • ξ₁
  let f : ℝ → ℝ := fun t ↦ ⟪pDistLin p X (γ t), γ t⟫_ℝ
  have hf_cont : Continuous f := by
    have hγ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (continuous_pDistQuad X).comp (continuous_const.prodMk hγ)
  have hf0 : f 0 = ⟪pDistLin p X ξ₀, ξ₀⟫_ℝ := by simp [f, γ]
  have hf1 : f 1 = ⟪pDistLin p X ξ₁, ξ₁⟫_ℝ := by simp [f, γ]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hzero_mem
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h0 ↦ by rw [← h0] at hfs; linarith
  have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 fun h1 ↦ by rw [h1] at hfs; linarith
  have hγs_mem : γ s ∈ EuclideanSpace.zeroSumSubmodule X :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hξ₀) (Submodule.smul_mem _ _ hξ₁)
  have hγs_ne : γ s ≠ 0 := by
    intro h0
    have heq : s • ξ₁ = (s - 1) • ξ₀ := by
      have h1 : (1 - s) • ξ₀ + s • ξ₁ = 0 := h0
      have h2 : s • ξ₁ = -((1 - s) • ξ₀) := eq_neg_of_add_eq_zero_right h1
      rw [h2, ← neg_smul, neg_sub]
    have hquad_eq : ⟪pDistLin p X (s • ξ₁), s • ξ₁⟫_ℝ =
        ⟪pDistLin p X ((s - 1) • ξ₀), (s - 1) • ξ₀⟫_ℝ := by rw [heq]
    have hlhs : ⟪pDistLin p X (s • ξ₁), s • ξ₁⟫_ℝ = s ^ 2 * ⟪pDistLin p X ξ₁, ξ₁⟫_ℝ := by
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    have hrhs : ⟪pDistLin p X ((s - 1) • ξ₀), (s - 1) • ξ₀⟫_ℝ =
        (s - 1) ^ 2 * ⟪pDistLin p X ξ₀, ξ₀⟫_ℝ := by
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hlhs, hrhs] at hquad_eq
    have hpos_lhs : 0 < s ^ 2 * ⟪pDistLin p X ξ₁, ξ₁⟫_ℝ := mul_pos (sq_pos_of_pos hs_pos) hpos₁
    have hneg_rhs : (s - 1) ^ 2 * ⟪pDistLin p X ξ₀, ξ₀⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hs_lt.ne)) hneg₀
    linarith
  exact hne0 (γ s) hγs_mem hγs_ne hfs

/-- On any finite pseudometric space $(X, d)$ and any $p \in \mathbb{R}$, the following are
equivalent: (i) $(X, d)$ has strict $p$-negative type, (ii) $(X, d)$ admits no nontrivial
$p$-polygonal equality, and (iii) $\langle D_p \xi, \xi \rangle \neq 0$ for every nonzero
$\xi \in F_0(X)$. -/
theorem isStrictPNegativeType_tfae_of_fintype (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (p : ℝ) :
    List.TFAE
      [ IsStrictPNegativeType p X,
        ¬ AdmitsNontrivialPolygonalEquality p X,
        ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 → ⟪pDistLin p X ξ, ξ⟫_ℝ ≠ 0 ] := by
  tfae_have 1 ↔ 3 := isStrictPNegativeType_iff_forall_inner_pDistLin_ne_zero
  tfae_have 2 ↔ 3 := by
    rw [admitsNontrivialPolygonalEquality_iff_exists_zeroSumVec]
    push Not
    rfl
  tfae_finish

/-- Main characterization on arbitrary pseudometric spaces: for any pseudometric space $(X, d)$
and any $p \in \mathbb{R}$, $(X, d)$ has strict $p$-negative type if and only if $(X, d)$ admits
no nontrivial $p$-polygonal equality. -/
theorem isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality
    {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    IsStrictPNegativeType p X ↔ ¬ AdmitsNontrivialPolygonalEquality p X := by
  rw [isStrictPNegativeType_iff, admitsNontrivialPolygonalEquality_iff_exists_finset]
  push Not
  refine forall_congr' fun s ↦ ?_
  rw [← isStrictPNegativeType_fintype_iff]
  exact (isStrictPNegativeType_tfae_of_fintype s p).out 1 2

/-- Dual form of the main characterization: a pseudometric space $(X, d)$ admits a nontrivial
$p$-polygonal equality ($p \in \mathbb{R}$) if and only if $(X, d)$ does not have strict
$p$-negative type. -/
theorem admitsNontrivialPolygonalEquality_iff_not_isStrictPNegativeType
    {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    AdmitsNontrivialPolygonalEquality p X ↔ ¬ IsStrictPNegativeType p X := by
  rw [isStrictPNegativeType_iff_not_admitsNontrivialPolygonalEquality, not_not]

/-- Complement characterization of `Metric.polygonalEqualitySet`: on any pseudometric space
$(X, d)$, $P_X = \{p \ge 0 \mid X \text{ is not of strict } p\text{-negative type}\}$. -/
theorem polygonalEqualitySet_eq (X : Type*) [PseudoMetricSpace X] :
    polygonalEqualitySet X = {p : ℝ | 0 ≤ p ∧ ¬ IsStrictPNegativeType p X} := by
  ext p
  simp only [mem_polygonalEqualitySet_iff, Set.mem_ofPred_eq,
    admitsNontrivialPolygonalEquality_iff_not_isStrictPNegativeType]

end MainEquivalence

/-! ### Interval Structure of $P_X$ -/

section IntervalStructure

private lemma not_isStrictPNegativeType_supremalPNegativeType_of_finite
    {X : Type*} [PseudoMetricSpace X] [Finite X] (h : supremalPNegativeType X ≠ ⊤) :
    ¬ IsStrictPNegativeType (supremalPNegativeType X).toReal X := by
  intro hstrict
  have hmem : {p : ℝ | IsStrictPNegativeType p X} ∈ 𝓝 (supremalPNegativeType X).toReal :=
    (isOpen_setOf_isStrictPNegativeType X).mem_nhds hstrict
  obtain ⟨ε, hε_pos, hball⟩ := _root_.Metric.mem_nhds_iff.mp hmem
  set p : ℝ := (supremalPNegativeType X).toReal + ε / 2
  have hp_strict : IsStrictPNegativeType p X := hball <| by
    rw [_root_.Metric.mem_ball, Real.dist_eq]
    have hsub : p - (supremalPNegativeType X).toReal = ε / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hε_pos)]
    linarith
  have hp_le : (supremalPNegativeType X).toReal + ε / 2 ≤ (supremalPNegativeType X).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).mp
      (le_supremalPNegativeType_of_isPNegativeType hp_strict.isPNegativeType)
  linarith

private lemma mem_polygonalEqualitySet_of_toReal_supremal_lt
    {X : Type*} [PseudoMetricSpace X] (h : supremalPNegativeType X ≠ ⊤) {p : ℝ}
    (hlt : (supremalPNegativeType X).toReal < p) : p ∈ polygonalEqualitySet X := by
  rw [polygonalEqualitySet_eq]
  have hp_pos : 0 < p := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  refine ⟨hp_pos.le, fun hstrict ↦ ?_⟩
  have hlt_enn : supremalPNegativeType X < ENNReal.ofReal p := by
    rw [← ofReal_toReal_supremalPNegativeType h]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hlt
  exact not_isPNegativeType_of_supremalPNegativeType_lt hlt_enn hstrict.isPNegativeType

private lemma notMem_polygonalEqualitySet_of_lt_toReal_supremal
    {X : Type*} [MetricSpace X] (h : supremalPNegativeType X ≠ ⊤) {p : ℝ}
    (hlt : p < (supremalPNegativeType X).toReal) : p ∉ polygonalEqualitySet X := by
  rw [polygonalEqualitySet_eq]
  rintro ⟨hp_nonneg, hnotstrict⟩
  have hw_pos : 0 < (supremalPNegativeType X).toReal := lt_of_le_of_lt hp_nonneg hlt
  have hlt_enn : ENNReal.ofReal p < supremalPNegativeType X := by
    rw [← ofReal_toReal_supremalPNegativeType h]
    exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mpr hlt
  exact hnotstrict (isStrictPNegativeType_of_lt_supremalPNegativeType hp_nonneg hlt_enn)

/-- When a metric space $(X, d)$ satisfies $\wp(X) < \infty$ and does not have strict
$\wp(X)$-negative type, its polygonal equality set is the closed ray $[\wp(X), \infty)$. -/
theorem polygonalEqualitySet_eq_Ici_of_not_isStrictPNegativeType_supremal
    {X : Type*} [MetricSpace X] (h : supremalPNegativeType X ≠ ⊤)
    (hs : ¬ IsStrictPNegativeType (supremalPNegativeType X).toReal X) :
    polygonalEqualitySet X = Set.Ici (supremalPNegativeType X).toReal := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hnotle
    exact notMem_polygonalEqualitySet_of_lt_toReal_supremal h (not_le.mp hnotle) hp
  · rcases (Set.mem_Ici.mp hp).eq_or_lt with rfl | hlt
    · rw [polygonalEqualitySet_eq]
      exact ⟨ENNReal.toReal_nonneg, hs⟩
    · exact mem_polygonalEqualitySet_of_toReal_supremal_lt h hlt

/-- When a metric space $(X, d)$ satisfies $\wp(X) < \infty$ and has strict $\wp(X)$-negative type,
its polygonal equality set is the open ray $(\wp(X), \infty)$. -/
theorem polygonalEqualitySet_eq_Ioi_of_isStrictPNegativeType_supremal
    {X : Type*} [MetricSpace X] (h : supremalPNegativeType X ≠ ⊤)
    (hs : IsStrictPNegativeType (supremalPNegativeType X).toReal X) :
    polygonalEqualitySet X = Set.Ioi (supremalPNegativeType X).toReal := by
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ mem_polygonalEqualitySet_of_toReal_supremal_lt h hp⟩
  rcases lt_trichotomy p (supremalPNegativeType X).toReal with hlt | heq | hgt
  · exact (notMem_polygonalEqualitySet_of_lt_toReal_supremal h hlt hp).elim
  · rw [heq, polygonalEqualitySet_eq] at hp
    exact (hp.2 hs).elim
  · exact hgt

/-- Interval dichotomy for metric spaces with finite supremal $p$-negative type: if
$\wp(X) < \infty$, then $P_X = [\wp(X), \infty)$ or $P_X = (\wp(X), \infty)$. -/
theorem polygonalEqualitySet_eq_Ici_or_Ioi {X : Type*} [MetricSpace X]
    (h : supremalPNegativeType X ≠ ⊤) :
    polygonalEqualitySet X = Set.Ici (supremalPNegativeType X).toReal ∨
      polygonalEqualitySet X = Set.Ioi (supremalPNegativeType X).toReal := by
  by_cases hs : IsStrictPNegativeType (supremalPNegativeType X).toReal X
  · exact Or.inr (polygonalEqualitySet_eq_Ioi_of_isStrictPNegativeType_supremal h hs)
  · exact Or.inl (polygonalEqualitySet_eq_Ici_of_not_isStrictPNegativeType_supremal h hs)

/-- If a metric space $(X, d)$ satisfies $\wp(X) = 0$, then $P_X = (0, \infty)$. -/
theorem polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero
    {X : Type*} [MetricSpace X] (h : supremalPNegativeType X = 0) :
    polygonalEqualitySet X = Set.Ioi 0 := by
  have hne : supremalPNegativeType X ≠ ⊤ := by rw [h]; exact ENNReal.zero_ne_top
  have hstrict : IsStrictPNegativeType (supremalPNegativeType X).toReal X := by
    rw [h, ENNReal.toReal_zero]
    exact isStrictPNegativeType_zero X
  simpa [h] using polygonalEqualitySet_eq_Ioi_of_isStrictPNegativeType_supremal hne hstrict

/-- For every finite metric space $(X, d)$ with finite supremal $p$-negative type $\wp(X)$, the
polygonal equality set is the closed ray $P_X = [\wp(X), \infty)$. -/
theorem polygonalEqualitySet_eq_Ici_of_finite {X : Type*} [MetricSpace X] [Finite X]
    (h : supremalPNegativeType X ≠ ⊤) :
    polygonalEqualitySet X = Set.Ici (supremalPNegativeType X).toReal :=
  polygonalEqualitySet_eq_Ici_of_not_isStrictPNegativeType_supremal h
    (not_isStrictPNegativeType_supremalPNegativeType_of_finite h)

/-- On any metric space $(X, d)$, $P_X = \emptyset$ if and only if $\wp(X) = \infty$. -/
theorem polygonalEqualitySet_eq_empty_iff_supremalPNegativeType_eq_top
    (X : Type*) [MetricSpace X] :
    polygonalEqualitySet X = ∅ ↔ supremalPNegativeType X = ⊤ := by
  constructor
  · intro hemp
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hnotMem : (r : ℝ) ∉ polygonalEqualitySet X := by rw [hemp]; exact Set.notMem_empty _
    rw [polygonalEqualitySet_eq] at hnotMem
    have hstrict : IsStrictPNegativeType (r : ℝ) X := by
      by_contra hns
      exact hnotMem ⟨r.2, hns⟩
    simpa only [ENNReal.ofReal_coe_nnreal] using
      le_supremalPNegativeType_of_isPNegativeType hstrict.isPNegativeType
  · intro htop
    rw [polygonalEqualitySet_eq]
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hp
    exact isStrictPNegativeType_of_lt_supremalPNegativeType hp
      (by rw [htop]; exact ENNReal.ofReal_lt_top)

/-- Dichotomy for finite metric spaces: for any finite metric space $(X, d)$, either there exists
$\wp > 0$ such that $P_X = [\wp, \infty)$, or $P_X = \emptyset$. -/
theorem polygonalEqualitySet_eq_Ici_or_empty_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    (∃ wp : ℝ, 0 < wp ∧ polygonalEqualitySet X = Set.Ici wp) ∨ polygonalEqualitySet X = ∅ := by
  by_cases htop : supremalPNegativeType X = ⊤
  · exact Or.inr ((polygonalEqualitySet_eq_empty_iff_supremalPNegativeType_eq_top X).mpr htop)
  · refine Or.inl ⟨(supremalPNegativeType X).toReal, ?_, polygonalEqualitySet_eq_Ici_of_finite htop⟩
    exact ENNReal.toReal_pos (supremalPNegativeType_pos_of_fintype X).ne' htop

/-- General trichotomy for arbitrary metric spaces: for any metric space $(X, d)$, $P_X$ is either
$[\wp, \infty)$ for some $\wp > 0$, $(\wp, \infty)$ for some $\wp \ge 0$, or $\emptyset$. -/
theorem polygonalEqualitySet_trichotomy (X : Type*) [MetricSpace X] :
    (∃ wp : ℝ, 0 < wp ∧ polygonalEqualitySet X = Set.Ici wp) ∨
      (∃ wp : ℝ, 0 ≤ wp ∧ polygonalEqualitySet X = Set.Ioi wp) ∨
      polygonalEqualitySet X = ∅ := by
  by_cases htop : supremalPNegativeType X = ⊤
  · exact Or.inr (Or.inr
      ((polygonalEqualitySet_eq_empty_iff_supremalPNegativeType_eq_top X).mpr htop))
  · rcases polygonalEqualitySet_eq_Ici_or_Ioi htop with hici | hioi
    · have hpos : 0 < (supremalPNegativeType X).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦
          zero_notMem_polygonalEqualitySet X (by rw [hici, ← h0]; exact le_rfl)
      exact Or.inl ⟨(supremalPNegativeType X).toReal, hpos, hici⟩
    · exact Or.inr (Or.inl ⟨(supremalPNegativeType X).toReal, ENNReal.toReal_nonneg, hioi⟩)

end IntervalStructure

/-! ### Ultrametric Characterization and Concrete Metric Spaces -/

section UltrametricAndExamples

/-- Ultrametric characterization of $P_X = \emptyset$: a metric space $(X, d)$ admits no
nontrivial $p$-polygonal equalities for any $p \ge 0$ if and only if $(X, d)$ is an ultrametric
space. -/
theorem polygonalEqualitySet_eq_empty_iff_isUltrametricDist (X : Type*) [MetricSpace X] :
    polygonalEqualitySet X = ∅ ↔ IsUltrametricDist X :=
  (polygonalEqualitySet_eq_empty_iff_supremalPNegativeType_eq_top X).trans
    (supremalPNegativeType_eq_top_iff_isUltrametricDist X)

/-- Every finite metric space with at most two points has empty polygonal equality set. -/
theorem polygonalEqualitySet_of_card_le_two {X : Type*} [MetricSpace X] [Fintype X]
    (hX : Fintype.card X ≤ 2) : polygonalEqualitySet X = ∅ := by
  rw [polygonalEqualitySet_eq]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun _ ↦ isStrictPNegativeType_of_card_le_two hX p

/-- The two-point discrete metric space has empty polygonal equality set. -/
theorem polygonalEqualitySet_fin_two :
    let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
    polygonalEqualitySet (Fin 2) = ∅ := by
  dsimp only
  let _ : MetricSpace (Fin 2) := discreteMetricSpace (Fin 2)
  exact polygonalEqualitySet_of_card_le_two (by simp)

/-- The Banach space $C([0, 1], \mathbb{R})$ has polygonal equality set $(0, \infty)$. -/
theorem polygonalEqualitySet_continuousMap_Icc :
    polygonalEqualitySet C(Set.Icc (0 : ℝ) 1, ℝ) = Set.Ioi 0 :=
  polygonalEqualitySet_eq_Ioi_zero_of_supremalPNegativeType_eq_zero
    supremalPNegativeType_continuousMap_Icc

/-- For every $p > 0$, $C([0, 1], \mathbb{R})$ admits a nontrivial $p$-polygonal equality. -/
theorem admitsNontrivialPolygonalEquality_continuousMap_Icc {p : ℝ} (hp : 0 < p) :
    AdmitsNontrivialPolygonalEquality p C(Set.Icc (0 : ℝ) 1, ℝ) := by
  have hmem : p ∈ polygonalEqualitySet C(Set.Icc (0 : ℝ) 1, ℝ) := by
    rw [polygonalEqualitySet_continuousMap_Icc]
    exact hp
  exact (mem_polygonalEqualitySet_iff.mp hmem).2

/-- The collinear three-point finite metric space $\{0, 1, 2\} \subset \mathbb{R}$ has polygonal
equality set $[2, \infty)$. -/
theorem polygonalEqualitySet_collinear_three :
    polygonalEqualitySet ({0, 1, 2} : Set ℝ) = Set.Ici 2 := by
  have _ : Finite ({0, 1, 2} : Set ℝ) := Set.Finite.to_subtype (by simp)
  have hge : (2 : ℝ≥0∞) ≤ supremalPNegativeType ({0, 1, 2} : Set ℝ) :=
    (two_le_supremalPNegativeType_of_innerProductSpace ℝ).trans
      (isometry_subtype_coe (s := ({0, 1, 2} : Set ℝ))).supremalPNegativeType_le
  have hwp : supremalPNegativeType ({0, 1, 2} : Set ℝ) = 2 :=
    le_antisymm supremalPNegativeType_le_two_of_collinear hge
  have hne : supremalPNegativeType ({0, 1, 2} : Set ℝ) ≠ ⊤ := by
    rw [hwp]
    exact ENNReal.ofNat_ne_top
  simpa [hwp] using polygonalEqualitySet_eq_Ici_of_finite hne

/-- Every nontrivial real inner-product space has polygonal equality set $[2, \infty)$. -/
theorem polygonalEqualitySet_of_innerProductSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    polygonalEqualitySet H = Set.Ici 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : H := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  let f : ({0, 1, 2} : Set ℝ) → H := fun t ↦ t.1 • e
  have hf : Isometry f := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Subtype.dist_eq,
      Real.dist_eq]
  have hwp : supremalPNegativeType H = 2 :=
    le_antisymm (hf.supremalPNegativeType_le.trans supremalPNegativeType_le_two_of_collinear)
      (two_le_supremalPNegativeType_of_innerProductSpace H)
  have hne : supremalPNegativeType H ≠ ⊤ := by
    rw [hwp]
    exact ENNReal.ofNat_ne_top
  have h2_mem : (2 : ℝ) ∈ polygonalEqualitySet H :=
    Isometry.polygonalEqualitySet_subset hf
      (by rw [polygonalEqualitySet_collinear_three]; exact le_rfl)
  have hnot_strict : ¬ IsStrictPNegativeType (supremalPNegativeType H).toReal H := by
    rw [hwp, ENNReal.toReal_ofNat]
    rw [polygonalEqualitySet_eq] at h2_mem
    exact h2_mem.2
  simpa [hwp] using
    polygonalEqualitySet_eq_Ici_of_not_isStrictPNegativeType_supremal hne hnot_strict

/-- The real line $\mathbb{R}$ has polygonal equality set $[2, \infty)$. -/
theorem polygonalEqualitySet_real : polygonalEqualitySet ℝ = Set.Ici 2 :=
  polygonalEqualitySet_of_innerProductSpace ℝ

/-- For every integer $n \ge 2$, the complete bipartite metric space $K_{n,n}$ has polygonal
equality set $[\wp(K_{n,n}), \infty)$. -/
theorem polygonalEqualitySet_completeBipartite {n : ℕ} (hn : 2 ≤ n) :
    polygonalEqualitySet (CompleteBipartite n) =
      Set.Ici (supremalPNegativeType (CompleteBipartite n)).toReal :=
  polygonalEqualitySet_eq_Ici_of_finite
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (supremalPNegativeType_completeBipartite_le hn))

/-- For every integer $n \ge 2$, every exponent $p \ge \log_2\bigl(\frac{n}{n - 1}\bigr)$ belongs
to the polygonal equality set of $K_{n,n}$. -/
theorem Ici_logb_subset_polygonalEqualitySet_completeBipartite {n : ℕ} (hn : 2 ≤ n) :
    Set.Ici (Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1))) ⊆
      polygonalEqualitySet (CompleteBipartite n) := by
  rw [polygonalEqualitySet_completeBipartite hn]
  refine Set.Ici_subset_Ici.mpr ?_
  have hratio_gt : (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    rw [one_lt_div (by linarith)]
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1)) :=
    Real.logb_nonneg (by norm_num) hratio_gt.le
  calc (supremalPNegativeType (CompleteBipartite n)).toReal
      ≤ (ENNReal.ofReal (Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (supremalPNegativeType_completeBipartite_le hn)
    _ = Real.logb 2 ((n : ℝ) / ((n : ℝ) - 1)) := ENNReal.toReal_ofReal hlog_nonneg

end UltrametricAndExamples

end Metric

end Papers.arxiv_2404_06658
