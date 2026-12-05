module

public import Papers.arxiv_2408_14327.Defs
public import Papers.arxiv_2408_14327.Trees
public import PaperLib.Geometry.RandomPolytope.HausdorffAttainment

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Topic Hierarchies and Augmented Tree-Directed Hausdorff Metric

Formalization of Sections 4.1–4.2 of `arXiv:2408.14327`: metric properties of `augTreeHausdorff`
and `treeHausdorff` (Lemma 4.1), non-obtuse corners and Nguyen (2015) Lemma 1(b) extreme-point
matching, and Proposition 1 (`lemma: tree-directed identifies tree structure`) sharp repairs under
`NoExternalTopicInPolytope` and `HasGeTwoChildren` (counterexamples are in
`TopicHierarchyCounterexamples.lean`).

## Source correspondence
- `body.tex`: Section 4.1 (Definitions 4.1–4.2), Section 4.2 (Definition 4.3, Lemma 4.1
  `lemma: dh+ triangle`, Assumptions `(A1)`–`(A2)`, Proposition 1
  `lemma: tree-directed identifies tree structure`).
- `appendix.tex`: Sections B.1–B.2 (Proofs of Lemma 4.1 and Proposition 1).

## Source notes
- `body.tex:280` (Lemma 4.1) prints `d_{ℍ+}(ω₁, ω₃) ≤ d_{ℍ+}(ω₁, ω₂) + d_{ℍ+}(ω₂, ω₂)` (typo
  for `ω₂, ω₃`), refuted by `exists_augTreeHausdorff_printed_typo_false` and proved in corrected
  form as `augTreeHausdorff_triangle`.
- `body.tex:297` (Proposition 1 Part 1): both claims fail as stated under `(A1)` and `(A2)` alone
  (`exists_prop1_same_K_not_iso`, `exists_prop1_approx_hierarchy_false`,
  `exists_prop1_assumpA1_same_K_not_iso_and_not_approx`), and `appendix.tex:136` claims
  `‖ρ(v) - ρ'(φ(v))‖ < ε` (`exists_prop1_proof_eps_displacement_false`; sharp bound is `< C₀ * ε`).
  Repaired sharply via `NoExternalTopicInPolytope`, `HasNonObtuseCorner`, and `HasGeTwoChildren`.
- `body.tex:298` (Proposition 1 Part 2): `d_{ℍ+}(ω, ω') = 0` under `(A1)` alone fails
  `IdenticalTopicHierarchy` along unary chains (`exists_prop1_part2_no_hasGeTwoChildren_false`);
  repaired sharply via `HasGeTwoChildren` (`augTreeHausdorff_eq_zero_iff_identicalTopicHierarchy`).
-/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory Convexity
open scoped RealInnerProductSpace

section LeafCountHelpers
theorem fintype_card_drt_leaf {V : Type*} [Finite V] (T : DRT V) :
    @Fintype.card T.Leaf (Fintype.ofFinite _) = T.digraph.leafCount := by
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  rw [Digraph.leafCount_def, Digraph.leafSet_def, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]; rfl

theorem leafFinset_card_eq {V : Type*} [Finite V] (T : DRT V) :
    T.leafFinset.card = T.digraph.leafCount := by
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  rw [show T.leafFinset = Finset.univ by ext l; simp, Finset.card_univ, fintype_card_drt_leaf]

end LeafCountHelpers

/-! ### 1. Lemma 4.1: Metric Properties of `augTreeHausdorff` and `treeHausdorff` -/

section TreeHausdorffMetrics

private lemma exists_sInf_range_eq {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, sInf (Set.range f) = f a := by
  classical
  let _ : Fintype α := Fintype.ofFinite _
  obtain ⟨a, _, hmin⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨a, le_antisymm (csInf_le (Set.finite_range f).bddBelow ⟨a, rfl⟩)
    (le_csInf ⟨f a, a, rfl⟩ fun _ ⟨b, hb⟩ ↦ hb ▸ hmin b (Finset.mem_univ b))⟩

private lemma hd_poly_ne_top {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)}
    (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V) (l₁ : T₁.Leaf) (l₂ : T₂.Leaf) :
    Metric.hausdorffEDist (componentPolytope T₁ ρ₁ l₁) (componentPolytope T₂ ρ₂ l₂) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (componentPolytope_nonempty _ _ _)
    (componentPolytope_nonempty _ _ _) (isCompact_componentPolytope _ _ _).isBounded
    (isCompact_componentPolytope _ _ _).isBounded

private lemma hd_poly_eq_zero_iff {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)} {T₂ : DRT (Fin K₂)}
    (ρ₁ : TopicMap K₁ V) (ρ₂ : TopicMap K₂ V) (l₁ : T₁.Leaf) (l₂ : T₂.Leaf) :
    Metric.hausdorffDist (componentPolytope T₁ ρ₁ l₁) (componentPolytope T₂ ρ₂ l₂) = 0 ↔
      componentPolytope T₁ ρ₁ l₁ = componentPolytope T₂ ρ₂ l₂ :=
  (isCompact_componentPolytope _ _ _).isClosed.hausdorffDist_zero_iff_eq
    (isCompact_componentPolytope _ _ _).isClosed (hd_poly_ne_top ρ₁ ρ₂ l₁ l₂)

theorem augCost_nonneg {I V : ℕ} (ω ω' : ModelParam I V) (l : ω.tree.Leaf)
    (l' : ω'.tree.Leaf) : 0 ≤ Metric.hausdorffDist (componentPolytope ω.tree ω.topicMap l)
      (componentPolytope ω'.tree ω'.topicMap l') +
      |ω.pathProb.weights l - ω'.pathProb.weights l'| :=
  add_nonneg Metric.hausdorffDist_nonneg (abs_nonneg _)

/-- Attainment of `augTreeHausdorff` by an optimal leaf bijection. -/
theorem exists_equiv_augTreeHausdorff_eq {I V : ℕ} (ω ω' : ModelParam I V) :
    ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf, augTreeHausdorff ω ω' = ∑ l ∈ ω.tree.leafFinset,
      (Metric.hausdorffDist (componentPolytope ω.tree ω.topicMap l)
        (componentPolytope ω'.tree ω'.topicMap (σ l)) +
        |ω.pathProb.weights l - ω'.pathProb.weights (σ l)|) := by
  let _ : Fintype ω.tree.Leaf := Fintype.ofFinite _
  let _ : Fintype ω'.tree.Leaf := Fintype.ofFinite _
  have : Nonempty (ω.tree.Leaf ≃ ω'.tree.Leaf) := ⟨Fintype.equivOfCardEq (by
    rw [fintype_card_drt_leaf, fintype_card_drt_leaf, ω.leafCount_eq, ω'.leafCount_eq])⟩
  rw [augTreeHausdorff_def]; exact exists_sInf_range_eq _

/-- Non-negativity of `augTreeHausdorff`. -/
theorem augTreeHausdorff_nonneg {I V : ℕ} (ω ω' : ModelParam I V) : 0 ≤ augTreeHausdorff ω ω' :=
  let ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq ω ω'
  hσ ▸ Finset.sum_nonneg fun l _ ↦ augCost_nonneg ω ω' l (σ l)

/-- Reflexivity of `augTreeHausdorff`. -/
@[simp] theorem augTreeHausdorff_self {I V : ℕ} (ω : ModelParam I V) :
    augTreeHausdorff ω ω = 0 :=
  le_antisymm (augTreeHausdorff_def ω ω ▸ (csInf_le (Set.finite_range _).bddBelow
    ⟨Equiv.refl _, rfl⟩).trans_eq (by simp [Metric.hausdorffDist_self_zero]))
    (augTreeHausdorff_nonneg ω ω)

/-- Symmetry of `augTreeHausdorff`. -/
theorem augTreeHausdorff_symm {I V : ℕ} (ω ω' : ModelParam I V) :
    augTreeHausdorff ω ω' = augTreeHausdorff ω' ω := by
  have hle : ∀ {A B : ModelParam I V}, augTreeHausdorff A B ≤ augTreeHausdorff B A := fun {A B} ↦ by
    obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq B A; rw [augTreeHausdorff_def]
    refine (csInf_le (Set.finite_range _).bddBelow ⟨σ.symm, rfl⟩).trans_eq ?_
    rw [hσ]; refine (Finset.sum_bijective σ (Equiv.bijective σ) (by simp) fun l' _ ↦ ?_).symm
    simp [Metric.hausdorffDist_comm, abs_sub_comm]
  exact le_antisymm hle hle

/-- **Lemma 4.1 (`lemma: dh+ triangle`)**: `augTreeHausdorff` satisfies the triangle inequality. -/
theorem augTreeHausdorff_triangle {I V : ℕ} (ω₁ ω₂ ω₃ : ModelParam I V) :
    augTreeHausdorff ω₁ ω₃ ≤ augTreeHausdorff ω₁ ω₂ + augTreeHausdorff ω₂ ω₃ := by
  obtain ⟨σ₁₂, h₁₂⟩ := exists_equiv_augTreeHausdorff_eq ω₁ ω₂
  obtain ⟨σ₂₃, h₂₃⟩ := exists_equiv_augTreeHausdorff_eq ω₂ ω₃; rw [augTreeHausdorff_def]
  refine (csInf_le (Set.finite_range _).bddBelow ⟨σ₁₂.trans σ₂₃, rfl⟩).trans ?_
  have hterm : ∀ l : ω₁.tree.Leaf,
      Metric.hausdorffDist (componentPolytope ω₁.tree ω₁.topicMap l)
        (componentPolytope ω₃.tree ω₃.topicMap ((σ₁₂.trans σ₂₃) l)) +
        |ω₁.pathProb.weights l - ω₃.pathProb.weights ((σ₁₂.trans σ₂₃) l)| ≤
      (Metric.hausdorffDist (componentPolytope ω₁.tree ω₁.topicMap l)
        (componentPolytope ω₂.tree ω₂.topicMap (σ₁₂ l)) +
        |ω₁.pathProb.weights l - ω₂.pathProb.weights (σ₁₂ l)|) +
      (Metric.hausdorffDist (componentPolytope ω₂.tree ω₂.topicMap (σ₁₂ l))
        (componentPolytope ω₃.tree ω₃.topicMap (σ₂₃ (σ₁₂ l))) +
        |ω₂.pathProb.weights (σ₁₂ l) - ω₃.pathProb.weights (σ₂₃ (σ₁₂ l))|) := fun l ↦ by
    have hhd := Metric.hausdorffDist_triangle
      (u := componentPolytope ω₃.tree ω₃.topicMap (σ₂₃ (σ₁₂ l)))
      (hd_poly_ne_top ω₁.topicMap ω₂.topicMap l (σ₁₂ l))
    have habs := abs_sub_le (ω₁.pathProb.weights l) (ω₂.pathProb.weights (σ₁₂ l))
      (ω₃.pathProb.weights (σ₂₃ (σ₁₂ l)))
    dsimp only [Equiv.trans_apply]; linarith
  calc ∑ l ∈ ω₁.tree.leafFinset, _ ≤ ∑ l ∈ ω₁.tree.leafFinset, _ :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = augTreeHausdorff ω₁ ω₂ + augTreeHausdorff ω₂ ω₃ := by
        rw [Finset.sum_add_distrib, ← h₁₂, h₂₃]
        exact congrArg (_ + ·)
          (Finset.sum_bijective σ₁₂ (Equiv.bijective σ₁₂) (by simp) fun _ _ ↦ rfl)

/-- Zero characterization for `augTreeHausdorff`. -/
theorem augTreeHausdorff_eq_zero_iff {I V : ℕ} (ω ω' : ModelParam I V) :
    augTreeHausdorff ω ω' = 0 ↔ ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf, ∀ l : ω.tree.Leaf,
      componentPolytope ω.tree ω.topicMap l = componentPolytope ω'.tree ω'.topicMap (σ l) ∧
        ω.pathProb.weights l = ω'.pathProb.weights (σ l) := by
  constructor
  · intro hzero; obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq ω ω'
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ augCost_nonneg ω ω' l (σ l)).mp
      (hσ.symm.trans hzero)
    refine ⟨σ, fun l ↦ ?_⟩; have hl := hsum l (DRT.mem_leafFinset _ l)
    have hhd : Metric.hausdorffDist (componentPolytope ω.tree ω.topicMap l)
        (componentPolytope ω'.tree ω'.topicMap (σ l)) = 0 := by
      linarith [Metric.hausdorffDist_nonneg (s := componentPolytope ω.tree ω.topicMap l)
        (t := componentPolytope ω'.tree ω'.topicMap (σ l)),
        abs_nonneg (ω.pathProb.weights l - ω'.pathProb.weights (σ l))]
    exact ⟨(hd_poly_eq_zero_iff _ _ _ _).mp hhd, sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩
  · rintro ⟨σ, hσ⟩; refine le_antisymm ?_ (augTreeHausdorff_nonneg ω ω'); rw [augTreeHausdorff_def]
    exact (csInf_le (Set.finite_range _).bddBelow ⟨σ, rfl⟩).trans_eq (Finset.sum_eq_zero fun l _ ↦
      by rw [(hσ l).1, (hσ l).2, Metric.hausdorffDist_self_zero, sub_self, abs_zero, add_zero])

/-- Attainment of `treeHausdorff` by an optimal leaf permutation. -/
theorem exists_perm_treeHausdorff_eq {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    ∃ σ : Equiv.Perm T.Leaf, treeHausdorff T ρ ρ' = ∑ l ∈ T.leafFinset,
      Metric.hausdorffDist (componentPolytope T ρ l) (componentPolytope T ρ' (σ l)) := by
  rw [treeHausdorff_def]; exact exists_sInf_range_eq _

/-- Non-negativity of `treeHausdorff`. -/
theorem treeHausdorff_nonneg {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    0 ≤ treeHausdorff T ρ ρ' :=
  let ⟨_, hσ⟩ := exists_perm_treeHausdorff_eq T ρ ρ'
  hσ ▸ Finset.sum_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg

/-- Reflexivity of `treeHausdorff`. -/
@[simp] theorem treeHausdorff_self {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) :
    treeHausdorff T ρ ρ = 0 :=
  le_antisymm (treeHausdorff_def T ρ ρ ▸ (csInf_le (Set.finite_range _).bddBelow
    ⟨1, rfl⟩).trans_eq (by simp [Metric.hausdorffDist_self_zero])) (treeHausdorff_nonneg T ρ ρ)

/-- Symmetry of `treeHausdorff`. -/
theorem treeHausdorff_symm {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    treeHausdorff T ρ ρ' = treeHausdorff T ρ' ρ := by
  have hle : ∀ {A B : TopicMap K V}, treeHausdorff T A B ≤ treeHausdorff T B A := fun {A B} ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_treeHausdorff_eq T B A; rw [treeHausdorff_def]
    refine (csInf_le (Set.finite_range _).bddBelow ⟨σ.symm, rfl⟩).trans_eq ?_
    rw [hσ]; refine (Finset.sum_bijective σ (Equiv.bijective σ) (by simp) fun l _ ↦ ?_).symm
    simp [Metric.hausdorffDist_comm]
  exact le_antisymm hle hle

/-- Triangle inequality for `treeHausdorff`. -/
theorem treeHausdorff_triangle {K V : ℕ} (T : DRT (Fin K)) (ρ₁ ρ₂ ρ₃ : TopicMap K V) :
    treeHausdorff T ρ₁ ρ₃ ≤ treeHausdorff T ρ₁ ρ₂ + treeHausdorff T ρ₂ ρ₃ := by
  obtain ⟨σ₁₂, h₁₂⟩ := exists_perm_treeHausdorff_eq T ρ₁ ρ₂
  obtain ⟨σ₂₃, h₂₃⟩ := exists_perm_treeHausdorff_eq T ρ₂ ρ₃; rw [treeHausdorff_def]
  refine (csInf_le (Set.finite_range _).bddBelow ⟨σ₁₂.trans σ₂₃, rfl⟩).trans ?_
  refine (Finset.sum_le_sum fun l _ ↦ Metric.hausdorffDist_triangle
    (hd_poly_ne_top ρ₁ ρ₂ l (σ₁₂ l))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← h₁₂, h₂₃]
  exact congrArg (_ + ·) (Finset.sum_bijective σ₁₂ (Equiv.bijective σ₁₂) (by simp) fun _ _ ↦ rfl)

/-- Zero characterization for `treeHausdorff`. -/
theorem treeHausdorff_eq_zero_iff {K V : ℕ} (T : DRT (Fin K)) (ρ ρ' : TopicMap K V) :
    treeHausdorff T ρ ρ' = 0 ↔ ∃ σ : Equiv.Perm T.Leaf, ∀ l : T.Leaf,
      componentPolytope T ρ l = componentPolytope T ρ' (σ l) := by
  constructor
  · intro hzero; obtain ⟨σ, hσ⟩ := exists_perm_treeHausdorff_eq T ρ ρ'
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg).mp
      (hσ.symm.trans hzero)
    exact ⟨σ, fun l ↦ (hd_poly_eq_zero_iff _ _ _ _).mp (hsum l (DRT.mem_leafFinset _ l))⟩
  · rintro ⟨σ, hσ⟩; refine le_antisymm ?_ (treeHausdorff_nonneg T ρ ρ'); rw [treeHausdorff_def]
    exact (csInf_le (Set.finite_range _).bddBelow ⟨σ, rfl⟩).trans_eq
      (Finset.sum_eq_zero fun l _ ↦ by rw [hσ l, Metric.hausdorffDist_self_zero])

end TreeHausdorffMetrics

/-! ### 2. Non-Obtuse Corners and Extreme-Point Matching (Nguyen 2015, Lemma 1(b)) -/

section NonObtuseAndVertexMatching

private lemma sum_smul_sub_eq {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (c : ι → ℝ) (z : ι → E) (θ : E) (hc : ∑ i : ι, c i = 1) :
    (∑ i : ι, c i • z i) - θ = ∑ i : ι, c i • (z i - θ) := by
  calc (∑ i, c i • z i) - θ = (∑ i, c i • z i) - (∑ i, c i) • θ := by rw [hc, one_smul]
    _ = ∑ i, c i • (z i - θ) := by simp_rw [Finset.sum_smul, ← Finset.sum_sub_distrib, smul_sub]

private lemma neg_sin_mul_le {δ₁ δ₂ d : ℝ} (h₁ : 0 < δ₁) (h₁₂ : δ₁ ≤ δ₂) (h₂ : δ₂ ≤ Real.pi / 2)
    (hd : 0 ≤ d) : -Real.sin δ₂ * d ≤ -Real.sin δ₁ * d := by
  have hsin := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], h₁₂.trans h₂⟩ ⟨by linarith [Real.pi_pos], h₂⟩ h₁₂
  nlinarith

private lemma not_mem_convexHull_extremePoints_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {θ : E} (hθ : θ ∈ S.extremePoints ℝ) :
    θ ∉ convexHull ℝ (S.extremePoints ℝ \ {θ}) := by
  classical
  rintro hmem; rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := hmem
  let F : Finset ι := Finset.univ.filter (w · ≠ 0)
  have hsub : ∑ i ∈ F, w i • z i = ∑ i : ι, w i • z i := Finset.sum_subset
    (Finset.filter_subset _ _) fun j _ hj ↦ by simp [show w j = 0 by simpa [F] using hj]
  have hF_sum : ∑ i ∈ F, w i = 1 := hw_sum ▸ Finset.sum_subset (Finset.filter_subset _ _)
    fun j _ hj ↦ by simp [show w j = 0 by simpa [F] using hj]
  obtain ⟨i₀, hi₀⟩ : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hF_sum
  have hw₀ : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) (Ne.symm (Finset.mem_filter.mp hi₀).2)
  obtain ⟨i₁, hi₁⟩ : (F.erase i₀).Nonempty := by_contra fun h ↦ by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
    have hF_eq : F = {i₀} := h.resolve_left (Finset.ne_empty_of_mem hi₀)
    exact (hz_mem i₀).2 (Set.mem_singleton_iff.mpr (by
      rwa [← hsub, hF_eq, Finset.sum_singleton, (by simpa [hF_eq] using hF_sum : w i₀ = 1),
        one_smul] at hz_eq))
  have hrest_eq : ∑ i ∈ F.erase i₀, w i = 1 - w i₀ := by linarith [Finset.add_sum_erase F w hi₀]
  have hrest_pos : 0 < 1 - w i₀ := by
    have hw₁ : 0 < w i₁ := lt_of_le_of_ne (hw_nn i₁)
      (Ne.symm (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₁)).2)
    linarith [Finset.single_le_sum (fun i _ ↦ hw_nn i) hi₁, Finset.add_sum_erase F w hi₀]
  let z₀ : E := (1 - w i₀)⁻¹ • ∑ i ∈ F.erase i₀, w i • z i
  have hz₀ : z₀ ∈ S := by
    simpa [z₀, mul_smul, ← Finset.smul_sum] using hS.sum_mem (t := F.erase i₀)
      (w := fun i ↦ (1 - w i₀)⁻¹ * w i) (z := z)
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hrest_pos.le) (hw_nn i))
      (by rw [← Finset.mul_sum, hrest_eq, inv_mul_cancel₀ hrest_pos.ne'])
      fun i _ ↦ extremePoints_subset (hz_mem i).1
  exact (hz_mem i₀).2 ((mem_extremePoints.mp hθ).2 (z i₀) (extremePoints_subset (hz_mem i₀).1) z₀
    hz₀ ⟨w i₀, 1 - w i₀, hw₀, hrest_pos, by ring, by
      rw [← hz_eq, ← hsub, ← Finset.add_sum_erase F (fun i ↦ w i • z i) hi₀]
      simp [z₀, smul_smul, hrest_pos.ne']⟩).1

private lemma hasNonObtuseCorner_at_vertex {V : ℕ} (hV : 0 < V)
    {S : Set (EuclideanSpace ℝ (Fin V))} (hS : Convex.IsPolytope S)
    {θ : EuclideanSpace ℝ (Fin V)} (hθ : θ ∈ S.extremePoints ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧ ∃ u : EuclideanSpace ℝ (Fin V),
      ‖u‖ = 1 ∧ (∀ y ∈ S, ⟪u, y - θ⟫ ≤ 0) ∧
      ∀ w ∈ S.extremePoints ℝ, w ≠ θ → ⟪u, w - θ⟫ ≤ -Real.sin δ * ‖w - θ‖ := by
  classical
  let E := S.extremePoints ℝ; have hEf := hS.extremePoints_finite
  have hSE := hS.convexHull_extremePoints
  by_cases hdiff : (E \ {θ}).Nonempty
  · let Q := convexHull ℝ (E \ {θ})
    obtain ⟨q, hqQ, hqmin⟩ := (hEf.subset Set.sdiff_subset).isCompact_convexHull ℝ
      |>.exists_isMinOn hdiff.convexHull (continuous_const.dist continuous_id).continuousOn
    have hr_pos : 0 < ‖θ - q‖ :=
      norm_sub_pos_iff.mpr fun h ↦ not_mem_convexHull_extremePoints_diff hS.convex hθ (h ▸ hqQ)
    let r := ‖θ - q‖; let u := r⁻¹ • (θ - q)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hq_inner : ∀ z ∈ Q, ⟪θ - q, z - q⟫ ≤ 0 := fun z hz ↦ by
      by_contra hpos; push Not at hpos
      let d := ⟪θ - q, z - q⟫ / (‖z - q‖ ^ 2 + 1); let t := min (1 / 2) d
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
      have hmin : dist θ q ≤ dist θ ((1 - t) • q + t • z) := isMinOn_iff.mp hqmin _
        ((convex_convexHull ℝ _) hqQ hz (by linarith [min_le_left (1 / 2) d]) ht_pos.le (by ring))
      rw [dist_eq_norm, dist_eq_norm,
        show θ - ((1 - t) • q + t • z) = (θ - q) - t • (z - q) by module] at hmin
      have hsq : ‖θ - q‖ ^ 2 ≤ ‖(θ - q) - t • (z - q)‖ ^ 2 := by nlinarith [norm_nonneg (θ - q)]
      rw [norm_sub_sq_real (θ - q) (t • (z - q)), norm_smul, Real.norm_of_nonneg ht_pos.le,
        inner_smul_right] at hsq
      have hlt : t * ‖z - q‖ ^ 2 < ⟪θ - q, z - q⟫ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_lt
          ((div_mul_eq_mul_div _ _ _).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith)))
      nlinarith [mul_lt_mul_of_pos_left hlt ht_pos]
    have hz_bound : ∀ z ∈ Q, ⟪u, z - θ⟫ ≤ -r := fun z hz ↦ by
      have h1 : ⟪θ - q, z - θ⟫ = ⟪θ - q, z - q⟫ - r ^ 2 := by
        rw [show z - θ = (z - q) - (θ - q) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
      rw [real_inner_smul_left, h1]
      have h3 : r⁻¹ * (⟪θ - q, z - q⟫ - r ^ 2) ≤ r⁻¹ * (0 - r ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hq_inner z hz]) (inv_nonneg.mpr hr_pos.le)
      have hr0 : r ≠ 0 := hr_pos.ne'; refine h3.trans_eq ?_; field_simp [hr0]; ring
    let Fd := (hEf.subset (Set.sdiff_subset (t := {θ}))).toFinset
    have hF_ne : Fd.Nonempty := let ⟨w₀, hw₀⟩ := hdiff; ⟨w₀, (Set.Finite.mem_toFinset _).mpr hw₀⟩
    obtain ⟨w₀, hw₀F, hw₀M⟩ := Fd.exists_mem_eq_sup' hF_ne fun w ↦ ‖w - θ‖
    let M := Fd.sup' hF_ne fun w ↦ ‖w - θ‖
    have hr_le_M : r ≤ M := by
      have hmin_w₀ := isMinOn_iff.mp hqmin w₀
        (subset_convexHull ℝ _ ((Set.Finite.mem_toFinset _).mp hw₀F))
      dsimp only [id] at hmin_w₀; rw [dist_eq_norm, dist_eq_norm, norm_sub_rev θ w₀] at hmin_w₀
      exact hmin_w₀.trans hw₀M.symm.le
    have hM_pos : 0 < M := hr_pos.trans_le hr_le_M
    let δ := Real.arcsin (r / M)
    have hδ_pos : 0 < δ := Real.arcsin_pos.mpr (div_pos hr_pos hM_pos)
    have hδ_le : δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin_δ : Real.sin δ = r / M :=
      Real.sin_arcsin (by linarith [div_pos hr_pos hM_pos]) ((div_le_one hM_pos).mpr hr_le_M)
    refine ⟨δ, hδ_pos, hδ_le, u, hu_norm, fun y hy ↦ ?_, fun w hw hne_w ↦ ?_⟩
    · rw [hSE, mem_convexHull_iff_exists_fintype] at hy
      obtain ⟨ι, _, c, z, hc_nn, hc_sum, hzE, rfl⟩ := hy
      rw [sum_smul_sub_eq c z θ hc_sum, inner_sum]; refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [real_inner_smul_right]; refine mul_nonpos_of_nonneg_of_nonpos (hc_nn i) ?_
      exact if hzi : z i = θ then by simp [hzi]
        else by linarith [hz_bound (z i) (subset_convexHull ℝ (E \ {θ}) ⟨hzE i, hzi⟩)]
    · have hwM : ‖w - θ‖ ≤ M := Finset.le_sup' (fun x ↦ ‖x - θ‖)
        ((Set.Finite.mem_toFinset (hEf.subset Set.sdiff_subset)).mpr ⟨hw, hne_w⟩)
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hδ_pos
        (hδ_le.trans_lt (by linarith [Real.pi_pos]))
      have h1 := hz_bound w (subset_convexHull ℝ (E \ {θ}) ⟨hw, hne_w⟩)
      have h2 : -r = -Real.sin δ * M := by rw [hsin_δ]; field_simp [hM_pos.ne']
      nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hdiff
    have hE_eq : E = {θ} :=
      Set.ext fun x ↦ ⟨fun hx ↦ by_contra fun hne ↦ hdiff.subset ⟨hx, hne⟩, fun hx ↦ hx ▸ hθ⟩
    have hS_eq : S = {θ} := by
      rw [hSE, show S.extremePoints ℝ = {θ} from hE_eq, convexHull_singleton]
    exact ⟨Real.pi / 2, half_pos Real.pi_pos, le_rfl, EuclideanSpace.single ⟨0, hV⟩ 1,
      by simp [PiLp.norm_single], fun y hy ↦ by rw [hS_eq, Set.mem_singleton_iff] at hy; simp [hy],
      fun w hw hne_w ↦ absurd (Set.mem_singleton_iff.mp (hE_eq ▸ hw)) hne_w⟩

/-- Every nonempty polytope in `EuclideanSpace ℝ (Fin V)` (`V ≥ 1`) satisfies
`HasNonObtuseCorner δ` for some `δ ∈ (0, π / 2]`. -/
theorem hasNonObtuseCorner_of_isPolytope {V : ℕ} (hV : 0 < V)
    {S : Set (EuclideanSpace ℝ (Fin V))} (hSne : S.Nonempty) (hS : Convex.IsPolytope S) :
    ∃ δ : ℝ, HasNonObtuseCorner δ S := by
  classical
  have hEne : (S.extremePoints ℝ).Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hSne.ne_empty (by rw [hS.convexHull_extremePoints, h, convexHull_empty])
  choose δ_fn hδ_pos hδ_le hu_fn hu_norm hu_supp hu_ext using
    fun θ : S.extremePoints ℝ ↦ hasNonObtuseCorner_at_vertex hV hS θ.2
  let F : Finset (S.extremePoints ℝ) := hS.extremePoints_finite.toFinset.subtype _
  have hFne : F.Nonempty := let ⟨θ₀, hθ₀⟩ := hEne; ⟨⟨θ₀, hθ₀⟩, by simp [F, hθ₀]⟩
  obtain ⟨θm, _, hθm⟩ := F.exists_mem_eq_inf' hFne δ_fn
  have hδ_pos_all : 0 < F.inf' hFne δ_fn := (Finset.lt_inf'_iff hFne).mpr fun θ _ ↦ hδ_pos θ
  refine ⟨F.inf' hFne δ_fn, hasNonObtuseCorner_iff.mpr
    ⟨hδ_pos_all, hθm ▸ hδ_le θm, fun θ hθ ↦ ⟨hu_fn ⟨θ, hθ⟩, hu_norm ⟨θ, hθ⟩, hu_supp ⟨θ, hθ⟩,
      fun w hw hne ↦ (hu_ext ⟨θ, hθ⟩ w hw hne).trans (neg_sin_mul_le hδ_pos_all
        (Finset.inf'_le δ_fn (by simp [F, hθ])) (hδ_le ⟨θ, hθ⟩) (norm_nonneg _))⟩⟩⟩

private lemma topicMap_pos_dim {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : 0 < V := by
  by_contra h; have hV0 : V = 0 := Nat.eq_zero_of_not_pos h; subst hV0
  obtain ⟨r⟩ := T.nonempty; have hm := ρ.mem_simplex r; rwa [Metric.euclideanStdSimplex_zero] at hm

/-- Uniform non-obtuse corner existence across all component polytopes of `(T, ρ)`. -/
theorem exists_hasNonObtuseCorner_componentPolytopes {K V : ℕ} (T : DRT (Fin K))
    (ρ : TopicMap K V) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      ∀ l : T.Leaf, HasNonObtuseCorner δ (componentPolytope T ρ l) := by
  classical
  choose δ_fn hδ_fn using fun l : T.Leaf ↦ hasNonObtuseCorner_of_isPolytope
    (topicMap_pos_dim T ρ) (componentPolytope_nonempty T ρ l) (isPolytope_componentPolytope T ρ l)
  simp only [hasNonObtuseCorner_iff] at hδ_fn ⊢
  let _ : Fintype T.Leaf := Fintype.ofFinite _; have := T.leaf_nonempty
  obtain ⟨lm, _, hlm⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty δ_fn
  have hδ_pos : 0 < Finset.univ.inf' Finset.univ_nonempty δ_fn :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ (hδ_fn l).1
  have hδ_le : Finset.univ.inf' Finset.univ_nonempty δ_fn ≤ Real.pi / 2 := hlm ▸ (hδ_fn lm).2.1
  refine ⟨_, hδ_pos, hδ_le, fun l ↦ ⟨hδ_pos, hδ_le, fun θ hθ ↦ ?_⟩⟩
  obtain ⟨_, hδl_le, hcorner⟩ := hδ_fn l; obtain ⟨u, hu_norm, hu_supp, hu_ext⟩ := hcorner θ hθ
  exact ⟨u, hu_norm, hu_supp, fun w hw hne ↦ (hu_ext w hw hne).trans
    (neg_sin_mul_le hδ_pos (Finset.inf'_le δ_fn (Finset.mem_univ l)) hδl_le (norm_nonneg _))⟩

/-- **Nguyen (2015), Lemma 1(b)** extreme-point matching bound: if polytope `S` satisfies
`HasNonObtuseCorner δ S` and `Metric.hausdorffDist S T < ε` with `T` a nonempty finite polytope,
then every extreme point of `S` lies within `(3 / Real.sin δ) * ε` of some extreme point of `T`.
-/
theorem exists_extremePoint_norm_sub_lt_of_hausdorffDist_lt {V : ℕ} {δ ε : ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin V))} (hS : Convex.IsPolytope S) (hSne : S.Nonempty)
    (hT : Convex.IsPolytope T) (hTne : T.Nonempty) (hnoc : HasNonObtuseCorner δ S)
    (hhd : Metric.hausdorffDist S T < ε) :
    ∀ θ ∈ S.extremePoints ℝ, ∃ θ' ∈ T.extremePoints ℝ, ‖θ - θ'‖ < (3 / Real.sin δ) * ε := by
  classical
  rcases hasNonObtuseCorner_iff.mp hnoc with ⟨hδ_pos, hδ_le, hcorner⟩
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_le.trans_lt (by linarith [Real.pi_pos]))
  have hε_pos : 0 < ε := lt_of_le_of_lt Metric.hausdorffDist_nonneg hhd
  have hST_ne_top : Metric.hausdorffEDist S T ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne hTne
      hS.isCompact.isBounded hT.isCompact.isBounded
  intro θ hθ; obtain ⟨u, hu_norm, _, hu_ext⟩ := hcorner θ hθ
  have hcone : ∀ y ∈ S, Real.sin δ * ‖y - θ‖ ≤ -⟪u, y - θ⟫ := fun y hy ↦ by
    rw [hS.convexHull_extremePoints, mem_convexHull_iff_exists_fintype] at hy
    obtain ⟨ι, _, c, z, hc_nn, hc_sum, hzE, rfl⟩ := hy; rw [sum_smul_sub_eq c z θ hc_sum]
    have htri : ‖∑ i : ι, c i • (z i - θ)‖ ≤ ∑ i : ι, c i * ‖z i - θ‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hc_nn i)])
    have hmul : Real.sin δ * ‖∑ i : ι, c i • (z i - θ)‖ ≤ ∑ i : ι, c i * (Real.sin δ * ‖z i - θ‖) :=
      (mul_le_mul_of_nonneg_left htri hsin_pos.le).trans_eq
        (by rw [Finset.mul_sum]; simp [mul_left_comm])
    have hsum_le : ∑ i : ι, c i * (Real.sin δ * ‖z i - θ‖) ≤ ∑ i : ι, c i * (-⟪u, z i - θ⟫) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (if hzi : z i = θ then by simp [hzi] else by linarith [hu_ext (z i) (hzE i) hzi]) (hc_nn i)
    refine (hmul.trans hsum_le).trans_eq ?_
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← real_inner_smul_right, ← inner_sum]
  obtain ⟨y₀, hy₀T, hy₀_dist⟩ := (Metric.infDist_lt_iff hTne).mp
    ((Metric.infDist_le_hausdorffDist_of_mem (extremePoints_subset hθ) hST_ne_top).trans_lt hhd)
  rw [dist_eq_norm, norm_sub_rev] at hy₀_dist
  have hy₀_inner : -⟪u, y₀ - θ⟫ < ε := by
    have hcs : -⟪u, y₀ - θ⟫ ≤ ‖u‖ * ‖y₀ - θ‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    rw [hu_norm, one_mul] at hcs; linarith
  rw [hT.convexHull_extremePoints, mem_convexHull_iff_exists_fintype] at hy₀T
  obtain ⟨ι', _, b, z', hb_nn, hb_sum, hz'E, rfl⟩ := hy₀T
  rw [sum_smul_sub_eq b z' θ hb_sum, inner_sum] at hy₀_inner
  simp_rw [real_inner_smul_right, ← Finset.sum_neg_distrib, ← mul_neg] at hy₀_inner
  obtain ⟨i, hi⟩ : ∃ i : ι', -⟪u, z' i - θ⟫ < ε := by_contra fun hall ↦ by
    push Not at hall
    have : ε ≤ ∑ i : ι', b i * (-⟪u, z' i - θ⟫) :=
      (by rw [← Finset.sum_mul, hb_sum, one_mul] : ε = ∑ i : ι', b i * ε).trans_le
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hall i) (hb_nn i))
    linarith
  let θ' := z' i
  have hinf_S : Metric.infDist θ' S < ε := by
    have h1 := Metric.infDist_le_hausdorffDist_of_mem (extremePoints_subset (hz'E i))
      (Metric.hausdorffEDist_comm (s := T) (t := S) ▸ hST_ne_top)
    rw [Metric.hausdorffDist_comm] at h1; exact h1.trans_lt hhd
  obtain ⟨w, hwS, hw_dist⟩ := (Metric.infDist_lt_iff hSne).mp hinf_S; rw [dist_eq_norm] at hw_dist
  have hw_inner : -⟪u, w - θ⟫ < 2 * ε := by
    have heq : -⟪u, w - θ⟫ = -⟪u, θ' - θ⟫ + ⟪u, θ' - w⟫ := by
      rw [show w - θ = (θ' - θ) - (θ' - w) by abel, inner_sub_right]; ring
    have hcs := real_inner_le_norm u (θ' - w); rw [hu_norm, one_mul] at hcs; linarith
  have hw_norm : ‖w - θ‖ < (2 * ε) / Real.sin δ :=
    (lt_div_iff₀ hsin_pos).mpr (by linarith [hcone w hwS])
  have htri : ‖θ - θ'‖ ≤ ‖w - θ‖ + ‖θ' - w‖ := by
    calc ‖θ - θ'‖ = ‖(θ - w) + (w - θ')‖ := by congr 1; abel
      _ ≤ ‖θ - w‖ + ‖w - θ'‖ := norm_add_le _ _
      _ = ‖w - θ‖ + ‖θ' - w‖ := by rw [norm_sub_rev θ w, norm_sub_rev w θ']
  have heps_le : ε ≤ ε / Real.sin δ := le_div_self hε_pos.le hsin_pos (Real.sin_le_one δ)
  refine ⟨θ', hz'E i, ?_⟩
  linarith [show (2 * ε) / Real.sin δ + ε / Real.sin δ = (3 / Real.sin δ) * ε by ring]

/-- Weak (`≤`) form of Nguyen (2015), Lemma 1(b) extreme-point matching bound. -/
theorem exists_extremePoint_norm_sub_le_of_hausdorffDist_lt {V : ℕ} {δ ε : ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin V))} (hS : Convex.IsPolytope S) (hSne : S.Nonempty)
    (hT : Convex.IsPolytope T) (hTne : T.Nonempty) (hnoc : HasNonObtuseCorner δ S)
    (hhd : Metric.hausdorffDist S T < ε) :
    ∀ θ ∈ S.extremePoints ℝ, ∃ θ' ∈ T.extremePoints ℝ, ‖θ - θ'‖ ≤ (3 / Real.sin δ) * ε :=
  fun θ hθ ↦ let ⟨θ', hθ', hlt⟩ :=
    exists_extremePoint_norm_sub_lt_of_hausdorffDist_lt hS hSne hT hTne hnoc hhd θ hθ
  ⟨θ', hθ', hlt.le⟩

end NonObtuseAndVertexMatching

/-! ### 3. Proposition 1: Sharp Repairs and Counterexamples -/

section Proposition1Repairs

/-- Separation condition for Proposition 1: no topic outside a maximal path `l` lies inside the
component polytope `componentPolytope T ρ l`. Implies `AssumpA2 T ρ`. -/
def NoExternalTopicInPolytope {K V : ℕ} (T : DRT (Fin K)) (ρ : TopicMap K V) : Prop :=
  ∀ (l : T.Leaf) (u : Fin K), u ∉ T.pathVertexList l.1 → ρ u ∉ componentPolytope T ρ l

/-- Characterization of `NoExternalTopicInPolytope`. -/
@[simp, grind =] theorem noExternalTopicInPolytope_iff {K V : ℕ} {T : DRT (Fin K)}
    {ρ : TopicMap K V} : NoExternalTopicInPolytope T ρ ↔
      ∀ (l : T.Leaf) (u : Fin K), u ∉ T.pathVertexList l.1 → ρ u ∉ componentPolytope T ρ l := by
  rfl

/-- `NoExternalTopicInPolytope` implies `AssumpA2`. -/
theorem NoExternalTopicInPolytope.assumpA2 {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    (h : NoExternalTopicInPolytope T ρ) : AssumpA2 T ρ := by
  rw [assumpA2_iff]; intro l₁ l₂ hne heq
  have hmem : ρ l₁.1 ∈ componentPolytope T ρ l₁ := componentPolytope_def _ _ _ ▸
    subset_convexHull ℝ _ ((mem_componentVertices_iff T ρ l₁).mpr
      ⟨l₁.1, T.self_mem_pathVertexList l₁.1, rfl⟩)
  exact (noExternalTopicInPolytope_iff.mp h l₂ l₁.1 fun hm ↦
    hne ((T.mem_pathVertexList_leaf_unique l₁ l₂).mp hm)) (heq ▸ hmem)

private lemma extremePoints_componentPolytope_of_assumpA1 {K V : ℕ} {T : DRT (Fin K)}
    {ρ : TopicMap K V} (hA1 : AssumpA1 T ρ) (l : T.Leaf) :
    (componentPolytope T ρ l).extremePoints ℝ = componentVertices T ρ l := by
  ext θ; refine ⟨fun hθ ↦ componentPolytope_def T ρ l ▸ hθ |> extremePoints_convexHull_subset, ?_⟩
  intro hθ; obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff T ρ l).mp hθ
  exact (assumpA1_iff.mp hA1) l u hu

private lemma exists_leaf_mem_pathVertexList {V : Type*} [Finite V] (T : DRT V) (u : V) :
    ∃ l : T.Leaf, u ∈ T.pathVertexList l.1 :=
  let ⟨l, hl, hul⟩ := T.isOutForest.exists_isSink_reflTransGen u
  ⟨⟨l, hl⟩, (T.mem_pathVertexList_iff_reflTransGen).mpr hul⟩

private lemma exists_min_topic_sep {K V : ℕ} (ρ : TopicMap K V) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ⦃u₁ u₂ : Fin K⦄, u₁ ≠ u₂ → r₁ ≤ ‖ρ u₁ - ρ u₂‖ := by
  classical
  let F := Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2
  by_cases hF : F.Nonempty
  · exact ⟨F.inf' hF (fun p ↦ ‖ρ p.1 - ρ p.2‖), (Finset.lt_inf'_iff hF).mpr fun p hp ↦
      norm_sub_pos_iff.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (ρ.injective h), fun u₁ u₂ hne ↦
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (u₁, u₂), hne⟩)⟩
  · exact ⟨1, zero_lt_one, fun u₁ u₂ hne ↦
      absurd ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩ hF⟩

private lemma exists_min_external_infDist {K V : ℕ} {T : DRT (Fin K)} {ρ : TopicMap K V}
    (hSep : NoExternalTopicInPolytope T ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (l : T.Leaf) (u : Fin K),
      u ∉ T.pathVertexList l.1 → r₀ ≤ Metric.infDist (ρ u) (componentPolytope T ρ l) := by
  classical
  let _ : Fintype T.Leaf := Fintype.ofFinite _
  let F := Finset.univ.filter fun p : T.Leaf × Fin K ↦ p.2 ∉ T.pathVertexList p.1.1
  by_cases hF : F.Nonempty
  · exact ⟨F.inf' hF (fun p ↦ Metric.infDist (ρ p.2) (componentPolytope T ρ p.1)),
      (Finset.lt_inf'_iff hF).mpr fun p hp ↦ ((isCompact_componentPolytope T ρ p.1).isClosed
        |>.notMem_iff_infDist_pos (componentPolytope_nonempty T ρ p.1)).mp
        (noExternalTopicInPolytope_iff.mp hSep p.1 p.2 (Finset.mem_filter.mp hp).2),
      fun l u hu ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (l, u), hu⟩)⟩
  · exact ⟨1, zero_lt_one, fun l u hu ↦
      absurd ⟨(l, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩ hF⟩

private lemma prop1_setup {I V : ℕ} (ω₀ : ModelParam I V)
    (hSep : NoExternalTopicInPolytope ω₀.tree ω₀.topicMap) (δ_min : ℝ)
    (hδ_pos : 0 < δ_min) (hδ_le : δ_min ≤ Real.pi / 2) :
    ∃ ε₀ > 0, ∃ C₀ > 0, 3 / Real.sin δ_min < C₀ ∧
      (∀ ⦃u₁ u₂ : Fin ω₀.numNodes⦄, u₁ ≠ u₂ →
        2 * (C₀ * ε₀) < ‖ω₀.topicMap u₁ - ω₀.topicMap u₂‖) ∧
      (∀ (l : ω₀.tree.Leaf) (u : Fin ω₀.numNodes), u ∉ ω₀.tree.pathVertexList l.1 →
        (C₀ + 1) * ε₀ <
          Metric.infDist (ω₀.topicMap u) (componentPolytope ω₀.tree ω₀.topicMap l)) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_min_topic_sep ω₀.topicMap
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_min_external_infDist hSep
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_le.trans_lt (by linarith [Real.pi_pos]))
  let C₀ : ℝ := 4 / Real.sin δ_min; have hC₀_pos : 0 < C₀ := div_pos (by norm_num) hsin_pos
  let ε₀ : ℝ := min (r₁ / (3 * C₀)) (r₀ / (2 * (C₀ + 1)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (div_pos hr₁_pos (by positivity)) (div_pos hr₀_pos (by positivity))
  refine ⟨ε₀, hε₀_pos, C₀, hC₀_pos, div_lt_div_of_pos_right (by norm_num) hsin_pos,
    fun u₁ u₂ hne ↦ ?_, fun l u hu ↦ ?_⟩
  · have h : (3 * C₀) * ε₀ ≤ r₁ := (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (by positivity)).trans_eq (mul_div_cancel₀ r₁ (by positivity))
    linarith [mul_pos hC₀_pos hε₀_pos, hr₁ hne]
  · have h : (2 * (C₀ + 1)) * ε₀ ≤ r₀ := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)).trans_eq (mul_div_cancel₀ r₀ (by positivity))
    linarith [mul_pos (by positivity : 0 < C₀ + 1) hε₀_pos, hr₀ l u hu]

private lemma hhd_lt_of_augTreeHausdorff_lt {I V : ℕ} {ω₀ ω' : ModelParam I V} {ε : ℝ}
    (hdist : augTreeHausdorff ω₀ ω' < ε) :
    ∃ σ : ω₀.tree.Leaf ≃ ω'.tree.Leaf,
      (∀ l : ω₀.tree.Leaf, Metric.hausdorffDist (componentPolytope ω₀.tree ω₀.topicMap l)
        (componentPolytope ω'.tree ω'.topicMap (σ l)) < ε) ∧
      ∀ l : ω₀.tree.Leaf, |ω₀.pathProb.weights l - ω'.pathProb.weights (σ l)| < ε := by
  obtain ⟨σ, hσ⟩ := exists_equiv_augTreeHausdorff_eq ω₀ ω'
  refine ⟨σ, fun l ↦ ?_, fun l ↦ ?_⟩ <;>
  · have hle := Finset.single_le_sum (fun k _ ↦ augCost_nonneg ω₀ ω' k (σ k))
      (DRT.mem_leafFinset _ l)
    linarith [Metric.hausdorffDist_nonneg (s := componentPolytope ω₀.tree ω₀.topicMap l)
      (t := componentPolytope ω'.tree ω'.topicMap (σ l)),
      abs_nonneg (ω₀.pathProb.weights l - ω'.pathProb.weights (σ l))]

private lemma eq_of_norm_sub_lt_half_sep {K V : ℕ} {ρ : TopicMap K V} {r : ℝ}
    (hsep : ∀ ⦃u₁ u₂ : Fin K⦄, u₁ ≠ u₂ → 2 * r < ‖ρ u₁ - ρ u₂‖) {u₁ u₂ : Fin K}
    {x : EuclideanSpace ℝ (Fin V)} (h₁ : ‖ρ u₁ - x‖ < r) (h₂ : ‖ρ u₂ - x‖ < r) : u₁ = u₂ := by
  by_contra hne
  have htri : ‖ρ u₁ - ρ u₂‖ ≤ ‖ρ u₁ - x‖ + ‖ρ u₂ - x‖ := by
    calc ‖ρ u₁ - ρ u₂‖ = ‖(ρ u₁ - x) + (x - ρ u₂)‖ := by congr 1; abel
      _ ≤ ‖ρ u₁ - x‖ + ‖x - ρ u₂‖ := norm_add_le _ _
      _ = ‖ρ u₁ - x‖ + ‖ρ u₂ - x‖ := by rw [norm_sub_rev x]
  linarith [hsep hne]

private lemma infDist_lt_of_hausdorffDist_lt {V : ℕ} {ε : ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin V))} (hSne : S.Nonempty) (hS : IsCompact S)
    (hTne : T.Nonempty) (hT : IsCompact T) (hhd : Metric.hausdorffDist S T < ε)
    {x : EuclideanSpace ℝ (Fin V)} (hx : x ∈ T) : Metric.infDist x S < ε := by
  have h1 := Metric.infDist_le_hausdorffDist_of_mem hx
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hTne hSne hT.isBounded hS.isBounded)
  rw [Metric.hausdorffDist_comm] at h1; exact h1.trans_lt hhd

private lemma infDist_le_norm_sub_add_infDist {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : s.Nonempty) (x y : E) :
    Metric.infDist x s ≤ ‖x - y‖ + Metric.infDist y s := by
  rw [← dist_eq_norm, ← sub_le_iff_le_add']
  exact (Metric.le_infDist hs).mpr fun z hz ↦
    sub_le_iff_le_add'.mpr ((Metric.infDist_le_dist_of_mem hz).trans (dist_triangle x y z))

private lemma extremePoint_match_componentPolytope {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {ρ₁ : TopicMap K₁ V} {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} {δ₁ ε C : ℝ}
    (hA1 : AssumpA1 T₁ ρ₁) (hC : 3 / Real.sin δ₁ < C) (hε : 0 < ε)
    {l₁ : T₁.Leaf} {l₂ : T₂.Leaf} (hnoc : HasNonObtuseCorner δ₁ (componentPolytope T₁ ρ₁ l₁))
    (hhd : Metric.hausdorffDist (componentPolytope T₁ ρ₁ l₁) (componentPolytope T₂ ρ₂ l₂) < ε) :
    ∀ u ∈ T₁.pathVertexList l₁.1, ∃ u' ∈ T₂.pathVertexList l₂.1, ‖ρ₁ u - ρ₂ u'‖ < C * ε := by
  intro u hu
  obtain ⟨θ', hθ'E, hlt⟩ := exists_extremePoint_norm_sub_lt_of_hausdorffDist_lt
    (isPolytope_componentPolytope _ _ l₁) (componentPolytope_nonempty _ _ l₁)
    (isPolytope_componentPolytope _ _ l₂) (componentPolytope_nonempty _ _ l₂)
    hnoc hhd (ρ₁ u) ((assumpA1_iff.mp hA1) l₁ u hu)
  rw [componentPolytope_def] at hθ'E
  obtain ⟨u', hu', rfl⟩ :=
    (mem_componentVertices_iff _ _ _).mp (extremePoints_convexHull_subset hθ'E)
  exact ⟨u', hu', hlt.trans (mul_lt_mul_of_pos_right hC hε)⟩

private lemma pathVertexSetCollection_mapEquiv_eq {K₁ K₂ : ℕ} {T₁ : DRT (Fin K₁)}
    {T₂ : DRT (Fin K₂)} (e : Fin K₁ ≃ Fin K₂) (σ : T₁.Leaf → T₂.Leaf)
    (hsurj : Function.Surjective σ) (hpath : ∀ l : T₁.Leaf,
      e '' (T₁.pathVertexFinset l.1 : Set (Fin K₁)) =
        (T₂.pathVertexFinset (σ l).1 : Set (Fin K₂))) :
    pathVertexSetCollection (T₁.mapEquiv e) = pathVertexSetCollection T₂ := by
  ext S; simp only [mem_pathVertexSetCollection_iff]; let ψ := T₁.isoMapEquiv e; constructor
  · rintro ⟨ltilde, rfl⟩; obtain ⟨l, rfl⟩ := ψ.leafEquiv.surjective ltilde; refine ⟨σ l, ?_⟩
    rw [← hpath l, DRT.Iso.leafEquiv_apply_coe, ← ψ.pathVertexFinset_coe_image l.1]
    exact Set.image_congr fun u _ ↦ (T₁.isoMapEquiv_apply e u).symm
  · rintro ⟨l', rfl⟩; obtain ⟨l, rfl⟩ := hsurj l'; refine ⟨ψ.leafEquiv l, ?_⟩
    rw [DRT.Iso.leafEquiv_apply_coe, ← ψ.pathVertexFinset_coe_image l.1, ← hpath l]
    exact Set.image_congr fun u _ ↦ T₁.isoMapEquiv_apply e u

private lemma iso_of_path_match_hasGeTwoChildren {K₁ K₂ : ℕ} {T₁ : DRT (Fin K₁)}
    {T₂ : DRT (Fin K₂)} (hleaf : T₁.digraph.leafCount = T₂.digraph.leafCount)
    (e : Fin K₁ ≃ Fin K₂) (σ : T₁.Leaf → T₂.Leaf)
    (hpath : ∀ l : T₁.Leaf, e '' (T₁.pathVertexFinset l.1 : Set (Fin K₁)) =
      (T₂.pathVertexFinset (σ l).1 : Set (Fin K₂)))
    (hchild : HasGeTwoChildren T₁.digraph ∨ HasGeTwoChildren T₂.digraph) :
    ∃ φ : T₁.Iso T₂, (∀ v, φ v = e v) ∧ ∀ l, φ.leafEquiv l = σ l := by
  classical
  let _ : Fintype T₁.Leaf := Fintype.ofFinite _; let _ : Fintype T₂.Leaf := Fintype.ofFinite _
  have hsurj : Function.Surjective σ := ((Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨fun l₁ l₂ heq ↦ T₁.pathVertexFinset_inj_leaf (by
      have h1 := hpath l₁; rw [heq, ← hpath l₂] at h1
      ext u; simpa [e.injective.mem_set_image] using Set.ext_iff.mp h1 (e u)),
      by rw [fintype_card_drt_leaf, fintype_card_drt_leaf, hleaf]⟩).2
  let Ttilde := T₁.mapEquiv e; let ψ := T₁.isoMapEquiv e
  have hcol := pathVertexSetCollection_mapEquiv_eq e σ hsurj hpath
  have hchild' : HasGeTwoChildren Ttilde.digraph ∨ HasGeTwoChildren T₂.digraph := by
    rcases hchild with h1 | h2
    · left; rw [hasGeTwoChildren_iff]; intro w hw
      have hw0 : ¬ T₁.digraph.IsSink (ψ.symm w) := fun hs ↦
        hw (by simpa using (ψ.isSink_iff (v := ψ.symm w)).mpr hs)
      have himg : Ttilde.digraph.outNeighborSet w = ψ '' T₁.digraph.outNeighborSet (ψ.symm w) := by
        ext z; simp only [Set.mem_image]
        change Ttilde.digraph.Adj w z ↔ ∃ u, T₁.digraph.Adj (ψ.symm w) u ∧ ψ u = z
        exact ⟨fun hz ↦ ⟨ψ.symm z, ψ.map_rel_iff.mp (by simpa using hz), ψ.apply_symm_apply z⟩,
          fun ⟨u, hu, hzu⟩ ↦ hzu ▸ by simpa using ψ.map_rel_iff.mpr hu⟩
      rw [himg, Set.ncard_image_of_injective _ ψ.injective]
      exact (hasGeTwoChildren_iff.mp h1) (ψ.symm w) hw0
    · exact .inr h2
  have hTeq := drt_eq_of_pathVertexSetCollection_eq_of_hasGeTwoChildren hcol hchild'
  let φ : T₁.Iso T₂ := ⟨e, fun {u v} ↦ by
    have hu : ψ u = e u := T₁.isoMapEquiv_apply e u; have hv : ψ v = e v := T₁.isoMapEquiv_apply e v
    rw [← hu, ← hv, ← hTeq]; exact ψ.map_rel_iff'⟩
  refine ⟨φ, fun _ ↦ rfl, fun l ↦ T₂.pathVertexFinset_inj_leaf ?_⟩
  change (T₂.pathVertexFinset (φ.leafEquiv l).1 : Set (Fin K₂)) =
    (T₂.pathVertexFinset (σ l).1 : Set (Fin K₂))
  rw [← hpath l, DRT.Iso.leafEquiv_apply_coe, ← φ.pathVertexFinset_coe_image l.1]; rfl

private lemma approxTopicHierarchy_of_fiber {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {ρ₁ : TopicMap K₁ V} {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} (g : Fin K₂ → Fin K₁) {r : ℝ}
    (hr : 0 < r) (hsurj : Function.Surjective g) (hdist : ∀ u', ‖ρ₁ (g u') - ρ₂ u'‖ < r)
    (hfwd : ∀ l₁ : T₁.Leaf, ∃ l₂ : T₂.Leaf,
      ∀ u' ∈ T₂.pathVertexList l₂.1, g u' ∈ T₁.pathVertexList l₁.1)
    (hbwd : ∀ l₂ : T₂.Leaf, ∃ l₁ : T₁.Leaf,
      ∀ u ∈ T₁.pathVertexList l₁.1, ∃ u' ∈ T₂.pathVertexList l₂.1, g u' = u) :
    ApproxTopicHierarchy r T₁ ρ₁ T₂ ρ₂ := by
  classical
  let f₁ : Fin K₁ → Set (EuclideanSpace ℝ (Fin V)) := fun u ↦ {ρ₁ u}
  let f₂ : Fin K₁ → Set (EuclideanSpace ℝ (Fin V)) := fun u ↦ ρ₂ '' {u' | g u' = u}
  have hf₂_ne : ∀ u, (f₂ u).Nonempty := fun u ↦ let ⟨u', hu'⟩ := hsurj u; ⟨ρ₂ u', u', hu', rfl⟩
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦
    ρ₁.injective (Set.singleton_eq_singleton_iff.mp h)
  have hf₂_inj : Function.Injective f₂ := fun u₁ u₂ h ↦ by
    obtain ⟨_, ⟨u', hu', rfl⟩⟩ := hf₂_ne u₁
    obtain ⟨_, hv', hve⟩ := (h ▸ ⟨u', hu', rfl⟩ : ρ₂ u' ∈ f₂ u₂)
    exact hu'.symm.trans (ρ₂.injective hve ▸ hv')
  let e₁ := Equiv.ofInjective f₁ hf₁_inj; let e₂ := Equiv.ofInjective f₂ hf₂_inj
  let τ : Set.range f₁ ≃ Set.range f₂ := e₁.symm.trans e₂
  have hτ : ∀ u, (τ ⟨f₁ u, u, rfl⟩).1 = f₂ u := fun u ↦ by
    change (e₂ (e₁.symm (e₁ u))).1 = f₂ u; rw [e₁.symm_apply_apply]; rfl
  rw [approxTopicHierarchy_iff]
  refine ⟨hr, Set.range f₁, Set.range f₂, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, τ, ?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩; exact Set.singleton_ne_empty _ hu
  · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne
    exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg f₁ (ρ₁.injective h))
  · ext x; exact ⟨fun ⟨_, ⟨u, rfl⟩, hx⟩ ↦ ⟨u, (Set.mem_singleton_iff.mp hx).symm⟩,
      fun ⟨u, hx⟩ ↦ ⟨f₁ u, ⟨u, rfl⟩, hx ▸ rfl⟩⟩
  · rintro ⟨u, hu⟩; exact (hf₂_ne u).ne_empty hu
  · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne; change Disjoint (f₂ u₁) (f₂ u₂); rw [Set.disjoint_left]
    rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hve⟩
    exact hne (congrArg f₂ (hv₁.symm.trans (ρ₂.injective hve.symm ▸ hv₂)))
  · ext θ'; exact ⟨by rintro ⟨_, ⟨_, rfl⟩, u', _, rfl⟩; exact ⟨u', rfl⟩,
      by rintro ⟨u', rfl⟩; exact ⟨f₂ (g u'), ⟨g u', rfl⟩, u', rfl, rfl⟩⟩
  · rintro ⟨_, u, rfl⟩ θ hθ θ' hθ'; rw [hτ u] at hθ'
    obtain ⟨u', hu', rfl⟩ := hθ'; rw [Set.mem_singleton_iff.mp hθ, ← hu']; exact hdist u'
  · intro l₁; obtain ⟨l₂, hl₂⟩ := hfwd l₁; refine ⟨l₂, fun θ' hθ' ↦ ?_⟩
    obtain ⟨u', hu', rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ'
    exact ⟨⟨f₁ (g u'), _, rfl⟩, ⟨ρ₁ (g u'), (mem_componentVertices_iff _ _ _).mpr
      ⟨_, hl₂ u' hu', rfl⟩, rfl⟩, by rw [hτ]; exact ⟨u', rfl, rfl⟩⟩
  · intro l₂; obtain ⟨l₁, hl₁⟩ := hbwd l₂; refine ⟨l₁, fun θ hθ ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := (mem_componentVertices_iff _ _ _).mp hθ
    obtain ⟨u', hu', rfl⟩ := hl₁ u hu
    exact ⟨⟨f₁ (g u'), _, rfl⟩, ⟨ρ₂ u', (mem_componentVertices_iff _ _ _).mpr ⟨u', hu', rfl⟩,
      by rw [hτ]; exact ⟨u', rfl, rfl⟩⟩, rfl⟩

private lemma approxTopicHierarchy_of_iso {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {ρ₁ : TopicMap K₁ V} {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} (φ : T₁.Iso T₂) {r : ℝ}
    (hr : 0 < r) (hdist : ∀ v : Fin K₁, ‖ρ₁ v - ρ₂ (φ v)‖ < r) :
    ApproxTopicHierarchy r T₁ ρ₁ T₂ ρ₂ :=
  approxTopicHierarchy_of_fiber φ.symm hr φ.symm.surjective
    (fun u' ↦ by simpa using hdist (φ.symm u'))
    (fun l₁ ↦ ⟨φ.leafEquiv l₁, fun u' hu' ↦ by
      rw [DRT.Iso.leafEquiv_apply_coe, ← φ.pathVertexList_map l₁.1, List.mem_map] at hu'
      obtain ⟨u, hu, he⟩ := hu'; rwa [← φ.injective (he.trans (φ.apply_symm_apply u').symm)]⟩)
    (fun l₂ ↦ ⟨φ.leafEquiv.symm l₂, fun u hu ↦ ⟨φ u, by
      have h := φ.pathVertexList_map (φ.leafEquiv.symm l₂).1
      rw [← DRT.Iso.leafEquiv_apply_coe, Equiv.apply_symm_apply] at h
      rw [← h]; exact List.mem_map_of_mem hu, φ.symm_apply_apply u⟩⟩)

/-- **Sharp Repair 1 of Proposition 1 Part 1 (Approximate Topic Hierarchy)**:
Given `ω₀` satisfying `(A1)` and `NoExternalTopicInPolytope` (which implies `(A2)`), and a lower
corner-angle bound `δ' > 0`, there exist `ε₀, C₀ > 0` such that whenever `ω'` satisfies `(A1)`,
uniform `HasNonObtuseCorner δ'`, and `augTreeHausdorff ω₀ ω' < ε ≤ ε₀`, `(ω₀, ω')` share
`(C₀ * ε)`-approximate topic hierarchies. -/
theorem prop1_part1_approxTopicHierarchy {I V : ℕ} (ω₀ : ModelParam I V)
    (hA1 : AssumpA1 ω₀.tree ω₀.topicMap)
    (hSep : NoExternalTopicInPolytope ω₀.tree ω₀.topicMap) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ (ω' : ModelParam I V),
      AssumpA1 ω'.tree ω'.topicMap →
      (∀ l' : ω'.tree.Leaf, HasNonObtuseCorner δ' (componentPolytope ω'.tree ω'.topicMap l')) →
      augTreeHausdorff ω₀ ω' < ε →
      ApproxTopicHierarchy (C₀ * ε) ω₀.tree ω₀.topicMap ω'.tree ω'.topicMap := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hnoc₀⟩ :=
    exists_hasNonObtuseCorner_componentPolytopes ω₀.tree ω₀.topicMap
  let δm := min δ₀ (min δ' (Real.pi / 2))
  have hδm_pos : 0 < δm := lt_min hδ₀_pos (lt_min hδ' (half_pos Real.pi_pos))
  have hδm_le : δm ≤ Real.pi / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε₀, hε₀_pos, C₀, hC₀_pos, h3_lt_C₀, hsep_balls, -⟩ :=
    prop1_setup ω₀ hSep δm hδm_pos hδm_le
  refine ⟨ε₀, hε₀_pos, C₀, hC₀_pos, fun {ε} hε hε₀ ω' hA1' hnoc' hdist ↦ ?_⟩
  obtain ⟨σ, hhd, -⟩ := hhd_lt_of_augTreeHausdorff_lt hdist
  have hsin_m_pos :=
    Real.sin_pos_of_pos_of_lt_pi hδm_pos (hδm_le.trans_lt (by linarith [Real.pi_pos]))
  have h3_le : ∀ {δ}, δm ≤ δ → δ ≤ Real.pi / 2 → 3 / Real.sin δ < C₀ := fun hlo hhi ↦
    (div_le_div_of_nonneg_left (by norm_num) hsin_m_pos (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hδm_le⟩ ⟨by linarith [Real.pi_pos], hhi⟩ hlo)).trans_lt h3_lt_C₀
  have hsep_lt : ∀ ⦃u₁ u₂ : Fin ω₀.numNodes⦄, u₁ ≠ u₂ →
      2 * (C₀ * ε) < ‖ω₀.topicMap u₁ - ω₀.topicMap u₂‖ := fun _ _ hne ↦
    lt_of_le_of_lt (by nlinarith) (hsep_balls hne)
  have hfwd_l : ∀ l : ω₀.tree.Leaf, ∀ u ∈ ω₀.tree.pathVertexList l.1,
      ∃ u' ∈ ω'.tree.pathVertexList (σ l).1, ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε :=
    fun l ↦ extremePoint_match_componentPolytope hA1 (h3_le (min_le_left _ _) hδ₀_le) hε
      (hnoc₀ l) (hhd l)
  have hbwd_l : ∀ l' : ω'.tree.Leaf, ∀ u' ∈ ω'.tree.pathVertexList l'.1,
      ∃ u ∈ ω₀.tree.pathVertexList (σ.symm l').1, ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε :=
    fun l' u' hu' ↦ by
      have hhd' : Metric.hausdorffDist (componentPolytope ω'.tree ω'.topicMap l')
          (componentPolytope ω₀.tree ω₀.topicMap (σ.symm l')) < ε := by
        rw [Metric.hausdorffDist_comm]; simpa using hhd (σ.symm l')
      obtain ⟨u, hu, hlt⟩ := extremePoint_match_componentPolytope hA1'
        (h3_le ((min_le_right _ _).trans (min_le_left _ _))
          (hasNonObtuseCorner_iff.mp (hnoc' l')).2.1) hε (hnoc' l') hhd' u' hu'
      exact ⟨u, hu, norm_sub_rev (ω'.topicMap u') _ ▸ hlt⟩
  have hmatch' : ∀ u' : Fin ω'.numNodes, ∃ u : Fin ω₀.numNodes,
      ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε := fun u' ↦ by
    obtain ⟨l', hu'⟩ := exists_leaf_mem_pathVertexList ω'.tree u'
    obtain ⟨u, _, hlt⟩ := hbwd_l l' u' hu'; exact ⟨u, hlt⟩
  choose g hg using hmatch'
  refine approxTopicHierarchy_of_fiber g (mul_pos hC₀_pos hε) (fun u ↦ ?_) hg
    (fun l ↦ ⟨σ l, fun u' hu' ↦ ?_⟩) (fun l' ↦ ⟨σ.symm l', fun u hu ↦ ?_⟩)
  · obtain ⟨l, hu⟩ := exists_leaf_mem_pathVertexList ω₀.tree u
    obtain ⟨u', _, hlt⟩ := hfwd_l l u hu; exact ⟨u', eq_of_norm_sub_lt_half_sep hsep_lt (hg u') hlt⟩
  · obtain ⟨u, hu, hlt⟩ := hbwd_l (σ l) u' hu'
    simp only [Equiv.symm_apply_apply] at hu; rwa [eq_of_norm_sub_lt_half_sep hsep_lt (hg u') hlt]
  · obtain ⟨u', hu', hlt⟩ := hfwd_l (σ.symm l') u hu
    exact ⟨u', by simpa using hu', eq_of_norm_sub_lt_half_sep hsep_lt (hg u') hlt⟩

/-- **Sharp Repair 2a of Proposition 1 Part 1 (same node count `K' = K₀`)**:
Under `(A1)` and `NoExternalTopicInPolytope` for `ω₀`, whenever `ω'.numNodes = ω₀.numNodes` and
`augTreeHausdorff ω₀ ω' < ε ≤ ε₀`, we obtain `Nonempty (ω₀.tree.Iso ω'.tree)`, a vertex bijection
`e` with `< C₀ * ε` topic displacement, and matching leaf-path vertex sets and `< ε` weights. -/
theorem prop1_part1_same_K {I V : ℕ} (ω₀ : ModelParam I V)
    (hA1 : AssumpA1 ω₀.tree ω₀.topicMap)
    (hSep : NoExternalTopicInPolytope ω₀.tree ω₀.topicMap) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ (ω' : ModelParam I V),
      ω'.numNodes = ω₀.numNodes → augTreeHausdorff ω₀ ω' < ε →
      Nonempty (ω₀.tree.Iso ω'.tree) ∧
        ∃ e : Fin ω₀.numNodes ≃ Fin ω'.numNodes,
          (∀ v : Fin ω₀.numNodes, ‖ω₀.topicMap v - ω'.topicMap (e v)‖ < C₀ * ε) ∧
          (∀ l : ω₀.tree.Leaf, ∃ l' : ω'.tree.Leaf,
            e '' (ω₀.tree.pathVertexFinset l.1 : Set (Fin ω₀.numNodes)) =
              (ω'.tree.pathVertexFinset l'.1 : Set (Fin ω'.numNodes)) ∧
            |ω₀.pathProb.weights l - ω'.pathProb.weights l'| < ε) := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hnoc₀⟩ :=
    exists_hasNonObtuseCorner_componentPolytopes ω₀.tree ω₀.topicMap
  obtain ⟨ε₀, hε₀_pos, C₀, hC₀_pos, h3_lt_C₀, hsep_balls, hsep_ext⟩ :=
    prop1_setup ω₀ hSep δ₀ hδ₀_pos hδ₀_le
  refine ⟨ε₀, hε₀_pos, C₀, hC₀_pos, fun {ε} hε hε₀ ω' hKeq hdist ↦ ?_⟩
  obtain ⟨σ, hhd, hpi⟩ := hhd_lt_of_augTreeHausdorff_lt hdist
  have hsep_lt : ∀ ⦃u₁ u₂ : Fin ω₀.numNodes⦄, u₁ ≠ u₂ →
      2 * (C₀ * ε) < ‖ω₀.topicMap u₁ - ω₀.topicMap u₂‖ := fun _ _ hne ↦
    lt_of_le_of_lt (by nlinarith) (hsep_balls hne)
  have hfwd_l : ∀ l : ω₀.tree.Leaf, ∀ u ∈ ω₀.tree.pathVertexList l.1,
      ∃ u' ∈ ω'.tree.pathVertexList (σ l).1, ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε :=
    fun l ↦ extremePoint_match_componentPolytope hA1 h3_lt_C₀ hε (hnoc₀ l) (hhd l)
  have hmatch : ∀ u : Fin ω₀.numNodes, ∃ u' : Fin ω'.numNodes,
      ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε := fun u ↦ by
    obtain ⟨l, hu⟩ := exists_leaf_mem_pathVertexList ω₀.tree u
    obtain ⟨u', _, hlt⟩ := hfwd_l l u hu; exact ⟨u', hlt⟩
  choose f hf_lt using hmatch
  let e : Fin ω₀.numNodes ≃ Fin ω'.numNodes := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun u₁ u₂ heq ↦ eq_of_norm_sub_lt_half_sep hsep_lt (hf_lt u₁) (heq ▸ hf_lt u₂),
        by simp [hKeq]⟩)
  have huniq : ∀ u u', ‖ω₀.topicMap u - ω'.topicMap u'‖ < C₀ * ε → e u = u' := fun u u' hlt ↦ by
    obtain ⟨v, rfl⟩ := e.surjective u'; rw [eq_of_norm_sub_lt_half_sep hsep_lt hlt (hf_lt v)]
  have hpath_eq : ∀ l : ω₀.tree.Leaf,
      e '' (ω₀.tree.pathVertexFinset l.1 : Set (Fin ω₀.numNodes)) =
        (ω'.tree.pathVertexFinset (σ l).1 : Set (Fin ω'.numNodes)) := fun l ↦ by
    ext u'; simp only [Set.mem_image, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨v', hv', hlt⟩ := hfwd_l l u hu; rwa [huniq u v' hlt]
    · intro hu'; obtain ⟨u, rfl⟩ := e.surjective u'; refine ⟨u, ?_, rfl⟩
      by_contra hnot
      have hmem_S' : ω'.topicMap (e u) ∈ componentPolytope ω'.tree ω'.topicMap (σ l) :=
        componentPolytope_def _ _ _ ▸ subset_convexHull ℝ _
          ((mem_componentVertices_iff _ _ _).mpr ⟨e u, hu', rfl⟩)
      have hinf1 := infDist_lt_of_hausdorffDist_lt (componentPolytope_nonempty _ _ l)
        (isCompact_componentPolytope _ _ l) (componentPolytope_nonempty _ _ (σ l))
        (isCompact_componentPolytope _ _ (σ l)) (hhd l) hmem_S'
      have hinf2 := infDist_le_norm_sub_add_infDist
        (componentPolytope_nonempty ω₀.tree ω₀.topicMap l) (ω₀.topicMap u) (ω'.topicMap (e u))
      have hfu : ‖ω₀.topicMap u - ω'.topicMap (e u)‖ < C₀ * ε := hf_lt u
      have hε_le : (C₀ + 1) * ε ≤ (C₀ + 1) * ε₀ := mul_le_mul_of_nonneg_left hε₀ (by positivity)
      linarith [hsep_ext l u hnot]
  obtain ⟨φ'⟩ := drt_iso_of_pathVertexSetCollection_eq
    (pathVertexSetCollection_mapEquiv_eq e σ σ.surjective hpath_eq)
  exact ⟨⟨(ω₀.tree.isoMapEquiv e).trans φ'⟩, e, hf_lt, fun l ↦ ⟨σ l, hpath_eq l, hpi l⟩⟩

/-- **Sharp Repair 2b of Proposition 1 Part 1 (with `HasGeTwoChildren`)**:
Under `(A1)`, `NoExternalTopicInPolytope`, and `HasGeTwoChildren` for `ω₀` or `ω'`, matching node
count and `augTreeHausdorff ω₀ ω' < ε ≤ ε₀` yields a DRT isomorphism `φ : ω₀.tree.Iso ω'.tree`
with `< C₀ * ε` vertex displacement, `< ε` path-weight difference, and
`ApproxTopicHierarchy (C₀ * ε)`. -/
theorem prop1_part1_iso_of_hasGeTwoChildren {I V : ℕ} (ω₀ : ModelParam I V)
    (hA1 : AssumpA1 ω₀.tree ω₀.topicMap)
    (hSep : NoExternalTopicInPolytope ω₀.tree ω₀.topicMap) :
    ∃ ε₀ > 0, ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ (ω' : ModelParam I V),
      ω'.numNodes = ω₀.numNodes →
      (HasGeTwoChildren ω₀.tree.digraph ∨ HasGeTwoChildren ω'.tree.digraph) →
      augTreeHausdorff ω₀ ω' < ε →
      (∃ φ : ω₀.tree.Iso ω'.tree,
        (∀ v : Fin ω₀.numNodes, ‖ω₀.topicMap v - ω'.topicMap (φ v)‖ < C₀ * ε) ∧
        (∀ l : ω₀.tree.Leaf,
          |ω₀.pathProb.weights l - ω'.pathProb.weights (φ.leafEquiv l)| < ε)) ∧
      ApproxTopicHierarchy (C₀ * ε) ω₀.tree ω₀.topicMap ω'.tree ω'.topicMap := by
  obtain ⟨ε₀, hε₀_pos, C₀, hC₀_pos, hmain⟩ := prop1_part1_same_K ω₀ hA1 hSep
  refine ⟨ε₀, hε₀_pos, C₀, hC₀_pos, fun {ε} hε hε₀ ω' hKeq hchild hdist ↦ ?_⟩
  obtain ⟨_, e, he_lt, hpaths⟩ := hmain hε hε₀ ω' hKeq hdist
  choose σ_fn hpath_eq hpi_lt using hpaths
  obtain ⟨φ, hφ_eq, hleaf⟩ := iso_of_path_match_hasGeTwoChildren
    (ω₀.leafCount_eq.trans ω'.leafCount_eq.symm) e σ_fn hpath_eq hchild
  exact ⟨⟨φ, fun v ↦ by simpa [hφ_eq v] using he_lt v, fun l ↦ by rw [hleaf l]; exact hpi_lt l⟩,
    approxTopicHierarchy_of_iso φ (mul_pos hC₀_pos hε) fun v ↦ by simpa [hφ_eq v] using he_lt v⟩

theorem identicalTopicHierarchy_iff_existsUnique_iso {K₁ K₂ V : ℕ}
    {T₁ : DRT (Fin K₁)} {ρ₁ : TopicMap K₁ V} {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} :
    IdenticalTopicHierarchy T₁ ρ₁ T₂ ρ₂ ↔
      ∃! φ : T₁.Iso T₂, ∀ v : Fin K₁, ρ₂ (φ v) = ρ₁ v := by
  rw [identicalTopicHierarchy_iff]
  let i₁ := inducedTopicTreeIso T₁ ρ₁; let i₂ := inducedTopicTreeIso T₂ ρ₂
  constructor
  · rintro ⟨σ, hσ, -⟩; let φ : T₁.Iso T₂ := i₁.trans (σ.trans i₂.symm)
    have hpt : ∀ v, ρ₂ (φ v) = ρ₁ v := fun v ↦
      (inducedTopicTreeIso_apply_coe T₂ ρ₂ (φ v)).symm.trans
        ((by simp [φ] : (i₂ (φ v)).1 = (σ (i₁ v)).1).trans
          ((hσ (i₁ v)).trans (inducedTopicTreeIso_apply_coe T₁ ρ₁ v)))
    exact ⟨φ, hpt, fun φ' hφ' ↦ RelIso.ext fun v ↦ ρ₂.injective ((hφ' v).trans (hpt v).symm)⟩
  · rintro ⟨φ, hφ, _⟩; let σ := RelIso.trans (RelIso.symm i₁) (RelIso.trans φ i₂)
    have hpt : ∀ θ : Set.range ρ₁, (σ θ).1 = θ.1 := fun θ ↦ by
      obtain ⟨v, rfl⟩ := i₁.surjective θ
      change (i₂ (φ (i₁.symm (i₁ v)))).1 = (i₁ v).1
      rw [i₁.symm_apply_apply, inducedTopicTreeIso_apply_coe, inducedTopicTreeIso_apply_coe, hφ v]
    exact ⟨σ, hpt, fun σ' hσ' ↦ RelIso.ext fun θ ↦ Subtype.ext ((hσ' θ).trans (hpt θ).symm)⟩

private lemma componentPolytope_eq_of_path_match {K₁ K₂ V : ℕ} {T₁ : DRT (Fin K₁)}
    {ρ₁ : TopicMap K₁ V} {T₂ : DRT (Fin K₂)} {ρ₂ : TopicMap K₂ V} (e : Fin K₁ ≃ Fin K₂)
    (he : ∀ v, ρ₂ (e v) = ρ₁ v) {l₁ : T₁.Leaf} {l₂ : T₂.Leaf}
    (hpath : e '' (T₁.pathVertexFinset l₁.1 : Set (Fin K₁)) =
      (T₂.pathVertexFinset l₂.1 : Set (Fin K₂))) :
    componentPolytope T₁ ρ₁ l₁ = componentPolytope T₂ ρ₂ l₂ := by
  rw [componentPolytope_def, componentPolytope_def]; congr 1; ext θ
  simp only [mem_componentVertices_iff]; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : e u ∈ (T₂.pathVertexFinset l₂.1 : Set (Fin K₂)) :=
      hpath ▸ ⟨u, Finset.mem_coe.mpr ((T₁.mem_pathVertexFinset_iff).mpr hu), rfl⟩
    exact ⟨e u, (T₂.mem_pathVertexFinset_iff).mp (Finset.mem_coe.mp hu'), he u⟩
  · rintro ⟨u', hu', rfl⟩; obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, hv, hve⟩ := (hpath.symm ▸ Finset.mem_coe.mpr
      ((T₂.mem_pathVertexFinset_iff).mpr hu') : e u ∈ e '' (T₁.pathVertexFinset l₁.1 : Set _))
    obtain rfl := e.injective hve
    exact ⟨v, (T₁.mem_pathVertexFinset_iff).mp (Finset.mem_coe.mp hv), (he v).symm⟩

/-- **Sharp Repair 3a of Proposition 1 Part 2 (general, without `HasGeTwoChildren`)**:
Under `(A1)` on both `ω, ω'`, `augTreeHausdorff ω ω' = 0` iff `ω.tree ≅ ω'.tree` and there is
a topic-preserving vertex bijection matching all path vertex sets and path weights. -/
theorem augTreeHausdorff_eq_zero_iff_topicHierarchy {I V : ℕ} (ω ω' : ModelParam I V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap) :
    augTreeHausdorff ω ω' = 0 ↔
      Nonempty (ω.tree.Iso ω'.tree) ∧
      ∃ e : Fin ω.numNodes ≃ Fin ω'.numNodes,
        (∀ v : Fin ω.numNodes, ω'.topicMap (e v) = ω.topicMap v) ∧
        ∃ σ : ω.tree.Leaf ≃ ω'.tree.Leaf,
          (∀ l : ω.tree.Leaf, e '' (ω.tree.pathVertexFinset l.1 : Set (Fin ω.numNodes)) =
            (ω'.tree.pathVertexFinset (σ l).1 : Set (Fin ω'.numNodes))) ∧
          ∀ l : ω.tree.Leaf, ω'.pathProb.weights (σ l) = ω.pathProb.weights l := by
  constructor
  · intro hzero; obtain ⟨σ, hσ⟩ := (augTreeHausdorff_eq_zero_iff ω ω').mp hzero
    have hvert : ∀ l : ω.tree.Leaf,
        componentVertices ω.tree ω.topicMap l = componentVertices ω'.tree ω'.topicMap (σ l) :=
      fun l ↦ by rw [← extremePoints_componentPolytope_of_assumpA1 hA1 l,
        ← extremePoints_componentPolytope_of_assumpA1 hA1' (σ l), (hσ l).1]
    have hrange : Set.range ω.topicMap = Set.range ω'.topicMap := by
      ext θ; simp only [Set.mem_range]; constructor
      · rintro ⟨u, rfl⟩; obtain ⟨l, hu⟩ := exists_leaf_mem_pathVertexList ω.tree u
        obtain ⟨u', _, hu'⟩ := (mem_componentVertices_iff _ _ _).mp
          (by rw [← hvert l, mem_componentVertices_iff]; exact ⟨u, hu, rfl⟩)
        exact ⟨u', hu'⟩
      · rintro ⟨u', rfl⟩; obtain ⟨l', hu'⟩ := exists_leaf_mem_pathVertexList ω'.tree u'
        obtain ⟨u, _, hu⟩ := (mem_componentVertices_iff _ _ _).mp (by
          rw [hvert (σ.symm l'), mem_componentVertices_iff]; exact ⟨u', by simpa using hu', rfl⟩)
        exact ⟨u, hu⟩
    choose f hf using fun u : Fin ω.numNodes ↦
      (hrange ▸ ⟨u, rfl⟩ : ω.topicMap u ∈ Set.range ω'.topicMap)
    let e : Fin ω.numNodes ≃ Fin ω'.numNodes := Equiv.ofBijective f
      ⟨fun u₁ u₂ heq ↦ ω.topicMap.injective (by rw [← hf u₁, ← hf u₂, heq]),
       fun u' ↦ let ⟨u, hu⟩ := (hrange.symm ▸ ⟨u', rfl⟩ : ω'.topicMap u' ∈ Set.range ω.topicMap)
         ⟨u, ω'.topicMap.injective ((hf u).trans hu)⟩⟩
    have hpath : ∀ l : ω.tree.Leaf,
        e '' (ω.tree.pathVertexFinset l.1 : Set (Fin ω.numNodes)) =
          (ω'.tree.pathVertexFinset (σ l).1 : Set (Fin ω'.numNodes)) := fun l ↦ by
      ext u'; simp only [Set.mem_image, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem : ω'.topicMap (e u) ∈ componentVertices ω'.tree ω'.topicMap (σ l) := by
          change ω'.topicMap (f u) ∈ _; rw [hf u, ← hvert l, mem_componentVertices_iff]
          exact ⟨u, hu, rfl⟩
        obtain ⟨v', hv', hv'_eq⟩ := (mem_componentVertices_iff _ _ _).mp hmem
        rwa [← ω'.topicMap.injective hv'_eq]
      · intro hu'; obtain ⟨u, rfl⟩ := e.surjective u'
        have hmem : ω.topicMap u ∈ componentVertices ω.tree ω.topicMap l := by
          rw [← hf u, hvert l, mem_componentVertices_iff]; exact ⟨e u, hu', rfl⟩
        obtain ⟨v, hv, hv_eq⟩ := (mem_componentVertices_iff _ _ _).mp hmem
        exact ⟨v, hv, congrArg e (ω.topicMap.injective hv_eq)⟩
    obtain ⟨φ'⟩ := drt_iso_of_pathVertexSetCollection_eq
      (pathVertexSetCollection_mapEquiv_eq e σ σ.surjective hpath)
    exact ⟨⟨(ω.tree.isoMapEquiv e).trans φ'⟩, e, hf, σ, hpath, fun l ↦ (hσ l).2.symm⟩
  · rintro ⟨_, e, he_eq, σ, hpath, hwt⟩; rw [augTreeHausdorff_eq_zero_iff]
    exact ⟨σ, fun l ↦ ⟨componentPolytope_eq_of_path_match e he_eq (hpath l), (hwt l).symm⟩⟩

/-- **Sharp Repair 3b of Proposition 1 Part 2 (with `HasGeTwoChildren`)**:
Under `(A1)` on both `ω, ω'` and `HasGeTwoChildren` on at least one tree,
`augTreeHausdorff ω ω' = 0` iff `(ω.tree, ω.topicMap)` and `(ω'.tree, ω'.topicMap)` have
`IdenticalTopicHierarchy` and their unique topic-preserving isomorphism also preserves path
probabilities. -/
theorem augTreeHausdorff_eq_zero_iff_identicalTopicHierarchy {I V : ℕ} (ω ω' : ModelParam I V)
    (hA1 : AssumpA1 ω.tree ω.topicMap) (hA1' : AssumpA1 ω'.tree ω'.topicMap)
    (hchild : HasGeTwoChildren ω.tree.digraph ∨ HasGeTwoChildren ω'.tree.digraph) :
    augTreeHausdorff ω ω' = 0 ↔
      IdenticalTopicHierarchy ω.tree ω.topicMap ω'.tree ω'.topicMap ∧
      ∃! φ : ω.tree.Iso ω'.tree,
        (∀ v : Fin ω.numNodes, ω'.topicMap (φ v) = ω.topicMap v) ∧
        ∀ l : ω.tree.Leaf, ω'.pathProb.weights (φ.leafEquiv l) = ω.pathProb.weights l := by
  constructor
  · intro hzero
    obtain ⟨_, e, he_eq, σ, hpath, hwt⟩ :=
      (augTreeHausdorff_eq_zero_iff_topicHierarchy ω ω' hA1 hA1').mp hzero
    obtain ⟨φ, hφ_eq, hleaf⟩ := iso_of_path_match_hasGeTwoChildren
      (ω.leafCount_eq.trans ω'.leafCount_eq.symm) e σ hpath hchild
    have hpt : ∀ v, ω'.topicMap (φ v) = ω.topicMap v :=
      fun v ↦ (congrArg _ (hφ_eq v)).trans (he_eq v)
    exact ⟨identicalTopicHierarchy_iff_existsUnique_iso.mpr ⟨φ, hpt, fun φ' hφ' ↦
        RelIso.ext fun v ↦ ω'.topicMap.injective ((hφ' v).trans (hpt v).symm)⟩,
      ⟨φ, ⟨hpt, fun l ↦ by rw [hleaf l]; exact hwt l⟩,
       fun φ' ⟨hφ', _⟩ ↦ RelIso.ext fun v ↦ ω'.topicMap.injective ((hφ' v).trans (hpt v).symm)⟩⟩
  · rintro ⟨_, φ, ⟨hφ, hwt⟩, -⟩; rw [augTreeHausdorff_eq_zero_iff]
    exact ⟨φ.leafEquiv, fun l ↦ ⟨componentPolytope_eq_of_path_match φ.toEquiv hφ (by
      rw [DRT.Iso.leafEquiv_apply_coe, ← φ.pathVertexFinset_coe_image l.1]; rfl), (hwt l).symm⟩⟩

end Proposition1Repairs

end Papers.arxiv_2408_14327
