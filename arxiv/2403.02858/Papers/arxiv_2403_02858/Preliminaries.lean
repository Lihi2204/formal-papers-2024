module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nira Dyn, Elza Farkhi, and Alona Mokhov,
   "Metrically differentiable set-valued functions and their local linear approximants",
   arXiv:2403.02858 (v1), https://arxiv.org/abs/2403.02858. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Preliminaries on Compact Sets, Metric Pairs, and Metric Chains

This module develops the hyperspace geometry, metric projections, metric pairs, Hausdorff distance
identities, Minkowski operations, metric chains, and metric linear combinations on nonempty compact
subsets (`TopologicalSpace.NonemptyCompacts`), specializing to the Euclidean hyperspace
$\mathcal{K}_n$ (`SetValuedMap.EuclideanCompacts`).

## Main declarations

- `SetValuedMap.EuclideanCompacts`, `SetValuedMap.completeSpace_euclideanCompacts`: the complete
  metric space $\mathcal{K}_n$ of nonempty compact subsets of $\mathbb{R}^n$ equipped with the
  Hausdorff metric.
- `SetValuedMap.metricProjSet`, `SetValuedMap.metricProj`,
  `SetValuedMap.notMem_metricProj_of_mem_interior`: metric projection $\Pi_B(a)$ of a point onto a
  set and non-projection onto interior points from distinct anchors.
- `SetValuedMap.metricPairsSet`, `SetValuedMap.metricPairs`,
  `SetValuedMap.dist_eq_sSup_metricPairs`, `SetValuedMap.exists_mem_metricPairs_dist_eq`,
  `SetValuedMap.hausdorffDist_eq_sSup_norm_sub_metricPairs`,
  `SetValuedMap.exists_mem_metricPairs_norm_sub_eq_hausdorffDist`: metric pairs $\Pi(A, B)$, their
  nonemptiness and compactness, and the representation of Hausdorff distance as the maximum distance
  over $\Pi(A, B)$.
- `SetValuedMap.hausdorffEDist_iUnion_le`, `SetValuedMap.hausdorffEDist_biUnion_le`,
  `SetValuedMap.hausdorffDist_iUnion_le`, `SetValuedMap.hausdorffDist_biUnion_le`,
  `SetValuedMap.hausdorffDist_biUnion_le_of_forall_le`: Hausdorff distance bounds for arbitrary
  indexed unions.
- `SetValuedMap.instSMulNonemptyCompacts`, `SetValuedMap.instAddNonemptyCompacts`,
  `SetValuedMap.mul_smul_nonemptyCompacts`, `SetValuedMap.add_comm_nonemptyCompacts`,
  `SetValuedMap.add_assoc_nonemptyCompacts`, `SetValuedMap.setNorm`,
  `SetValuedMap.minkowskiLinearComb`, `SetValuedMap.dist_singleton_add`,
  `SetValuedMap.hausdorffDist_singleton_add`, `SetValuedMap.dist_smul_nonemptyCompacts`,
  `SetValuedMap.hausdorffDist_smul_of_nonempty_of_isBounded`: scalar dilation, Minkowski addition,
  the set norm $\|A\| = \max_{a \in A} \|a\|$, and Hausdorff metric translation and scaling laws.
- `SetValuedMap.metricChainsSet`, `SetValuedMap.metricChains`,
  `SetValuedMap.exists_mem_metricChains_apply_eq`, `SetValuedMap.metricLinearCombSet`,
  `SetValuedMap.metricLinearComb`, `SetValuedMap.metricDiffSet`, `SetValuedMap.metricDiff`,
  `SetValuedMap.artsteinComb`: metric chains $\mathrm{CH}(A_0, \ldots, A_m)$, metric linear
  combinations $\bigoplus_{i=0}^m \lambda_i A_i$, metric differences $A \ominus B$, and Artstein
  binary combinations.
- `SetValuedMap.graphOn`, `SetValuedMap.mapLinearIsometryEquiv`,
  `SetValuedMap.euclideanOneEquiv`: graphs of univariate set-valued maps and isometric transport of
  hyperspace operations across linear isometries, including $\mathbb{R} \simeq \mathbb{R}^1$.

## Source correspondence

- `arXiv:2403.02858v1`, Section 2 (Preliminaries, lines 224--318).
- Euclidean hyperspace $\mathcal{K}_n$ and completeness (lines 226, 249):
  `SetValuedMap.EuclideanCompacts`, `SetValuedMap.completeSpace_euclideanCompacts`.
- Metric projections $\Pi_B(a)$ (lines 232--235): `SetValuedMap.metricProjSet`,
  `SetValuedMap.metricProj`, `SetValuedMap.notMem_metricProj_of_mem_interior`.
- Metric pairs $\Pi(A, B)$ and `\label{rem-1}` (lines 236--243):
  `SetValuedMap.metricPairsSet`, `SetValuedMap.isCompact_metricPairsSet`,
  `SetValuedMap.metricPairsSet_nonempty`, `SetValuedMap.metricPairs`.
- Hausdorff distance via metric pairs `\label{haus_MetrPair}` (lines 244--247):
  `SetValuedMap.dist_eq_sSup_metricPairs`, `SetValuedMap.exists_mem_metricPairs_dist_eq`,
  `SetValuedMap.hausdorffDist_eq_sSup_norm_sub_metricPairs`,
  `SetValuedMap.exists_mem_metricPairs_norm_sub_eq_hausdorffDist`.
- Hausdorff distance of indexed unions `\label{haus_pr_uni}` (lines 253--257):
  `SetValuedMap.hausdorffEDist_iUnion_le`, `SetValuedMap.hausdorffEDist_biUnion_le`,
  `SetValuedMap.hausdorffDist_iUnion_le`, `SetValuedMap.hausdorffDist_biUnion_le`,
  `SetValuedMap.hausdorffDist_biUnion_le_of_forall_le`.
- Set scaling, set norm $\|A\|$, Minkowski combinations, and `\label{prop:haus}` (lines 258--274):
  `SetValuedMap.setNorm`, `SetValuedMap.minkowskiLinearComb`, `SetValuedMap.dist_singleton_add`,
  `SetValuedMap.hausdorffDist_singleton_add`, `SetValuedMap.dist_smul_nonemptyCompacts`,
  `SetValuedMap.hausdorffDist_smul_of_nonempty_of_isBounded`.
- Metric chains `\label{def_MetrChain}`, metric linear combinations `\label{def_MLC}`, and
  `\label{rem_2}` (lines 278--311): `SetValuedMap.metricChainsSet`, `SetValuedMap.metricChains`,
  `SetValuedMap.exists_mem_metricChains_apply_eq`, `SetValuedMap.metricLinearCombSet`,
  `SetValuedMap.metricLinearComb`, `SetValuedMap.metricDiffSet`, `SetValuedMap.metricDiff`,
  `SetValuedMap.artsteinComb`.
- Graph of a multifunction (lines 314--317): `SetValuedMap.graphOn`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_02858.SetValuedMap

/-! ### Euclidean hyperspace $\mathcal{K}_n$ -/

/-- The space $\mathcal{K}_n$ of nonempty compact subsets of Euclidean $n$-space $\mathbb{R}^n$,
equipped with the Hausdorff metric. -/
abbrev EuclideanCompacts (n : ℕ) : Type :=
  NonemptyCompacts (EuclideanSpace ℝ (Fin n))

/-- The hyperspace $\mathcal{K}_n$ of nonempty compact subsets of $\mathbb{R}^n$ is a complete
metric space with respect to the Hausdorff distance. -/
theorem completeSpace_euclideanCompacts (n : ℕ) : CompleteSpace (EuclideanCompacts n) :=
  inferInstance

/-! ### Metric projections -/

section MetricProj

variable {X : Type*} [MetricSpace X]

/-- The set $\Pi_B(a) = \{b \in B \mid d(a, b) = \mathrm{dist}(a, B)\}$ of metric projections of a
point `a` onto a subset `B` of a metric space. -/
def metricProjSet (a : X) (B : Set X) : Set X :=
  {b ∈ B | dist a b = Metric.infDist a B}

/-- Definitional unfolding of `SetValuedMap.metricProjSet`. -/
theorem metricProjSet_def (a : X) (B : Set X) :
    metricProjSet a B = {b ∈ B | dist a b = Metric.infDist a B} := rfl

@[simp, grind =]
theorem mem_metricProjSet_iff {a b : X} {B : Set X} :
    b ∈ metricProjSet a B ↔ b ∈ B ∧ dist a b = Metric.infDist a B := Iff.rfl

/-- Every metric projection onto `B` belongs to `B`. -/
theorem metricProjSet_subset (a : X) (B : Set X) : metricProjSet a B ⊆ B := fun _ h ↦ h.1

/-- If `B` is compact, then the metric projection set `metricProjSet a B` is compact. -/
theorem isCompact_metricProjSet (a : X) {B : Set X} (hB : IsCompact B) :
    IsCompact (metricProjSet a B) :=
  hB.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)

/-- If `B` is nonempty and compact, then `metricProjSet a B` is nonempty. -/
theorem metricProjSet_nonempty (a : X) {B : Set X} (hBc : IsCompact B) (hBne : B.Nonempty) :
    (metricProjSet a B).Nonempty := by
  obtain ⟨b, hb, hdist⟩ := hBc.exists_infDist_eq_dist hBne a
  exact ⟨b, hb, hdist.symm⟩

/-- If `a ∈ B`, then the unique metric projection of `a` onto `B` is `a` itself. -/
theorem metricProjSet_of_mem {a : X} {B : Set X} (ha : a ∈ B) :
    metricProjSet a B = {a} := by
  ext b
  rw [mem_metricProjSet_iff, Metric.infDist_zero_of_mem ha, dist_eq_zero, mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ ha, h.symm⟩⟩

@[simp]
theorem metricProjSet_singleton (a b : X) : metricProjSet a {b} = {b} := by
  ext x
  simp only [mem_metricProjSet_iff, mem_singleton_iff, Metric.infDist_singleton,
    and_iff_left_iff_imp]
  rintro rfl
  rfl

/-- The nonempty compact set $\Pi_B(a)$ of metric projections of `a` onto a nonempty compact set
`B`. -/
def metricProj (a : X) (B : NonemptyCompacts X) : NonemptyCompacts X :=
  ⟨⟨metricProjSet a B, isCompact_metricProjSet a B.isCompact⟩,
    metricProjSet_nonempty a B.isCompact B.nonempty⟩

/-- Definitional unfolding of `SetValuedMap.metricProj`. -/
theorem metricProj_def (a : X) (B : NonemptyCompacts X) :
    metricProj a B =
      ⟨⟨metricProjSet a B, isCompact_metricProjSet a B.isCompact⟩,
        metricProjSet_nonempty a B.isCompact B.nonempty⟩ := rfl

@[simp, norm_cast]
theorem coe_metricProj (a : X) (B : NonemptyCompacts X) :
    (metricProj a B : Set X) = metricProjSet a B := rfl

@[simp, grind =]
theorem mem_metricProj_iff {a b : X} {B : NonemptyCompacts X} :
    b ∈ metricProj a B ↔ b ∈ B ∧ dist a b = Metric.infDist a B := Iff.rfl

/-- Every point of `metricProj a B` lies in `B`. -/
theorem metricProj_subset (a : X) (B : NonemptyCompacts X) : (metricProj a B : Set X) ⊆ B :=
  metricProjSet_subset a B

/-- Every point of `metricProj a B` attains `Metric.infDist a B`. -/
theorem dist_eq_infDist_of_mem_metricProj {a b : X} {B : NonemptyCompacts X}
    (hb : b ∈ metricProj a B) : dist a b = Metric.infDist a B := hb.2

/-- If `a ∈ B`, then the metric projection `metricProj a B` is the singleton `{a}`. -/
theorem metricProj_of_mem {a : X} {B : NonemptyCompacts X} (ha : a ∈ B) :
    metricProj a B = {a} :=
  NonemptyCompacts.ext (metricProjSet_of_mem ha)

@[simp]
theorem metricProj_singleton (a b : X) : metricProj a {b} = {b} :=
  NonemptyCompacts.ext (metricProjSet_singleton a b)

end MetricProj

section InteriorNonProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An interior point `y₀` of a set `A` in a real normed space cannot be a metric projection onto
`A` of any distinct point `y ≠ y₀`. -/
theorem notMem_metricProjSet_of_mem_interior {y₀ y : E} {A : Set E}
    (hy₀ : y₀ ∈ interior A) (hne : y ≠ y₀) : y₀ ∉ metricProjSet y A := by
  intro hy₀_proj
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  set d : ℝ := ‖y - y₀‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  set ε : ℝ := min d (r / 2)
  have hε_pos : 0 < ε := lt_min hd_pos (half_pos hr)
  have hε_le_d : ε ≤ d := min_le_left d (r / 2)
  have hε_lt_r : ε < r := (min_le_right d (r / 2)).trans_lt (half_lt_self hr)
  set z : E := y₀ + (ε / d) • (y - y₀)
  have hz_mem : z ∈ A := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε_pos hd_pos), div_mul_cancel₀ ε hd_pos.ne']
    exact hε_lt_r
  have hyz_sub : y - z = (1 - ε / d) • (y - y₀) := by
    dsimp only [z]
    rw [sub_smul, one_smul]
    abel
  have hcoeff_nonneg : 0 ≤ 1 - ε / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hε_le_d)
  have hyz_dist : dist y z = d - ε := by
    rw [dist_eq_norm, hyz_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg,
      sub_mul, one_mul, div_mul_cancel₀ ε hd_pos.ne']
  have hle : Metric.infDist y A ≤ dist y z := Metric.infDist_le_dist_of_mem hz_mem
  have heq : dist y y₀ = Metric.infDist y A := hy₀_proj.2
  rw [dist_eq_norm] at heq
  linarith

/-- An interior point `y₀` of a nonempty compact set `A` in a real normed space cannot belong to
`metricProj y A` for any `y ≠ y₀`. -/
theorem notMem_metricProj_of_mem_interior {y₀ y : E} {A : NonemptyCompacts E}
    (hy₀ : y₀ ∈ interior (A : Set E)) (hne : y ≠ y₀) : y₀ ∉ metricProj y A :=
  notMem_metricProjSet_of_mem_interior hy₀ hne

end InteriorNonProj

/-! ### Metric pairs and Hausdorff distance -/

section MetricPairs

variable {X : Type*} [MetricSpace X]

/-- The set $\Pi(A, B) = \{(a, b) \in A \times B \mid a \in \Pi_A(b) \text{ or } b \in \Pi_B(a)\}$
of metric pairs of two subsets `A` and `B` of a metric space. -/
def metricPairsSet (A B : Set X) : Set (X × X) :=
  {p ∈ A ×ˢ B | p.1 ∈ metricProjSet p.2 A ∨ p.2 ∈ metricProjSet p.1 B}

/-- Definitional unfolding of `SetValuedMap.metricPairsSet`. -/
theorem metricPairsSet_def (A B : Set X) :
    metricPairsSet A B = {p ∈ A ×ˢ B | p.1 ∈ metricProjSet p.2 A ∨ p.2 ∈ metricProjSet p.1 B} :=
  rfl

@[simp, grind =]
theorem mem_metricPairsSet_iff {A B : Set X} {p : X × X} :
    p ∈ metricPairsSet A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧
        (dist p.2 p.1 = Metric.infDist p.2 A ∨ dist p.1 p.2 = Metric.infDist p.1 B) := by
  simp only [metricPairsSet, mem_ofPred_eq, mem_prod, mem_metricProjSet_iff]
  tauto

/-- If `A` and `B` are compact subsets of a metric space, then `metricPairsSet A B` is compact. -/
theorem isCompact_metricPairsSet {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (metricPairsSet A B) := by
  have hS₁ : IsClosed {p : X × X | dist p.2 p.1 = Metric.infDist p.2 A} :=
    isClosed_eq (continuous_snd.dist continuous_fst)
      ((Metric.continuous_infDist_pt A).comp continuous_snd)
  have hS₂ : IsClosed {p : X × X | dist p.1 p.2 = Metric.infDist p.1 B} :=
    isClosed_eq (continuous_fst.dist continuous_snd)
      ((Metric.continuous_infDist_pt B).comp continuous_fst)
  have heq : metricPairsSet A B =
      (A ×ˢ B) ∩ ({p : X × X | dist p.2 p.1 = Metric.infDist p.2 A} ∪
        {p : X × X | dist p.1 p.2 = Metric.infDist p.1 B}) := by
    ext p
    simp [mem_metricPairsSet_iff, and_assoc]
  rw [heq]
  exact (hA.prod hB).inter_right (hS₁.union hS₂)

/-- If `A` is nonempty and `B` is nonempty and compact, then `metricPairsSet A B` is nonempty. -/
theorem metricPairsSet_nonempty {A B : Set X} (hAne : A.Nonempty) (hBc : IsCompact B)
    (hBne : B.Nonempty) : (metricPairsSet A B).Nonempty := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := metricProjSet_nonempty a hBc hBne
  exact ⟨(a, b), mem_metricPairsSet_iff.mpr ⟨ha, hb.1, Or.inr hb.2⟩⟩

/-- The nonempty compact set $\Pi(A, B)$ of metric pairs of two nonempty compact sets `A` and
`B`. -/
def metricPairs (A B : NonemptyCompacts X) : NonemptyCompacts (X × X) :=
  ⟨⟨metricPairsSet A B, isCompact_metricPairsSet A.isCompact B.isCompact⟩,
    metricPairsSet_nonempty A.nonempty B.isCompact B.nonempty⟩

/-- Definitional unfolding of `SetValuedMap.metricPairs`. -/
theorem metricPairs_def (A B : NonemptyCompacts X) :
    metricPairs A B =
      ⟨⟨metricPairsSet A B, isCompact_metricPairsSet A.isCompact B.isCompact⟩,
        metricPairsSet_nonempty A.nonempty B.isCompact B.nonempty⟩ := rfl

@[simp, norm_cast]
theorem coe_metricPairs (A B : NonemptyCompacts X) :
    (metricPairs A B : Set (X × X)) = metricPairsSet A B := rfl

@[simp, grind =]
theorem mem_metricPairs_iff {A B : NonemptyCompacts X} {p : X × X} :
    p ∈ metricPairs A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧
        (dist p.2 p.1 = Metric.infDist p.2 A ∨ dist p.1 p.2 = Metric.infDist p.1 B) :=
  mem_metricPairsSet_iff

/-- Characterization of `metricPairs A B` directly in terms of `metricProj`. -/
theorem mem_metricPairs_iff_metricProj {A B : NonemptyCompacts X} {p : X × X} :
    p ∈ metricPairs A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ (p.1 ∈ metricProj p.2 A ∨ p.2 ∈ metricProj p.1 B) := by
  simp only [mem_metricPairs_iff, mem_metricProj_iff]
  tauto

theorem swap_mem_metricPairs_iff {A B : NonemptyCompacts X} {p : X × X} :
    p.swap ∈ metricPairs A B ↔ p ∈ metricPairs B A := by
  simp only [mem_metricPairs_iff, Prod.fst_swap, Prod.snd_swap]
  tauto

/-- Every point `a ∈ A` appears as the first coordinate of at least one metric pair in
`metricPairs A B`. -/
theorem exists_right_mem_metricPairs {A B : NonemptyCompacts X} {a : X} (ha : a ∈ A) :
    ∃ b ∈ B, (a, b) ∈ metricPairs A B := by
  obtain ⟨b, hb⟩ := (metricProj a B).nonempty
  rw [coe_metricProj, mem_metricProjSet_iff] at hb
  exact ⟨b, hb.1, mem_metricPairs_iff.mpr ⟨ha, hb.1, Or.inr hb.2⟩⟩

/-- Every point `b ∈ B` appears as the second coordinate of at least one metric pair in
`metricPairs A B`. -/
theorem exists_left_mem_metricPairs {A B : NonemptyCompacts X} {b : X} (hb : b ∈ B) :
    ∃ a ∈ A, (a, b) ∈ metricPairs A B := by
  obtain ⟨a, ha⟩ := (metricProj b A).nonempty
  rw [coe_metricProj, mem_metricProjSet_iff] at ha
  exact ⟨a, ha.1, mem_metricPairs_iff.mpr ⟨ha.1, hb, Or.inl ha.2⟩⟩

theorem mem_metricPairs_self_iff {A : NonemptyCompacts X} {p : X × X} :
    p ∈ metricPairs A A ↔ p.1 ∈ A ∧ p.2 = p.1 := by
  rcases p with ⟨a, b⟩
  rw [mem_metricPairs_iff]
  refine ⟨fun ⟨ha, hb, h⟩ ↦ ⟨ha, ?_⟩, ?_⟩
  · rcases h with h | h
    · rw [Metric.infDist_zero_of_mem hb, dist_eq_zero] at h
      exact h
    · rw [Metric.infDist_zero_of_mem ha, dist_eq_zero] at h
      exact h.symm
  · rintro ⟨ha, rfl : b = a⟩
    exact ⟨ha, ha, Or.inl (by simp [Metric.infDist_zero_of_mem ha])⟩

theorem mem_metricPairs_singleton_left_iff {a : X} {B : NonemptyCompacts X} {p : X × X} :
    p ∈ metricPairs {a} B ↔ p.1 = a ∧ p.2 ∈ B := by
  rw [mem_metricPairs_iff]
  refine ⟨fun ⟨hp1, hp2, _⟩ ↦ ⟨hp1, hp2⟩, fun ⟨hp1, hp2⟩ ↦ ⟨hp1, hp2, Or.inl ?_⟩⟩
  rw [hp1]
  exact Metric.infDist_singleton.symm

theorem mem_metricPairs_singleton_right_iff {A : NonemptyCompacts X} {b : X} {p : X × X} :
    p ∈ metricPairs A {b} ↔ p.1 ∈ A ∧ p.2 = b := by
  rw [← swap_mem_metricPairs_iff, mem_metricPairs_singleton_left_iff, Prod.fst_swap, Prod.snd_swap,
    and_comm]

/-- For any `a : X`, the right slice `{b : X | (a, b) ∈ metricPairs A B}` is compact. -/
theorem isCompact_rightSlice_metricPairs (A B : NonemptyCompacts X) (a : X) :
    IsCompact {b : X | (a, b) ∈ metricPairs A B} := by
  have heq : {b : X | (a, b) ∈ metricPairs A B} =
      (B : Set X) ∩ (fun b : X ↦ (a, b)) ⁻¹' (metricPairs A B : Set (X × X)) := by
    ext b
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, SetLike.mem_coe]
    exact ⟨fun h ↦ ⟨(mem_metricPairs_iff.mp h).2.1, h⟩, fun h ↦ h.2⟩
  rw [heq]
  exact B.isCompact.inter_right
    ((metricPairs A B).isCompact.isClosed.preimage (continuous_const.prodMk continuous_id))

/-- For any `a ∈ A`, the right slice `{b : X | (a, b) ∈ metricPairs A B}` is nonempty. -/
theorem rightSlice_metricPairs_nonempty {A B : NonemptyCompacts X} {a : X} (ha : a ∈ A) :
    {b : X | (a, b) ∈ metricPairs A B}.Nonempty := by
  obtain ⟨b, _, hab⟩ := exists_right_mem_metricPairs (B := B) ha
  exact ⟨b, hab⟩

/-- Every metric pair `(a, b) ∈ metricPairs A B` has distance at most the Hausdorff distance
`dist A B`. -/
theorem dist_le_of_mem_metricPairs {A B : NonemptyCompacts X} {p : X × X}
    (hp : p ∈ metricPairs A B) : dist p.1 p.2 ≤ dist A B := by
  rcases mem_metricPairs_iff.mp hp with ⟨hp1, hp2, h | h⟩
  · rw [dist_comm, h, dist_comm A B, NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hp2 (edist_ne_top B A)
  · rw [h, NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hp1 (edist_ne_top A B)

/-- There exists a metric pair `p ∈ metricPairs A B` attaining the maximum pairwise distance on
`metricPairs A B`, and this maximum equals the Hausdorff distance `dist A B`. -/
theorem exists_mem_metricPairs_dist_eq (A B : NonemptyCompacts X) :
    ∃ p ∈ metricPairs A B,
      IsMaxOn (fun q : X × X ↦ dist q.1 q.2) (metricPairs A B) p ∧ dist p.1 p.2 = dist A B := by
  have hcont : Continuous (fun q : X × X ↦ dist q.1 q.2) := continuous_fst.dist continuous_snd
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (metricPairs A B).isCompact.exists_isMaxOn (metricPairs A B).nonempty hcont.continuousOn
  refine ⟨p, hp_mem, hp_max, le_antisymm (dist_le_of_mem_metricPairs hp_mem) ?_⟩
  rw [NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_infDist dist_nonneg (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨b, hb_proj⟩ := (metricProj a B).nonempty
    rw [coe_metricProj, mem_metricProjSet_iff] at hb_proj
    have hab : (a, b) ∈ (metricPairs A B : Set (X × X)) :=
      mem_metricPairsSet_iff.mpr ⟨ha, hb_proj.1, Or.inr hb_proj.2⟩
    exact hb_proj.2.symm.trans_le (hp_max hab)
  · obtain ⟨a, ha_proj⟩ := (metricProj b A).nonempty
    rw [coe_metricProj, mem_metricProjSet_iff] at ha_proj
    have hab : (a, b) ∈ (metricPairs A B : Set (X × X)) :=
      mem_metricPairsSet_iff.mpr ⟨ha_proj.1, hb, Or.inl ha_proj.2⟩
    calc
      Metric.infDist b A = dist b a := ha_proj.2.symm
      _ = dist a b := dist_comm b a
      _ ≤ dist p.1 p.2 := hp_max hab

/-- The Hausdorff distance between nonempty compact sets `A` and `B` equals the supremum of
`dist p.1 p.2` over all metric pairs `p ∈ metricPairs A B`. -/
theorem dist_eq_sSup_metricPairs (A B : NonemptyCompacts X) :
    dist A B = sSup ((fun p : X × X ↦ dist p.1 p.2) '' (metricPairs A B : Set (X × X))) := by
  obtain ⟨p, hp_mem, hp_max, hp_eq⟩ := exists_mem_metricPairs_dist_eq A B
  have hgreat :
      IsGreatest ((fun q : X × X ↦ dist q.1 q.2) '' (metricPairs A B : Set (X × X)))
        (dist p.1 p.2) :=
    ⟨mem_image_of_mem _ hp_mem, forall_mem_image.mpr hp_max⟩
  rw [← hp_eq, hgreat.csSup_eq]

end MetricPairs

section NormedMetricPairs

variable {E : Type*} [NormedAddCommGroup E]

/-- In a normed group, the Hausdorff distance between nonempty compact sets `A` and `B` equals the
supremum of `‖p.1 - p.2‖` over `p ∈ metricPairs A B`. -/
theorem hausdorffDist_eq_sSup_norm_sub_metricPairs (A B : NonemptyCompacts E) :
    Metric.hausdorffDist (A : Set E) B =
      sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) '' (metricPairs A B : Set (E × E))) := by
  simpa only [NonemptyCompacts.dist_eq, dist_eq_norm] using dist_eq_sSup_metricPairs A B

/-- In a normed group, there exists a metric pair `p ∈ metricPairs A B` maximizing `‖q.1 - q.2‖` on
`metricPairs A B` with value `Metric.hausdorffDist (A : Set E) B`. -/
theorem exists_mem_metricPairs_norm_sub_eq_hausdorffDist (A B : NonemptyCompacts E) :
    ∃ p ∈ metricPairs A B,
      IsMaxOn (fun q : E × E ↦ ‖q.1 - q.2‖) (metricPairs A B) p ∧
        ‖p.1 - p.2‖ = Metric.hausdorffDist (A : Set E) B := by
  simpa only [NonemptyCompacts.dist_eq, dist_eq_norm] using exists_mem_metricPairs_dist_eq A B

end NormedMetricPairs

/-! ### Hausdorff distance of indexed unions -/

section HausdorffUnion

variable {X : Type*} [MetricSpace X]

/-- The extended Hausdorff distance of indexed unions is bounded above by the supremum of the
componentwise extended Hausdorff distances. -/
theorem hausdorffEDist_iUnion_le {ι : Sort*} {A B : ι → Set X} :
    Metric.hausdorffEDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, Metric.hausdorffEDist (A i) (B i) :=
  Metric.hausdorffEDist_iUnion_le

/-- The extended Hausdorff distance of bounded indexed unions over a set `s` is at most the
supremum of the componentwise extended Hausdorff distances over `i ∈ s`. -/
theorem hausdorffEDist_biUnion_le {ι : Type*} {s : Set ι} {A B : ι → Set X} :
    Metric.hausdorffEDist (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤
      ⨆ i ∈ s, Metric.hausdorffEDist (A i) (B i) := by
  rw [biUnion_eq_iUnion, biUnion_eq_iUnion, iSup_subtype']
  exact Metric.hausdorffEDist_iUnion_le

/-- If `0 ≤ M` and every `i ∈ s` has finite `hausdorffEDist (A i) (B i)` with
`hausdorffDist (A i) (B i) ≤ M`, then `hausdorffDist (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤ M`. -/
theorem hausdorffDist_biUnion_le_of_forall_le {ι : Type*} {s : Set ι} {A B : ι → Set X} {M : ℝ}
    (hM : 0 ≤ M) (hfin : ∀ i ∈ s, Metric.hausdorffEDist (A i) (B i) ≠ ⊤)
    (hle : ∀ i ∈ s, Metric.hausdorffDist (A i) (B i) ≤ M) :
    Metric.hausdorffDist (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤ M := by
  refine ENNReal.toReal_le_of_le_ofReal hM (hausdorffEDist_biUnion_le.trans ?_)
  refine iSup₂_le fun i hi ↦ ?_
  rw [← ENNReal.ofReal_toReal (hfin i hi)]
  exact ENNReal.ofReal_le_ofReal (hle i hi)

/-- Over a nonempty index set `s`, if the componentwise extended Hausdorff distances are finite and
the componentwise Hausdorff distances are bounded above on `s`, then the Hausdorff distance of the
unions is bounded by the supremum over `s`. -/
theorem hausdorffDist_biUnion_le {ι : Type*} {s : Set ι} (hs : s.Nonempty) {A B : ι → Set X}
    (hfin : ∀ i ∈ s, Metric.hausdorffEDist (A i) (B i) ≠ ⊤)
    (hbdd : BddAbove ((fun i ↦ Metric.hausdorffDist (A i) (B i)) '' s)) :
    Metric.hausdorffDist (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ≤
      sSup ((fun i ↦ Metric.hausdorffDist (A i) (B i)) '' s) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hM : 0 ≤ sSup ((fun i ↦ Metric.hausdorffDist (A i) (B i)) '' s) :=
    Metric.hausdorffDist_nonneg.trans (le_csSup hbdd (mem_image_of_mem _ hi₀))
  exact hausdorffDist_biUnion_le_of_forall_le hM hfin fun i hi ↦
    le_csSup hbdd (mem_image_of_mem _ hi)

/-- Over a nonempty index type `ι`, if the componentwise extended Hausdorff distances are finite
and the componentwise Hausdorff distances are bounded above, then the Hausdorff distance of the
unions is at most `⨆ i, Metric.hausdorffDist (A i) (B i)`. -/
theorem hausdorffDist_iUnion_le {ι : Sort*} [Nonempty ι] {A B : ι → Set X}
    (hfin : ∀ i, Metric.hausdorffEDist (A i) (B i) ≠ ⊤)
    (hbdd : BddAbove (Set.range fun i ↦ Metric.hausdorffDist (A i) (B i))) :
    Metric.hausdorffDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, Metric.hausdorffDist (A i) (B i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ ⨆ i, Metric.hausdorffDist (A i) (B i) :=
    Metric.hausdorffDist_nonneg.trans (le_ciSup hbdd i₀)
  refine ENNReal.toReal_le_of_le_ofReal hM (hausdorffEDist_iUnion_le.trans ?_)
  refine iSup_le fun i ↦ ?_
  rw [← ENNReal.ofReal_toReal (hfin i)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)

end HausdorffUnion

/-! ### Minkowski operations, set norm, and Hausdorff scaling laws -/

section NormedGroupOps

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise Minkowski addition of nonempty compact subsets of a normed additive group. -/
instance instAddNonemptyCompacts : Add (NonemptyCompacts E) where
  add A B := ⟨⟨(A : Set E) + (B : Set E), A.isCompact.add B.isCompact⟩, A.nonempty.add B.nonempty⟩

@[simp, norm_cast]
theorem coe_add_nonemptyCompacts (A B : NonemptyCompacts E) :
    (↑(A + B) : Set E) = (A : Set E) + (B : Set E) := rfl

@[simp, grind =]
theorem mem_add_nonemptyCompacts_iff {A B : NonemptyCompacts E} {z : E} :
    z ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := Set.mem_add

@[simp]
theorem zero_add_nonemptyCompacts (A : NonemptyCompacts E) :
    ({0} : NonemptyCompacts E) + A = A :=
  NonemptyCompacts.ext (by simp)

@[simp]
theorem add_zero_nonemptyCompacts (A : NonemptyCompacts E) :
    A + ({0} : NonemptyCompacts E) = A :=
  NonemptyCompacts.ext (by simp)

@[simp]
theorem singleton_add_singleton (x y : E) :
    ({x} : NonemptyCompacts E) + {y} = {x + y} :=
  NonemptyCompacts.ext Set.singleton_add_singleton

/-- Minkowski addition on `NonemptyCompacts E` is commutative. -/
theorem add_comm_nonemptyCompacts (A B : NonemptyCompacts E) : A + B = B + A :=
  NonemptyCompacts.ext (add_comm (A : Set E) (B : Set E))

/-- Minkowski addition on `NonemptyCompacts E` is associative. -/
theorem add_assoc_nonemptyCompacts (A B C : NonemptyCompacts E) :
    A + B + C = A + (B + C) :=
  NonemptyCompacts.ext (add_assoc (A : Set E) (B : Set E) (C : Set E))

/-- The norm $\|A\| = \sup \{\|a\| \mid a \in A\}$ of a nonempty compact subset `A` of a normed
group. -/
def setNorm (A : NonemptyCompacts E) : ℝ :=
  sSup (norm '' (A : Set E))

/-- Definitional unfolding of `SetValuedMap.setNorm`. -/
theorem setNorm_def (A : NonemptyCompacts E) :
    setNorm A = sSup (norm '' (A : Set E)) := rfl

/-- Every element of `A` has norm bounded above by `setNorm A`. -/
theorem norm_le_setNorm_of_mem {A : NonemptyCompacts E} {a : E} (ha : a ∈ A) :
    ‖a‖ ≤ setNorm A :=
  le_csSup (A.isCompact.image continuous_norm).bddAbove (mem_image_of_mem norm ha)

/-- The set norm `setNorm A` is nonnegative. -/
theorem setNorm_nonneg (A : NonemptyCompacts E) : 0 ≤ setNorm A := by
  obtain ⟨a, ha⟩ := A.nonempty
  exact (norm_nonneg a).trans (norm_le_setNorm_of_mem ha)

/-- Upper bounds on `setNorm A` correspond to uniform norm bounds on all elements of `A`. -/
theorem setNorm_le_iff {A : NonemptyCompacts E} {M : ℝ} :
    setNorm A ≤ M ↔ ∀ a ∈ A, ‖a‖ ≤ M := by
  rw [setNorm_def, csSup_le_iff (A.isCompact.image continuous_norm).bddAbove
    (A.nonempty.image norm), forall_mem_image]
  exact ⟨fun h a ha ↦ h ha, fun h a ha ↦ h a ha⟩

/-- There exists an element `a ∈ A` attaining `setNorm A`. -/
theorem exists_mem_norm_eq_setNorm (A : NonemptyCompacts E) :
    ∃ a ∈ A, ‖a‖ = setNorm A := by
  obtain ⟨a, ha, hmax⟩ := A.isCompact.exists_isMaxOn A.nonempty continuous_norm.continuousOn
  have hgreat : IsGreatest (norm '' (A : Set E)) ‖a‖ :=
    ⟨mem_image_of_mem norm ha, forall_mem_image.mpr hmax⟩
  exact ⟨a, ha, hgreat.csSup_eq.symm⟩

@[simp]
theorem setNorm_singleton (x : E) : setNorm {x} = ‖x‖ := by
  simp [setNorm_def]

/-- The set norm `setNorm A` coincides with the Hausdorff distance `dist A {0}` to `{0}`. -/
theorem setNorm_eq_dist_singleton_zero (A : NonemptyCompacts E) :
    setNorm A = dist A {0} := by
  rw [dist_eq_sSup_metricPairs, setNorm_def]
  congr 1
  ext r
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a, 0), mem_metricPairs_singleton_right_iff.mpr ⟨ha, rfl⟩, by simp⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rcases mem_metricPairs_singleton_right_iff.mp hab with ⟨ha, rfl⟩
    exact ⟨a, ha, by simp⟩

/-- Translation by a singleton `{x}` preserves Hausdorff distance on arbitrary subsets of a normed
group. -/
theorem hausdorffDist_singleton_add (x : E) (A B : Set E) :
    Metric.hausdorffDist (({x} : Set E) + A) (({x} : Set E) + B) = Metric.hausdorffDist A B := by
  rw [Set.singleton_add, Set.singleton_add, Metric.hausdorffDist_image (isometry_add_left x)]

/-- Translation by a singleton `{x}` preserves Hausdorff distance on `NonemptyCompacts E`. -/
@[simp]
theorem dist_singleton_add (x : E) (A B : NonemptyCompacts E) :
    dist ({x} + A) ({x} + B) = dist A B :=
  hausdorffDist_singleton_add x A B

end NormedGroupOps

section NormedSpaceOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise real scalar dilation of a nonempty compact subset of a real normed space. -/
instance instSMulNonemptyCompacts : SMul ℝ (NonemptyCompacts E) where
  smul c A := ⟨⟨c • (A : Set E), A.isCompact.smul c⟩, A.nonempty.smul_set⟩

@[simp, norm_cast]
theorem coe_smul_nonemptyCompacts (c : ℝ) (A : NonemptyCompacts E) :
    (↑(c • A) : Set E) = c • (A : Set E) := rfl

@[simp, grind =]
theorem mem_smul_nonemptyCompacts_iff {c : ℝ} {A : NonemptyCompacts E} {y : E} :
    y ∈ c • A ↔ ∃ a ∈ A, c • a = y := Set.mem_smul_set

@[simp]
theorem zero_smul_nonemptyCompacts (A : NonemptyCompacts E) :
    (0 : ℝ) • A = {0} :=
  NonemptyCompacts.ext (Set.zero_smul_set A.nonempty)

@[simp]
theorem one_smul_nonemptyCompacts (A : NonemptyCompacts E) :
    (1 : ℝ) • A = A :=
  NonemptyCompacts.ext (one_smul ℝ (A : Set E))

/-- Scalar multiplication on `NonemptyCompacts E` is associative with real multiplication. -/
theorem mul_smul_nonemptyCompacts (c d : ℝ) (A : NonemptyCompacts E) :
    (c * d) • A = c • (d • A) :=
  NonemptyCompacts.ext (mul_smul c d (A : Set E))

@[simp]
theorem smul_singleton_nonemptyCompacts (c : ℝ) (x : E) :
    c • ({x} : NonemptyCompacts E) = {c • x} :=
  NonemptyCompacts.ext Set.smul_set_singleton

/-- The linear Minkowski combination $\lambda A + \mu B$ of two nonempty compact sets `A` and
`B`. -/
def minkowskiLinearComb (c d : ℝ) (A B : NonemptyCompacts E) : NonemptyCompacts E :=
  c • A + d • B

/-- Definitional unfolding of `SetValuedMap.minkowskiLinearComb`. -/
theorem minkowskiLinearComb_def (c d : ℝ) (A B : NonemptyCompacts E) :
    minkowskiLinearComb c d A B = c • A + d • B := rfl

@[simp, norm_cast]
theorem coe_minkowskiLinearComb (c d : ℝ) (A B : NonemptyCompacts E) :
    (minkowskiLinearComb c d A B : Set E) = c • (A : Set E) + d • (B : Set E) := rfl

@[simp, grind =]
theorem mem_minkowskiLinearComb_iff {c d : ℝ} {A B : NonemptyCompacts E} {z : E} :
    z ∈ minkowskiLinearComb c d A B ↔ ∃ a ∈ A, ∃ b ∈ B, c • a + d • b = z := by
  simp only [minkowskiLinearComb_def, mem_add_nonemptyCompacts_iff, mem_smul_nonemptyCompacts_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨c • a, ⟨a, ha, rfl⟩, d • b, ⟨b, hb, rfl⟩, rfl⟩

private lemma infDist_smul_le_mul_hausdorffDist {c : ℝ} (hc : c ≠ 0) {A B : Set E}
    (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) {x : E} (hx : x ∈ c • A) :
    Metric.infDist x (c • B) ≤ |c| * Metric.hausdorffDist A B := by
  rcases hx with ⟨a, ha, rfl⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Metric.infDist a B < Metric.hausdorffDist A B + ε / |c| :=
    (Metric.infDist_le_hausdorffDist_of_mem ha hfin).trans_lt
      (lt_add_of_pos_right _ (div_pos hε hc_pos))
  obtain ⟨b, hb, hab⟩ := (Metric.infDist_lt_iff hBne).mp hlt
  calc
    Metric.infDist (c • a) (c • B) ≤ dist (c • a) (c • b) :=
      Metric.infDist_le_dist_of_mem (Set.smul_mem_smul_set hb)
    _ = |c| * dist a b := by rw [dist_smul₀, Real.norm_eq_abs]
    _ ≤ |c| * (Metric.hausdorffDist A B + ε / |c|) :=
      mul_le_mul_of_nonneg_left hab.le (abs_nonneg c)
    _ = |c| * Metric.hausdorffDist A B + ε := by rw [mul_add, mul_div_cancel₀ ε hc_pos.ne']

private lemma hausdorffDist_smul_le_of_nonempty_of_isBounded (c : ℝ) {A B : Set E}
    (hAne : A.Nonempty) (hAb : Bornology.IsBounded A) (hBne : B.Nonempty)
    (hBb : Bornology.IsBounded B) :
    Metric.hausdorffDist (c • A) (c • B) ≤ |c| * Metric.hausdorffDist A B := by
  by_cases hc : c = 0
  · subst hc
    rw [Set.zero_smul_set hAne, Set.zero_smul_set hBne, abs_zero, zero_mul,
      Metric.hausdorffDist_self_zero]
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAb hBb
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  refine Metric.hausdorffDist_le_of_infDist
    (mul_nonneg (abs_nonneg c) Metric.hausdorffDist_nonneg)
    (fun _ hx ↦ infDist_smul_le_mul_hausdorffDist hc hBne hfin hx)
    (fun _ hy ↦ ?_)
  rw [Metric.hausdorffDist_comm]
  exact infDist_smul_le_mul_hausdorffDist hc hAne hfin' hy

/-- For nonempty bounded subsets `A` and `B` of a real normed space, scalar dilation scales
Hausdorff distance by `|c|`. -/
theorem hausdorffDist_smul_of_nonempty_of_isBounded (c : ℝ) {A B : Set E}
    (hAne : A.Nonempty) (hAb : Bornology.IsBounded A) (hBne : B.Nonempty)
    (hBb : Bornology.IsBounded B) :
    Metric.hausdorffDist (c • A) (c • B) = |c| * Metric.hausdorffDist A B := by
  refine le_antisymm (hausdorffDist_smul_le_of_nonempty_of_isBounded c hAne hAb hBne hBb) ?_
  by_cases hc : c = 0
  · subst hc
    rw [Set.zero_smul_set hAne, Set.zero_smul_set hBne, abs_zero, zero_mul,
      Metric.hausdorffDist_self_zero]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hinv := hausdorffDist_smul_le_of_nonempty_of_isBounded c⁻¹
      hAne.smul_set (hAb.smul₀ c) hBne.smul_set (hBb.smul₀ c)
    rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc, abs_inv, inv_mul_eq_div,
      le_div_iff₀' hc_pos] at hinv
    exact hinv

/-- Scalar dilation scales the Hausdorff distance on `NonemptyCompacts E` by `|c|`. -/
@[simp]
theorem dist_smul_nonemptyCompacts (c : ℝ) (A B : NonemptyCompacts E) :
    dist (c • A) (c • B) = |c| * dist A B :=
  hausdorffDist_smul_of_nonempty_of_isBounded c
    A.nonempty A.isCompact.isBounded B.nonempty B.isCompact.isBounded

/-- Scalar dilation scales the set norm by `|c|`. -/
@[simp]
theorem setNorm_smul (c : ℝ) (A : NonemptyCompacts E) :
    setNorm (c • A) = |c| * setNorm A := by
  rw [setNorm_eq_dist_singleton_zero, setNorm_eq_dist_singleton_zero, ← dist_smul_nonemptyCompacts,
    smul_singleton_nonemptyCompacts, smul_zero]

/-- Distance from a scaled point `c • a` to a scaled nonempty compact set `c • B` scales by `|c|`.
-/
theorem infDist_smul_nonemptyCompacts (c : ℝ) (a : E) (B : NonemptyCompacts E) :
    Metric.infDist (c • a) (c • (B : Set E)) = |c| * Metric.infDist a B := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, Set.zero_smul_set B.nonempty, abs_zero, zero_mul, ← Set.singleton_zero,
      Metric.infDist_singleton, dist_self]
  · obtain ⟨b₀, hb₀⟩ := (metricProj a B).nonempty
    rw [coe_metricProj, mem_metricProjSet_iff] at hb₀
    refine le_antisymm ?_ ?_
    · calc
        Metric.infDist (c • a) (c • (B : Set E)) ≤ dist (c • a) (c • b₀) :=
          Metric.infDist_le_dist_of_mem (Set.smul_mem_smul_set hb₀.1)
        _ = |c| * dist a b₀ := by rw [dist_smul₀, Real.norm_eq_abs]
        _ = |c| * Metric.infDist a B := by rw [hb₀.2]
    · rw [Metric.le_infDist B.nonempty.smul_set]
      rintro _ ⟨b, hb, rfl⟩
      rw [dist_smul₀, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hb) (abs_nonneg c)

/-- Metric projection commutes with real scalar multiplication on `NonemptyCompacts E`. -/
theorem metricProj_smul (c : ℝ) (a : E) (B : NonemptyCompacts E) :
    metricProj (c • a) (c • B) = c • metricProj a B := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine SetLike.ext fun y ↦ ?_
    simp only [mem_metricProj_iff, mem_smul_nonemptyCompacts_iff, coe_smul_nonemptyCompacts,
      infDist_smul_nonemptyCompacts]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hdist⟩
      rw [dist_smul₀, Real.norm_eq_abs, mul_eq_mul_left_iff, or_iff_left hc_pos.ne'] at hdist
      exact ⟨b, ⟨hb, hdist⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hdist⟩, rfl⟩
      refine ⟨⟨b, hb, rfl⟩, ?_⟩
      rw [dist_smul₀, Real.norm_eq_abs, hdist]

end NormedSpaceOps

/-! ### Metric chains, metric linear combinations, metric differences, and Artstein combinations -/

section MetricChains

variable {X : Type*} [MetricSpace X]

/-- The set $\mathrm{CH}(A_0, \ldots, A_m)$ of metric chains of a finite family of `(m + 1)` sets
`A : Fin (m + 1) → Set X`. -/
def metricChainsSet (m : ℕ) (A : Fin (m + 1) → Set X) : Set (Fin (m + 1) → X) :=
  {a | (∀ i, a i ∈ A i) ∧
    ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ)}

/-- Definitional unfolding of `SetValuedMap.metricChainsSet`. -/
theorem metricChainsSet_def (m : ℕ) (A : Fin (m + 1) → Set X) :
    metricChainsSet m A =
      {a | (∀ i, a i ∈ A i) ∧
        ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ)} := rfl

@[simp, grind =]
theorem mem_metricChainsSet_iff {m : ℕ} {A : Fin (m + 1) → Set X} {a : Fin (m + 1) → X} :
    a ∈ metricChainsSet m A ↔
      (∀ i, a i ∈ A i) ∧
        ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ) :=
  Iff.rfl

/-- If each `A i` is compact, then `metricChainsSet m A` is compact in `Fin (m + 1) → X`. -/
theorem isCompact_metricChainsSet (m : ℕ) {A : Fin (m + 1) → Set X}
    (hA : ∀ i, IsCompact (A i)) : IsCompact (metricChainsSet m A) := by
  have hcl : IsClosed
      {a : Fin (m + 1) → X |
        ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ)} := by
    have heq :
        {a : Fin (m + 1) → X |
          ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ)} =
          ⋂ i : Fin m,
            (fun a : Fin (m + 1) → X ↦ (a i.castSucc, a i.succ)) ⁻¹'
              metricPairsSet (A i.castSucc) (A i.succ) := by
      ext a
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      (isCompact_metricPairsSet (hA i.castSucc) (hA i.succ)).isClosed.preimage
        ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ))
  have hset : metricChainsSet m A =
      Set.univ.pi A ∩
        {a : Fin (m + 1) → X |
          ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairsSet (A i.castSucc) (A i.succ)} := by
    ext a
    simp [mem_metricChainsSet_iff]
  rw [hset]
  exact (isCompact_univ_pi hA).inter_right hcl

private lemma snoc_mem_metricChainsSet {m : ℕ} {A : Fin (m + 2) → Set X}
    {a' : Fin (m + 1) → X} (ha' : a' ∈ metricChainsSet m (fun i ↦ A i.castSucc))
    {y : X} (hy : y ∈ A (Fin.last (m + 1)))
    (hpair : (a' (Fin.last m), y) ∈
      metricPairsSet (A (Fin.last m).castSucc) (A (Fin.last (m + 1)))) :
    Fin.snoc a' y ∈ metricChainsSet (m + 1) A := by
  rw [mem_metricChainsSet_iff] at ha' ⊢
  refine ⟨fun i ↦ Fin.lastCases (by simpa only [Fin.snoc_last] using hy)
    (fun j ↦ by simpa only [Fin.snoc_castSucc] using ha'.1 j) i,
    fun i ↦ Fin.lastCases
      (by simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hpair)
      (fun j ↦ by simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using ha'.2 j) i⟩

/-- Every point `x ∈ A k` of a family of nonempty compact sets `A` extends to a metric chain
`a ∈ metricChainsSet m A` satisfying `a k = x`. -/
theorem exists_mem_metricChainsSet_apply_eq (m : ℕ) {A : Fin (m + 1) → Set X}
    (hAc : ∀ i, IsCompact (A i)) (hAne : ∀ i, (A i).Nonempty) (k : Fin (m + 1)) {x : X}
    (hx : x ∈ A k) : ∃ a ∈ metricChainsSet m A, a k = x := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ ↦ x, ?_, rfl⟩
    rw [mem_metricChainsSet_iff]
    exact ⟨fun i ↦ by rwa [Fin.eq_zero i, ← Fin.eq_zero k], fun i ↦ i.elim0⟩
  | succ m ih =>
    revert hx
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · intro hx_last
      obtain ⟨z, hz⟩ := metricProjSet_nonempty x (hAc (Fin.last m).castSucc)
        (hAne (Fin.last m).castSucc)
      obtain ⟨a', ha', ha'_last⟩ :=
        ih (fun i ↦ hAc i.castSucc) (fun i ↦ hAne i.castSucc) (Fin.last m) hz.1
      have hpair : (a' (Fin.last m), x) ∈
          metricPairsSet (A (Fin.last m).castSucc) (A (Fin.last (m + 1))) := by
        rw [ha'_last, mem_metricPairsSet_iff]
        exact ⟨hz.1, hx_last, Or.inl hz.2⟩
      exact ⟨Fin.snoc a' x, snoc_mem_metricChainsSet ha' hx_last hpair, Fin.snoc_last _ _⟩
    · intro hx_cast
      obtain ⟨a', ha', ha'_eq⟩ :=
        ih (fun i ↦ hAc i.castSucc) (fun i ↦ hAne i.castSucc) k' hx_cast
      obtain ⟨y, hy⟩ := metricProjSet_nonempty (a' (Fin.last m)) (hAc (Fin.last (m + 1)))
        (hAne (Fin.last (m + 1)))
      have hpair : (a' (Fin.last m), y) ∈
          metricPairsSet (A (Fin.last m).castSucc) (A (Fin.last (m + 1))) := by
        rw [mem_metricPairsSet_iff]
        exact ⟨ha'.1 (Fin.last m), hy.1, Or.inr hy.2⟩
      exact ⟨Fin.snoc a' y, snoc_mem_metricChainsSet ha' hy.1 hpair,
        by rw [Fin.snoc_castSucc, ha'_eq]⟩

/-- If each `A i` is nonempty and compact, then `metricChainsSet m A` is nonempty. -/
theorem metricChainsSet_nonempty (m : ℕ) {A : Fin (m + 1) → Set X}
    (hAc : ∀ i, IsCompact (A i)) (hAne : ∀ i, (A i).Nonempty) :
    (metricChainsSet m A).Nonempty := by
  obtain ⟨x, hx⟩ := hAne 0
  obtain ⟨a, ha, -⟩ := exists_mem_metricChainsSet_apply_eq m hAc hAne 0 hx
  exact ⟨a, ha⟩

/-- The nonempty compact set $\mathrm{CH}(A_0, \ldots, A_m)$ of metric chains of `(m + 1)` nonempty
compact sets `A : Fin (m + 1) → NonemptyCompacts X`. -/
def metricChains (m : ℕ) (A : Fin (m + 1) → NonemptyCompacts X) :
    NonemptyCompacts (Fin (m + 1) → X) :=
  ⟨⟨metricChainsSet m (fun i ↦ A i), isCompact_metricChainsSet m fun i ↦ (A i).isCompact⟩,
    metricChainsSet_nonempty m (fun i ↦ (A i).isCompact) (fun i ↦ (A i).nonempty)⟩

/-- Definitional unfolding of `SetValuedMap.metricChains`. -/
theorem metricChains_def (m : ℕ) (A : Fin (m + 1) → NonemptyCompacts X) :
    metricChains m A =
      ⟨⟨metricChainsSet m (fun i ↦ A i), isCompact_metricChainsSet m fun i ↦ (A i).isCompact⟩,
        metricChainsSet_nonempty m (fun i ↦ (A i).isCompact) (fun i ↦ (A i).nonempty)⟩ := rfl

@[simp, norm_cast]
theorem coe_metricChains (m : ℕ) (A : Fin (m + 1) → NonemptyCompacts X) :
    (metricChains m A : Set (Fin (m + 1) → X)) = metricChainsSet m (fun i ↦ A i) := rfl

@[simp, grind =]
theorem mem_metricChains_iff {m : ℕ} {A : Fin (m + 1) → NonemptyCompacts X}
    {a : Fin (m + 1) → X} :
    a ∈ metricChains m A ↔
      (∀ i, a i ∈ A i) ∧
        ∀ i : Fin m, (a i.castSucc, a i.succ) ∈ metricPairs (A i.castSucc) (A i.succ) :=
  Iff.rfl

theorem mem_metricChains_zero_iff {A : Fin 1 → NonemptyCompacts X} {a : Fin 1 → X} :
    a ∈ metricChains 0 A ↔ a 0 ∈ A 0 := by
  rw [mem_metricChains_iff, Fin.forall_fin_one]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ i.elim0⟩⟩

theorem mem_metricChains_one_iff {A : Fin 2 → NonemptyCompacts X} {a : Fin 2 → X} :
    a ∈ metricChains 1 A ↔ (a 0, a 1) ∈ metricPairs (A 0) (A 1) := by
  rw [mem_metricChains_iff, Fin.forall_fin_two, Fin.forall_fin_one]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases mem_metricPairs_iff.mp h with ⟨h0, h1, -⟩
  exact ⟨h0, h1⟩

/-- Every element `x ∈ A k` belongs to at least one metric chain `a ∈ metricChains m A` with
`a k = x`. -/
theorem exists_mem_metricChains_apply_eq (m : ℕ) (A : Fin (m + 1) → NonemptyCompacts X)
    (k : Fin (m + 1)) {x : X} (hx : x ∈ A k) :
    ∃ a ∈ metricChains m A, a k = x :=
  exists_mem_metricChainsSet_apply_eq m (fun i ↦ (A i).isCompact) (fun i ↦ (A i).nonempty) k hx

end MetricChains

section MetricDiffNormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- The metric difference $A \ominus B = \{a - b \mid (a, b) \in \Pi(A, B)\}$ of two subsets `A`
and `B` of a normed group. -/
def metricDiffSet (A B : Set E) : Set E :=
  (fun p : E × E ↦ p.1 - p.2) '' metricPairsSet A B

/-- Definitional unfolding of `SetValuedMap.metricDiffSet`. -/
theorem metricDiffSet_def (A B : Set E) :
    metricDiffSet A B = (fun p : E × E ↦ p.1 - p.2) '' metricPairsSet A B := rfl

@[simp, grind =]
theorem mem_metricDiffSet_iff {A B : Set E} {x : E} :
    x ∈ metricDiffSet A B ↔ ∃ p ∈ metricPairsSet A B, p.1 - p.2 = x := Iff.rfl

/-- If `A` and `B` are compact, then `metricDiffSet A B` is compact. -/
theorem isCompact_metricDiffSet {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (metricDiffSet A B) :=
  (isCompact_metricPairsSet hA hB).image (continuous_fst.sub continuous_snd)

/-- The metric difference $A \ominus B = \{a - b \mid (a, b) \in \Pi(A, B)\}$ of two nonempty
compact subsets `A` and `B` of a normed group. -/
def metricDiff (A B : NonemptyCompacts E) : NonemptyCompacts E :=
  ⟨⟨metricDiffSet A B, isCompact_metricDiffSet A.isCompact B.isCompact⟩,
    (metricPairs A B).nonempty.image (fun p : E × E ↦ p.1 - p.2)⟩

/-- Definitional unfolding of `SetValuedMap.metricDiff`. -/
theorem metricDiff_def (A B : NonemptyCompacts E) :
    metricDiff A B =
      ⟨⟨metricDiffSet A B, isCompact_metricDiffSet A.isCompact B.isCompact⟩,
        (metricPairs A B).nonempty.image (fun p : E × E ↦ p.1 - p.2)⟩ := rfl

@[simp, norm_cast]
theorem coe_metricDiff (A B : NonemptyCompacts E) :
    (metricDiff A B : Set E) = metricDiffSet A B := rfl

@[simp, grind =]
theorem mem_metricDiff_iff {A B : NonemptyCompacts E} {x : E} :
    x ∈ metricDiff A B ↔ ∃ p ∈ metricPairs A B, p.1 - p.2 = x := Iff.rfl

/-- The set norm of the metric difference `metricDiff A B` equals the Hausdorff distance `dist A B`.
-/
@[simp]
theorem setNorm_metricDiff (A B : NonemptyCompacts E) :
    setNorm (metricDiff A B) = dist A B := by
  rw [setNorm_def, coe_metricDiff, metricDiffSet_def, Set.image_image, dist_eq_sSup_metricPairs,
    coe_metricPairs]
  simp_rw [dist_eq_norm]

end MetricDiffNormedGroup

section MetricLinearComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric linear combination $\bigoplus_{i=0}^m c_i A_i$ at the `Set` level, formed by summing
$\sum_{i=0}^m c_i a_i$ over all metric chains in $\mathrm{CH}(A_0, \ldots, A_m)$. -/
def metricLinearCombSet (m : ℕ) (c : Fin (m + 1) → ℝ) (A : Fin (m + 1) → Set E) : Set E :=
  (fun a : Fin (m + 1) → E ↦ ∑ i, c i • a i) '' metricChainsSet m A

/-- Definitional unfolding of `SetValuedMap.metricLinearCombSet`. -/
theorem metricLinearCombSet_def (m : ℕ) (c : Fin (m + 1) → ℝ) (A : Fin (m + 1) → Set E) :
    metricLinearCombSet m c A =
      (fun a : Fin (m + 1) → E ↦ ∑ i, c i • a i) '' metricChainsSet m A := rfl

@[simp, grind =]
theorem mem_metricLinearCombSet_iff {m : ℕ} {c : Fin (m + 1) → ℝ} {A : Fin (m + 1) → Set E}
    {x : E} :
    x ∈ metricLinearCombSet m c A ↔ ∃ a ∈ metricChainsSet m A, ∑ i, c i • a i = x := Iff.rfl

/-- If each `A i` is compact, then the metric linear combination `metricLinearCombSet m c A` is
compact. -/
theorem isCompact_metricLinearCombSet (m : ℕ) (c : Fin (m + 1) → ℝ) {A : Fin (m + 1) → Set E}
    (hA : ∀ i, IsCompact (A i)) : IsCompact (metricLinearCombSet m c A) :=
  (isCompact_metricChainsSet m hA).image (by fun_prop)

/-- If each `A i` is nonempty and compact, then `metricLinearCombSet m c A` is nonempty. -/
theorem metricLinearCombSet_nonempty (m : ℕ) (c : Fin (m + 1) → ℝ) {A : Fin (m + 1) → Set E}
    (hAc : ∀ i, IsCompact (A i)) (hAne : ∀ i, (A i).Nonempty) :
    (metricLinearCombSet m c A).Nonempty :=
  (metricChainsSet_nonempty m hAc hAne).image _

/-- The nonempty compact metric linear combination $\bigoplus_{i=0}^m c_i A_i$ of `(m + 1)`
nonempty compact sets `A : Fin (m + 1) → NonemptyCompacts E`. -/
def metricLinearComb (m : ℕ) (c : Fin (m + 1) → ℝ) (A : Fin (m + 1) → NonemptyCompacts E) :
    NonemptyCompacts E :=
  ⟨⟨metricLinearCombSet m c (fun i ↦ A i),
      isCompact_metricLinearCombSet m c fun i ↦ (A i).isCompact⟩,
    metricLinearCombSet_nonempty m c (fun i ↦ (A i).isCompact) (fun i ↦ (A i).nonempty)⟩

/-- Definitional unfolding of `SetValuedMap.metricLinearComb`. -/
theorem metricLinearComb_def (m : ℕ) (c : Fin (m + 1) → ℝ)
    (A : Fin (m + 1) → NonemptyCompacts E) :
    metricLinearComb m c A =
      ⟨⟨metricLinearCombSet m c (fun i ↦ A i),
          isCompact_metricLinearCombSet m c fun i ↦ (A i).isCompact⟩,
        metricLinearCombSet_nonempty m c (fun i ↦ (A i).isCompact) (fun i ↦ (A i).nonempty)⟩ :=
  rfl

@[simp, norm_cast]
theorem coe_metricLinearComb (m : ℕ) (c : Fin (m + 1) → ℝ)
    (A : Fin (m + 1) → NonemptyCompacts E) :
    (metricLinearComb m c A : Set E) = metricLinearCombSet m c (fun i ↦ A i) := rfl

@[simp, grind =]
theorem mem_metricLinearComb_iff {m : ℕ} {c : Fin (m + 1) → ℝ}
    {A : Fin (m + 1) → NonemptyCompacts E} {x : E} :
    x ∈ metricLinearComb m c A ↔ ∃ a ∈ metricChains m A, ∑ i, c i • a i = x := Iff.rfl

/-- The metric difference $A \ominus B$ coincides with the two-term metric linear combination
`metricLinearComb 1 ![1, -1] ![A, B]`. -/
theorem metricDiff_eq_metricLinearComb (A B : NonemptyCompacts E) :
    metricDiff A B = metricLinearComb 1 ![1, -1] ![A, B] := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_metricDiff_iff, mem_metricLinearComb_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    refine ⟨![a, b], (mem_metricChains_one_iff (A := ![A, B])).mpr hab, ?_⟩
    rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  · rintro ⟨f, hf, rfl⟩
    have hpair : (f 0, f 1) ∈ metricPairs A B := (mem_metricChains_one_iff (A := ![A, B])).mp hf
    refine ⟨(f 0, f 1), hpair, ?_⟩
    rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]

/-- Scaling the metric difference `metricDiff A B` by `-1` reverses the arguments to
`metricDiff B A`. -/
theorem neg_one_smul_metricDiff (A B : NonemptyCompacts E) :
    (-1 : ℝ) • metricDiff A B = metricDiff B A := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_smul_nonemptyCompacts_iff, mem_metricDiff_iff, neg_one_smul]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.swap, swap_mem_metricPairs_iff.mpr hp, by simp [neg_sub]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2 - q.1, ⟨q.swap, swap_mem_metricPairs_iff.mpr hq, rfl⟩, by simp [neg_sub]⟩

/-- Metric pairs of scaled nonempty compact sets `c • A` and `c • B` are the scaled images of
`metricPairs A B`. -/
theorem metricPairs_smul (c : ℝ) (A B : NonemptyCompacts E) :
    metricPairs (c • A) (c • B) = c • metricPairs A B := by
  by_cases hc : c = 0
  · subst hc
    refine SetLike.ext fun ⟨u, v⟩ ↦ ?_
    simp only [zero_smul_nonemptyCompacts, mem_metricPairs_singleton_left_iff,
      NonemptyCompacts.mem_singleton, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  · refine SetLike.ext fun p ↦ ?_
    simp only [mem_metricPairs_iff_metricProj, mem_smul_nonemptyCompacts_iff]
    constructor
    · rintro ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩, hproj⟩
      have hp : p = (c • a, c • b) := Prod.ext ha_eq.symm hb_eq.symm
      rw [hp] at hproj ⊢
      simp only [metricProj_smul, mem_smul_nonemptyCompacts_iff, smul_right_inj hc,
        exists_eq_right] at hproj
      exact ⟨(a, b), ⟨ha, hb, hproj⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hproj⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
      change c • a ∈ metricProj (c • b) (c • A) ∨ c • b ∈ metricProj (c • a) (c • B)
      simp only [metricProj_smul, mem_smul_nonemptyCompacts_iff]
      rcases hproj with ha_proj | hb_proj
      · exact Or.inl ⟨a, ha_proj, rfl⟩
      · exact Or.inr ⟨b, hb_proj, rfl⟩

/-- Scalar multiplication commutes with `metricDiff`: `c • (A ⊖ B) = (c • A) ⊖ (c • B)`. -/
theorem smul_metricDiff_comm (c : ℝ) (A B : NonemptyCompacts E) :
    c • metricDiff A B = metricDiff (c • A) (c • B) := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_smul_nonemptyCompacts_iff, mem_metricDiff_iff, metricPairs_smul]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨c • p, ⟨p, hp, rfl⟩, (smul_sub c p.1 p.2).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.1 - p.2, ⟨p, hp, rfl⟩, smul_sub c p.1 p.2⟩

/-- The binary metric linear combination `c₀ A ⊕ c₁ B` of two nonempty compact sets, specializing
for `c₀, c₁ ∈ [0, 1]` with `c₀ + c₁ = 1` to Artstein's binary metric average. -/
def artsteinComb (c₀ c₁ : ℝ) (A B : NonemptyCompacts E) : NonemptyCompacts E :=
  metricLinearComb 1 ![c₀, c₁] ![A, B]

/-- Definitional unfolding of `SetValuedMap.artsteinComb`. -/
theorem artsteinComb_def (c₀ c₁ : ℝ) (A B : NonemptyCompacts E) :
    artsteinComb c₀ c₁ A B = metricLinearComb 1 ![c₀, c₁] ![A, B] := rfl

@[simp, grind =]
theorem mem_artsteinComb_iff {c₀ c₁ : ℝ} {A B : NonemptyCompacts E} {x : E} :
    x ∈ artsteinComb c₀ c₁ A B ↔ ∃ p ∈ metricPairs A B, c₀ • p.1 + c₁ • p.2 = x := by
  rw [artsteinComb_def, mem_metricLinearComb_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hpair : (f 0, f 1) ∈ metricPairs A B := (mem_metricChains_one_iff (A := ![A, B])).mp hf
    refine ⟨(f 0, f 1), hpair, ?_⟩
    rw [Fin.sum_univ_two]
    rfl
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    refine ⟨![a, b], (mem_metricChains_one_iff (A := ![A, B])).mpr hab, ?_⟩
    rw [Fin.sum_univ_two]
    rfl

@[simp, norm_cast]
theorem coe_artsteinComb (c₀ c₁ : ℝ) (A B : NonemptyCompacts E) :
    (artsteinComb c₀ c₁ A B : Set E) =
      (fun p : E × E ↦ c₀ • p.1 + c₁ • p.2) '' (metricPairs A B : Set (E × E)) := by
  ext x
  simp [mem_artsteinComb_iff]

/-- Symmetry of `artsteinComb` upon swapping weights and sets. -/
theorem artsteinComb_comm (c₀ c₁ : ℝ) (A B : NonemptyCompacts E) :
    artsteinComb c₀ c₁ A B = artsteinComb c₁ c₀ B A := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_artsteinComb_iff]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p.swap, swap_mem_metricPairs_iff.mpr hp, by simpa [add_comm] using h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨q.swap, swap_mem_metricPairs_iff.mpr hq, by simpa [add_comm] using h⟩⟩

@[simp]
theorem artsteinComb_one_zero (A B : NonemptyCompacts E) :
    artsteinComb 1 0 A B = A := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_artsteinComb_iff, one_smul, zero_smul, add_zero]
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ (mem_metricPairs_iff.mp hp).1, fun hx ↦ ?_⟩
  obtain ⟨b, _, hab⟩ := exists_right_mem_metricPairs (B := B) hx
  exact ⟨(x, b), hab, rfl⟩

@[simp]
theorem artsteinComb_zero_one (A B : NonemptyCompacts E) :
    artsteinComb 0 1 A B = B := by
  rw [artsteinComb_comm, artsteinComb_one_zero]

/-- When `c₀ + c₁ = 1`, the Artstein combination of `A` with itself is `A`. -/
theorem artsteinComb_self {c₀ c₁ : ℝ} (hsum : c₀ + c₁ = 1) (A : NonemptyCompacts E) :
    artsteinComb c₀ c₁ A A = A := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_artsteinComb_iff, mem_metricPairs_self_iff]
  refine ⟨?_, fun hx ↦ ⟨(x, x), ⟨hx, rfl⟩, by rw [← add_smul, hsum, one_smul]⟩⟩
  rintro ⟨⟨a, b⟩, ⟨ha, rfl : b = a⟩, rfl⟩
  rwa [← add_smul, hsum, one_smul]

/-- For convex weights `c₀, c₁ ∈ [0, 1]` with `c₀ + c₁ = 1`, every point of
`artsteinComb c₀ c₁ A B` lies on the closed segment joining `p.1` and `p.2` for some metric pair
`p ∈ metricPairs A B`. -/
theorem artsteinComb_subset_biUnion_segment {c₀ c₁ : ℝ} (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hsum : c₀ + c₁ = 1) (A B : NonemptyCompacts E) :
    (artsteinComb c₀ c₁ A B : Set E) ⊆
      ⋃ p ∈ (metricPairs A B : Set (E × E)), segment ℝ p.1 p.2 := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_artsteinComb_iff.mp hx
  exact mem_biUnion hp ⟨c₀, c₁, hc₀.1, hc₁.1, hsum, rfl⟩

private lemma dist_left_artsteinComb_le {c₀ c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hsum : c₀ + c₁ = 1)
    (A B : NonemptyCompacts E) :
    dist A (artsteinComb c₀ c₁ A B) ≤ c₁ * dist A B := by
  have hc₀_eq : c₀ = 1 - c₁ := eq_sub_of_add_eq hsum
  rw [NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hc₁ dist_nonneg) ?_ ?_
  · intro a ha
    obtain ⟨b, _, hab⟩ := exists_right_mem_metricPairs (B := B) ha
    refine ⟨c₀ • a + c₁ • b, mem_artsteinComb_iff.mpr ⟨(a, b), hab, rfl⟩, ?_⟩
    have hsub : a - (c₀ • a + c₁ • b) = c₁ • (a - b) := by
      rw [hc₀_eq, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₁, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_le_of_mem_metricPairs hab) hc₁
  · intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_artsteinComb_iff.mp hz
    refine ⟨a, (mem_metricPairs_iff.mp hab).1, ?_⟩
    have hsub : c₀ • a + c₁ • b - a = c₁ • (b - a) := by
      rw [hc₀_eq, sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc₁, ← dist_eq_norm,
      dist_comm b a]
    exact mul_le_mul_of_nonneg_left (dist_le_of_mem_metricPairs hab) hc₁

/-- For convex weights `c₀, c₁ ∈ [0, 1]` with `c₀ + c₁ = 1`, Artstein's binary operation
interpolates exact Hausdorff distances between `A` and `B`:
`dist A (artsteinComb c₀ c₁ A B) = c₁ * dist A B` and
`dist (artsteinComb c₀ c₁ A B) B = c₀ * dist A B`. -/
theorem dist_artsteinComb_eq {c₀ c₁ : ℝ} (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hc₁ : c₁ ∈ Set.Icc (0 : ℝ) 1) (hsum : c₀ + c₁ = 1) (A B : NonemptyCompacts E) :
    dist A (artsteinComb c₀ c₁ A B) = c₁ * dist A B ∧
      dist (artsteinComb c₀ c₁ A B) B = c₀ * dist A B := by
  have hle_left : dist A (artsteinComb c₀ c₁ A B) ≤ c₁ * dist A B :=
    dist_left_artsteinComb_le hc₁.1 hsum A B
  have hle_right : dist (artsteinComb c₀ c₁ A B) B ≤ c₀ * dist A B := by
    rw [dist_comm, artsteinComb_comm, dist_comm A B]
    exact dist_left_artsteinComb_le hc₀.1 (add_comm c₁ c₀ ▸ hsum) B A
  have htri : dist A B ≤ dist A (artsteinComb c₀ c₁ A B) + dist (artsteinComb c₀ c₁ A B) B :=
    dist_triangle A (artsteinComb c₀ c₁ A B) B
  have htot : c₁ * dist A B + c₀ * dist A B = dist A B := by
    rw [← add_mul, add_comm c₁ c₀, hsum, one_mul]
  exact ⟨by linarith, by linarith⟩

end MetricLinearComb

/-! ### Multifunction graphs and linear isometry transport -/

section GraphOn

variable {E : Type*} [TopologicalSpace E]

/-- The graph $\mathrm{Graph}(F) = \{(x, y) \mid x \in s,\ y \in F(x)\}$ of a univariate set-valued
map `F : ℝ → NonemptyCompacts E` over a domain `s : Set ℝ`. -/
def graphOn (F : ℝ → NonemptyCompacts E) (s : Set ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ s ∧ p.2 ∈ F p.1}

/-- Definitional unfolding of `SetValuedMap.graphOn`. -/
theorem graphOn_def (F : ℝ → NonemptyCompacts E) (s : Set ℝ) :
    graphOn F s = {p | p.1 ∈ s ∧ p.2 ∈ F p.1} := rfl

@[simp, grind =]
theorem mem_graphOn_iff {F : ℝ → NonemptyCompacts E} {s : Set ℝ} {p : ℝ × E} :
    p ∈ graphOn F s ↔ p.1 ∈ s ∧ p.2 ∈ F p.1 := Iff.rfl

/-- If `(x₀, y₀)` belongs to the interior of `graphOn F s`, then for all `x` sufficiently close to
`x₀` we have `x ∈ s` and `y₀ ∈ interior (F x : Set E)`. -/
theorem eventually_mem_interior_of_mem_interior_graphOn {F : ℝ → NonemptyCompacts E} {s : Set ℝ}
    {x₀ : ℝ} {y₀ : E} (h : (x₀, y₀) ∈ interior (graphOn F s)) :
    ∀ᶠ x in 𝓝 x₀, x ∈ s ∧ y₀ ∈ interior (F x : Set E) := by
  rw [mem_interior_iff_mem_nhds, nhds_prod_eq, Filter.mem_prod_iff] at h
  obtain ⟨U, hU, V, hV, hsub⟩ := h
  filter_upwards [hU] with x hx
  have hy₀V : y₀ ∈ V := mem_of_mem_nhds hV
  have hxy₀ : (x, y₀) ∈ graphOn F s := hsub (Set.mk_mem_prod hx hy₀V)
  refine ⟨hxy₀.1, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Filter.mem_of_superset hV fun y hy ↦ (hsub (Set.mk_mem_prod hx hy)).2

end GraphOn

section LinearIsometryTransport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Isometric equivalence on `NonemptyCompacts` induced by a real linear isometric equivalence
`e : E ≃ₗᵢ[ℝ] E'`. -/
def mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') :
    NonemptyCompacts E ≃ᵢ NonemptyCompacts E' where
  toFun A := A.map e e.continuous
  invFun B := B.map e.symm e.symm.continuous
  left_inv A := by ext x; simp
  right_inv B := by ext y; simp
  isometry_toFun A B := Metric.hausdorffEDist_image e.isometry

@[simp, norm_cast]
theorem coe_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') (A : NonemptyCompacts E) :
    (mapLinearIsometryEquiv e A : Set E') = e '' (A : Set E) := rfl

@[simp, grind =]
theorem mem_mapLinearIsometryEquiv_iff {e : E ≃ₗᵢ[ℝ] E'} {A : NonemptyCompacts E} {y : E'} :
    y ∈ mapLinearIsometryEquiv e A ↔ e.symm y ∈ A := by
  change y ∈ e '' (A : Set E) ↔ e.symm y ∈ A
  simp [← e.eq_symm_apply]

/-- Definitional application of `SetValuedMap.mapLinearIsometryEquiv`. -/
theorem mapLinearIsometryEquiv_apply (e : E ≃ₗᵢ[ℝ] E') (A : NonemptyCompacts E) :
    mapLinearIsometryEquiv e A = A.map e e.continuous := rfl

@[simp]
theorem mapLinearIsometryEquiv_symm (e : E ≃ₗᵢ[ℝ] E') :
    (mapLinearIsometryEquiv e).symm = mapLinearIsometryEquiv e.symm := rfl

@[simp]
theorem mapLinearIsometryEquiv_refl :
    mapLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) =
      IsometryEquiv.refl (NonemptyCompacts E) := by
  ext A : 1
  exact A.map_id

@[simp]
theorem mapLinearIsometryEquiv_singleton (e : E ≃ₗᵢ[ℝ] E') (x : E) :
    mapLinearIsometryEquiv e {x} = {e x} := by
  ext y
  simp

@[simp]
theorem mapLinearIsometryEquiv_metricProj (e : E ≃ₗᵢ[ℝ] E') (a : E) (B : NonemptyCompacts E) :
    mapLinearIsometryEquiv e (metricProj a B) = metricProj (e a) (mapLinearIsometryEquiv e B) := by
  refine SetLike.ext fun y ↦ ?_
  rw [mem_mapLinearIsometryEquiv_iff, mem_metricProj_iff, mem_metricProj_iff,
    mem_mapLinearIsometryEquiv_iff, coe_mapLinearIsometryEquiv]
  rw [← e.apply_symm_apply y, e.dist_map, e.symm_apply_apply, Metric.infDist_image e.isometry]

/-- Membership in `metricPairs` after transporting by `mapLinearIsometryEquiv e` corresponds to
membership of the preimage pair in `metricPairs A B`. -/
theorem mem_metricPairs_mapLinearIsometryEquiv_iff {e : E ≃ₗᵢ[ℝ] E'} {A B : NonemptyCompacts E}
    {p : E' × E'} :
    p ∈ metricPairs (mapLinearIsometryEquiv e A) (mapLinearIsometryEquiv e B) ↔
      (e.symm p.1, e.symm p.2) ∈ metricPairs A B := by
  rw [mem_metricPairs_iff_metricProj, mem_metricPairs_iff_metricProj]
  have h1 : p.1 ∈ metricProj p.2 (mapLinearIsometryEquiv e A) ↔
      e.symm p.1 ∈ metricProj (e.symm p.2) A := by
    conv_lhs => rw [← e.apply_symm_apply p.2, ← mapLinearIsometryEquiv_metricProj,
      mem_mapLinearIsometryEquiv_iff]
  have h2 : p.2 ∈ metricProj p.1 (mapLinearIsometryEquiv e B) ↔
      e.symm p.2 ∈ metricProj (e.symm p.1) B := by
    conv_lhs => rw [← e.apply_symm_apply p.1, ← mapLinearIsometryEquiv_metricProj,
      mem_mapLinearIsometryEquiv_iff]
  simp only [mem_mapLinearIsometryEquiv_iff, h1, h2]

@[simp]
theorem metricPairs_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') (A B : NonemptyCompacts E) :
    metricPairs (mapLinearIsometryEquiv e A) (mapLinearIsometryEquiv e B) =
      (metricPairs A B).map (Prod.map e e) (e.continuous.prodMap e.continuous) := by
  refine SetLike.ext fun ⟨u, v⟩ ↦ ?_
  change (u, v) ∈ metricPairs (mapLinearIsometryEquiv e A) (mapLinearIsometryEquiv e B) ↔
    (u, v) ∈ Prod.map e e '' (metricPairs A B : Set (E × E))
  rw [mem_metricPairs_mapLinearIsometryEquiv_iff]
  refine ⟨fun h ↦ ⟨(e.symm u, e.symm v), h, by simp⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  simpa using hab

@[simp]
theorem mapLinearIsometryEquiv_smul (e : E ≃ₗᵢ[ℝ] E') (c : ℝ) (A : NonemptyCompacts E) :
    mapLinearIsometryEquiv e (c • A) = c • mapLinearIsometryEquiv e A := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_mapLinearIsometryEquiv_iff, mem_smul_nonemptyCompacts_iff]
  constructor
  · rintro ⟨a, ha, ha_eq⟩
    exact ⟨e a, by simpa using ha, by rw [← map_smul, ha_eq, e.apply_symm_apply]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e.symm z, hz, (map_smul e.symm c z).symm⟩

@[simp]
theorem mapLinearIsometryEquiv_add (e : E ≃ₗᵢ[ℝ] E') (A B : NonemptyCompacts E) :
    mapLinearIsometryEquiv e (A + B) = mapLinearIsometryEquiv e A + mapLinearIsometryEquiv e B := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_mapLinearIsometryEquiv_iff, mem_add_nonemptyCompacts_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨e a, by simpa using ha, e b, by simpa using hb,
      by rw [← map_add, hab, e.apply_symm_apply]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨e.symm u, hu, e.symm v, hv, (map_add e.symm u v).symm⟩

@[simp]
theorem setNorm_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E') (A : NonemptyCompacts E) :
    setNorm (mapLinearIsometryEquiv e A) = setNorm A := by
  rw [setNorm_eq_dist_singleton_zero, setNorm_eq_dist_singleton_zero, ← map_zero e,
    ← mapLinearIsometryEquiv_singleton, (mapLinearIsometryEquiv e).dist_eq]

@[simp]
theorem mapLinearIsometryEquiv_metricDiff (e : E ≃ₗᵢ[ℝ] E') (A B : NonemptyCompacts E) :
    mapLinearIsometryEquiv e (metricDiff A B) =
      metricDiff (mapLinearIsometryEquiv e A) (mapLinearIsometryEquiv e B) := by
  refine SetLike.ext fun y ↦ ?_
  rw [mem_mapLinearIsometryEquiv_iff, mem_metricDiff_iff, mem_metricDiff_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hsub⟩
    refine ⟨(e a, e b), ?_, by rw [← map_sub, hsub, e.apply_symm_apply]⟩
    rw [mem_metricPairs_mapLinearIsometryEquiv_iff, e.symm_apply_apply, e.symm_apply_apply]
    exact hab
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    exact ⟨(e.symm u, e.symm v), mem_metricPairs_mapLinearIsometryEquiv_iff.mp huv,
      (map_sub e.symm u v).symm⟩

@[simp]
theorem mapLinearIsometryEquiv_metricLinearComb (e : E ≃ₗᵢ[ℝ] E') (m : ℕ) (c : Fin (m + 1) → ℝ)
    (A : Fin (m + 1) → NonemptyCompacts E) :
    mapLinearIsometryEquiv e (metricLinearComb m c A) =
      metricLinearComb m c (fun i ↦ mapLinearIsometryEquiv e (A i)) := by
  refine SetLike.ext fun y ↦ ?_
  rw [mem_mapLinearIsometryEquiv_iff, mem_metricLinearComb_iff, mem_metricLinearComb_iff]
  constructor
  · rintro ⟨a, ha, hsum⟩
    refine ⟨fun i ↦ e (a i), ?_, ?_⟩
    · rw [mem_metricChains_iff] at ha ⊢
      refine ⟨fun i ↦ by simpa using ha.1 i, fun i ↦ ?_⟩
      rw [mem_metricPairs_mapLinearIsometryEquiv_iff, e.symm_apply_apply, e.symm_apply_apply]
      exact ha.2 i
    · simp_rw [← map_smul, ← map_sum, hsum, e.apply_symm_apply]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun i ↦ e.symm (b i), ?_, by simp_rw [map_sum, map_smul]⟩
    rw [mem_metricChains_iff] at hb ⊢
    exact ⟨fun i ↦ by simpa using hb.1 i,
      fun i ↦ mem_metricPairs_mapLinearIsometryEquiv_iff.mp (hb.2 i)⟩

@[simp]
theorem mapLinearIsometryEquiv_artsteinComb (e : E ≃ₗᵢ[ℝ] E') (c₀ c₁ : ℝ)
    (A B : NonemptyCompacts E) :
    mapLinearIsometryEquiv e (artsteinComb c₀ c₁ A B) =
      artsteinComb c₀ c₁ (mapLinearIsometryEquiv e A) (mapLinearIsometryEquiv e B) := by
  rw [artsteinComb_def, artsteinComb_def, mapLinearIsometryEquiv_metricLinearComb]
  congr 1
  ext i
  fin_cases i <;> rfl

end LinearIsometryTransport

/-! ### Canonical linear isometry $\mathbb{R} \simeq \mathbb{R}^1$ -/

/-- The canonical real linear isometric equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
def euclideanOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- Definitional unfolding of `SetValuedMap.euclideanOneEquiv`. -/
theorem euclideanOneEquiv_def :
    euclideanOneEquiv = (OrthonormalBasis.singleton (Fin 1) ℝ).repr := rfl

@[simp]
theorem euclideanOneEquiv_apply (x : ℝ) (i : Fin 1) :
    euclideanOneEquiv x i = x :=
  OrthonormalBasis.singleton_repr x i

@[simp]
theorem euclideanOneEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanOneEquiv.symm v = v 0 := by
  rw [← euclideanOneEquiv.symm_apply_apply (v 0)]
  congr 1
  ext i
  rw [Subsingleton.elim i 0, euclideanOneEquiv_apply]

/-- Norm of `euclideanOneEquiv x` equals `|x|`. -/
theorem norm_euclideanOneEquiv (x : ℝ) : ‖euclideanOneEquiv x‖ = |x| := by
  rw [euclideanOneEquiv.norm_map, Real.norm_eq_abs]

@[simp]
theorem norm_euclideanSpace_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v 0| := by
  calc
    ‖v‖ = ‖euclideanOneEquiv (euclideanOneEquiv.symm v)‖ := by
      rw [euclideanOneEquiv.apply_symm_apply]
    _ = |v 0| := by
      rw [norm_euclideanOneEquiv, euclideanOneEquiv_symm_apply]

@[simp]
theorem dist_euclideanSpace_fin_one (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = |u 0 - v 0| := by
  rw [dist_eq_norm, norm_euclideanSpace_fin_one, PiLp.sub_apply]

end Papers.arxiv_2403_02858.SetValuedMap
