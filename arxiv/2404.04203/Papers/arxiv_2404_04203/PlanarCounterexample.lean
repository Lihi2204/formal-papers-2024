module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nebojša Elez and Ognjen Papaz,
"On a generalization of compact and connected spaces", arXiv:2404.04203 (v1),
https://arxiv.org/abs/2404.04203v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_04203.CCC

import Mathlib.Analysis.Real.Cardinality

/-!
# Planar GCC Space That Is Not a CCC Space

This module formalizes the planar counterexample separating generalized compact and connected (GCC)
spaces from CCC spaces, together with its quasicomponent properties, from Nebojša Elez and Ognjen
Papaz, *On a generalization of compact and connected spaces* (`arXiv:2404.04203v1`,
`main.tex`, lines 327--341), under standard Lean axioms.

1. **Literal formula and height-overlap analysis** (`Papers.arxiv_2404_04203.example3LiteralBand`,
   `Papers.arxiv_2404_04203.example3LiteralSet`): formalizes the literal formula
   $A_n = \bigcup_{m \ge n + 1} ([0, 1] \times \{1/n + 1/m\})$ and
   $X = \{(1, 1/n) : n \ge 1\} \cup \bigcup_{n \ge 1} A_n \cup \{(0, 0)\}$, shows that
   $[0, 1] \times \{1/k\} \subseteq A_{k + 1} \subseteq X$ for every $k \ge 2$ via
   $1/(k + 1) + 1/(k(k + 1)) = 1/k$, and proves
   `Papers.arxiv_2404_04203.isCCCSpace_example3LiteralSet`
   (`IsCCCSpace ↥example3LiteralSet`).
2. **Repaired planar ladder space** (`Papers.arxiv_2404_04203.planarLadderBand`,
   `Papers.arxiv_2404_04203.planarGCCNotCCCSet`): tightens the summation bound to $m \ge n^2 + 1$
   so that every band height $1/n + 1/m$ is disjoint from $\{1/k : k \ge 1\}$, proves that
   connected components coincide with quasicomponents (clopen intersections
   `⋂₀ {s | IsClopen s ∧ p ∈ s}`), proves that the right-pole set $\{(1, 1/k) : k \ge 1\}$ is
   infinite, closed, and discrete with singleton components, deduces
   `¬ IsCCCSpace ↥planarGCCNotCCCSet` and the nonexistence of any compact subset meeting every
   quasicomponent, and proves `IsGCCSpace ↥planarGCCNotCCCSet`.
3. **Transport to `EuclideanSpace ℝ (Fin 2)`** (`Papers.arxiv_2404_04203.euclideanGCCNotCCCSet`):
   transports the planar subspace and all of its GCC, non-CCC, and quasicomponent properties to the
   Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Literal band formula and CCC proof**:
  - `Papers.arxiv_2404_04203.example3LiteralBand`,
    `Papers.arxiv_2404_04203.example3LiteralBand_def`,
    `Papers.arxiv_2404_04203.mem_example3LiteralBand_iff`,
    `Papers.arxiv_2404_04203.example3LiteralSet`,
    `Papers.arxiv_2404_04203.example3LiteralSet_def`,
    `Papers.arxiv_2404_04203.mem_example3LiteralSet_iff`,
    `Papers.arxiv_2404_04203.one_div_succ_add_one_div_mul_succ`,
    `Papers.arxiv_2404_04203.Icc_prod_singleton_one_div_subset_example3LiteralBand`,
    `Papers.arxiv_2404_04203.Icc_prod_singleton_one_div_subset_example3LiteralSet`,
    `Papers.arxiv_2404_04203.instIsCCCSpaceExample3LiteralSet`,
    `Papers.arxiv_2404_04203.isCCCSpace_example3LiteralSet`,
    `Papers.arxiv_2404_04203.isGCCSpace_example3LiteralSet`.
- **Repaired planar ladder space (`ℝ × ℝ`)**:
  - `Papers.arxiv_2404_04203.planarLadderBand`, `Papers.arxiv_2404_04203.planarLadderBand_def`,
    `Papers.arxiv_2404_04203.mem_planarLadderBand_iff`,
    `Papers.arxiv_2404_04203.planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.planarGCCNotCCCSet_def`,
    `Papers.arxiv_2404_04203.mem_planarGCCNotCCCSet_iff`,
    `Papers.arxiv_2404_04203.zero_zero_mem_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.right_pole_mem_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.rung_mem_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.Icc_prod_singleton_subset_planarLadderBand`,
    `Papers.arxiv_2404_04203.Icc_prod_singleton_subset_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.one_div_add_one_div_ne_one_div`,
    `Papers.arxiv_2404_04203.countable_image_snd_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.exists_mem_Ioo_notMem_image_snd_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.isClopen_snd_lt_planarGCCNotCCCSet`.
  - `Papers.arxiv_2404_04203.connectedComponent_eq_quasicomponent_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.mem_connectedComponent_planarGCCNotCCCSet_iff`,
    `Papers.arxiv_2404_04203.mem_quasicomponent_planarGCCNotCCCSet_iff`,
    `Papers.arxiv_2404_04203.planarRightPole`, `Papers.arxiv_2404_04203.planarRightPole_def`,
    `Papers.arxiv_2404_04203.coe_planarRightPole`,
    `Papers.arxiv_2404_04203.connectedComponent_planarRightPole`,
    `Papers.arxiv_2404_04203.quasicomponent_planarRightPole`.
  - `Papers.arxiv_2404_04203.planarRightPoleSet`,
    `Papers.arxiv_2404_04203.planarRightPoleSet_def`,
    `Papers.arxiv_2404_04203.mem_planarRightPoleSet_iff`,
    `Papers.arxiv_2404_04203.infinite_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.isClosed_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.discreteTopology_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.isDiscrete_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.not_isCCCSpace_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.instIsGCCSpacePlanarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.isGCCSpace_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.exists_subspace_prod_real_isGCCSpace_not_isCCCSpace`.
- **Euclidean plane (`EuclideanSpace ℝ (Fin 2)`)**:
  - `Papers.arxiv_2404_04203.euclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.euclideanGCCNotCCCSet_def`,
    `Papers.arxiv_2404_04203.mem_euclideanGCCNotCCCSet_iff`,
    `Papers.arxiv_2404_04203.euclideanGCCNotCCCSetHomeomorph`,
    `Papers.arxiv_2404_04203.coe_euclideanGCCNotCCCSetHomeomorph_apply`,
    `Papers.arxiv_2404_04203.euclideanGCCNotCCCSetHomeomorph_symm_apply_zero`,
    `Papers.arxiv_2404_04203.euclideanGCCNotCCCSetHomeomorph_symm_apply_one`,
    `Papers.arxiv_2404_04203.instIsGCCSpaceEuclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.isGCCSpace_euclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.not_isCCCSpace_euclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.connectedComponent_eq_quasicomponent_euclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.not_exists_isCompact_inter_quasicomponent_euclideanGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.exists_subspace_euclideanSpace_two_isGCCSpace_not_isCCCSpace`.

## Source correspondence

- Introductory statement (`main.tex` line 327):
  `Papers.arxiv_2404_04203.exists_subspace_prod_real_isGCCSpace_not_isCCCSpace`,
  `Papers.arxiv_2404_04203.exists_subspace_euclideanSpace_two_isGCCSpace_not_isCCCSpace`.
- Example 3 (`main.tex` lines 329--338):
  - Literal formula (`main.tex` lines 330--331):
    `Papers.arxiv_2404_04203.example3LiteralBand`, `Papers.arxiv_2404_04203.example3LiteralSet`,
    `Papers.arxiv_2404_04203.isCCCSpace_example3LiteralSet`.
  - Repaired planar subspace and non-CCC argument (`main.tex` lines 330--333):
    `Papers.arxiv_2404_04203.planarLadderBand`, `Papers.arxiv_2404_04203.planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.planarRightPoleSet`,
    `Papers.arxiv_2404_04203.infinite_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.isClosed_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.isDiscrete_planarRightPoleSet`,
    `Papers.arxiv_2404_04203.not_isCCCSpace_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.not_isCCCSpace_euclideanGCCNotCCCSet`.
  - GCC proof (`main.tex` lines 335--338):
    `Papers.arxiv_2404_04203.isGCCSpace_planarGCCNotCCCSet`,
    `Papers.arxiv_2404_04203.isGCCSpace_euclideanGCCNotCCCSet`.
- Quasicomponent remark (`main.tex` line 340):
  `Papers.arxiv_2404_04203.connectedComponent_eq_quasicomponent_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.connectedComponent_eq_quasicomponent_euclideanGCCNotCCCSet`,
  `Papers.arxiv_2404_04203.not_exists_isCompact_inter_quasicomponent_euclideanGCCNotCCCSet`.

## Formalization Notes

- **Statement discrepancy in `arXiv:2404.04203v1`, Example 3 (`main.tex` lines 330--333)**:
  Example 3 defines $A_n = \bigcup_{m \ge n + 1} ([0, 1] \times \{1/n + 1/m\})$ and
  $x_n = (1, 1/n)$ for $n \ge 1$, sets
  $X = \{x_n : n \ge 1\} \cup \bigcup_{n \ge 1} A_n \cup \{(0, 0)\}$, and argues that any compact
  subspace $K \subseteq X$ intersecting every connected component of $X$ must contain
  $\{x_n : n \ge 1\}$, concluding that $X$ is not a CCC space. With the lower summation bound
  $m \ge n + 1$, however, for every integer $k \ge 2$ the choices $n = k + 1 \ge 1$ and
  $m = k(k + 1) \ge n + 1$ satisfy $\frac{1}{k + 1} + \frac{1}{k(k + 1)} = \frac{1}{k}$, so the
  horizontal segment $[0, 1] \times \{1/k\}$ lies in $A_{k + 1} \subseteq X$
  (`Papers.arxiv_2404_04203.Icc_prod_singleton_one_div_subset_example3LiteralSet`).
  Consequently, $x_k$ ($k \ge 2$) belongs to a connected horizontal segment reaching the vertical
  axis rather than forming a singleton component, and the compact arc
  $\{(\min(y, 1), y) : y \in \{0, 1\} \cup \{1/n + 1/m : n \ge 1,\, m \ge n + 1\}\} \subseteq X$
  meets every connected component of $X$, making the literal space a CCC space
  (`Papers.arxiv_2404_04203.isCCCSpace_example3LiteralSet`). Tightening the lower summation bound
  from $m \ge n + 1$ to $m \ge n^2 + 1$ (`Papers.arxiv_2404_04203.planarLadderBand`,
  `Papers.arxiv_2404_04203.planarGCCNotCCCSet`) ensures $1/n + 1/m \ne 1/k$ for all $n \ge 1$,
  $m \ge n^2 + 1$, and $k \ge 1$ (`Papers.arxiv_2404_04203.one_div_add_one_div_ne_one_div`), under
  which every step of the proof in Example 3 and the quasicomponent remark on line 340 holds
  verbatim.
-/

public section

namespace Papers.arxiv_2404_04203

open Filter Function Set TopologicalSpace Topology

/-! ### 1. Literal band formula and height-overlap CCC proof -/

section LiteralFormula

/-- The horizontal-segment band $\bigcup_{m \ge n + 1} ([0, 1] \times \{1/n + 1/m\})$ in
`ℝ × ℝ` with lower index bound `m ≥ n + 1`. -/
noncomputable def example3LiteralBand (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ m ≥ n + 1, Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.example3LiteralBand`. -/
theorem example3LiteralBand_def (n : ℕ) :
    example3LiteralBand n =
      ⋃ m ≥ n + 1, Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.example3LiteralBand`. -/
@[simp, grind =]
theorem mem_example3LiteralBand_iff {p : ℝ × ℝ} {n : ℕ} :
    p ∈ example3LiteralBand n ↔
      ∃ m ≥ n + 1, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = (1 : ℝ) / n + (1 : ℝ) / m := by
  simp only [example3LiteralBand, mem_iUnion, mem_prod, mem_singleton_iff, exists_prop]

/-- The planar subset $\{(1, 1/n) : n \ge 1\} \cup \bigcup_{n \ge 1} A_n \cup \{(0, 0)\}$ of
`ℝ × ℝ` built from `Papers.arxiv_2404_04203.example3LiteralBand`. -/
noncomputable def example3LiteralSet : Set (ℝ × ℝ) :=
  {p | ∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)} ∪
    (⋃ n ≥ (1 : ℕ), example3LiteralBand n) ∪ {(0, 0)}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.example3LiteralSet`. -/
theorem example3LiteralSet_def :
    example3LiteralSet =
      {p | ∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)} ∪
        (⋃ n ≥ (1 : ℕ), example3LiteralBand n) ∪ {(0, 0)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.example3LiteralSet`. -/
@[simp, grind =]
theorem mem_example3LiteralSet_iff {p : ℝ × ℝ} :
    p ∈ example3LiteralSet ↔
      (∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)) ∨
        (∃ n ≥ (1 : ℕ), p ∈ example3LiteralBand n) ∨ p = (0, 0) := by
  simp only [example3LiteralSet, mem_union, mem_ofPred_eq, mem_iUnion, mem_singleton_iff,
    exists_prop, or_assoc]

/-- Egyptian-fraction identity $\frac{1}{k + 1} + \frac{1}{k(k + 1)} = \frac{1}{k}$ in `ℝ` for
every natural number `k ≥ 1`. -/
theorem one_div_succ_add_one_div_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (k + 1 : ℕ) + (1 : ℝ) / (k * (k + 1) : ℕ) = (1 : ℝ) / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- For every `k ≥ 2`, the horizontal segment `[0, 1] × {1 / k}` is contained in
`example3LiteralBand (k + 1)`, witnessed by `m = k * (k + 1) ≥ (k + 1) + 1`. -/
theorem Icc_prod_singleton_one_div_subset_example3LiteralBand {k : ℕ} (hk : 2 ≤ k) :
    Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / k} ⊆ example3LiteralBand (k + 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_singleton_iff] at hy
  rw [mem_example3LiteralBand_iff]
  exact ⟨k * (k + 1), by nlinarith, hx,
    hy.trans (one_div_succ_add_one_div_mul_succ (by omega : 1 ≤ k)).symm⟩

/-- For every `k ≥ 2`, the horizontal segment `[0, 1] × {1 / k}` is contained in
`example3LiteralSet`. -/
theorem Icc_prod_singleton_one_div_subset_example3LiteralSet {k : ℕ} (hk : 2 ≤ k) :
    Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / k} ⊆ example3LiteralSet := by
  intro p hp
  rw [mem_example3LiteralSet_iff]
  exact Or.inr (Or.inl ⟨k + 1, by omega,
    Icc_prod_singleton_one_div_subset_example3LiteralBand hk hp⟩)

private def literalHeights : Set ℝ :=
  {y : ℝ | ∃ n ≥ (1 : ℕ), ∃ m ≥ n + 1, y = (1 : ℝ) / n + (1 : ℝ) / m}

private def literalHeightClosure : Set ℝ :=
  ({0, 1} : Set ℝ) ∪ literalHeights

private lemma one_div_mem_literalHeightClosure {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / n ∈ literalHeightClosure := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [literalHeightClosure]
  · exact Or.inr ⟨n + 1, by omega, n * (n + 1), by nlinarith,
      (one_div_succ_add_one_div_mul_succ hn).symm⟩

private lemma literalHeightClosure_subset_Icc :
    literalHeightClosure ⊆ Set.Icc (0 : ℝ) 2 := by
  rintro y ((rfl | rfl) | ⟨n, hn, m, hm, rfl⟩)
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨zero_le_one, by norm_num⟩
  · have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h1 : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ hn_pos (by positivity)
    have h2 : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ hm_pos (by positivity)
    exact ⟨by positivity, by linarith⟩

private noncomputable def literalRowSeq (n k : ℕ) : ℝ :=
  (1 : ℝ) / n + (1 : ℝ) / (k + (n + 1) : ℕ)

private lemma isCompact_insert_range_literalRowSeq (n : ℕ) :
    IsCompact (insert ((1 : ℝ) / n) (Set.range (literalRowSeq n))) := by
  have htend₀ : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend₁ : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + (n + 1) : ℕ)) atTop (𝓝 (0 : ℝ)) := by
    refine (htend₀.comp (tendsto_add_atTop_nat n)).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    push_cast
    ring
  have htend : Tendsto (literalRowSeq n) atTop (𝓝 ((1 : ℝ) / n)) := by
    change Tendsto (fun k : ℕ ↦ (1 : ℝ) / n + (1 : ℝ) / (k + (n + 1) : ℕ)) atTop (𝓝 ((1 : ℝ) / n))
    simpa only [add_zero] using tendsto_const_nhds.add htend₁
  exact htend.isCompact_insert_range

private lemma isCompact_literalHeightClosure : IsCompact literalHeightClosure := by
  refine isCompact_Icc.of_isClosed_subset ?_ literalHeightClosure_subset_Icc
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  by_cases hy0 : y ≤ 0
  · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h ↦ hy (Or.inl (Or.inl h))
    refine ⟨Set.Iio 0, fun z hz hzS ↦ ?_, isOpen_Iio, hy_neg⟩
    exact not_le_of_gt hz (literalHeightClosure_subset_Icc hzS).1
  · push Not at hy0
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 / y))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    have hN_bound : 2 / (N : ℝ) ≤ y / 2 := by
      have h4 : 4 / y < N := lt_of_le_of_lt (le_max_right _ _) hN
      have hN_pos : (0 : ℝ) < N := by positivity
      rw [div_lt_iff₀ hy0] at h4
      rw [div_le_iff₀ hN_pos]
      linarith
    let C : Set ℝ :=
      Set.Iic (y / 2) ∪
        ⋃ n ∈ Finset.Icc 1 N, insert ((1 : ℝ) / n) (Set.range (literalRowSeq n))
    have hC_closed : IsClosed C :=
      isClosed_Iic.union <|
        isClosed_biUnion_finset fun n _ ↦ (isCompact_insert_range_literalRowSeq n).isClosed
    have hsub : literalHeightClosure ⊆ C := by
      rintro z ((rfl | rfl) | ⟨n, hn, m, hm, rfl⟩)
      · exact Or.inl (mem_Iic.mpr (by positivity))
      · refine Or.inr (mem_biUnion (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) ?_)
        left
        norm_num
      · by_cases hnN : n ≤ N
        · refine Or.inr (mem_biUnion (Finset.mem_Icc.mpr ⟨hn, hnN⟩) (Or.inr ?_))
          refine ⟨m - (n + 1), ?_⟩
          simp only [literalRowSeq, Nat.sub_add_cancel hm]
        · push Not at hnN
          refine Or.inl (mem_Iic.mpr ?_)
          have hn_ge : (N : ℝ) ≤ n := by exact_mod_cast hnN.le
          have hm_ge : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
          have hN_pos : (0 : ℝ) < N := by positivity
          have h1 : (1 : ℝ) / n ≤ 1 / N := one_div_le_one_div_of_le hN_pos hn_ge
          have h2 : (1 : ℝ) / m ≤ 1 / N := one_div_le_one_div_of_le hN_pos hm_ge
          have h12 : (1 : ℝ) / N + 1 / N = 2 / N := by ring
          linarith
    have hy_not_C : y ∉ C := by
      rintro (hy_le | hy_union)
      · linarith [mem_Iic.mp hy_le]
      · obtain ⟨n, hnI, hyn⟩ := mem_iUnion₂.mp hy_union
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        rcases hyn with rfl | ⟨k, rfl⟩
        · exact hy (one_div_mem_literalHeightClosure hn1)
        · exact hy (Or.inr ⟨n, hn1, k + (n + 1), by omega, rfl⟩)
    exact ⟨Cᶜ, compl_subset_compl.mpr hsub, hC_closed.isOpen_compl, hy_not_C⟩

private noncomputable def literalTransversalArc (y : ℝ) : ℝ × ℝ :=
  (min y 1, y)

private lemma literalTransversalArc_mapsTo :
    MapsTo literalTransversalArc literalHeightClosure example3LiteralSet := by
  rintro y ((rfl | rfl) | ⟨n, hn, m, hm, rfl⟩)
  · simp [literalTransversalArc, example3LiteralSet]
  · rw [mem_example3LiteralSet_iff]
    refine Or.inl ⟨1, le_rfl, ?_⟩
    simp [literalTransversalArc]
  · rw [mem_example3LiteralSet_iff]
    refine Or.inr (Or.inl ⟨n, hn, mem_example3LiteralBand_iff.mpr ⟨m, hm, ?_, rfl⟩⟩)
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / n + (1 : ℝ) / m := by positivity
    exact ⟨le_min hpos zero_le_one, min_le_right _ _⟩

private lemma connectedComponent_inter_literalArc_of_segment {p : ↥example3LiteralSet} {h : ℝ}
    (hh_mem : h ∈ literalHeightClosure) (hh_nonneg : 0 ≤ h)
    (hseg : Set.Icc (0 : ℝ) 1 ×ˢ {h} ⊆ example3LiteralSet)
    (hp1 : p.1.1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p.1.2 = h) :
    (Set.range (fun z : ↥literalHeightClosure ↦
      (⟨literalTransversalArc z.1, literalTransversalArc_mapsTo z.2⟩ : ↥example3LiteralSet)) ∩
        connectedComponent p).Nonempty := by
  let γSub : ↥literalHeightClosure → ↥example3LiteralSet :=
    fun z ↦ ⟨literalTransversalArc z.1, literalTransversalArc_mapsTo z.2⟩
  let seg : Set.Icc (0 : ℝ) 1 → ↥example3LiteralSet :=
    fun t ↦ ⟨(t.1, h), hseg ⟨t.2, rfl⟩⟩
  have hseg_cont : Continuous seg :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected (Set.range seg) := isPreconnected_range hseg_cont
  have hp_seg : p ∈ Set.range seg := ⟨⟨p.1.1, hp1⟩, Subtype.ext (Prod.ext rfl hp2.symm)⟩
  have hmin : min h 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hh_nonneg zero_le_one, min_le_right _ _⟩
  have hγ_seg : γSub ⟨h, hh_mem⟩ ∈ Set.range seg := ⟨⟨min h 1, hmin⟩, rfl⟩
  exact ⟨γSub ⟨h, hh_mem⟩, ⟨⟨h, hh_mem⟩, rfl⟩, hpre.subset_connectedComponent hp_seg hγ_seg⟩

/-- The subspace `↥example3LiteralSet` is a CCC space: because the lower bound `m ≥ n + 1` allows
the horizontal segments `[0, 1] × {1 / k}` (`k ≥ 2`) inside the bands, a compact diagonal-vertical
arc inside `example3LiteralSet` intersects every connected component. -/
instance instIsCCCSpaceExample3LiteralSet : IsCCCSpace ↥example3LiteralSet := by
  rw [isCCCSpace_iff_exists_isCompact_inter_connectedComponent]
  have hS_compact : CompactSpace ↥literalHeightClosure :=
    isCompact_iff_compactSpace.mp isCompact_literalHeightClosure
  let γSub : ↥literalHeightClosure → ↥example3LiteralSet :=
    fun z ↦ ⟨literalTransversalArc z.1, literalTransversalArc_mapsTo z.2⟩
  have hγ_cont : Continuous γSub :=
    Continuous.subtype_mk
      (((continuous_subtype_val.min continuous_const).prodMk continuous_subtype_val)) _
  refine ⟨Set.range γSub, isCompact_range hγ_cont, fun p ↦ ?_⟩
  rcases mem_example3LiteralSet_iff.mp p.2 with ⟨n, hn, hp⟩ | ⟨n, hn, hp⟩ | hp
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · let z₁ : ↥literalHeightClosure := ⟨1, Or.inl (Or.inr rfl)⟩
      have hp_eq : γSub z₁ = p := by
        apply Subtype.ext
        rw [hp]
        simp [γSub, z₁, literalTransversalArc]
      exact ⟨p, ⟨z₁, hp_eq⟩, mem_connectedComponent⟩
    · refine connectedComponent_inter_literalArc_of_segment
        (one_div_mem_literalHeightClosure hn) (by positivity)
        (Icc_prod_singleton_one_div_subset_example3LiteralSet hn2) ?_ ?_
      · rw [hp]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [hp]
  · obtain ⟨m, hm, hp1, hp2⟩ := mem_example3LiteralBand_iff.mp hp
    have hh_mem : (1 : ℝ) / n + (1 : ℝ) / m ∈ literalHeightClosure :=
      Or.inr ⟨n, hn, m, hm, rfl⟩
    have hseg : Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m} ⊆ example3LiteralSet := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [mem_singleton_iff] at hy
      rw [mem_example3LiteralSet_iff]
      exact Or.inr (Or.inl ⟨n, hn, mem_example3LiteralBand_iff.mpr ⟨m, hm, hx, hy⟩⟩)
    exact connectedComponent_inter_literalArc_of_segment hh_mem (by positivity) hseg hp1 hp2
  · let z₀ : ↥literalHeightClosure := ⟨0, Or.inl (Or.inl rfl)⟩
    have hp_eq : γSub z₀ = p := by
      apply Subtype.ext
      rw [hp]
      simp [γSub, z₀, literalTransversalArc]
    exact ⟨p, ⟨z₀, hp_eq⟩, mem_connectedComponent⟩

/-- The subspace `↥example3LiteralSet` defined with summation bound `m ≥ n + 1` is a CCC space. -/
theorem isCCCSpace_example3LiteralSet : IsCCCSpace ↥example3LiteralSet :=
  inferInstance

/-- The subspace `↥example3LiteralSet` is a GCC space. -/
theorem isGCCSpace_example3LiteralSet : IsGCCSpace ↥example3LiteralSet :=
  inferInstance

end LiteralFormula

/-! ### 2. Repaired planar ladder space: GCC, not CCC, and quasicomponent structure -/

section RepairedPlanarSpace

/-- The horizontal-segment band $\bigcup_{m \ge n^2 + 1} ([0, 1] \times \{1/n + 1/m\})$ in
`ℝ × ℝ` with tightened lower index bound `m ≥ n ^ 2 + 1`. -/
noncomputable def planarLadderBand (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ m ≥ n ^ 2 + 1, Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.planarLadderBand`. -/
theorem planarLadderBand_def (n : ℕ) :
    planarLadderBand n =
      ⋃ m ≥ n ^ 2 + 1, Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.planarLadderBand`. -/
@[simp, grind =]
theorem mem_planarLadderBand_iff {p : ℝ × ℝ} {n : ℕ} :
    p ∈ planarLadderBand n ↔
      ∃ m ≥ n ^ 2 + 1, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = (1 : ℝ) / n + (1 : ℝ) / m := by
  simp only [planarLadderBand, mem_iUnion, mem_prod, mem_singleton_iff, exists_prop]

/-- The planar subspace
$X = \{(1, 1/n) : n \ge 1\} \cup \bigcup_{n \ge 1} \mathrm{planarLadderBand}(n) \cup \{(0, 0)\}$
of `ℝ × ℝ`, which is a GCC space but not a CCC space. -/
noncomputable def planarGCCNotCCCSet : Set (ℝ × ℝ) :=
  {p | ∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)} ∪
    (⋃ n ≥ (1 : ℕ), planarLadderBand n) ∪ {(0, 0)}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.planarGCCNotCCCSet`. -/
theorem planarGCCNotCCCSet_def :
    planarGCCNotCCCSet =
      {p | ∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)} ∪
        (⋃ n ≥ (1 : ℕ), planarLadderBand n) ∪ {(0, 0)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.planarGCCNotCCCSet`. -/
@[simp, grind =]
theorem mem_planarGCCNotCCCSet_iff {p : ℝ × ℝ} :
    p ∈ planarGCCNotCCCSet ↔
      (∃ n ≥ (1 : ℕ), p = (1, (1 : ℝ) / n)) ∨
        (∃ n ≥ (1 : ℕ), p ∈ planarLadderBand n) ∨ p = (0, 0) := by
  simp only [planarGCCNotCCCSet, mem_union, mem_ofPred_eq, mem_iUnion, mem_singleton_iff,
    exists_prop, or_assoc]

/-- The origin `(0, 0)` belongs to `planarGCCNotCCCSet`. -/
theorem zero_zero_mem_planarGCCNotCCCSet : ((0 : ℝ), (0 : ℝ)) ∈ planarGCCNotCCCSet :=
  mem_planarGCCNotCCCSet_iff.mpr (Or.inr (Or.inr rfl))

/-- For every `n ≥ 1`, the right-pole point `(1, 1 / n)` belongs to `planarGCCNotCCCSet`. -/
theorem right_pole_mem_planarGCCNotCCCSet {n : ℕ} (hn : 1 ≤ n) :
    ((1 : ℝ), (1 : ℝ) / n) ∈ planarGCCNotCCCSet :=
  mem_planarGCCNotCCCSet_iff.mpr (Or.inl ⟨n, hn, rfl⟩)

/-- Every horizontal-rung point `(x, 1 / n + 1 / m)` with `n ≥ 1`, `m ≥ n ^ 2 + 1`, and
`x ∈ [0, 1]` belongs to `planarGCCNotCCCSet`. -/
theorem rung_mem_planarGCCNotCCCSet {n m : ℕ} {x : ℝ} (hn : 1 ≤ n) (hm : n ^ 2 + 1 ≤ m)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x, (1 : ℝ) / n + (1 : ℝ) / m) ∈ planarGCCNotCCCSet :=
  mem_planarGCCNotCCCSet_iff.mpr
    (Or.inr (Or.inl ⟨n, hn, mem_planarLadderBand_iff.mpr ⟨m, hm, hx, rfl⟩⟩))

/-- For every `m ≥ n ^ 2 + 1`, `[0, 1] × {1 / n + 1 / m}` is contained in `planarLadderBand n`. -/
theorem Icc_prod_singleton_subset_planarLadderBand {n m : ℕ} (hm : n ^ 2 + 1 ≤ m) :
    Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m} ⊆ planarLadderBand n := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_singleton_iff] at hy
  exact mem_planarLadderBand_iff.mpr ⟨m, hm, hx, hy⟩

/-- For every `n ≥ 1` and `m ≥ n ^ 2 + 1`, `[0, 1] × {1 / n + 1 / m}` is contained in
`planarGCCNotCCCSet`. -/
theorem Icc_prod_singleton_subset_planarGCCNotCCCSet {n m : ℕ} (hn : 1 ≤ n)
    (hm : n ^ 2 + 1 ≤ m) :
    Set.Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ) / n + (1 : ℝ) / m} ⊆ planarGCCNotCCCSet := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_singleton_iff] at hy
  subst hy
  exact rung_mem_planarGCCNotCCCSet hn hm hx

/-- Height disjointness: for all `n ≥ 1`, `m ≥ n ^ 2 + 1`, and `k ≥ 1`,
`1 / n + 1 / m ≠ 1 / k` in `ℝ`. -/
theorem one_div_add_one_div_ne_one_div {n m k : ℕ} (hn : 1 ≤ n) (hm : n ^ 2 + 1 ≤ m)
    (hk : 1 ≤ k) :
    (1 : ℝ) / n + (1 : ℝ) / m ≠ (1 : ℝ) / k := by
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hgt : (1 : ℝ) < (1 : ℝ) / (1 : ℕ) + (1 : ℝ) / m := by
      have : (0 : ℝ) < (1 : ℝ) / m := by positivity
      norm_num
      linarith
    have hle : (1 : ℝ) / k ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_le_one_of_le₀ hk1 (by positivity)
    linarith
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hd1 : 1 ≤ d := by omega
    have hdn_lt_m : d * (d + 1) < m := by nlinarith
    have hdn_pos : (0 : ℝ) < (d * (d + 1) : ℕ) := by
      have : 1 ≤ d * (d + 1) := by nlinarith
      exact_mod_cast this
    have hdn_lt_real : ((d * (d + 1) : ℕ) : ℝ) < m := by exact_mod_cast hdn_lt_m
    have hm_lt : (1 : ℝ) / m < (1 : ℝ) / (d * (d + 1) : ℕ) :=
      one_div_lt_one_div_of_lt hdn_pos hdn_lt_real
    have hupper : (1 : ℝ) / (d + 1 : ℕ) + (1 : ℝ) / m < (1 : ℝ) / d := by
      calc
        (1 : ℝ) / (d + 1 : ℕ) + (1 : ℝ) / m
            < (1 : ℝ) / (d + 1 : ℕ) + (1 : ℝ) / (d * (d + 1) : ℕ) := by linarith
        _ = (1 : ℝ) / d := one_div_succ_add_one_div_mul_succ hd1
    have hlower : (1 : ℝ) / (d + 1 : ℕ) < (1 : ℝ) / (d + 1 : ℕ) + (1 : ℝ) / m := by
      have : (0 : ℝ) < (1 : ℝ) / m := by positivity
      linarith
    by_cases hkn : d + 1 ≤ k
    · have hkn_real : ((d + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkn
      have hle : (1 : ℝ) / k ≤ (1 : ℝ) / (d + 1 : ℕ) :=
        one_div_le_one_div_of_le (by positivity) hkn_real
      linarith
    · have hkd : k ≤ d := by omega
      have hkd_real : (k : ℝ) ≤ d := by exact_mod_cast hkd
      have hge : (1 : ℝ) / d ≤ (1 : ℝ) / k :=
        one_div_le_one_div_of_le hk_pos hkd_real
      linarith

/-- The set of second coordinates `Prod.snd '' planarGCCNotCCCSet` is countable. -/
theorem countable_image_snd_planarGCCNotCCCSet :
    (Prod.snd '' planarGCCNotCCCSet).Countable := by
  let S : Set ℝ :=
    ({0} : Set ℝ) ∪ Set.range (fun n : ℕ ↦ (1 : ℝ) / n) ∪
      Set.range (fun nm : ℕ × ℕ ↦ (1 : ℝ) / nm.1 + (1 : ℝ) / nm.2)
  have hS : S.Countable :=
    ((countable_singleton 0).union (countable_range _)).union (countable_range _)
  refine hS.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  rcases mem_planarGCCNotCCCSet_iff.mp hp with ⟨n, -, rfl⟩ | ⟨n, -, hp_band⟩ | rfl
  · exact Or.inl (Or.inr ⟨n, rfl⟩)
  · obtain ⟨m, -, -, hp2⟩ := mem_planarLadderBand_iff.mp hp_band
    exact Or.inr ⟨(n, m), hp2.symm⟩
  · exact Or.inl (Or.inl rfl)

/-- Every nonempty open interval `(a, b)` in `ℝ` contains a height `r` missed by
`Prod.snd '' planarGCCNotCCCSet`. -/
theorem exists_mem_Ioo_notMem_image_snd_planarGCCNotCCCSet {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∉ Prod.snd '' planarGCCNotCCCSet := by
  by_contra h
  push Not at h
  have hcount : (Set.Ioo a b).Countable := countable_image_snd_planarGCCNotCCCSet.mono h
  have hle : b ≤ a := Cardinal.Real.Ioo_countable_iff.mp hcount
  linarith

/-- For any height `r ∉ Prod.snd '' planarGCCNotCCCSet`, the horizontal sublevel set
`{p : ↥planarGCCNotCCCSet | p.1.2 < r}` coincides with `{p | p.1.2 ≤ r}` and is clopen in
`↥planarGCCNotCCCSet`. -/
theorem isClopen_snd_lt_planarGCCNotCCCSet {r : ℝ}
    (hr : r ∉ Prod.snd '' planarGCCNotCCCSet) :
    IsClopen {p : ↥planarGCCNotCCCSet | p.1.2 < r} := by
  have heq :
      {p : ↥planarGCCNotCCCSet | p.1.2 < r} = {p : ↥planarGCCNotCCCSet | p.1.2 ≤ r} := by
    ext p
    simp only [mem_ofPred_eq]
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq_r ↦ ?_⟩
    exact hr ⟨p.1, p.2, heq_r⟩
  refine ⟨?_, isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)⟩
  rw [heq]
  exact isClosed_Iic.preimage (continuous_snd.comp continuous_subtype_val)

private lemma eq_zero_zero_of_snd_eq_zero {p : ℝ × ℝ} (hp : p ∈ planarGCCNotCCCSet)
    (hp2 : p.2 = 0) :
    p = (0, 0) := by
  rcases mem_planarGCCNotCCCSet_iff.mp hp with ⟨n, hn, rfl⟩ | ⟨n, hn, hp_band⟩ | hp0
  · have hn_pos : (0 : ℝ) < (1 : ℝ) / n := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith [hp2]
  · obtain ⟨m, hm, -, hy⟩ := mem_planarLadderBand_iff.mp hp_band
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hy_pos : (0 : ℝ) < (1 : ℝ) / n + (1 : ℝ) / m := by positivity
    linarith [hp2.symm.trans hy]
  · exact hp0

private lemma eq_right_pole_of_snd_eq_one_div {p : ℝ × ℝ} {k : ℕ} (hp : p ∈ planarGCCNotCCCSet)
    (hk : 1 ≤ k) (hp2 : p.2 = (1 : ℝ) / k) :
    p = (1, (1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < (1 : ℝ) / k := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  rcases mem_planarGCCNotCCCSet_iff.mp hp with ⟨n, -, rfl⟩ | ⟨n, hn, hp_band⟩ | rfl
  · exact Prod.ext rfl hp2
  · obtain ⟨m, hm, -, hy⟩ := mem_planarLadderBand_iff.mp hp_band
    exact False.elim (one_div_add_one_div_ne_one_div hn hm hk (hy.symm.trans hp2))
  · linarith [hp2]

private lemma fst_mem_Icc_of_snd_eq_rung {p : ℝ × ℝ} {n m : ℕ} (hp : p ∈ planarGCCNotCCCSet)
    (hn : 1 ≤ n) (hm : n ^ 2 + 1 ≤ m) (hp2 : p.2 = (1 : ℝ) / n + (1 : ℝ) / m) :
    p.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpos : (0 : ℝ) < (1 : ℝ) / n + (1 : ℝ) / m := by positivity
  rcases mem_planarGCCNotCCCSet_iff.mp hp with ⟨k, hk, rfl⟩ | ⟨n', -, hp_band⟩ | rfl
  · exact False.elim (one_div_add_one_div_ne_one_div hn hm hk hp2.symm)
  · obtain ⟨_, -, hx, -⟩ := mem_planarLadderBand_iff.mp hp_band
    exact hx
  · linarith [hp2]

private lemma mem_connectedComponent_of_snd_eq {p q : ↥planarGCCNotCCCSet}
    (h : q.1.2 = p.1.2) :
    q ∈ connectedComponent p := by
  rcases mem_planarGCCNotCCCSet_iff.mp p.2 with ⟨k, hk, hp⟩ | ⟨n, hn, hp_band⟩ | hp
  · have hp2 : p.1.2 = (1 : ℝ) / k := by rw [hp]
    have hq_eq : q.1 = (1, (1 : ℝ) / k) :=
      eq_right_pole_of_snd_eq_one_div q.2 hk (h.trans hp2)
    have hqp : q = p := Subtype.ext (hq_eq.trans hp.symm)
    exact hqp ▸ mem_connectedComponent
  · obtain ⟨m, hm, hp1, hp2⟩ := mem_planarLadderBand_iff.mp hp_band
    have hq2 : q.1.2 = (1 : ℝ) / n + (1 : ℝ) / m := h.trans hp2
    have hq1 : q.1.1 ∈ Set.Icc (0 : ℝ) 1 := fst_mem_Icc_of_snd_eq_rung q.2 hn hm hq2
    let seg : Set.Icc (0 : ℝ) 1 → ↥planarGCCNotCCCSet :=
      fun t ↦ ⟨(t.1, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hn hm t.2⟩
    have hseg : Continuous seg :=
      Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
    have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hpre : IsPreconnected (Set.range seg) := isPreconnected_range hseg
    have hp_seg : p ∈ Set.range seg := ⟨⟨p.1.1, hp1⟩, Subtype.ext (Prod.ext rfl hp2.symm)⟩
    have hq_seg : q ∈ Set.range seg := ⟨⟨q.1.1, hq1⟩, Subtype.ext (Prod.ext rfl hq2.symm)⟩
    exact hpre.subset_connectedComponent hp_seg hq_seg
  · have hp2 : p.1.2 = 0 := by rw [hp]
    have hq_eq : q.1 = (0, 0) := eq_zero_zero_of_snd_eq_zero q.2 (h.trans hp2)
    have hqp : q = p := Subtype.ext (hq_eq.trans hp.symm)
    exact hqp ▸ mem_connectedComponent

private lemma exists_clopen_sep_of_snd_ne {p q : ↥planarGCCNotCCCSet}
    (hne : q.1.2 ≠ p.1.2) :
    ∃ s : Set ↥planarGCCNotCCCSet, IsClopen s ∧ p ∈ s ∧ q ∉ s := by
  rcases lt_or_gt_of_ne hne with hqp | hpq
  · obtain ⟨r, ⟨hqr, hrp⟩, hr_not⟩ := exists_mem_Ioo_notMem_image_snd_planarGCCNotCCCSet hqp
    refine ⟨{z : ↥planarGCCNotCCCSet | z.1.2 < r}ᶜ,
      (isClopen_snd_lt_planarGCCNotCCCSet hr_not).compl, ?_, ?_⟩
    · simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      exact hrp.le
    · simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      exact not_le_of_gt hqr
  · obtain ⟨r, ⟨hpr, hrq⟩, hr_not⟩ := exists_mem_Ioo_notMem_image_snd_planarGCCNotCCCSet hpq
    refine ⟨{z : ↥planarGCCNotCCCSet | z.1.2 < r},
      isClopen_snd_lt_planarGCCNotCCCSet hr_not, hpr, ?_⟩
    simp only [mem_ofPred_eq, not_lt]
    exact hrq.le

private lemma connectedComponent_eq_sInter_isClopen_of_clopen_sep
    {X : Type*} [TopologicalSpace X] {x : X}
    (h : ∀ y ∉ connectedComponent x, ∃ s : Set X, IsClopen s ∧ x ∈ s ∧ y ∉ s) :
    connectedComponent x = ⋂₀ {s : Set X | IsClopen s ∧ x ∈ s} := by
  refine Subset.antisymm (subset_sInter fun _ ⟨hs, hx⟩ ↦ hs.connectedComponent_subset hx) ?_
  intro y hy
  by_contra hny
  obtain ⟨s, hs, hxs, hys⟩ := h y hny
  exact hys (mem_sInter.mp hy s ⟨hs, hxs⟩)

private lemma homeomorph_image_sInter_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e '' ⋂₀ {s : Set X | IsClopen s ∧ x ∈ s} = ⋂₀ {t : Set Y | IsClopen t ∧ e x ∈ t} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine mem_sInter.mpr fun t ⟨ht, hxt⟩ ↦ ?_
    exact mem_sInter.mp hz (e ⁻¹' t) ⟨ht.preimage e.continuous, hxt⟩
  · intro hy
    refine ⟨e.symm y, mem_sInter.mpr fun s ⟨hs, hxs⟩ ↦ ?_, e.apply_symm_apply y⟩
    have hpre_cl : IsClopen (e.symm ⁻¹' s) := hs.preimage e.symm.continuous
    have hx_mem : e x ∈ e.symm ⁻¹' s := by
      simpa only [mem_preimage, e.symm_apply_apply] using hxs
    exact mem_sInter.mp hy (e.symm ⁻¹' s) ⟨hpre_cl, hx_mem⟩

/-- Every connected component of `↥planarGCCNotCCCSet` coincides with its quasicomponent. -/
theorem connectedComponent_eq_quasicomponent_planarGCCNotCCCSet (p : ↥planarGCCNotCCCSet) :
    connectedComponent p = ⋂₀ {s : Set ↥planarGCCNotCCCSet | IsClopen s ∧ p ∈ s} := by
  refine connectedComponent_eq_sInter_isClopen_of_clopen_sep fun q hq ↦ ?_
  have hne : q.1.2 ≠ p.1.2 := fun heq ↦ hq (mem_connectedComponent_of_snd_eq heq)
  exact exists_clopen_sep_of_snd_ne hne

/-- Two points of `↥planarGCCNotCCCSet` belong to the same connected component if and only if they
have the same second coordinate. -/
@[simp, grind =]
theorem mem_connectedComponent_planarGCCNotCCCSet_iff {p q : ↥planarGCCNotCCCSet} :
    q ∈ connectedComponent p ↔ q.1.2 = p.1.2 := by
  refine ⟨fun hq ↦ ?_, mem_connectedComponent_of_snd_eq⟩
  by_contra hne
  obtain ⟨s, hs, hps, hqs⟩ := exists_clopen_sep_of_snd_ne hne
  exact hqs (hs.connectedComponent_subset hps hq)

/-- Two points of `↥planarGCCNotCCCSet` belong to the same quasicomponent if and only if they have
the same second coordinate. -/
theorem mem_quasicomponent_planarGCCNotCCCSet_iff {p q : ↥planarGCCNotCCCSet} :
    q ∈ ⋂₀ {s : Set ↥planarGCCNotCCCSet | IsClopen s ∧ p ∈ s} ↔ q.1.2 = p.1.2 := by
  rw [← connectedComponent_eq_quasicomponent_planarGCCNotCCCSet,
    mem_connectedComponent_planarGCCNotCCCSet_iff]

/-- The `k`-th right-pole point `⟨(1, 1 / k), _⟩` (`k ≥ 1`) in `↥planarGCCNotCCCSet`. -/
noncomputable def planarRightPole {k : ℕ} (hk : 1 ≤ k) : ↥planarGCCNotCCCSet :=
  ⟨(1, (1 : ℝ) / k), right_pole_mem_planarGCCNotCCCSet hk⟩

/-- Definitional unfolding of `Papers.arxiv_2404_04203.planarRightPole`. -/
theorem planarRightPole_def {k : ℕ} (hk : 1 ≤ k) :
    planarRightPole hk = ⟨(1, (1 : ℝ) / k), right_pole_mem_planarGCCNotCCCSet hk⟩ := by
  rfl

/-- Underlying point in `ℝ × ℝ` of `Papers.arxiv_2404_04203.planarRightPole`. -/
@[simp, grind =]
theorem coe_planarRightPole {k : ℕ} (hk : 1 ≤ k) :
    (planarRightPole hk : ℝ × ℝ) = (1, (1 : ℝ) / k) := by
  rfl

/-- For every `k ≥ 1`, the connected component of `planarRightPole hk` in `↥planarGCCNotCCCSet` is
the singleton `{planarRightPole hk}`. -/
theorem connectedComponent_planarRightPole {k : ℕ} (hk : 1 ≤ k) :
    connectedComponent (planarRightPole hk) = {planarRightPole hk} := by
  ext q
  simp only [mem_connectedComponent_planarGCCNotCCCSet_iff, coe_planarRightPole,
    mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ by rw [hq, coe_planarRightPole]⟩
  exact Subtype.ext (eq_right_pole_of_snd_eq_one_div q.2 hk hq)

/-- For every `k ≥ 1`, the quasicomponent of `planarRightPole hk` in `↥planarGCCNotCCCSet` is the
singleton `{planarRightPole hk}`. -/
theorem quasicomponent_planarRightPole {k : ℕ} (hk : 1 ≤ k) :
    ⋂₀ {s : Set ↥planarGCCNotCCCSet | IsClopen s ∧ planarRightPole hk ∈ s} =
      {planarRightPole hk} := by
  rw [← connectedComponent_eq_quasicomponent_planarGCCNotCCCSet,
    connectedComponent_planarRightPole]

/-- The subset `{x_k : k ≥ 1} = {(1, 1 / k) : k ≥ 1}` viewed inside `↥planarGCCNotCCCSet`. -/
def planarRightPoleSet : Set ↥planarGCCNotCCCSet :=
  {q : ↥planarGCCNotCCCSet | ∃ k ≥ (1 : ℕ), q.1 = (1, (1 : ℝ) / k)}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.planarRightPoleSet`. -/
theorem planarRightPoleSet_def :
    planarRightPoleSet =
      {q : ↥planarGCCNotCCCSet | ∃ k ≥ (1 : ℕ), q.1 = (1, (1 : ℝ) / k)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.planarRightPoleSet`. -/
@[simp, grind =]
theorem mem_planarRightPoleSet_iff {q : ↥planarGCCNotCCCSet} :
    q ∈ planarRightPoleSet ↔ ∃ k ≥ (1 : ℕ), q.1 = (1, (1 : ℝ) / k) := by
  rfl

/-- The right-pole subset `planarRightPoleSet` of `↥planarGCCNotCCCSet` is infinite. -/
theorem infinite_planarRightPoleSet : planarRightPoleSet.Infinite := by
  let f : ℕ → ↥planarGCCNotCCCSet := fun n ↦ planarRightPole (Nat.succ_le_succ (Nat.zero_le n))
  have hf_inj : Injective f := by
    intro a b hab
    have hval : (1 : ℝ) / (a + 1 : ℕ) = (1 : ℝ) / (b + 1 : ℕ) :=
      congrArg (fun q : ↥planarGCCNotCCCSet ↦ q.1.2) hab
    simp only [one_div] at hval
    have hcast : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := inv_inj.mp hval
    have hnat : a + 1 = b + 1 := Nat.cast_injective hcast
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩

/-- The right-pole subset `planarRightPoleSet` is closed in `↥planarGCCNotCCCSet` because its
unique ambient accumulation point `(1, 0)` does not belong to `planarGCCNotCCCSet`. -/
theorem isClosed_planarRightPoleSet : IsClosed planarRightPoleSet := by
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1, (1 : ℝ) / ((n : ℝ) + 1))
  have htend : Tendsto seq atTop (𝓝 ((1 : ℝ), (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  have hP_closed : IsClosed (insert ((1 : ℝ), (0 : ℝ)) (Set.range seq)) :=
    htend.isCompact_insert_range.isClosed
  have h10_not : ((1 : ℝ), (0 : ℝ)) ∉ planarGCCNotCCCSet := by
    intro hmem
    have heq := eq_zero_zero_of_snd_eq_zero hmem rfl
    exact one_ne_zero (congrArg Prod.fst heq)
  have hpre :
      (Subtype.val : ↥planarGCCNotCCCSet → ℝ × ℝ) ⁻¹'
        insert ((1 : ℝ), (0 : ℝ)) (Set.range seq) = planarRightPoleSet := by
    ext q
    simp only [mem_preimage, mem_insert_iff, mem_range, mem_planarRightPoleSet_iff]
    constructor
    · rintro (hq0 | ⟨n, hqn⟩)
      · exact False.elim (h10_not (hq0 ▸ q.2))
      · refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
        simpa [seq, Nat.cast_add, Nat.cast_one] using hqn.symm
    · rintro ⟨k, hk, hqk⟩
      refine Or.inr ⟨k - 1, ?_⟩
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1
      simp only [seq, hcast]
      exact hqk.symm
  rw [← hpre]
  exact hP_closed.preimage continuous_subtype_val

/-- The subspace `↥planarRightPoleSet` carries the discrete topology. -/
theorem discreteTopology_planarRightPoleSet : DiscreteTopology ↥planarRightPoleSet := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  obtain ⟨k, hk, hqk⟩ := mem_planarRightPoleSet_iff.mp a.2
  let u : ℝ := if k = 1 then 2 else (1 : ℝ) / (k - 1 : ℕ)
  let l : ℝ := (1 : ℝ) / (k + 1 : ℕ)
  have heq : ({a} : Set ↥planarRightPoleSet) =
      {z : ↥planarRightPoleSet | z.1.1.2 ∈ Set.Ioo l u} := by
    ext b
    obtain ⟨j, hj, hbz⟩ := mem_planarRightPoleSet_iff.mp b.2
    simp only [mem_singleton_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro rfl
      have hq2 : b.1.1.2 = (1 : ℝ) / k := by rw [hqk]
      rw [hq2]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hl : l < (1 : ℝ) / k :=
        one_div_lt_one_div_of_lt hk_pos (by exact_mod_cast (by omega : k < k + 1))
      refine ⟨hl, ?_⟩
      dsimp only [u]
      split_ifs with hk1
      · subst hk1
        norm_num
      · have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
        exact one_div_lt_one_div_of_lt hkm1_pos (by exact_mod_cast (by omega : k - 1 < k))
    · rintro ⟨hl, hu⟩
      have hb2 : b.1.1.2 = (1 : ℝ) / j := by rw [hbz]
      rw [hb2] at hl hu
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hj_lt : j < k + 1 := by
        have hcast : (j : ℝ) < (k + 1 : ℕ) :=
          (one_div_lt_one_div (by positivity) hj_pos).mp hl
        exact_mod_cast hcast
      have hk_le_j : k ≤ j := by
        dsimp only [u] at hu
        split_ifs at hu with hk1
        · omega
        · have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
          have hcast : ((k - 1 : ℕ) : ℝ) < j :=
            (one_div_lt_one_div hj_pos hkm1_pos).mp hu
          have hnat : k - 1 < j := by exact_mod_cast hcast
          omega
      have hjk : j = k := by omega
      subst hjk
      exact Subtype.ext (Subtype.ext (hbz.trans hqk.symm))
  rw [heq]
  exact isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- The right-pole subset `planarRightPoleSet` is a discrete subset of `↥planarGCCNotCCCSet`. -/
theorem isDiscrete_planarRightPoleSet : IsDiscrete planarRightPoleSet :=
  isDiscrete_iff_discreteTopology.mpr discreteTopology_planarRightPoleSet

/-- `↥planarGCCNotCCCSet` has no compact subset intersecting every quasicomponent. -/
theorem not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet :
    ¬ ∃ K : Set ↥planarGCCNotCCCSet,
      IsCompact K ∧ ∀ p : ↥planarGCCNotCCCSet,
        (K ∩ ⋂₀ {s : Set ↥planarGCCNotCCCSet | IsClopen s ∧ p ∈ s}).Nonempty := by
  rintro ⟨K, hK, hinter⟩
  have hsub : planarRightPoleSet ⊆ K := by
    rintro q ⟨k, hk, hqk⟩
    have hq_eq : q = planarRightPole hk := Subtype.ext hqk
    obtain ⟨z, hzK, hzq⟩ := hinter (planarRightPole hk)
    rw [quasicomponent_planarRightPole hk, mem_singleton_iff] at hzq
    exact hq_eq ▸ hzq ▸ hzK
  have hP_compact : IsCompact planarRightPoleSet :=
    hK.of_isClosed_subset isClosed_planarRightPoleSet hsub
  have : CompactSpace ↥planarRightPoleSet := isCompact_iff_compactSpace.mp hP_compact
  have : DiscreteTopology ↥planarRightPoleSet := discreteTopology_planarRightPoleSet
  have hfin : Finite ↥planarRightPoleSet := finite_of_compact_of_discrete
  exact infinite_planarRightPoleSet (Set.toFinite planarRightPoleSet)

/-- The planar ladder subspace `↥planarGCCNotCCCSet` is not a CCC space. -/
theorem not_isCCCSpace_planarGCCNotCCCSet : ¬ IsCCCSpace ↥planarGCCNotCCCSet := by
  rw [isCCCSpace_iff_exists_isCompact_inter_connectedComponent]
  rintro ⟨K, hK, hinter⟩
  refine not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet ⟨K, hK, fun p ↦ ?_⟩
  rw [← connectedComponent_eq_quasicomponent_planarGCCNotCCCSet]
  exact hinter p

private lemma rung_mem_of_isClopen_mem {n m : ℕ} {x₀ x : ℝ} {S : Set ↥planarGCCNotCCCSet}
    (hn : 1 ≤ n) (hm : n ^ 2 + 1 ≤ m) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : IsClopen S)
    (hmem : (⟨(x₀, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hn hm hx₀⟩ :
      ↥planarGCCNotCCCSet) ∈ S) :
    (⟨(x, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hn hm hx⟩ :
      ↥planarGCCNotCCCSet) ∈ S := by
  let g : Set.Icc (0 : ℝ) 1 → ↥planarGCCNotCCCSet :=
    fun t ↦ ⟨(t.1, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hn hm t.2⟩
  have hg : Continuous g :=
    Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
  have hconn : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have huniv : g ⁻¹' S = Set.univ := (hS.preimage hg).eq_univ ⟨⟨x₀, hx₀⟩, hmem⟩
  have hx_mem : (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1) ∈ g ⁻¹' S := huniv ▸ mem_univ _
  exact hx_mem

private lemma exists_nat_band_tail_subset_of_isClopen {S : Set ↥planarGCCNotCCCSet}
    (hS : IsClopen S)
    (h0 : (⟨(0, 0), zero_zero_mem_planarGCCNotCCCSet⟩ : ↥planarGCCNotCCCSet) ∈ S) :
    ∃ N₀ : ℕ,
      (∀ n (hnN : N₀ < n) m (hm : n ^ 2 + 1 ≤ m) x (hx : x ∈ Set.Icc (0 : ℝ) 1),
        (⟨(x, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet (by omega) hm hx⟩ :
          ↥planarGCCNotCCCSet) ∈ S) ∧
      (∀ n (hnN : N₀ < n), planarRightPole (by omega : 1 ≤ n) ∈ S) := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS.isOpen
  have h0W : ((0 : ℝ), (0 : ℝ)) ∈ W := by
    have : (⟨(0, 0), zero_zero_mem_planarGCCNotCCCSet⟩ : ↥planarGCCNotCCCSet) ∈
        Subtype.val ⁻¹' W := hW_eq ▸ h0
    exact this
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open (0, 0) h0W
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  have hN₀_pos : (0 : ℝ) < N₀ := lt_trans (by positivity) hN₀
  have hrung : ∀ n (hnN : N₀ < n) m (hm : n ^ 2 + 1 ≤ m) x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (⟨(x, (1 : ℝ) / n + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet (by omega) hm hx⟩ :
        ↥planarGCCNotCCCSet) ∈ S := by
    intro n hnN m hm x hx
    have hn1 : 1 ≤ n := by omega
    have hn_gt_real : (N₀ : ℝ) < n := by exact_mod_cast hnN
    have hm_ge_n : (n : ℝ) ≤ m := by
      have : n ≤ n ^ 2 + 1 := by nlinarith
      exact_mod_cast (le_trans this hm)
    have hn_pos : (0 : ℝ) < n := lt_trans hN₀_pos hn_gt_real
    have hsum_pos : (0 : ℝ) < (1 : ℝ) / n + (1 : ℝ) / m := by positivity
    have hsum_lt : (1 : ℝ) / n + (1 : ℝ) / m < δ := by
      have h1 : (1 : ℝ) / m ≤ (1 : ℝ) / n := one_div_le_one_div_of_le hn_pos hm_ge_n
      have h2 : (1 : ℝ) / n < (1 : ℝ) / N₀ := one_div_lt_one_div_of_lt hN₀_pos hn_gt_real
      have h3 : 2 / (N₀ : ℝ) < δ := (div_lt_iff₀ hδ_pos).mp hN₀ |> fun h ↦ by
        exact (div_lt_iff₀ hN₀_pos).mpr (by linarith)
      have h12 : (1 : ℝ) / N₀ + (1 : ℝ) / N₀ = 2 / N₀ := by ring
      linarith
    have hleft_S :
        (⟨(0, (1 : ℝ) / n + (1 : ℝ) / m),
          rung_mem_planarGCCNotCCCSet hn1 hm ⟨le_rfl, zero_le_one⟩⟩ : ↥planarGCCNotCCCSet) ∈ S := by
      rw [← hW_eq]
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, sub_zero, abs_of_pos hsum_pos, max_eq_right hsum_pos.le]
      exact hsum_lt
    exact rung_mem_of_isClopen_mem hn1 hm ⟨le_rfl, zero_le_one⟩ hx hS hleft_S
  refine ⟨N₀, hrung, fun n hnN ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  let seq : ℕ → ↥planarGCCNotCCCSet := fun j ↦
    ⟨(1, (1 : ℝ) / n + (1 : ℝ) / (j + (n ^ 2 + 1) : ℕ)),
      rung_mem_planarGCCNotCCCSet hn1 (by omega) ⟨zero_le_one, le_rfl⟩⟩
  have htend₀ : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend₁ : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j + (n ^ 2 + 1) : ℕ)) atTop (𝓝 (0 : ℝ)) := by
    refine (htend₀.comp (tendsto_add_atTop_nat (n ^ 2))).congr fun j ↦ ?_
    dsimp only [Function.comp_def]
    push_cast
    ring
  have htend : Tendsto seq atTop (𝓝 (planarRightPole hn1)) := by
    refine tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds ?_)
    simpa only [add_zero] using tendsto_const_nhds.add htend₁
  exact hS.isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun j ↦ hrung n hnN (j + (n ^ 2 + 1)) (by omega) 1 ⟨zero_le_one, le_rfl⟩)

private lemma exists_nat_rung_tail_subset_of_pole_mem {k : ℕ} (hk : 1 ≤ k)
    {S : Set ↥planarGCCNotCCCSet} (hS : IsClopen S) (hpole : planarRightPole hk ∈ S) :
    ∃ M : ℕ, ∀ m (hm : max (k ^ 2 + 1) M ≤ m) x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (⟨(x, (1 : ℝ) / k + (1 : ℝ) / m),
        rung_mem_planarGCCNotCCCSet hk (le_of_max_le_left hm) hx⟩ : ↥planarGCCNotCCCSet) ∈ S := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hS.isOpen
  have hpW : ((1 : ℝ), (1 : ℝ) / k) ∈ W := by
    have : planarRightPole hk ∈ Subtype.val ⁻¹' W := hW_eq ▸ hpole
    exact this
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open (1, (1 : ℝ) / k) hpW
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM_pos : (0 : ℝ) < M := lt_trans (by positivity) hM
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  have hm1 : k ^ 2 + 1 ≤ m := le_of_max_le_left hm
  have hmM : M ≤ m := le_of_max_le_right hm
  have hm_real : (M : ℝ) ≤ m := by exact_mod_cast hmM
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hM_pos hm_real
  have h1m_lt : (1 : ℝ) / m < ε := by
    have hle : (1 : ℝ) / m ≤ 1 / M := one_div_le_one_div_of_le hM_pos hm_real
    have hlt : (1 : ℝ) / M < ε :=
      (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hε_pos).mp hM |> fun h ↦ by linarith)
    linarith
  have hright_S :
      (⟨(1, (1 : ℝ) / k + (1 : ℝ) / m),
        rung_mem_planarGCCNotCCCSet hk hm1 ⟨zero_le_one, le_rfl⟩⟩ : ↥planarGCCNotCCCSet) ∈ S := by
    rw [← hW_eq]
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    have hpos_m : (0 : ℝ) < (1 : ℝ) / m := by positivity
    simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos_m,
      max_eq_right hpos_m.le]
    exact h1m_lt
  exact rung_mem_of_isClopen_mem hk hm1 ⟨zero_le_one, le_rfl⟩ hx hS hright_S

/-- The planar ladder subspace `↥planarGCCNotCCCSet` is a GCC space. -/
instance instIsGCCSpacePlanarGCCNotCCCSet : IsGCCSpace ↥planarGCCNotCCCSet := by
  rw [isGCCSpace_iff_countable_clopen_cover]
  intro U hU hcov
  classical
  have hex_mem : ∀ p : ↥planarGCCNotCCCSet, ∃ i : ℕ, p ∈ U i :=
    fun p ↦ mem_iUnion.mp (hcov ▸ mem_univ p)
  let z₀ : ↥planarGCCNotCCCSet := ⟨(0, 0), zero_zero_mem_planarGCCNotCCCSet⟩
  obtain ⟨i₀, hi₀⟩ := hex_mem z₀
  obtain ⟨N₀, hN₀_rung, hN₀_pole⟩ := exists_nat_band_tail_subset_of_isClopen (hU i₀) hi₀
  let idxPole : ℕ → ℕ := fun k ↦
    if hk : 1 ≤ k then Classical.choose (hex_mem (planarRightPole hk)) else 0
  have hidxPole_mem : ∀ {k : ℕ} (hk : 1 ≤ k), planarRightPole hk ∈ U (idxPole k) := by
    intro k hk
    dsimp only [idxPole]
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hex_mem (planarRightPole hk))
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, ∀ (hk : 1 ≤ k) m (hm : max (k ^ 2 + 1) M ≤ m)
      x (hx : x ∈ Set.Icc (0 : ℝ) 1),
        (⟨(x, (1 : ℝ) / k + (1 : ℝ) / m),
          rung_mem_planarGCCNotCCCSet hk (le_of_max_le_left hm) hx⟩ :
            ↥planarGCCNotCCCSet) ∈ U (idxPole k) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨M, hM⟩ :=
        exists_nat_rung_tail_subset_of_pole_mem hk (hU (idxPole k)) (hidxPole_mem hk)
      exact ⟨M, fun _ ↦ hM⟩
    · exact ⟨0, fun hk' ↦ False.elim (hk hk')⟩
  choose M hM using hex_M
  let idxRung : ℕ → ℕ → ℕ := fun k m ↦
    if hkm : 1 ≤ k ∧ k ^ 2 + 1 ≤ m then
      Classical.choose
        (hex_mem ⟨(0, (1 : ℝ) / k + (1 : ℝ) / m),
          rung_mem_planarGCCNotCCCSet hkm.1 hkm.2 ⟨le_rfl, zero_le_one⟩⟩)
    else 0
  have hidxRung_mem : ∀ {k m : ℕ} (hk : 1 ≤ k) (hm : k ^ 2 + 1 ≤ m)
      {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (⟨(x, (1 : ℝ) / k + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hk hm hx⟩ :
        ↥planarGCCNotCCCSet) ∈ U (idxRung k m) := by
    intro k m hk hm x hx
    have hleft :
        (⟨(0, (1 : ℝ) / k + (1 : ℝ) / m),
          rung_mem_planarGCCNotCCCSet hk hm ⟨le_rfl, zero_le_one⟩⟩ :
            ↥planarGCCNotCCCSet) ∈ U (idxRung k m) := by
      dsimp only [idxRung]
      rw [dite_eq_left ⟨hk, hm⟩]
      exact Classical.choose_spec
        (hex_mem ⟨(0, (1 : ℝ) / k + (1 : ℝ) / m),
          rung_mem_planarGCCNotCCCSet hk hm ⟨le_rfl, zero_le_one⟩⟩)
    exact rung_mem_of_isClopen_mem hk hm ⟨le_rfl, zero_le_one⟩ hx (hU (idxRung k m)) hleft
  let t : Finset ℕ :=
    insert i₀
      ((Finset.Icc 1 N₀).image idxPole ∪
        (Finset.Icc 1 N₀).biUnion fun k ↦ (Finset.Ico (k ^ 2 + 1) (M k)).image (idxRung k))
  refine ⟨t, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
  rcases mem_planarGCCNotCCCSet_iff.mp p.2 with ⟨k, hk, hp⟩ | ⟨k, hk, hp_band⟩ | hp
  · have hp_eq : p = planarRightPole hk := Subtype.ext hp
    subst hp_eq
    by_cases hkN : k ≤ N₀
    · refine mem_biUnion ?_ (hidxPole_mem hk)
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem idxPole (Finset.mem_Icc.mpr ⟨hk, hkN⟩)))
    · push Not at hkN
      exact mem_biUnion (Finset.mem_insert_self i₀ _) (hN₀_pole k hkN)
  · obtain ⟨m, hm, hp1, hp2⟩ := mem_planarLadderBand_iff.mp hp_band
    have hp_eq :
        p = ⟨(p.1.1, (1 : ℝ) / k + (1 : ℝ) / m), rung_mem_planarGCCNotCCCSet hk hm hp1⟩ :=
      Subtype.ext (Prod.ext rfl hp2)
    rw [hp_eq]
    by_cases hkN : k ≤ N₀
    · by_cases hmM : M k ≤ m
      · refine mem_biUnion ?_ (hM k hk m (max_le hm hmM) p.1.1 hp1)
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem idxPole (Finset.mem_Icc.mpr ⟨hk, hkN⟩)))
      · push Not at hmM
        refine mem_biUnion ?_ (hidxRung_mem hk hm hp1)
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hk, hkN⟩,
            Finset.mem_image_of_mem (idxRung k) (Finset.mem_Ico.mpr ⟨hm, hmM⟩)⟩
    · push Not at hkN
      exact mem_biUnion (Finset.mem_insert_self i₀ _) (hN₀_rung k hkN m hm p.1.1 hp1)
  · have hp_eq : p = z₀ := Subtype.ext hp
    subst hp_eq
    exact mem_biUnion (Finset.mem_insert_self i₀ _) hi₀

/-- The planar ladder subspace `↥planarGCCNotCCCSet` is a GCC space. -/
theorem isGCCSpace_planarGCCNotCCCSet : IsGCCSpace ↥planarGCCNotCCCSet :=
  inferInstance

/-- There exists a subspace `X` of `ℝ × ℝ` that is a GCC space, is not a CCC space, has every
connected component equal to its quasicomponent, and admits no compact subset intersecting every
quasicomponent. -/
theorem exists_subspace_prod_real_isGCCSpace_not_isCCCSpace :
    ∃ X : Set (ℝ × ℝ),
      IsGCCSpace ↥X ∧ ¬ IsCCCSpace ↥X ∧
        (∀ p : ↥X, connectedComponent p = ⋂₀ {s : Set ↥X | IsClopen s ∧ p ∈ s}) ∧
        ¬ ∃ K : Set ↥X, IsCompact K ∧
          ∀ p : ↥X, (K ∩ ⋂₀ {s : Set ↥X | IsClopen s ∧ p ∈ s}).Nonempty :=
  ⟨planarGCCNotCCCSet, isGCCSpace_planarGCCNotCCCSet, not_isCCCSpace_planarGCCNotCCCSet,
    connectedComponent_eq_quasicomponent_planarGCCNotCCCSet,
    not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet⟩

end RepairedPlanarSpace

/-! ### 3. Transport to the Euclidean plane `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanPlane

private noncomputable def euclideanTwoHomeomorphProd : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).trans Homeomorph.finTwoArrow

/-- The planar GCC-not-CCC subspace transported to `EuclideanSpace ℝ (Fin 2)` via `(v 0, v 1)`. -/
noncomputable def euclideanGCCNotCCCSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v : EuclideanSpace ℝ (Fin 2) | (v 0, v 1) ∈ planarGCCNotCCCSet}

/-- Definitional unfolding of `Papers.arxiv_2404_04203.euclideanGCCNotCCCSet`. -/
theorem euclideanGCCNotCCCSet_def :
    euclideanGCCNotCCCSet =
      {v : EuclideanSpace ℝ (Fin 2) | (v 0, v 1) ∈ planarGCCNotCCCSet} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2404_04203.euclideanGCCNotCCCSet`. -/
@[simp, grind =]
theorem mem_euclideanGCCNotCCCSet_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ euclideanGCCNotCCCSet ↔ (v 0, v 1) ∈ planarGCCNotCCCSet := by
  rfl

private lemma euclideanTwoHomeomorphProd_symm_mem (q : ↥planarGCCNotCCCSet) :
    euclideanTwoHomeomorphProd.symm q.1 ∈ euclideanGCCNotCCCSet := by
  have h := euclideanTwoHomeomorphProd.apply_symm_apply q.1
  have h0 : euclideanTwoHomeomorphProd.symm q.1 0 = q.1.1 := congrArg Prod.fst h
  have h1 : euclideanTwoHomeomorphProd.symm q.1 1 = q.1.2 := congrArg Prod.snd h
  rw [mem_euclideanGCCNotCCCSet_iff, h0, h1]
  exact q.2

/-- Canonical homeomorphism between `↥euclideanGCCNotCCCSet` and `↥planarGCCNotCCCSet` induced by
`v ↦ (v 0, v 1)`. -/
noncomputable def euclideanGCCNotCCCSetHomeomorph :
    ↥euclideanGCCNotCCCSet ≃ₜ ↥planarGCCNotCCCSet where
  toFun p := ⟨(p.1 0, p.1 1), p.2⟩
  invFun q := ⟨euclideanTwoHomeomorphProd.symm q.1, euclideanTwoHomeomorphProd_symm_mem q⟩
  left_inv p := by
    apply Subtype.ext
    change euclideanTwoHomeomorphProd.symm (euclideanTwoHomeomorphProd p.1) = p.1
    exact euclideanTwoHomeomorphProd.symm_apply_apply p.1
  right_inv q := by
    apply Subtype.ext
    exact euclideanTwoHomeomorphProd.apply_symm_apply q.1
  continuous_toFun :=
    Continuous.subtype_mk (euclideanTwoHomeomorphProd.continuous.comp continuous_subtype_val)
      fun p ↦ p.2
  continuous_invFun :=
    Continuous.subtype_mk (euclideanTwoHomeomorphProd.symm.continuous.comp continuous_subtype_val)
      euclideanTwoHomeomorphProd_symm_mem

/-- Evaluation formula for `Papers.arxiv_2404_04203.euclideanGCCNotCCCSetHomeomorph`. -/
@[simp, grind =]
theorem coe_euclideanGCCNotCCCSetHomeomorph_apply (p : ↥euclideanGCCNotCCCSet) :
    (euclideanGCCNotCCCSetHomeomorph p : ℝ × ℝ) = (p.1 0, p.1 1) := by
  rfl

/-- Zeroth coordinate of `euclideanGCCNotCCCSetHomeomorph.symm`. -/
@[simp, grind =]
theorem euclideanGCCNotCCCSetHomeomorph_symm_apply_zero (q : ↥planarGCCNotCCCSet) :
    (euclideanGCCNotCCCSetHomeomorph.symm q : EuclideanSpace ℝ (Fin 2)) 0 = q.1.1 := by
  exact congrArg Prod.fst (euclideanTwoHomeomorphProd.apply_symm_apply q.1)

/-- First coordinate of `euclideanGCCNotCCCSetHomeomorph.symm`. -/
@[simp, grind =]
theorem euclideanGCCNotCCCSetHomeomorph_symm_apply_one (q : ↥planarGCCNotCCCSet) :
    (euclideanGCCNotCCCSetHomeomorph.symm q : EuclideanSpace ℝ (Fin 2)) 1 = q.1.2 := by
  exact congrArg Prod.snd (euclideanTwoHomeomorphProd.apply_symm_apply q.1)

/-- `↥euclideanGCCNotCCCSet` is a GCC space. -/
instance instIsGCCSpaceEuclideanGCCNotCCCSet : IsGCCSpace ↥euclideanGCCNotCCCSet :=
  (homeomorph_isGCCSpace_iff euclideanGCCNotCCCSetHomeomorph.symm).mp
    isGCCSpace_planarGCCNotCCCSet

/-- `↥euclideanGCCNotCCCSet` is a GCC space. -/
theorem isGCCSpace_euclideanGCCNotCCCSet : IsGCCSpace ↥euclideanGCCNotCCCSet :=
  inferInstance

/-- `↥euclideanGCCNotCCCSet` is not a CCC space. -/
theorem not_isCCCSpace_euclideanGCCNotCCCSet : ¬ IsCCCSpace ↥euclideanGCCNotCCCSet :=
  fun h ↦ not_isCCCSpace_planarGCCNotCCCSet
    ((homeomorph_isCCCSpace_iff euclideanGCCNotCCCSetHomeomorph).mp h)

/-- Every connected component of `↥euclideanGCCNotCCCSet` coincides with its quasicomponent. -/
theorem connectedComponent_eq_quasicomponent_euclideanGCCNotCCCSet
    (p : ↥euclideanGCCNotCCCSet) :
    connectedComponent p = ⋂₀ {s : Set ↥euclideanGCCNotCCCSet | IsClopen s ∧ p ∈ s} := by
  let e := euclideanGCCNotCCCSetHomeomorph
  have himg : e '' connectedComponent p = connectedComponent (e p) := by
    refine Subset.antisymm
      ((isPreconnected_connectedComponent.image e
        e.continuous.continuousOn).subset_connectedComponent ⟨p, mem_connectedComponent, rfl⟩) ?_
    calc
      connectedComponent (e p) = e '' (e.symm '' connectedComponent (e p)) := by
        simp [image_image]
      _ ⊆ e '' connectedComponent (e.symm (e p)) :=
        image_mono ((isPreconnected_connectedComponent.image e.symm
          e.symm.continuous.continuousOn).subset_connectedComponent
            ⟨e p, mem_connectedComponent, rfl⟩)
      _ = e '' connectedComponent p := by simp
  calc
    connectedComponent p
        = e.symm '' (e '' connectedComponent p) := by simp [image_image]
    _ = e.symm '' connectedComponent (e p) := by rw [himg]
    _ = e.symm '' ⋂₀ {s : Set ↥planarGCCNotCCCSet | IsClopen s ∧ e p ∈ s} := by
        rw [connectedComponent_eq_quasicomponent_planarGCCNotCCCSet]
    _ = ⋂₀ {s : Set ↥euclideanGCCNotCCCSet | IsClopen s ∧ e.symm (e p) ∈ s} :=
        homeomorph_image_sInter_isClopen e.symm (e p)
    _ = ⋂₀ {s : Set ↥euclideanGCCNotCCCSet | IsClopen s ∧ p ∈ s} := by simp

/-- `↥euclideanGCCNotCCCSet` has no compact subset intersecting every quasicomponent. -/
theorem not_exists_isCompact_inter_quasicomponent_euclideanGCCNotCCCSet :
    ¬ ∃ K : Set ↥euclideanGCCNotCCCSet,
      IsCompact K ∧ ∀ p : ↥euclideanGCCNotCCCSet,
        (K ∩ ⋂₀ {s : Set ↥euclideanGCCNotCCCSet | IsClopen s ∧ p ∈ s}).Nonempty := by
  rintro ⟨K, hK, hinter⟩
  let e := euclideanGCCNotCCCSetHomeomorph
  refine not_exists_isCompact_inter_quasicomponent_planarGCCNotCCCSet
    ⟨e '' K, hK.image e.continuous, fun q ↦ ?_⟩
  obtain ⟨x, hxK, hxq⟩ := hinter (e.symm q)
  refine ⟨e x, mem_image_of_mem e hxK, ?_⟩
  have himg : e x ∈ e '' ⋂₀ {s : Set ↥euclideanGCCNotCCCSet | IsClopen s ∧ e.symm q ∈ s} :=
    mem_image_of_mem e hxq
  rwa [homeomorph_image_sInter_isClopen, e.apply_symm_apply] at himg

/-- Existence of a subspace of `EuclideanSpace ℝ (Fin 2)` that is a GCC space, is not a CCC space,
has every connected component equal to its quasicomponent, and admits no compact subset
intersecting every quasicomponent. -/
theorem exists_subspace_euclideanSpace_two_isGCCSpace_not_isCCCSpace :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      IsGCCSpace ↥X ∧ ¬ IsCCCSpace ↥X ∧
        (∀ p : ↥X, connectedComponent p = ⋂₀ {s : Set ↥X | IsClopen s ∧ p ∈ s}) ∧
        ¬ ∃ K : Set ↥X, IsCompact K ∧
          ∀ p : ↥X, (K ∩ ⋂₀ {s : Set ↥X | IsClopen s ∧ p ∈ s}).Nonempty :=
  ⟨euclideanGCCNotCCCSet, isGCCSpace_euclideanGCCNotCCCSet,
    not_isCCCSpace_euclideanGCCNotCCCSet,
    connectedComponent_eq_quasicomponent_euclideanGCCNotCCCSet,
    not_exists_isCompact_inter_quasicomponent_euclideanGCCNotCCCSet⟩

end EuclideanPlane

end Papers.arxiv_2404_04203
