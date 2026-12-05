module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2405_18225.PracticalSets

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuity of the Mapping $\mathcal{PR}$

This module formalizes Section 4.2 (*"Continuity of $\mathcal{PR}$"*) of Andrzej Kukla and Piotr
Miska, *"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`).

We show that membership of $k \le n$ in $\mathrm{Pr}(A)$ depends only on the initial segment
$A \cap \{1, \dots, n\}$, equip the power set $\mathcal{P}(\mathbb{N}_+)$ (`PowerSetSpace`)
with the ultrametric $d(A, B) = (\inf(A \triangle B))^{-1}$ (`symmDiffDist`), establish its
homeomorphism with the Cantor product space $\{0, 1\}^{\mathbb{N}_+}$ (`ℕ+ → Bool`) together with
compactness and completeness, prove that $\mathcal{PR}$ (`practicalOfSpace`) is $1$-Lipschitz
with optimal Lipschitz constant $1$, prove via Banach's fixed-point theorem and the absence of
fixed points that no topologically compatible metric makes $\mathcal{PR}$ a contraction, and
establish sequential convergence, $\liminf = \limsup$ characterizations, continuity of
$\mathcal{PR}$, and monotone union / antitone intersection limit formulas.

## Main declarations

- **Initial-segment independence**:
  `mem_practicalOf_iff_of_inter_Iic_eq`, `practicalOf_inter_Iic_eq_of_inter_Iic_eq`.
- **Symmetric-difference metric and Cantor product topology on $\mathcal{P}(\mathbb{N}_+)$**:
  `symmDiffDist`, `symmDiffDist_self`, `symmDiffDist_eq_zero_iff`,
  `symmDiffDist_comm`, `symmDiffDist_nonneg`, `symmDiffDist_le_one`,
  `symmDiffDist_eq_one_div_of_isLeast`, `symmDiffDist_eq_inv_min_of_ne`,
  `symmDiffDist_le_max`, `symmDiffDist_triangle`,
  `inter_Iic_eq_iff_symmDiffDist_lt`, `PowerSetSpace`, `powerSetSpaceEquiv`,
  `instMetricSpacePowerSetSpace`, `dist_powerSetSpace_def`,
  `powerSetSpaceHomeomorphPiBool`, `instCompactSpacePowerSetSpace`,
  `instCompleteSpacePowerSetSpace`.
- **$1$-Lipschitz property, optimality of constant $1$, and non-contractivity**:
  `practicalOfSpace`, `symmDiffDist_practicalOf_le`,
  `lipschitzWith_one_practicalOfSpace`, `practicalOf_singleton_of_two_le`,
  `practicalOf_singleton_eq_div_add_rem`, `symmDiffDist_empty_singleton`,
  `symmDiffDist_practicalOf_empty_singleton`,
  `not_lipschitzWith_lt_one_practicalOfSpace`, `not_isFixedPt_practicalOf`,
  `not_isFixedPt_practicalOfSpace`, `not_exists_compatible_metric_lipschitz_lt_one`.
- **Sequential convergence, $\liminf = \limsup$, and continuity of $\mathcal{PR}$**:
  `tendsto_powerSetSpace_iff_eventually`,
  `exists_tendsto_powerSetSpace_iff_liminf_eq_limsup`,
  `univ_eq_liminf_union_liminf_compl_of_tendsto`, `ofPowerSet_lim_eq_liminf`,
  `ofPowerSet_lim_eq_limsup`, `continuous_practicalOfSpace`,
  `tendsto_practicalOfSpace_of_tendsto`,
  `tendsto_practicalOfSpace_iUnion_of_monotone`,
  `tendsto_practicalOfSpace_iInter_of_antitone`,
  `practicalOf_iUnion_of_practicalLe_atTop`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 4.2 (*"Continuity of $\mathcal{PR}$"*):
  - `\label{4: independence on greater elements}`: `mem_practicalOf_iff_of_inter_Iic_eq`,
    `practicalOf_inter_Iic_eq_of_inter_Iic_eq`.
  - Symmetric-difference metric $d(A, B) = (\inf(A \triangle B))^{-1}$ and Cantor product topology:
    `symmDiffDist`, `inter_Iic_eq_iff_symmDiffDist_lt`, `PowerSetSpace`,
    `powerSetSpaceHomeomorphPiBool`, `instCompactSpacePowerSetSpace`,
    `instCompleteSpacePowerSetSpace`.
  - $1$-Lipschitz corollary and optimality of Lipschitz constant $1$:
    `symmDiffDist_practicalOf_le`, `lipschitzWith_one_practicalOfSpace`,
    `practicalOf_singleton_of_two_le`, `practicalOf_singleton_eq_div_add_rem`,
    `symmDiffDist_empty_singleton`, `symmDiffDist_practicalOf_empty_singleton`,
    `not_lipschitzWith_lt_one_practicalOfSpace`.
  - Absence of fixed points and non-existence of compatible contracting metrics:
    `not_isFixedPt_practicalOf`, `not_isFixedPt_practicalOfSpace`,
    `not_exists_compatible_metric_lipschitz_lt_one`.
  - Sequence convergence, $\liminf = \limsup$, continuity, and monotone/antitone limits:
    `tendsto_powerSetSpace_iff_eventually`,
    `exists_tendsto_powerSetSpace_iff_liminf_eq_limsup`,
    `univ_eq_liminf_union_liminf_compl_of_tendsto`, `ofPowerSet_lim_eq_liminf`,
    `ofPowerSet_lim_eq_limsup`, `continuous_practicalOfSpace`,
    `tendsto_practicalOfSpace_of_tendsto`,
    `tendsto_practicalOfSpace_iUnion_of_monotone`,
    `tendsto_practicalOfSpace_iInter_of_antitone`,
    `practicalOf_iUnion_of_practicalLe_atTop`.

## Formalization Notes

- In `arXiv:2405.18225v1`, Section 4.2 states in prose that there is no metric on
  $\mathcal{P}(\mathbb{N})$ with respect to which $\mathcal{PR}$ has Lipschitz constant strictly
  less than $1$, justifying completeness via compactness of $\mathcal{P}(\mathbb{N})$ *"with
  respect to any metric inducing the topology on $\mathcal{P}(\mathbb{N})$"* and applying Banach's
  fixed-point theorem. The formalization `not_exists_compatible_metric_lipschitz_lt_one` makes
  the topological compatibility hypothesis explicit so that compactness transfers directly to metric
  completeness.
-/

@[expose] public section

namespace Papers.arxiv_2405_18225

open scoped ENNReal NNReal symmDiff Topology

/-! ### Independence of $\mathrm{Pr}(A) \cap \{1, \dots, n\}$ from Larger Elements -/

section PrefixIndependence

/-- Membership of `k ≤ n` in `practicalOf A` depends only on the initial segment
`A ∩ Set.Iic n`: if `A ∩ Set.Iic n = B ∩ Set.Iic n`, then
`k ∈ practicalOf A ↔ k ∈ practicalOf B`. -/
theorem mem_practicalOf_iff_of_inter_Iic_eq {A B : Set ℕ+} {n k : ℕ+}
    (hAB : A ∩ Set.Iic n = B ∩ Set.Iic n) (hk : k ≤ n) :
    k ∈ practicalOf A ↔ k ∈ practicalOf B := by
  have hdiv : divisorsSet k ⊆ Set.Iic n :=
    (divisorsSet_subset_Iic k).trans (Set.Iic_subset_Iic.mpr hk)
  have hinter : ∀ S : Set ℕ+, divisorsSet k ∩ S = divisorsSet k ∩ (S ∩ Set.Iic n) := fun S ↦ by
    ext d
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hd, hdS⟩ ↦ ⟨hd, hdS, hdiv hd⟩, fun ⟨hd, hdS, _⟩ ↦ ⟨hd, hdS⟩⟩
  rw [mem_practicalOf, mem_practicalOf, isAPractical_iff, isAPractical_iff,
    hinter A, hinter B, hAB]

/-- If `A` and `B` agree on `{1, ..., n}`, then `practicalOf A` and `practicalOf B` also agree on
`{1, ..., n}`. -/
theorem practicalOf_inter_Iic_eq_of_inter_Iic_eq {A B : Set ℕ+} {n : ℕ+}
    (hAB : A ∩ Set.Iic n = B ∩ Set.Iic n) :
    practicalOf A ∩ Set.Iic n = practicalOf B ∩ Set.Iic n := by
  ext k
  simp only [Set.mem_inter_iff, Set.mem_Iic]
  exact and_congr_left fun hk ↦ mem_practicalOf_iff_of_inter_Iic_eq hAB hk

end PrefixIndependence

/-! ### Symmetric-Difference Metric and Cantor Product Topology on $\mathcal{P}(\mathbb{N}_+)$ -/

section MetricAndTopology

/-- The symmetric-difference distance $d(A, B) = (\inf(A \triangle B))^{-1}$ on subsets of `ℕ+`,
evaluated via `ℝ≥0∞` so that $\inf \emptyset = \top$ and $\top^{-1} = 0$. -/
noncomputable def symmDiffDist (A B : Set ℕ+) : ℝ :=
  ((⨅ x ∈ symmDiff A B, ((x : ℕ) : ℝ≥0∞))⁻¹).toReal

/-- Definitional unfolding of `symmDiffDist`. -/
theorem symmDiffDist_def (A B : Set ℕ+) :
    symmDiffDist A B = ((⨅ x ∈ symmDiff A B, ((x : ℕ) : ℝ≥0∞))⁻¹).toReal := rfl

@[simp]
theorem symmDiffDist_self (A : Set ℕ+) : symmDiffDist A A = 0 := by
  simp [symmDiffDist]

/-- If `m` is the least element of `symmDiff A B`, then `symmDiffDist A B = 1 / (m : ℝ)`. -/
theorem symmDiffDist_eq_one_div_of_isLeast {A B : Set ℕ+} {m : ℕ+}
    (hm : IsLeast (symmDiff A B) m) :
    symmDiffDist A B = 1 / (m : ℝ) := by
  have hinf : (⨅ x ∈ symmDiff A B, ((x : ℕ) : ℝ≥0∞)) = ((m : ℕ) : ℝ≥0∞) :=
    le_antisymm (biInf_le (fun x : ℕ+ ↦ ((x : ℕ) : ℝ≥0∞)) hm.1)
      (le_iInf₂ fun x hx ↦ Nat.cast_le.mpr (hm.2 hx))
  rw [symmDiffDist_def, hinf, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma isLeast_wellFounded_min_symmDiff {A B : Set ℕ+} (hAB : A ≠ B) :
    IsLeast (symmDiff A B) (wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hAB)) :=
  ⟨wellFounded_lt.min_mem _ _,
    fun _ hx ↦ not_lt.mp (wellFounded_lt.not_lt_min (symmDiff A B) hx)⟩

/-- When `A ≠ B`, `symmDiffDist A B` equals the reciprocal `1 / (m : ℝ)` of the minimum element `m`
of `symmDiff A B`. -/
theorem symmDiffDist_eq_inv_min_of_ne {A B : Set ℕ+} (hAB : A ≠ B) :
    symmDiffDist A B =
      1 / ((wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hAB) : ℕ+) : ℝ) :=
  symmDiffDist_eq_one_div_of_isLeast (isLeast_wellFounded_min_symmDiff hAB)

private lemma one_div_le_symmDiffDist_of_mem {A B : Set ℕ+} {x : ℕ+} (hx : x ∈ symmDiff A B) :
    1 / (x : ℝ) ≤ symmDiffDist A B := by
  have hAB : A ≠ B := Set.symmDiff_nonempty.mp ⟨x, hx⟩
  set m : ℕ+ := wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hAB)
  have hm : m ≤ x := (isLeast_wellFounded_min_symmDiff hAB).2 hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  rw [symmDiffDist_eq_inv_min_of_ne hAB]
  exact one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr hm)

/-- `symmDiffDist A B` vanishes if and only if `A = B`. -/
theorem symmDiffDist_eq_zero_iff {A B : Set ℕ+} : symmDiffDist A B = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ symmDiffDist_self A⟩
  by_contra hne
  set m : ℕ+ := wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hne)
  have hpos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr m.pos)
  rw [symmDiffDist_eq_inv_min_of_ne hne] at h0
  exact hpos.ne' h0

/-- Symmetry of `symmDiffDist`. -/
theorem symmDiffDist_comm (A B : Set ℕ+) : symmDiffDist A B = symmDiffDist B A := by
  rw [symmDiffDist_def, symmDiffDist_def, symmDiff_comm]

/-- Nonnegativity of `symmDiffDist`. -/
theorem symmDiffDist_nonneg (A B : Set ℕ+) : 0 ≤ symmDiffDist A B :=
  ENNReal.toReal_nonneg

/-- `symmDiffDist` is bounded above by `1`. -/
theorem symmDiffDist_le_one (A B : Set ℕ+) : symmDiffDist A B ≤ 1 := by
  by_cases hAB : A = B
  · rw [hAB, symmDiffDist_self]; exact zero_le_one
  · rw [symmDiffDist_eq_inv_min_of_ne hAB]
    set m : ℕ+ := wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hAB)
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr m.pos) (Nat.cast_nonneg _)

/-- Strong (ultrametric) triangle inequality for `symmDiffDist`. -/
theorem symmDiffDist_le_max (A B C : Set ℕ+) :
    symmDiffDist A C ≤ max (symmDiffDist A B) (symmDiffDist B C) := by
  by_cases hAC : A = C
  · rw [hAC, symmDiffDist_self]
    exact le_max_of_le_left (symmDiffDist_nonneg C B)
  · set m : ℕ+ := wellFounded_lt.min (symmDiff A C) (Set.symmDiff_nonempty.mpr hAC)
    have hm_mem : m ∈ symmDiff A C := (isLeast_wellFounded_min_symmDiff hAC).1
    rw [symmDiffDist_eq_inv_min_of_ne hAC]
    rcases symmDiff_triangle A B C hm_mem with hmAB | hmBC
    · exact (one_div_le_symmDiffDist_of_mem hmAB).trans (le_max_left _ _)
    · exact (one_div_le_symmDiffDist_of_mem hmBC).trans (le_max_right _ _)

/-- Triangle inequality for `symmDiffDist`. -/
theorem symmDiffDist_triangle (A B C : Set ℕ+) :
    symmDiffDist A C ≤ symmDiffDist A B + symmDiffDist B C :=
  (symmDiffDist_le_max A B C).trans
    (max_le_add_of_nonneg (symmDiffDist_nonneg A B) (symmDiffDist_nonneg B C))

/-- Two sets `A, B : Set ℕ+` agree on `{1, ..., n}` if and only if
`symmDiffDist A B < 1 / (n : ℝ)`. -/
theorem inter_Iic_eq_iff_symmDiffDist_lt (A B : Set ℕ+) (n : ℕ+) :
    A ∩ Set.Iic n = B ∩ Set.Iic n ↔ symmDiffDist A B < 1 / (n : ℝ) := by
  rw [← Set.symmDiff_eq_empty, ← Set.inter_symmDiff_distrib_right]
  constructor
  · intro hempty
    by_cases hAB : A = B
    · rw [hAB, symmDiffDist_self]
      exact one_div_pos.mpr (Nat.cast_pos.mpr n.pos)
    · set m : ℕ+ := wellFounded_lt.min (symmDiff A B) (Set.symmDiff_nonempty.mpr hAB)
      have hm_mem : m ∈ symmDiff A B := (isLeast_wellFounded_min_symmDiff hAB).1
      have hgt : n < m := by
        by_contra hle
        exact Set.eq_empty_iff_forall_notMem.mp hempty m ⟨hm_mem, not_lt.mp hle⟩
      rw [symmDiffDist_eq_inv_min_of_ne hAB]
      exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr n.pos) (Nat.cast_lt.mpr hgt)
  · intro hlt
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx_mem, hx_le⟩
    have h1 : 1 / (n : ℝ) ≤ 1 / (x : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr x.pos) (Nat.cast_le.mpr hx_le)
    exact not_le_of_gt hlt (h1.trans (one_div_le_symmDiffDist_of_mem hx_mem))

/-- Metric-space carrier for the power set $\mathcal{P}(\mathbb{N}_+)$, equipped with the
symmetric-difference ultrametric `symmDiffDist`. -/
@[ext]
structure PowerSetSpace : Type where
  /-- Underlying subset of `ℕ+`. -/
  ofPowerSet : Set ℕ+

/-- `PowerSetSpace` is inhabited by the empty subset `⟨∅⟩`. -/
instance instInhabitedPowerSetSpace : Inhabited PowerSetSpace := ⟨⟨∅⟩⟩

/-- Canonical bijection between `PowerSetSpace` and `Set ℕ+`. -/
def powerSetSpaceEquiv : PowerSetSpace ≃ Set ℕ+ where
  toFun X := X.ofPowerSet
  invFun A := ⟨A⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem powerSetSpaceEquiv_apply (X : PowerSetSpace) :
    powerSetSpaceEquiv X = X.ofPowerSet := rfl

@[simp, grind =]
theorem powerSetSpaceEquiv_symm_apply (A : Set ℕ+) :
    powerSetSpaceEquiv.symm A = ⟨A⟩ := rfl

/-- Metric space structure on `PowerSetSpace` given by `symmDiffDist`. -/
noncomputable instance instMetricSpacePowerSetSpace : MetricSpace PowerSetSpace where
  dist X Y := symmDiffDist X.ofPowerSet Y.ofPowerSet
  dist_self X := symmDiffDist_self X.ofPowerSet
  dist_comm X Y := symmDiffDist_comm X.ofPowerSet Y.ofPowerSet
  dist_triangle X Y Z := symmDiffDist_triangle X.ofPowerSet Y.ofPowerSet Z.ofPowerSet
  eq_of_dist_eq_zero h := PowerSetSpace.ext (symmDiffDist_eq_zero_iff.mp h)

/-- Distance in `PowerSetSpace` equals `symmDiffDist` on the underlying subsets of `ℕ+`. -/
theorem dist_powerSetSpace_def (X Y : PowerSetSpace) :
    dist X Y = symmDiffDist X.ofPowerSet Y.ofPowerSet := rfl

/-- Homeomorphism between `PowerSetSpace` (with the symmetric-difference metric) and the Cantor
product space `ℕ+ → Bool` (where `Bool` carries the discrete topology). -/
noncomputable def powerSetSpaceHomeomorphPiBool : PowerSetSpace ≃ₜ (ℕ+ → Bool) where
  toFun X n := @decide (n ∈ X.ofPowerSet) (Classical.propDecidable _)
  invFun f := ⟨{n : ℕ+ | f n = true}⟩
  left_inv X := by
    ext n
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
  right_inv f := by
    ext n
    simp only [Set.mem_ofPred_eq, Bool.decide_eq_true]
  continuous_toFun := by
    refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun X ↦ ?_
    rw [ContinuousAt, @nhds_discrete Bool _ _, Filter.tendsto_pure, Metric.eventually_nhds_iff]
    refine ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr n.pos), fun Y hdist ↦ ?_⟩
    have hinter := (inter_Iic_eq_iff_symmDiffDist_lt Y.ofPowerSet X.ofPowerSet n).mpr
      (by rwa [← dist_powerSetSpace_def])
    have hmem : n ∈ Y.ofPowerSet ↔ n ∈ X.ofPowerSet := by
      simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using Set.ext_iff.mp hinter n
    exact decide_eq_decide.mpr hmem
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [Metric.continuousAt_iff']
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
    let M : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hcoord : ∀ m ∈ Set.Iic M, ∀ᶠ g : ℕ+ → Bool in nhds f, g m = f m := fun m _ ↦ by
      have hopen : {b : Bool | b = f m} ∈ nhds (f m) :=
        (isOpen_discrete {b : Bool | b = f m}).mem_nhds rfl
      exact (continuousAt_apply m f).eventually hopen
    filter_upwards [(Set.finite_Iic M).eventually_all.mpr hcoord] with g hg
    have hinter :
        ({n : ℕ+ | g n = true} : Set ℕ+) ∩ Set.Iic M =
          {n : ℕ+ | f n = true} ∩ Set.Iic M := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun hm ↦ by rw [hg m hm]
    have hlt := (inter_Iic_eq_iff_symmDiffDist_lt _ _ M).mp hinter
    have hM : (M : ℝ) = (k : ℝ) + 1 := by simp [M]
    rw [dist_powerSetSpace_def]
    exact hlt.trans (by rwa [hM])

@[simp, grind =]
theorem powerSetSpaceHomeomorphPiBool_apply_eq_true (X : PowerSetSpace) (n : ℕ+) :
    powerSetSpaceHomeomorphPiBool X n = true ↔ n ∈ X.ofPowerSet := by
  simp [powerSetSpaceHomeomorphPiBool]

@[simp, grind =]
theorem powerSetSpaceHomeomorphPiBool_apply_eq_false (X : PowerSetSpace) (n : ℕ+) :
    powerSetSpaceHomeomorphPiBool X n = false ↔ n ∉ X.ofPowerSet := by
  rw [← Bool.not_eq_true, powerSetSpaceHomeomorphPiBool_apply_eq_true]

@[simp, grind =]
theorem powerSetSpaceHomeomorphPiBool_symm_apply (f : ℕ+ → Bool) :
    powerSetSpaceHomeomorphPiBool.symm f = ⟨{n : ℕ+ | f n = true}⟩ := rfl

/-- `PowerSetSpace` is compact, being homeomorphic to the Cantor product space `ℕ+ → Bool`. -/
instance instCompactSpacePowerSetSpace : CompactSpace PowerSetSpace :=
  powerSetSpaceHomeomorphPiBool.symm.compactSpace

/-- `PowerSetSpace` is a complete metric space. -/
instance instCompleteSpacePowerSetSpace : CompleteSpace PowerSetSpace :=
  complete_of_compact

end MetricAndTopology

/-! ### $1$-Lipschitz Continuity, Optimality, and Non-Contractivity of $\mathcal{PR}$ -/

section LipschitzAndFixedPoints

/-- The mapping $\mathcal{PR}$ packaged as an endomap of the metric space `PowerSetSpace`. -/
def practicalOfSpace (X : PowerSetSpace) : PowerSetSpace := ⟨practicalOf X.ofPowerSet⟩

/-- Definitional unfolding of `practicalOfSpace`. -/
theorem practicalOfSpace_def (X : PowerSetSpace) :
    practicalOfSpace X = ⟨practicalOf X.ofPowerSet⟩ := rfl

@[simp, grind =]
theorem ofPowerSet_practicalOfSpace (X : PowerSetSpace) :
    (practicalOfSpace X).ofPowerSet = practicalOf X.ofPowerSet := rfl

/-- `practicalOf` does not increase the symmetric-difference metric:
$d(\mathrm{Pr}(A), \mathrm{Pr}(B)) \le d(A, B)$ for all $A, B \subseteq \mathbb{N}_+$. -/
theorem symmDiffDist_practicalOf_le (A B : Set ℕ+) :
    symmDiffDist (practicalOf A) (practicalOf B) ≤ symmDiffDist A B := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < symmDiffDist (practicalOf A) (practicalOf B) :=
    (symmDiffDist_nonneg A B).trans_lt hlt
  have hne : practicalOf A ≠ practicalOf B := fun heq ↦ by
    rw [heq, symmDiffDist_self] at hpos; exact lt_irrefl 0 hpos
  set k : ℕ+ := wellFounded_lt.min (symmDiff (practicalOf A) (practicalOf B))
    (Set.symmDiff_nonempty.mpr hne)
  rw [symmDiffDist_eq_inv_min_of_ne hne] at hlt
  have hAB : A ∩ Set.Iic k = B ∩ Set.Iic k :=
    (inter_Iic_eq_iff_symmDiffDist_lt A B k).mpr hlt
  have hPr : practicalOf A ∩ Set.Iic k = practicalOf B ∩ Set.Iic k :=
    practicalOf_inter_Iic_eq_of_inter_Iic_eq hAB
  have hlt' : symmDiffDist (practicalOf A) (practicalOf B) < 1 / (k : ℝ) :=
    (inter_Iic_eq_iff_symmDiffDist_lt (practicalOf A) (practicalOf B) k).mp hPr
  rw [symmDiffDist_eq_inv_min_of_ne hne] at hlt'
  exact lt_irrefl _ hlt'

/-- `practicalOfSpace` is $1$-Lipschitz with respect to `symmDiffDist`. -/
theorem lipschitzWith_one_practicalOfSpace : LipschitzWith 1 practicalOfSpace :=
  LipschitzWith.mk_one fun X Y ↦ symmDiffDist_practicalOf_le X.ofPowerSet Y.ofPowerSet

/-- For every `N : ℕ+` with `2 ≤ N`, the `{N}`-practical positive integers are precisely the
positive integers not divisible by `N`. -/
theorem practicalOf_singleton_of_two_le {N : ℕ+} (hN : 2 ≤ N) :
    practicalOf {N} = {m : ℕ+ | ¬ (N ∣ m)} := by
  ext m
  rw [mem_practicalOf, Set.mem_ofPred_eq, isAPractical_iff]
  by_cases hdvd : N ∣ m
  · have hinter : divisorsSet m ∩ {N} = {N} :=
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (mem_divisorsSet.mpr hdvd))
    rw [hinter, isPracticalSet_singleton_iff]
    refine iff_of_false (fun h1 ↦ ?_) (not_not.mpr hdvd)
    have h2N : 2 ≤ (N : ℕ) := hN
    rw [h1, PNat.one_coe] at h2N
    omega
  · have hinter : divisorsSet m ∩ {N} = ∅ := by
      rw [Set.inter_singleton_eq_empty, mem_divisorsSet]; exact hdvd
    rw [hinter]
    exact iff_of_true isPracticalSet_empty hdvd

/-- Euclidean-division form of `{N}`-practical numbers (`2 ≤ N`):
$\mathrm{Pr}(\{N\}) = \{q N + r : q \in \mathbb{N}_0, r \in \{1, \dots, N - 1\}\}$. -/
theorem practicalOf_singleton_eq_div_add_rem {N : ℕ+} (hN : 2 ≤ N) :
    practicalOf {N} =
      {m : ℕ+ | ∃ q : ℕ, ∃ r ∈ Set.Icc 1 ((N : ℕ) - 1), (m : ℕ) = q * (N : ℕ) + r} := by
  rw [practicalOf_singleton_of_two_le hN]
  ext m
  simp only [Set.mem_ofPred_eq, PNat.dvd_iff, Set.mem_Icc]
  constructor
  · intro hndvd
    have hrem_ne : (m : ℕ) % (N : ℕ) ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : (m : ℕ) % (N : ℕ) < (N : ℕ) := Nat.mod_lt _ N.pos
    refine ⟨(m : ℕ) / (N : ℕ), (m : ℕ) % (N : ℕ), ⟨by omega, by omega⟩, ?_⟩
    exact (Nat.div_add_mod' (m : ℕ) (N : ℕ)).symm
  · rintro ⟨q, r, ⟨hr1, hrN⟩, hmq⟩ hdvd
    have h2N : 2 ≤ (N : ℕ) := hN
    have hmod : (m : ℕ) % (N : ℕ) = r := by
      rw [hmq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact absurd (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hdvd)) (by omega)

/-- The symmetric-difference distance between `∅` and a singleton `{N}` is `1 / (N : ℝ)`. -/
theorem symmDiffDist_empty_singleton (N : ℕ+) : symmDiffDist ∅ {N} = 1 / (N : ℝ) := by
  refine symmDiffDist_eq_one_div_of_isLeast ?_
  have hsd : symmDiff (∅ : Set ℕ+) {N} = {N} := bot_symmDiff {N}
  rw [hsd]
  exact isLeast_singleton

/-- For `2 ≤ N`, `symmDiffDist (practicalOf ∅) (practicalOf {N}) = 1 / (N : ℝ)`, witnessing that
$d(\mathrm{Pr}(\emptyset), \mathrm{Pr}(\{N\})) = d(\emptyset, \{N\}) = 1 / N$. -/
theorem symmDiffDist_practicalOf_empty_singleton {N : ℕ+} (hN : 2 ≤ N) :
    symmDiffDist (practicalOf ∅) (practicalOf {N}) = 1 / (N : ℝ) := by
  refine symmDiffDist_eq_one_div_of_isLeast ?_
  rw [practicalOf_empty, practicalOf_singleton_of_two_le hN]
  have hsd : symmDiff (Set.univ : Set ℕ+) {m : ℕ+ | ¬ (N ∣ m)} = {m : ℕ+ | N ∣ m} := by
    ext m
    simp [Set.mem_symmDiff]
  rw [hsd]
  exact ⟨dvd_rfl, fun m hm ↦ PNat.le_of_dvd hm⟩

/-- Optimality of Lipschitz constant `1`: `practicalOfSpace` is not `K`-Lipschitz for any
`K < 1`. -/
theorem not_lipschitzWith_lt_one_practicalOfSpace {K : ℝ≥0} (hK : K < 1) :
    ¬ LipschitzWith K practicalOfSpace := by
  intro hLip
  have hle := hLip.dist_le_mul ⟨∅⟩ ⟨{(2 : ℕ+)}⟩
  rw [dist_powerSetSpace_def, dist_powerSetSpace_def, ofPowerSet_practicalOfSpace,
    ofPowerSet_practicalOfSpace, symmDiffDist_practicalOf_empty_singleton le_rfl,
    symmDiffDist_empty_singleton 2] at hle
  norm_num at hle
  exact not_le_of_gt hK hle

private lemma mem_symmDiff_practicalOf_of_odd_prime {A : Set ℕ+} {p : ℕ+} (hp : p.Prime)
    (hp3 : 3 ≤ p) : p ∈ symmDiff A (practicalOf A) := by
  rw [Set.mem_symmDiff]
  by_cases hpA : p ∈ A
  · refine Or.inl ⟨hpA, fun hp_prac ↦ ?_⟩
    rw [mem_practicalOf, isAPractical_iff, divisorsSet_prime hp] at hp_prac
    by_cases h1A : (1 : ℕ+) ∈ A
    · have hinter : ({1, p} : Set ℕ+) ∩ A = {1, p} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hx ↦ ⟨hx, hx.elim (fun h ↦ h ▸ h1A) (fun h ↦ h ▸ hpA)⟩⟩
      rw [hinter] at hp_prac
      have hnt : ({1, p} : Set ℕ+).Nontrivial :=
        ⟨1, by simp, p, by simp, fun h1p ↦ by
          have : (3 : ℕ) ≤ (p : ℕ) := hp3
          have : (1 : ℕ) = (p : ℕ) := congrArg PNat.val h1p
          omega⟩
      have h2 := hp_prac.two_mem_of_nontrivial hnt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h21 | h2p
      · exact absurd (congrArg PNat.val h21) (by decide)
      · have h3p : (3 : ℕ) ≤ (p : ℕ) := hp3
        have h2p' : (2 : ℕ) = (p : ℕ) := congrArg PNat.val h2p
        omega
    · have hinter : ({1, p} : Set ℕ+) ∩ A = {p} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hx ↦ ⟨Or.inr hx, hx ▸ hpA⟩⟩
        rintro ⟨rfl | rfl, hxA⟩
        · exact absurd hxA h1A
        · rfl
      rw [hinter, isPracticalSet_singleton_iff] at hp_prac
      have h3p : (3 : ℕ) ≤ (p : ℕ) := hp3
      have hp1 : (p : ℕ) = 1 := congrArg PNat.val hp_prac
      omega
  · refine Or.inr ⟨?_, hpA⟩
    rw [mem_practicalOf, isAPractical_iff, divisorsSet_prime hp]
    by_cases h1A : (1 : ℕ+) ∈ A
    · have hinter : ({1, p} : Set ℕ+) ∩ A = {1} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hx ▸ h1A⟩⟩
        rintro ⟨rfl | rfl, hxA⟩
        · rfl
        · exact absurd hxA hpA
      rw [hinter]
      exact isPracticalSet_singleton_iff.mpr rfl
    · have hinter : ({1, p} : Set ℕ+) ∩ A = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl)
        · exact h1A
        · exact hpA
      rw [hinter]
      exact isPracticalSet_empty

/-- The mapping `practicalOf` has no fixed points: `practicalOf A ≠ A` for every `A : Set ℕ+`. -/
theorem not_isFixedPt_practicalOf (A : Set ℕ+) : practicalOf A ≠ A := by
  intro heq
  have h3 : (3 : ℕ+) ∈ symmDiff A (practicalOf A) :=
    mem_symmDiff_practicalOf_of_odd_prime (Fact.out : (3 : ℕ+).Prime) le_rfl
  rw [heq, symmDiff_self] at h3
  exact h3

/-- `practicalOfSpace` has no fixed points on `PowerSetSpace`. -/
theorem not_isFixedPt_practicalOfSpace (X : PowerSetSpace) :
    ¬ Function.IsFixedPt practicalOfSpace X :=
  fun h ↦ not_isFixedPt_practicalOf X.ofPowerSet (congrArg PowerSetSpace.ofPowerSet h)

/-- No metric inducing the product topology on `PowerSetSpace` makes `practicalOfSpace` a
contraction (`LipschitzWith K` with `K < 1`). -/
theorem not_exists_compatible_metric_lipschitz_lt_one :
    ¬ ∃ (ms : MetricSpace PowerSetSpace) (K : ℝ≥0),
      ms.toUniformSpace.toTopologicalSpace =
        instMetricSpacePowerSetSpace.toUniformSpace.toTopologicalSpace ∧
      K < 1 ∧
      @LipschitzWith PowerSetSpace PowerSetSpace
        (@MetricSpace.toEMetricSpace PowerSetSpace ms).toPseudoEMetricSpace
        (@MetricSpace.toEMetricSpace PowerSetSpace ms).toPseudoEMetricSpace
        K practicalOfSpace := by
  rintro ⟨ms, K, htop, hK, hLip⟩
  have hcpt : @CompactSpace PowerSetSpace ms.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    exact instCompactSpacePowerSetSpace
  have hcomp : @CompleteSpace PowerSetSpace ms.toUniformSpace :=
    @complete_of_compact PowerSetSpace ms.toUniformSpace hcpt
  have hcontr : @ContractingWith PowerSetSpace (@MetricSpace.toEMetricSpace PowerSetSpace ms)
      K practicalOfSpace := ⟨hK, hLip⟩
  have hfp :=
    @ContractingWith.fixedPoint_isFixedPt PowerSetSpace ms K practicalOfSpace hcontr
      inferInstance hcomp
  exact not_isFixedPt_practicalOf _ (congrArg PowerSetSpace.ofPowerSet hfp)

end LipschitzAndFixedPoints

/-! ### Sequential Convergence, $\liminf = \limsup$, and Continuity of $\mathcal{PR}$ -/

section ConvergenceAndContinuity

/-- Coordinatewise stabilization characterization of sequential convergence in `PowerSetSpace`:
`A` converges to `L` if and only if for every `n : ℕ+`, either eventually `n ∈ A j` and `n ∈ L`,
or eventually `n ∉ A j` and `n ∉ L`. -/
theorem tendsto_powerSetSpace_iff_eventually {A : ℕ → PowerSetSpace} {L : PowerSetSpace} :
    Filter.Tendsto A Filter.atTop (nhds L) ↔
      ∀ n : ℕ+,
        (∀ᶠ j in Filter.atTop, n ∈ (A j).ofPowerSet ∧ n ∈ L.ofPowerSet) ∨
          (∀ᶠ j in Filter.atTop, n ∉ (A j).ofPowerSet ∧ n ∉ L.ofPowerSet) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h n
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr n.pos)
    rcases h (1 / (n : ℝ)) hn_pos with ⟨N, hN⟩
    have hev : ∀ᶠ j in Filter.atTop, n ∈ (A j).ofPowerSet ↔ n ∈ L.ofPowerSet := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun j hj ↦ ?_⟩
      have hinter := (inter_Iic_eq_iff_symmDiffDist_lt (A j).ofPowerSet L.ofPowerSet n).mpr
        (by rw [← dist_powerSetSpace_def]; exact hN j hj)
      have hmem := Set.ext_iff.mp hinter n
      simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using hmem
    by_cases hnL : n ∈ L.ofPowerSet
    · exact Or.inl (hev.mono fun j hj ↦ ⟨hj.mpr hnL, hnL⟩)
    · exact Or.inr (hev.mono fun j hj ↦ ⟨fun hjA ↦ hnL (hj.mp hjA), hnL⟩)
  · intro h ε hε
    rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
    let M : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hcoord : ∀ m ∈ Set.Iic M,
        ∀ᶠ j in Filter.atTop, (m ∈ (A j).ofPowerSet ↔ m ∈ L.ofPowerSet) := fun m _ ↦ by
      rcases h m with hm1 | hm2
      · exact hm1.mono fun j ⟨hjA, hmL⟩ ↦ ⟨fun _ ↦ hmL, fun _ ↦ hjA⟩
      · exact hm2.mono fun j ⟨hjA, hmL⟩ ↦ ⟨fun hA ↦ absurd hA hjA, fun hL ↦ absurd hL hmL⟩
    have hall := (Set.finite_Iic M).eventually_all.mpr hcoord
    rw [Filter.eventually_atTop] at hall
    rcases hall with ⟨N, hN⟩
    refine ⟨N, fun j hj ↦ ?_⟩
    have hinter : (A j).ofPowerSet ∩ Set.Iic M = L.ofPowerSet ∩ Set.Iic M := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_Iic]
      exact and_congr_left fun hm ↦ hN j hj m hm
    have hM : (M : ℝ) = (k : ℝ) + 1 := by simp [M]
    rw [dist_powerSetSpace_def]
    exact ((inter_Iic_eq_iff_symmDiffDist_lt _ _ M).mp hinter).trans (by rwa [hM])

/-- If `A : ℕ → PowerSetSpace` converges to `L`, then `Set.univ` decomposes as the union of
`liminf (A ·)` and `liminf ((A ·)ᶜ)`. -/
theorem univ_eq_liminf_union_liminf_compl_of_tendsto {A : ℕ → PowerSetSpace} {L : PowerSetSpace}
    (h : Filter.Tendsto A Filter.atTop (nhds L)) :
    (Set.univ : Set ℕ+) =
      Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop ∪
        Filter.liminf (fun j ↦ ((A j).ofPowerSet)ᶜ) Filter.atTop := by
  ext n
  simp only [Set.mem_univ, Set.mem_union, Filter.mem_liminf_iff_eventually_mem, Set.mem_compl_iff,
    true_iff]
  rcases (tendsto_powerSetSpace_iff_eventually.mp h) n with h1 | h2
  · exact Or.inl (h1.mono fun _ hj ↦ hj.1)
  · exact Or.inr (h2.mono fun _ hj ↦ hj.1)

/-- If `A : ℕ → PowerSetSpace` converges to `L`, then the underlying set `L.ofPowerSet` equals
`Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop`. -/
theorem ofPowerSet_lim_eq_liminf {A : ℕ → PowerSetSpace} {L : PowerSetSpace}
    (h : Filter.Tendsto A Filter.atTop (nhds L)) :
    L.ofPowerSet = Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop := by
  ext n
  rw [Filter.mem_liminf_iff_eventually_mem]
  rcases (tendsto_powerSetSpace_iff_eventually.mp h) n with h1 | h2
  · exact ⟨fun _ ↦ h1.mono fun _ hj ↦ hj.1, fun _ ↦ h1.exists.choose_spec.2⟩
  · refine ⟨fun hnL ↦ absurd hnL h2.exists.choose_spec.2, fun hev ↦ ?_⟩
    rcases (h2.and hev).exists with ⟨j, ⟨hnA, _⟩, hjA⟩
    exact absurd hjA hnA

/-- A sequence `A : ℕ → PowerSetSpace` converges in `PowerSetSpace` if and only if its set-theoretic
`liminf` and `limsup` coincide. -/
theorem exists_tendsto_powerSetSpace_iff_liminf_eq_limsup {A : ℕ → PowerSetSpace} :
    (∃ L : PowerSetSpace, Filter.Tendsto A Filter.atTop (nhds L)) ↔
      Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop =
        Filter.limsup (fun j ↦ (A j).ofPowerSet) Filter.atTop := by
  constructor
  · rintro ⟨L, hL⟩
    ext n
    rw [Filter.mem_liminf_iff_eventually_mem, Filter.mem_limsup_iff_frequently_mem]
    refine ⟨Filter.Eventually.frequently, fun hfreq ↦ ?_⟩
    rcases (tendsto_powerSetSpace_iff_eventually.mp hL) n with h1 | h2
    · exact h1.mono fun _ hj ↦ hj.1
    · rcases (hfreq.and_eventually (h2.mono fun _ hj ↦ hj.1)).exists with ⟨j, hj1, hj2⟩
      exact absurd hj1 hj2
  · intro heq
    refine ⟨⟨Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop⟩, ?_⟩
    rw [tendsto_powerSetSpace_iff_eventually]
    intro n
    by_cases hn : ∀ᶠ j in Filter.atTop, n ∈ (A j).ofPowerSet
    · have hnL : n ∈ Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop :=
        Filter.mem_liminf_iff_eventually_mem.mpr hn
      exact Or.inl (hn.mono fun j hj ↦ ⟨hj, hnL⟩)
    · have hnot : ∀ᶠ j in Filter.atTop, n ∉ (A j).ofPowerSet := by
        by_contra hfreq'
        have hfreq : ∃ᶠ j in Filter.atTop, n ∈ (A j).ofPowerSet := by
          simpa only [Filter.not_eventually, not_not] using hfreq'
        have hmem : n ∈ Filter.limsup (fun j ↦ (A j).ofPowerSet) Filter.atTop :=
          Filter.mem_limsup_iff_frequently_mem.mpr hfreq
        rw [← heq, Filter.mem_liminf_iff_eventually_mem] at hmem
        exact hn hmem
      have hnL : n ∉ Filter.liminf (fun j ↦ (A j).ofPowerSet) Filter.atTop := by
        rwa [Filter.mem_liminf_iff_eventually_mem]
      exact Or.inr (hnot.mono fun j hj ↦ ⟨hj, hnL⟩)

/-- If `A : ℕ → PowerSetSpace` converges to `L`, then `L.ofPowerSet` also equals
`Filter.limsup (fun j ↦ (A j).ofPowerSet) Filter.atTop`. -/
theorem ofPowerSet_lim_eq_limsup {A : ℕ → PowerSetSpace} {L : PowerSetSpace}
    (h : Filter.Tendsto A Filter.atTop (nhds L)) :
    L.ofPowerSet = Filter.limsup (fun j ↦ (A j).ofPowerSet) Filter.atTop :=
  (ofPowerSet_lim_eq_liminf h).trans
    (exists_tendsto_powerSetSpace_iff_liminf_eq_limsup.mp ⟨L, h⟩)

/-- `practicalOfSpace` is continuous on `PowerSetSpace`. -/
theorem continuous_practicalOfSpace : Continuous practicalOfSpace :=
  lipschitzWith_one_practicalOfSpace.continuous

/-- Sequential continuity of `practicalOfSpace`: if `A` converges to `L` in `PowerSetSpace`, then
`fun j ↦ practicalOfSpace (A j)` converges to `practicalOfSpace L`, i.e.,
$\mathrm{Pr}(\lim_{j \to \infty} A_j) = \lim_{j \to \infty} \mathrm{Pr}(A_j)$. -/
theorem tendsto_practicalOfSpace_of_tendsto {A : ℕ → PowerSetSpace} {L : PowerSetSpace}
    (h : Filter.Tendsto A Filter.atTop (nhds L)) :
    Filter.Tendsto (fun j ↦ practicalOfSpace (A j)) Filter.atTop (nhds (practicalOfSpace L)) :=
  (continuous_practicalOfSpace.tendsto L).comp h

private lemma tendsto_powerSetSpace_iUnion_of_monotone {A : ℕ → Set ℕ+} (hmono : Monotone A) :
    Filter.Tendsto (fun j ↦ (⟨A j⟩ : PowerSetSpace)) Filter.atTop (nhds ⟨⋃ j, A j⟩) := by
  rw [tendsto_powerSetSpace_iff_eventually]
  intro n
  by_cases hn : n ∈ ⋃ j, A j
  · rcases Set.mem_iUnion.mp hn with ⟨j₀, hj₀⟩
    refine Or.inl ?_
    rw [Filter.eventually_atTop]
    exact ⟨j₀, fun j hj ↦ ⟨hmono hj hj₀, hn⟩⟩
  · exact Or.inr
      (Filter.Eventually.of_forall fun j ↦ ⟨fun hjA ↦ hn (Set.mem_iUnion_of_mem j hjA), hn⟩)

private lemma tendsto_powerSetSpace_iInter_of_antitone {A : ℕ → Set ℕ+} (hanti : Antitone A) :
    Filter.Tendsto (fun j ↦ (⟨A j⟩ : PowerSetSpace)) Filter.atTop (nhds ⟨⋂ j, A j⟩) := by
  rw [tendsto_powerSetSpace_iff_eventually]
  intro n
  by_cases hn : n ∈ ⋂ j, A j
  · exact Or.inl (Filter.Eventually.of_forall fun j ↦ ⟨Set.mem_iInter.mp hn j, hn⟩)
  · have hnot : ∃ j₀, n ∉ A j₀ := by
      simpa only [Set.mem_iInter, not_forall] using hn
    rcases hnot with ⟨j₀, hj₀⟩
    refine Or.inr ?_
    rw [Filter.eventually_atTop]
    exact ⟨j₀, fun j hj ↦ ⟨fun hjA ↦ hj₀ (hanti hj hjA), hn⟩⟩

/-- For an increasing sequence `A : ℕ → Set ℕ+` (`Monotone A`), `practicalOf (A j)` converges in
`PowerSetSpace` to `practicalOf (⋃ j, A j)`. -/
theorem tendsto_practicalOfSpace_iUnion_of_monotone {A : ℕ → Set ℕ+} (hmono : Monotone A) :
    Filter.Tendsto (fun j ↦ (⟨practicalOf (A j)⟩ : PowerSetSpace)) Filter.atTop
      (nhds ⟨practicalOf (⋃ j, A j)⟩) :=
  tendsto_practicalOfSpace_of_tendsto (tendsto_powerSetSpace_iUnion_of_monotone hmono)

/-- For a decreasing sequence `A : ℕ → Set ℕ+` (`Antitone A`), `practicalOf (A j)` converges in
`PowerSetSpace` to `practicalOf (⋂ j, A j)`. -/
theorem tendsto_practicalOfSpace_iInter_of_antitone {A : ℕ → Set ℕ+} (hanti : Antitone A) :
    Filter.Tendsto (fun j ↦ (⟨practicalOf (A j)⟩ : PowerSetSpace)) Filter.atTop
      (nhds ⟨practicalOf (⋂ j, A j)⟩) :=
  tendsto_practicalOfSpace_of_tendsto (tendsto_powerSetSpace_iInter_of_antitone hanti)

/-- For a sequence `A : ℕ → Set ℕ+` monotone with respect to `≺ₚ` (`PracticalLe`),
`practicalOf (⋃ j, A j) = ⋃ j, practicalOf (A j)` via topological limit uniqueness in
`PowerSetSpace`. -/
theorem practicalOf_iUnion_of_practicalLe_atTop {A : ℕ → Set ℕ+}
    (hchain : ∀ ⦃i j : ℕ⦄, i ≤ j → A i ≺ₚ A j) :
    practicalOf (⋃ j, A j) = ⋃ j, practicalOf (A j) := by
  have hmonoA : Monotone A := fun _ _ hij ↦ (hchain hij).subset
  have hmonoPr : Monotone (fun j ↦ practicalOf (A j)) :=
    fun _ _ hij ↦ (hchain hij).practicalOf_subset
  exact congrArg PowerSetSpace.ofPowerSet
    (tendsto_nhds_unique (tendsto_practicalOfSpace_iUnion_of_monotone hmonoA)
      (tendsto_powerSetSpace_iUnion_of_monotone hmonoPr))

end ConvergenceAndContinuity

end Papers.arxiv_2405_18225
