module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.InheritanceMeasure
public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Ultrametric Distance, Atomic Counterexample, and Regular $q$-ary Trees

Defines the inheritance distance $\delta(\mathbf{v}, \mathbf{w})$ on `DescendantChain hG o`,
proves the strong triangle inequality (`treeDist_triangle_max`, Lemma `ultrametric`), proves
continuity and measurability, constructs the ultrametric `MetricSpace` inducing the profinite
topology when $\mu$ has no atoms, formalizes the unary-atom witness from `randomtreefigure.pdf`,
and specializes to regular $q$-ary trees.

## Main declarations

- `Papers.arxiv_2407_06433.treeDist`: inheritance distance $\delta(\mathbf{v}, \mathbf{w})$.
- `Papers.arxiv_2407_06433.treeDist_triangle_max`: strong triangle inequality.
- `Papers.arxiv_2407_06433.treeMetricSpace`: ultrametric `MetricSpace` under
  `NullSingletonClass μ`.
- `Papers.arxiv_2407_06433.treeDist_subtreeChainEmb`: subtree scaling for $\delta$.
- `Papers.arxiv_2407_06433.figureUnaryAtomTree_atom_pos`: witness with `0 < δ u u`.
- `Papers.arxiv_2407_06433.regularTreeConfig`: regular $q$-ary tree configuration.

## Source correspondence

Corresponds to `randomtree.tex`, Section 2 (lines 96–131) and
`randomtreefigure.pdf`.

## Formalization Notes

Line 102 calls $\delta$ a "pseudo-ultrametric" when $\mu$ has atoms, though line 128 notes
$\delta(\mathbf{u}, \mathbf{u}) = \mu\{\mathbf{u}\} > 0$ fails `dist_self = 0`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal

namespace Papers.arxiv_2407_06433

/-! ### 1. Least common ancestor and inheritance distance $\delta$ -/

section TreeDistance

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)

private lemma exists_vert_ne_of_ne {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    ∃ n : ℕ, c₁.vert n ≠ c₂.vert n := by
  by_contra h
  push Not at h
  exact hne (DescendantChain.ext (funext h))

/-- Depth of the least common ancestor of two distinct descendant chains. -/
def lcaDepth {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) : ℕ :=
  @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
    (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) - 1

/-- Least common ancestor vertex of two distinct descendant chains. -/
def lcaVert {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) : V :=
  c₁.vert (lcaDepth hG o hne)

private lemma lcaDepth_eq {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    lcaDepth hG o hne = @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) - 1 := rfl

private lemma lcaVert_eq {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    lcaVert hG o hne = c₁.vert (lcaDepth hG o hne) := rfl

private lemma lcaDepth_add_one {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    lcaDepth hG o hne + 1 = @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) := by
  have hpos : 0 < @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hneq := @Nat.find_spec (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne)
    rw [h0, c₁.vert_zero, c₂.vert_zero] at hneq
    exact hneq rfl
  rw [lcaDepth_eq]
  exact Nat.sub_add_cancel hpos

theorem lcaVert_vert_eq {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    c₁.vert (lcaDepth hG o hne) = lcaVert hG o hne ∧
      c₂.vert (lcaDepth hG o hne) = lcaVert hG o hne := by
  classical
  have hlt : lcaDepth hG o hne < @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) := by
    rw [← lcaDepth_add_one hG o hne]
    exact Nat.lt_succ_self _
  have heq : ¬ c₁.vert (lcaDepth hG o hne) ≠ c₂.vert (lcaDepth hG o hne) :=
    @Nat.find_min (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) _ hlt
  push Not at heq
  exact ⟨rfl, heq.symm⟩

theorem vert_eq_of_le_lcaDepth {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂)
    {n : ℕ} (hn : n ≤ lcaDepth hG o hne) :
    c₁.vert n = c₂.vert n := by
  have hlt : n < @Nat.find (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) := by
    rw [← lcaDepth_add_one hG o hne]
    omega
  have heq : ¬ c₁.vert n ≠ c₂.vert n :=
    @Nat.find_min (fun n ↦ c₁.vert n ≠ c₂.vert n)
      (Classical.decPred _) (exists_vert_ne_of_ne hG o hne) _ hlt
  push Not at heq
  exact heq

theorem lcaVert_succ_ne {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    c₁.vert (lcaDepth hG o hne + 1) ≠ c₂.vert (lcaDepth hG o hne + 1) := by
  rw [lcaDepth_add_one hG o hne]
  exact @Nat.find_spec (fun n ↦ c₁.vert n ≠ c₂.vert n)
    (Classical.decPred _) (exists_vert_ne_of_ne hG o hne)

theorem mem_sectorCylinder_lcaVert {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂) :
    c₁ ∈ sectorCylinder hG o (lcaVert hG o hne) ∧
      c₂ ∈ sectorCylinder hG o (lcaVert hG o hne) := by
  obtain ⟨h1, h2⟩ := lcaVert_vert_eq hG o hne
  exact ⟨⟨lcaDepth hG o hne, h1⟩, ⟨lcaDepth hG o hne, h2⟩⟩

theorem sectorCylinder_lcaVert_subset_of_mem {c₁ c₂ : DescendantChain hG o} (hne : c₁ ≠ c₂)
    {u : V} (hu₁ : c₁ ∈ sectorCylinder hG o u) (hu₂ : c₂ ∈ sectorCylinder hG o u) :
    sectorCylinder hG o (lcaVert hG o hne) ⊆ sectorCylinder hG o u := by
  rw [mem_sectorCylinder_iff_vert] at hu₁ hu₂
  have hle : G.vertexLength o u ≤ lcaDepth hG o hne := by
    by_contra hgt
    push Not at hgt
    have hsucc : lcaDepth hG o hne + 1 ≤ G.vertexLength o u := hgt
    have ha1 := c₁.isAncestor_vert_of_le hsucc
    have ha2 := c₂.isAncestor_vert_of_le hsucc
    rw [hu₁] at ha1
    rw [hu₂] at ha2
    have hveq : c₁.vert (lcaDepth hG o hne + 1) = c₂.vert (lcaDepth hG o hne + 1) := by
      classical
      have hk1 : G.vertexLength o (c₁.vert (lcaDepth hG o hne + 1)) = lcaDepth hG o hne + 1 :=
        c₁.vertexLength_vert _
      have hk2 : G.vertexLength o (c₂.vert (lcaDepth hG o hne + 1)) = lcaDepth hG o hne + 1 :=
        c₂.vertexLength_vert _
      have hmem1 : c₁.vert (lcaDepth hG o hne + 1) ∈ (hG.uniquePath o u).support := ha1
      have hmem2 : c₂.vert (lcaDepth hG o hne + 1) ∈ (hG.uniquePath o u).support := ha2
      have h1_eq : (hG.uniquePath o u).getVert (lcaDepth hG o hne + 1) =
          c₁.vert (lcaDepth hG o hne + 1) := by
        have hsub : (hG.uniquePath o u).takeUntil (c₁.vert (lcaDepth hG o hne + 1)) hmem1 =
            hG.uniquePath o (c₁.vert (lcaDepth hG o hne + 1)) :=
          hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath o u).takeUntil hmem1)
        have hl : ((hG.uniquePath o u).takeUntil _ hmem1).length = lcaDepth hG o hne + 1 := by
          rw [hsub, hG.uniquePath_length_eq_dist, ← vertexLength_def, hk1]
        have hlen_end := Walk.getVert_length
          ((hG.uniquePath o u).takeUntil (c₁.vert (lcaDepth hG o hne + 1)) hmem1)
        rw [hl] at hlen_end
        exact (Walk.getVert_takeUntil hmem1 hl.symm.le).symm.trans hlen_end
      have h2_eq : (hG.uniquePath o u).getVert (lcaDepth hG o hne + 1) =
          c₂.vert (lcaDepth hG o hne + 1) := by
        have hsub : (hG.uniquePath o u).takeUntil (c₂.vert (lcaDepth hG o hne + 1)) hmem2 =
            hG.uniquePath o (c₂.vert (lcaDepth hG o hne + 1)) :=
          hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath o u).takeUntil hmem2)
        have hl : ((hG.uniquePath o u).takeUntil _ hmem2).length = lcaDepth hG o hne + 1 := by
          rw [hsub, hG.uniquePath_length_eq_dist, ← vertexLength_def, hk2]
        have hlen_end := Walk.getVert_length
          ((hG.uniquePath o u).takeUntil (c₂.vert (lcaDepth hG o hne + 1)) hmem2)
        rw [hl] at hlen_end
        exact (Walk.getVert_takeUntil hmem2 hl.symm.le).symm.trans hlen_end
      exact h1_eq.symm.trans h2_eq
    exact lcaVert_succ_ne hG o hne hveq
  have hanc : hG.IsAncestor o u (lcaVert hG o hne) := by
    rw [← hu₁, ← (lcaVert_vert_eq hG o hne).1]
    exact c₁.isAncestor_vert_of_le hle
  exact sectorCylinder_subset_of_isAncestor hG o hanc

variable [G.LocallyFinite]

/-- Inheritance distance $\delta(\mathbf{v}, \mathbf{w}) = \inf \{ \mu(\mathcal{T}(v)) :
v \in V, \, \mathbf{v}, \mathbf{w} \in \mathcal{T}(v) \}$. -/
def treeDist (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) : ℝ :=
  sInf { r : ℝ | ∃ v : V, c₁ ∈ sectorCylinder hG o v ∧ c₂ ∈ sectorCylinder hG o v ∧
    r = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) }

private lemma treeDist_eq (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    treeDist hG o hne c₁ c₂ =
      sInf { r : ℝ | ∃ v : V, c₁ ∈ sectorCylinder hG o v ∧ c₂ ∈ sectorCylinder hG o v ∧
        r = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) } := rfl

theorem treeDist_def (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    treeDist hG o hne c₁ c₂ =
      sInf { r : ℝ | ∃ v : V, c₁ ∈ sectorCylinder hG o v ∧ c₂ ∈ sectorCylinder hG o v ∧
        r = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) } :=
  treeDist_eq hG o hne c₁ c₂

private lemma treeDist_set_nonempty (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    { r : ℝ | ∃ v : V, c₁ ∈ sectorCylinder hG o v ∧ c₂ ∈ sectorCylinder hG o v ∧
      r = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) }.Nonempty :=
  ⟨(inheritanceMeasure hG o hne).real (sectorCylinder hG o o), o, by simp, by simp, rfl⟩

private lemma treeDist_set_bddBelow (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    BddBelow { r : ℝ | ∃ v : V, c₁ ∈ sectorCylinder hG o v ∧ c₂ ∈ sectorCylinder hG o v ∧
      r = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) } :=
  ⟨0, by rintro r ⟨v, _, _, rfl⟩; exact measureReal_nonneg⟩

theorem treeDist_nonneg (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) : 0 ≤ treeDist hG o hne c₁ c₂ := by
  rw [treeDist_eq]
  exact le_csInf (treeDist_set_nonempty hG o hne c₁ c₂)
    fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ measureReal_nonneg

theorem treeDist_le_measureReal_of_mem (hne : ∀ v : V, (hG.children o v).Nonempty)
    {c₁ c₂ : DescendantChain hG o} {v : V}
    (hv₁ : c₁ ∈ sectorCylinder hG o v) (hv₂ : c₂ ∈ sectorCylinder hG o v) :
    treeDist hG o hne c₁ c₂ ≤ (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) := by
  rw [treeDist_eq]
  exact csInf_le (treeDist_set_bddBelow hG o hne c₁ c₂) ⟨v, hv₁, hv₂, rfl⟩

theorem treeDist_le_one (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) : treeDist hG o hne c₁ c₂ ≤ 1 :=
  (treeDist_le_measureReal_of_mem hG o hne (v := o) (by simp) (by simp)).trans measureReal_le_one

theorem treeDist_symm (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ : DescendantChain hG o) :
    treeDist hG o hne c₁ c₂ = treeDist hG o hne c₂ c₁ := by
  simp only [treeDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, h1, h2, hr⟩ ↦ ⟨v, h2, h1, hr⟩, fun ⟨v, h1, h2, hr⟩ ↦ ⟨v, h2, h1, hr⟩⟩

theorem treeDist_eq_measureReal_lca (hne : ∀ v : V, (hG.children o v).Nonempty)
    {c₁ c₂ : DescendantChain hG o} (h : c₁ ≠ c₂) :
    treeDist hG o hne c₁ c₂ =
      (inheritanceMeasure hG o hne).real (sectorCylinder hG o (lcaVert hG o h)) := by
  obtain ⟨hl1, hl2⟩ := mem_sectorCylinder_lcaVert hG o h
  refine le_antisymm (treeDist_le_measureReal_of_mem hG o hne hl1 hl2) ?_
  rw [treeDist_eq]
  refine le_csInf (treeDist_set_nonempty hG o hne c₁ c₂) ?_
  rintro r ⟨u, hu1, hu2, rfl⟩
  exact measureReal_mono (sectorCylinder_lcaVert_subset_of_mem hG o h hu1 hu2)

theorem treeDist_pos_of_ne (hne : ∀ v : V, (hG.children o v).Nonempty)
    {c₁ c₂ : DescendantChain hG o} (h : c₁ ≠ c₂) :
    0 < treeDist hG o hne c₁ c₂ := by
  rw [treeDist_eq_measureReal_lca hG o hne h]
  exact inheritanceMeasure_real_sectorCylinder_pos hG o hne _

omit [G.LocallyFinite] in
theorem iInter_sectorCylinder_vert_eq (c : DescendantChain hG o) :
    (⋂ n : ℕ, sectorCylinder hG o (c.vert n)) = {c} := by
  ext d
  simp only [Set.mem_iInter, mem_sectorCylinder_iff_vert, DescendantChain.vertexLength_vert,
    Set.mem_singleton_iff]
  constructor
  · intro h
    ext n
    exact h n
  · rintro rfl n
    rfl

theorem tendsto_measureReal_sectorCylinder_vert (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c : DescendantChain hG o) :
    Tendsto (fun n ↦ (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert n)))
      atTop (𝓝 ((inheritanceMeasure hG o hne).real {c})) := by
  have hanti : Antitone (fun n ↦ sectorCylinder hG o (c.vert n)) := by
    intro m n hmn
    exact sectorCylinder_subset_of_isAncestor hG o (c.isAncestor_vert_of_le hmn)
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_sectorCylinder hG o (c.vert n)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top (inheritanceMeasure hG o hne) _⟩
  rw [iInter_sectorCylinder_vert_eq hG o c] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem treeDist_self (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c : DescendantChain hG o) :
    treeDist hG o hne c c = (inheritanceMeasure hG o hne).real {c} := by
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_measureReal_sectorCylinder_vert hG o hne c) fun n ↦
      treeDist_le_measureReal_of_mem hG o hne ⟨n, rfl⟩ ⟨n, rfl⟩
  · rw [treeDist_eq]
    refine le_csInf (treeDist_set_nonempty hG o hne c c) ?_
    rintro r ⟨v, hv, -, rfl⟩
    exact measureReal_mono (Set.singleton_subset_iff.mpr hv)

theorem treeDist_self_of_noAtoms (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] (c : DescendantChain hG o) :
    treeDist hG o hne c c = 0 := by
  rw [treeDist_self, Measure.real, measure_singleton, ENNReal.toReal_zero]

theorem treeDist_eq_zero_iff_of_noAtoms (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] (c₁ c₂ : DescendantChain hG o) :
    treeDist hG o hne c₁ c₂ = 0 ↔ c₁ = c₂ := by
  constructor
  · intro h
    by_contra hne_c
    exact (treeDist_pos_of_ne hG o hne hne_c).ne' h
  · rintro rfl
    exact treeDist_self_of_noAtoms hG o hne c₁

/-- **Lemma (`ultrametric`, `randomtree.tex:96–122`)**: $\delta$ satisfies the strong triangle
inequality $\delta(\mathbf{v}, \mathbf{w}) \le \max(\delta(\mathbf{v}, \mathbf{z}),
\delta(\mathbf{z}, \mathbf{w}))$, unconditionally (with or without atoms). -/
theorem treeDist_triangle_max (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c₁ c₂ c₃ : DescendantChain hG o) :
    treeDist hG o hne c₁ c₃ ≤ max (treeDist hG o hne c₁ c₂) (treeDist hG o hne c₂ c₃) := by
  by_cases h12 : c₁ = c₂
  · subst h12
    exact le_max_right _ _
  by_cases h23 : c₂ = c₃
  · subst h23
    exact le_max_left _ _
  by_cases h13 : c₁ = c₃
  · subst h13
    obtain ⟨hl1, _⟩ := mem_sectorCylinder_lcaVert hG o h12
    have hle := treeDist_le_measureReal_of_mem hG o hne hl1 hl1
    rw [← treeDist_eq_measureReal_lca hG o hne h12] at hle
    exact hle.trans (le_max_left _ _)
  rw [treeDist_eq_measureReal_lca hG o hne h12, treeDist_eq_measureReal_lca hG o hne h23]
  have hc2_1 : c₂ ∈ sectorCylinder hG o (lcaVert hG o h12) :=
    (mem_sectorCylinder_lcaVert hG o h12).2
  have hc2_2 : c₂ ∈ sectorCylinder hG o (lcaVert hG o h23) :=
    (mem_sectorCylinder_lcaVert hG o h23).1
  rcases sectorCylinder_inter_subset_or_disjoint hG o (lcaVert hG o h12) (lcaVert hG o h23) with
    hsub | hsub | hdisj
  · have hc1 : c₁ ∈ sectorCylinder hG o (lcaVert hG o h23) :=
      hsub (mem_sectorCylinder_lcaVert hG o h12).1
    have hc3 : c₃ ∈ sectorCylinder hG o (lcaVert hG o h23) :=
      (mem_sectorCylinder_lcaVert hG o h23).2
    exact (treeDist_le_measureReal_of_mem hG o hne hc1 hc3).trans (le_max_right _ _)
  · have hc1 : c₁ ∈ sectorCylinder hG o (lcaVert hG o h12) :=
      (mem_sectorCylinder_lcaVert hG o h12).1
    have hc3 : c₃ ∈ sectorCylinder hG o (lcaVert hG o h12) :=
      hsub (mem_sectorCylinder_lcaVert hG o h23).2
    exact (treeDist_le_measureReal_of_mem hG o hne hc1 hc3).trans (le_max_left _ _)
  · exact (Set.disjoint_left.mp hdisj hc2_1 hc2_2).elim

theorem treeDist_eq_one_of_child_ne (hne : ∀ v : V, (hG.children o v).Nonempty)
    {w₁ w₂ : V} (hw₁ : hG.IsChild o o w₁) (hw₂ : hG.IsChild o o w₂) (hne_w : w₁ ≠ w₂)
    {c₁ c₂ : DescendantChain hG o}
    (hc₁ : c₁ ∈ sectorCylinder hG o w₁) (hc₂ : c₂ ∈ sectorCylinder hG o w₂) :
    treeDist hG o hne c₁ c₂ = 1 := by
  have hne_c : c₁ ≠ c₂ := by
    intro h
    subst h
    exact Set.disjoint_left.mp (disjoint_sectorCylinder_of_isChild_ne hG o hw₁ hw₂ hne_w) hc₁ hc₂
  rw [treeDist_eq_measureReal_lca hG o hne hne_c]
  have hlca0 : lcaDepth hG o hne_c = 0 := by
    have hvert1 : c₁.vert 1 = w₁ := by
      rw [mem_sectorCylinder_iff_vert, hw₁.vertexLength_eq, vertexLength_self] at hc₁
      exact hc₁
    have hvert2 : c₂.vert 1 = w₂ := by
      rw [mem_sectorCylinder_iff_vert, hw₂.vertexLength_eq, vertexLength_self] at hc₂
      exact hc₂
    by_contra hnz
    have h1le : 1 ≤ lcaDepth hG o hne_c := Nat.pos_of_ne_zero hnz
    have heq1 := vert_eq_of_le_lcaDepth hG o hne_c h1le
    rw [hvert1, hvert2] at heq1
    exact hne_w heq1
  have hlca : lcaVert hG o hne_c = o := by
    rw [lcaVert_eq, hlca0, c₁.vert_zero]
  rw [hlca, sectorCylinder_root, probReal_univ]

/-! ### 2. Continuity, measurability, ultrametric `MetricSpace`, and subtree scaling -/

private lemma exists_isolated_of_singleton_pos (hne : ∀ v : V, (hG.children o v).Nonempty)
    (c : DescendantChain hG o) (hpos : 0 < (inheritanceMeasure hG o hne).real {c}) :
    ∃ N : ℕ, sectorCylinder hG o (c.vert N) = {c} := by
  classical
  have hall : ∀ᶠ n in atTop, (hG.childrenFinset o (c.vert n)).card = 1 := by
    by_contra hinf
    rw [Filter.not_eventually, Filter.frequently_atTop] at hinf
    have hpow : ∀ k : ℕ, ∃ N : ℕ,
        (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert N)) ≤
          (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp [measureReal_le_one]⟩
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨n, hNn, hn_ne⟩ := hinf N
        obtain ⟨w, hw⟩ := hne (c.vert n)
        have hpos_card : 0 < (hG.childrenFinset o (c.vert n)).card :=
          Finset.card_pos.mpr ⟨w, (hG.mem_childrenFinset_iff).mpr hw⟩
        have htwo : 2 ≤ (hG.childrenFinset o (c.vert n)).card := by omega
        refine ⟨n + 1, ?_⟩
        have hchild := c.isChild_succ n
        have hcard_inv : ((hG.childrenFinset o (c.vert n)).card : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast htwo)
        have hrel : (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert (n + 1))) =
            ((hG.childrenFinset o (c.vert n)).card : ℝ)⁻¹ *
              (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert n)) := by
          rw [inheritanceMeasure_real_sectorCylinder, inheritanceMeasure_real_sectorCylinder,
            strictAncestorFinset_of_isChild hG o hchild]
          have hnot : c.vert n ∉ strictAncestorFinset hG o (c.vert n) := by simp
          rw [Finset.prod_insert hnot]
        have hmono : (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert n)) ≤
            (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c.vert N)) :=
          measureReal_mono (sectorCylinder_subset_of_isAncestor hG o (c.isAncestor_vert_of_le hNn))
        rw [hrel, pow_succ']
        exact mul_le_mul hcard_inv (hmono.trans hN) measureReal_nonneg (by norm_num)
    have hle_pow : ∀ k : ℕ, (inheritanceMeasure hG o hne).real {c} ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      obtain ⟨N, hN⟩ := hpow k
      have hcN : {c} ⊆ sectorCylinder hG o (c.vert N) :=
        Set.singleton_subset_iff.mpr ⟨N, rfl⟩
      exact (measureReal_mono hcN).trans hN
    have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hle0 : (inheritanceMeasure hG o hne).real {c} ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle_pow
    linarith
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, ?_⟩
  ext d
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hd
    have hdN : d.vert N = c.vert N := by
      rw [mem_sectorCylinder_iff_vert, c.vertexLength_vert] at hd
      exact hd
    refine DescendantChain.ext (funext fun n ↦ ?_)
    rcases le_or_gt n N with hn | hn
    · have hanc : hG.IsAncestor o (c.vert n) (d.vert N) := by
        rw [hdN]
        exact c.isAncestor_vert_of_le hn
      have heq := (d.vert_eq_of_isAncestor hanc).2
      rw [c.vertexLength_vert] at heq
      exact heq
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      clear hn
      induction k with
      | zero => simpa using hdN
      | succ k ih =>
        have ih' : d.vert (N + k) = c.vert (N + k) := ih
        have hc_mem : c.vert (N + k + 1) ∈ hG.childrenFinset o (c.vert (N + k)) :=
          (hG.mem_childrenFinset_iff).mpr (c.isChild_succ (N + k))
        have hd_mem : d.vert (N + k + 1) ∈ hG.childrenFinset o (c.vert (N + k)) := by
          rw [hG.mem_childrenFinset_iff, ← ih']
          exact d.isChild_succ (N + k)
        exact Finset.card_le_one.mp (hN (N + k) (Nat.le_add_right N k)).le
          (d.vert (N + k + 1)) hd_mem (c.vert (N + k + 1)) hc_mem
  · rintro rfl
    exact ⟨N, rfl⟩

/-- Distance between two chains in distinct child subtrees of a vertex `v` equals
$\mu(\mathcal{T}(v))$. -/
theorem treeDist_eq_measureReal_of_child_ne (hne : ∀ v : V, (hG.children o v).Nonempty)
    {v w₁ w₂ : V} (hw₁ : hG.IsChild o v w₁) (hw₂ : hG.IsChild o v w₂) (hne_w : w₁ ≠ w₂)
    {c₁ c₂ : DescendantChain hG o}
    (hc₁ : c₁ ∈ sectorCylinder hG o w₁) (hc₂ : c₂ ∈ sectorCylinder hG o w₂) :
    treeDist hG o hne c₁ c₂ = (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) := by
  have hc1_v : c₁ ∈ sectorCylinder hG o v :=
    sectorCylinder_subset_of_isAncestor hG o hw₁.isAncestor hc₁
  have hc2_v : c₂ ∈ sectorCylinder hG o v :=
    sectorCylinder_subset_of_isAncestor hG o hw₂.isAncestor hc₂
  refine le_antisymm (treeDist_le_measureReal_of_mem hG o hne hc1_v hc2_v) ?_
  rw [treeDist_eq]
  refine le_csInf (treeDist_set_nonempty hG o hne c₁ c₂) ?_
  rintro r ⟨u, hu1, hu2, rfl⟩
  have hle : G.vertexLength o u ≤ G.vertexLength o v := by
    by_contra hgt
    push Not at hgt
    have h1 : hG.IsAncestor o w₁ u := by
      refine isAncestor_of_mem_sectorCylinder hG o hc₁ hu1 ?_
      rw [hw₁.vertexLength_eq]
      omega
    have h2 : hG.IsAncestor o w₂ u := by
      refine isAncestor_of_mem_sectorCylinder hG o hc₂ hu2 ?_
      rw [hw₂.vertexLength_eq]
      omega
    exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hw₁ hw₂ hne_w) h1 h2
  have huv : hG.IsAncestor o u v := isAncestor_of_mem_sectorCylinder hG o hu1 hc1_v hle
  exact measureReal_mono (sectorCylinder_subset_of_isAncestor hG o huv)

/-- `treeDist` is continuous on `DescendantChain hG o × DescendantChain hG o` (even when `μ` has
atoms). -/
theorem continuous_treeDist (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Continuous (fun p : DescendantChain hG o × DescendantChain hG o ↦
      treeDist hG o hne p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨c₁, c₂⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases heq : c₁ = c₂
  · subst heq
    by_cases hatom : 0 < (inheritanceMeasure hG o hne).real {c₁}
    · obtain ⟨N, hN⟩ := exists_isolated_of_singleton_pos hG o hne c₁ hatom
      have hopen : IsOpen (sectorCylinder hG o (c₁.vert N) ×ˢ sectorCylinder hG o (c₁.vert N)) :=
        (isOpen_sectorCylinder hG o _).prod (isOpen_sectorCylinder hG o _)
      have hmem : (c₁, c₁) ∈
          sectorCylinder hG o (c₁.vert N) ×ˢ sectorCylinder hG o (c₁.vert N) :=
        ⟨⟨N, rfl⟩, ⟨N, rfl⟩⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp1 : p.1 = c₁ := by
        have hx := hp.1
        rw [hN, Set.mem_singleton_iff] at hx
        exact hx
      have hp2 : p.2 = c₁ := by
        have hx := hp.2
        rw [hN, Set.mem_singleton_iff] at hx
        exact hx
      simp [hp1, hp2, hε]
    · have hzero : (inheritanceMeasure hG o hne).real {c₁} = 0 :=
        le_antisymm (not_lt.mp hatom) measureReal_nonneg
      have ht := tendsto_measureReal_sectorCylinder_vert hG o hne c₁
      rw [hzero] at ht
      have hev : ∀ᶠ n in atTop,
          (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c₁.vert n)) < ε :=
        (tendsto_order.mp ht).2 ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hNε := hN N le_rfl
      have hopen : IsOpen (sectorCylinder hG o (c₁.vert N) ×ˢ sectorCylinder hG o (c₁.vert N)) :=
        (isOpen_sectorCylinder hG o _).prod (isOpen_sectorCylinder hG o _)
      have hmem : (c₁, c₁) ∈
          sectorCylinder hG o (c₁.vert N) ×ˢ sectorCylinder hG o (c₁.vert N) :=
        ⟨⟨N, rfl⟩, ⟨N, rfl⟩⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have h0 : treeDist hG o hne c₁ c₁ = 0 := by rw [treeDist_self, hzero]
      have hpos : 0 ≤ treeDist hG o hne p.1 p.2 := treeDist_nonneg hG o hne p.1 p.2
      have hle : treeDist hG o hne p.1 p.2 ≤
          (inheritanceMeasure hG o hne).real (sectorCylinder hG o (c₁.vert N)) :=
        treeDist_le_measureReal_of_mem hG o hne hp.1 hp.2
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg hpos]
      exact hle.trans_lt hNε
  · let k := lcaDepth hG o heq
    let w₁ := c₁.vert (k + 1)
    let w₂ := c₂.vert (k + 1)
    have hveq := lcaVert_vert_eq hG o heq
    have hw₁ : hG.IsChild o (lcaVert hG o heq) w₁ := by
      rw [← hveq.1]
      exact c₁.isChild_succ k
    have hw₂ : hG.IsChild o (lcaVert hG o heq) w₂ := by
      rw [← hveq.2]
      exact c₂.isChild_succ k
    have hne_w : w₁ ≠ w₂ := lcaVert_succ_ne hG o heq
    have hopen : IsOpen (sectorCylinder hG o w₁ ×ˢ sectorCylinder hG o w₂) :=
      (isOpen_sectorCylinder hG o w₁).prod (isOpen_sectorCylinder hG o w₂)
    have hmem : (c₁, c₂) ∈ sectorCylinder hG o w₁ ×ˢ sectorCylinder hG o w₂ :=
      ⟨⟨k + 1, rfl⟩, ⟨k + 1, rfl⟩⟩
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hd1 : treeDist hG o hne p.1 p.2 =
        (inheritanceMeasure hG o hne).real (sectorCylinder hG o (lcaVert hG o heq)) :=
      treeDist_eq_measureReal_of_child_ne hG o hne hw₁ hw₂ hne_w hp.1 hp.2
    rw [hd1, ← treeDist_eq_measureReal_lca hG o hne heq, _root_.dist_self]
    exact hε

/-- `treeDist` is Borel measurable on `DescendantChain hG o × DescendantChain hG o`. -/
theorem measurable_treeDist (hne : ∀ v : V, (hG.children o v).Nonempty) :
    Measurable (fun p : DescendantChain hG o × DescendantChain hG o ↦
      treeDist hG o hne p.1 p.2) :=
  (continuous_treeDist hG o hne).measurable

/-- **Lemma (`ultrametric`, `randomtree.tex:96–103`)**: when `μ` has no atoms, `treeDist` defines
an ultrametric `MetricSpace` on `DescendantChain hG o` inducing the profinite topology. -/
@[instance_reducible]
def treeMetricSpace (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] :
    MetricSpace (DescendantChain hG o) :=
  MetricSpace.ofDistTopology (treeDist hG o hne)
    (fun x ↦ treeDist_self_of_noAtoms hG o hne x)
    (fun x y ↦ treeDist_symm hG o hne x y)
    (fun x y z ↦ (treeDist_triangle_max hG o hne x y z).trans
      (max_le (le_add_of_nonneg_right (treeDist_nonneg hG o hne y z))
        (le_add_of_nonneg_left (treeDist_nonneg hG o hne x y))))
    (by
      intro s
      constructor
      · intro hs x hx
        have hex : ∃ n : ℕ, sectorCylinder hG o (x.vert n) ⊆ s := by
          change TopologicalSpace.GenerateOpen (Set.range (sectorCylinder hG o)) s at hs
          induction hs generalizing x with
          | basic t ht =>
            obtain ⟨v, rfl⟩ := ht
            refine ⟨G.vertexLength o v, fun y hy ↦ ?_⟩
            rw [mem_sectorCylinder_iff_vert] at hx hy ⊢
            rwa [← hx]
          | univ => exact ⟨0, Set.subset_univ _⟩
          | inter t₁ t₂ _ _ ih₁ ih₂ =>
            obtain ⟨n₁, hn₁⟩ := ih₁ x hx.1
            obtain ⟨n₂, hn₂⟩ := ih₂ x hx.2
            refine ⟨max n₁ n₂, fun y hy ↦ ⟨hn₁ ?_, hn₂ ?_⟩⟩
            · exact sectorCylinder_subset_of_isAncestor hG o
                (x.isAncestor_vert_of_le (le_max_left n₁ n₂)) hy
            · exact sectorCylinder_subset_of_isAncestor hG o
                (x.isAncestor_vert_of_le (le_max_right n₁ n₂)) hy
          | sUnion S _ ih =>
            obtain ⟨t, htS, hxt⟩ := hx
            obtain ⟨n, hn⟩ := ih t htS x hxt
            exact ⟨n, hn.trans (Set.subset_sUnion_of_mem htS)⟩
        obtain ⟨n, hn⟩ := hex
        refine ⟨(inheritanceMeasure hG o hne).real (sectorCylinder hG o (x.vert n)),
          inheritanceMeasure_real_sectorCylinder_pos hG o hne _, fun y hy ↦ hn ?_⟩
        by_contra hnot
        have hxy : x ≠ y := by
          rintro rfl
          exact hnot ⟨n, rfl⟩
        have hlt : lcaDepth hG o hxy < n := by
          by_contra hge
          push Not at hge
          have heq_n := vert_eq_of_le_lcaDepth hG o hxy hge
          exact hnot (by rw [mem_sectorCylinder_iff_vert, x.vertexLength_vert]; exact heq_n.symm)
        have hanc : hG.IsAncestor o (lcaVert hG o hxy) (x.vert n) := by
          rw [lcaVert_eq]
          exact x.isAncestor_vert_of_le hlt.le
        have hle : (inheritanceMeasure hG o hne).real (sectorCylinder hG o (x.vert n)) ≤
            treeDist hG o hne x y := by
          rw [treeDist_eq_measureReal_lca hG o hne hxy]
          exact measureReal_mono (sectorCylinder_subset_of_isAncestor hG o hanc)
        linarith
      · intro hs
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        have ht := tendsto_measureReal_sectorCylinder_vert hG o hne x
        rw [Measure.real, measure_singleton, ENNReal.toReal_zero] at ht
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
        refine ⟨sectorCylinder hG o (x.vert N), fun y hy ↦ hball y ?_,
          isOpen_sectorCylinder hG o _, ⟨N, rfl⟩⟩
        exact (treeDist_le_measureReal_of_mem hG o hne ⟨N, rfl⟩ hy).trans_lt (hN N le_rfl))
    (fun {x y} h ↦ (treeDist_eq_zero_iff_of_noAtoms hG o hne x y).mp h)

theorem isUltrametricDist_treeMetricSpace (hne : ∀ v : V, (hG.children o v).Nonempty)
    [NullSingletonClass (inheritanceMeasure hG o hne)] :
    @IsUltrametricDist (DescendantChain hG o) (treeMetricSpace hG o hne).toDist :=
  @IsUltrametricDist.mk _ (treeMetricSpace hG o hne).toDist
    (fun x y z ↦ treeDist_triangle_max hG o hne x y z)

theorem treeDist_subtreeChainEmb (hne : ∀ u : V, (hG.children o u).Nonempty) (v : V)
    (c₁ c₂ : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)) :
    treeDist hG o hne (subtreeChainEmb hG o v c₁) (subtreeChainEmb hG o v c₂) =
      (inheritanceMeasure hG o hne).real (sectorCylinder hG o v) *
        treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
          (subtreeChildren_nonempty hG o v hne) c₁ c₂ := by
  classical
  let μ := inheritanceMeasure hG o hne
  let μsub := inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
    (subtreeChildren_nonempty hG o v hne)
  by_cases heq : c₁ = c₂
  · subst heq
    rw [treeDist_self, treeDist_self]
    have hmap := inheritanceMeasure_map_subtreeChainEmb hG o hne v
    have hsing : (μsub.map (subtreeChainEmb hG o v)) {subtreeChainEmb hG o v c₁} =
        μsub {c₁} := by
      rw [Measure.map_apply (measurable_subtreeChainEmb hG o v) (MeasurableSet.singleton _)]
      congr 1
      ext c
      simp [(subtreeChainEmb_injective hG o v).eq_iff]
    rw [hmap, smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.singleton _)] at hsing
    have hmem : subtreeChainEmb hG o v c₁ ∈ sectorCylinder hG o v := by
      rw [← range_subtreeChainEmb hG o v]
      exact ⟨c₁, rfl⟩
    have hinter : {subtreeChainEmb hG o v c₁} ∩ sectorCylinder hG o v =
        {subtreeChainEmb hG o v c₁} := by
      ext c; simp [hmem]
    rw [hinter] at hsing
    have hpos : μ (sectorCylinder hG o v) ≠ 0 := by
      intro h0
      have hlt := inheritanceMeasure_real_sectorCylinder_pos hG o hne v
      change 0 < (μ (sectorCylinder hG o v)).toReal at hlt
      simp [h0] at hlt
    have htop : μ (sectorCylinder hG o v) ≠ ⊤ := measure_ne_top _ _
    have hmul : μ {subtreeChainEmb hG o v c₁} =
        μ (sectorCylinder hG o v) * μsub {c₁} := by
      rw [← hsing, ← mul_assoc, ENNReal.mul_inv_cancel hpos htop, one_mul]
    dsimp only [μ, μsub] at hmul
    rw [Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul]
  · let k := lcaDepth (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq
    let w₁_sub := c₁.vert (k + 1)
    let w₂_sub := c₂.vert (k + 1)
    have hveq_sub := lcaVert_vert_eq (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq
    have hw₁_sub : (isTree_subtreeGraph hG o v).IsChild (subtreeRoot hG o v)
        (lcaVert (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq) w₁_sub := by
      rw [← hveq_sub.1]
      exact c₁.isChild_succ k
    have hw₂_sub : (isTree_subtreeGraph hG o v).IsChild (subtreeRoot hG o v)
        (lcaVert (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq) w₂_sub := by
      rw [← hveq_sub.2]
      exact c₂.isChild_succ k
    have hw₁ : hG.IsChild o
        (lcaVert (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq).1 w₁_sub.1 :=
      (subtreeIsChild_iff hG o v).mp hw₁_sub
    have hw₂ : hG.IsChild o
        (lcaVert (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq).1 w₂_sub.1 :=
      (subtreeIsChild_iff hG o v).mp hw₂_sub
    have hne_w : w₁_sub.1 ≠ w₂_sub.1 :=
      fun h ↦ lcaVert_succ_ne (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq (Subtype.ext h)
    have hc1_mem : subtreeChainEmb hG o v c₁ ∈ sectorCylinder hG o w₁_sub.1 := by
      rw [← Set.mem_preimage,
        subtreeChainEmb_preimage_sectorCylinder_of_mem_sector hG o v w₁_sub.2]
      exact ⟨k + 1, rfl⟩
    have hc2_mem : subtreeChainEmb hG o v c₂ ∈ sectorCylinder hG o w₂_sub.1 := by
      rw [← Set.mem_preimage,
        subtreeChainEmb_preimage_sectorCylinder_of_mem_sector hG o v w₂_sub.2]
      exact ⟨k + 1, rfl⟩
    rw [treeDist_eq_measureReal_of_child_ne hG o hne hw₁ hw₂ hne_w hc1_mem hc2_mem,
      treeDist_eq_measureReal_lca _ _ _ heq]
    have hscale := congrArg ENNReal.toReal
      (inheritanceMeasure_subtree_sectorCylinder hG o hne v
        (lcaVert (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) heq))
    simpa [Measure.real, ENNReal.toReal_mul, mul_comm] using hscale.symm

end TreeDistance

/-! ### 3. Unary-atom witness (`randomtreefigure.pdf`) and regular $q$-ary trees -/

section Examples

open ProbabilityTheory

/-- Rooted tree configuration modeling `randomtreefigure.pdf`: root `[]` ($v_0$) has 3
children, the path `[] -> [0] -> [0, 0] -> ...` ($v_0 \to a_1 \to a_2 \to v$) has branching counts
`3, 2, 2`, and branch `[] -> [1] -> [1, 0] -> [1, 0, 0] -> ...` has branching counts `3, 3, 2`
followed by a purely unary ray (`Q = 1`), giving an atom `u` of mass `1/18`. -/
@[expose]
def figureUnaryAtomConfig : List ℕ → ℕ
  | [] => 3
  | [0] => 2
  | [0, 0] => 2
  | [1] => 3
  | [1, 0] => 2
  | 1 :: 0 :: 0 :: _ => 1
  | _ => 2

theorem figureUnaryAtomConfig_pos (u : List ℕ) : 0 < figureUnaryAtomConfig u := by
  unfold figureUnaryAtomConfig
  split <;> omega

/-- Every vertex in `aliveTreeGraph ω` has a child when `∀ u, 0 < ω u`. -/
theorem ulamHarris_children_nonempty (ω : List ℕ → ℕ) (hpos : ∀ u : List ℕ, 0 < ω u)
    (v : ulamHarrisAliveSet ω) :
    ((isTree_aliveTreeGraph ω).children (aliveRoot ω) v).Nonempty := by
  have hmem : v.1 ++ [0] ∈ ulamHarrisAliveSet ω :=
    mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨v.2, hpos v.1⟩
  refine ⟨⟨v.1 ++ [0], hmem⟩, ?_⟩
  rw [IsTree.mem_children_iff, (isTree_aliveTreeGraph ω).isChild_iff_adj_and_dist_eq]
  refine ⟨aliveTreeGraph_adj.mpr (ulamHarrisGraph_adj_snoc v.1 0), ?_⟩
  simp

/-- Characterization of children in `aliveTreeGraph ω`: `w` is a child of `u` iff
`w.1 = u.1 ++ [i]` for some `i < ω u.1`. -/
theorem ulamHarris_isChild_iff (ω : List ℕ → ℕ) (u w : ulamHarrisAliveSet ω) :
    (isTree_aliveTreeGraph ω).IsChild (aliveRoot ω) u w ↔
      ∃ i < ω u.1, w.1 = u.1 ++ [i] := by
  rw [(isTree_aliveTreeGraph ω).isChild_iff_adj_and_dist_eq, aliveTreeGraph_adj,
    dist_aliveRoot, dist_aliveRoot, ulamHarrisGraph_adj]
  constructor
  · rintro ⟨⟨i, hi⟩ | ⟨i, hi⟩, hlen⟩
    · refine ⟨i, ?_, hi⟩
      have hw := w.2
      rw [hi, mem_ulamHarrisAliveSet_snoc_iff] at hw
      exact hw.2
    · have hlen2 := congrArg List.length hi
      simp at hlen2
      omega
  · rintro ⟨i, _, hi⟩
    exact ⟨Or.inl ⟨i, hi⟩, by simp [hi]⟩

/-- The number of children of `u` in `aliveTreeGraph ω` is `ω u.1`. -/
theorem ulamHarris_childrenFinset_card (ω : List ℕ → ℕ) (u : ulamHarrisAliveSet ω) :
    ((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω) u).card = ω u.1 := by
  classical
  symm
  rw [← Finset.card_range (ω u.1)]
  refine Finset.card_bij
    (fun i hi ↦ ⟨u.1 ++ [i], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨u.2, Finset.mem_range.mp hi⟩⟩)
    ?_ ?_ ?_
  · intro i hi
    rw [(isTree_aliveTreeGraph ω).mem_childrenFinset_iff, ulamHarris_isChild_iff]
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  · intro i₁ _ i₂ _ h
    exact List.singleton_inj.mp (List.append_cancel_left (congrArg Subtype.val h))
  · intro w hw
    rw [(isTree_aliveTreeGraph ω).mem_childrenFinset_iff, ulamHarris_isChild_iff] at hw
    obtain ⟨i, hi, heq⟩ := hw
    exact ⟨i, Finset.mem_range.mpr hi, Subtype.ext heq.symm⟩

private def figureAtomWord : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => 1 :: 0 :: List.replicate n 0

private lemma figureAtomWord_step (n : ℕ) :
    figureAtomWord (n + 1) = figureAtomWord n ++ [if n = 0 then 1 else 0] := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · simp [figureAtomWord, List.replicate_succ']

private lemma figureUnaryAtomConfig_atom_eq (k : ℕ) :
    figureUnaryAtomConfig (figureAtomWord (k + 3)) = 1 := by
  simp only [figureAtomWord, List.replicate_succ]
  rfl

private lemma figureAtomWord_alive (n : ℕ) :
    figureAtomWord n ∈ ulamHarrisAliveSet figureUnaryAtomConfig := by
  induction n with
  | zero => exact nil_mem_ulamHarrisAliveSet _
  | succ n ih =>
    rw [figureAtomWord_step, mem_ulamHarrisAliveSet_snoc_iff]
    refine ⟨ih, ?_⟩
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · simp [figureUnaryAtomConfig_atom_eq]

/-- Witness from `randomtreefigure.pdf` (`randomtree.tex:125–128`): when a ray eventually branches
only once at every step, `inheritanceMeasure` has an atom `u` of mass `1 / 18` and
`treeDist u u = 1 / 18 > 0`, refuting `dist_self = 0` (the remark at `randomtree.tex:102`). -/
theorem figureUnaryAtomTree_atom_pos :
    ∃ (V : Type) (G : SimpleGraph V) (hG : G.IsTree) (o : V) (_ : G.LocallyFinite)
      (hne : ∀ v : V, (hG.children o v).Nonempty) (u : DescendantChain hG o),
      0 < treeDist hG o hne u u ∧
        (inheritanceMeasure hG o hne).real {u} = 1 / 18 := by
  classical
  let hG := isTree_aliveTreeGraph figureUnaryAtomConfig
  let o := aliveRoot figureUnaryAtomConfig
  let hne := ulamHarris_children_nonempty figureUnaryAtomConfig figureUnaryAtomConfig_pos
  let u : DescendantChain hG o :=
    { vert := fun n ↦ ⟨figureAtomWord n, figureAtomWord_alive n⟩
      vert_zero := rfl
      isChild_succ := fun n ↦ by
        rw [ulamHarris_isChild_iff]
        refine ⟨if n = 0 then 1 else 0, ?_, figureAtomWord_step n⟩
        rcases n with _ | _ | _ | n
        · decide
        · decide
        · decide
        · simp [figureUnaryAtomConfig_atom_eq] }
  have hc3 : sectorCylinder hG o (u.vert 3) = {u} := by
    ext d
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hd
      have hd3 : d.vert 3 = u.vert 3 := by
        rw [mem_sectorCylinder_iff_vert, u.vertexLength_vert] at hd
        exact hd
      refine DescendantChain.ext (funext fun n ↦ ?_)
      rcases le_or_gt n 3 with hn | hn
      · have hanc : hG.IsAncestor o (u.vert n) (d.vert 3) := by
          rw [hd3]
          exact u.isAncestor_vert_of_le hn
        have heq := (d.vert_eq_of_isAncestor hanc).2
        rw [u.vertexLength_vert] at heq
        exact heq
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
        clear hn
        induction k with
        | zero => simpa using hd3
        | succ k ih =>
          have ih' : d.vert (3 + k) = u.vert (3 + k) := ih
          have hc_mem : u.vert (3 + k + 1) ∈ hG.childrenFinset o (u.vert (3 + k)) :=
            (hG.mem_childrenFinset_iff).mpr (u.isChild_succ (3 + k))
          have hd_mem : d.vert (3 + k + 1) ∈ hG.childrenFinset o (u.vert (3 + k)) := by
            rw [hG.mem_childrenFinset_iff, ← ih']
            exact d.isChild_succ (3 + k)
          have hcard1 : (hG.childrenFinset o (u.vert (3 + k))).card = 1 := by
            rw [ulamHarris_childrenFinset_card]
            simpa [Nat.add_comm] using figureUnaryAtomConfig_atom_eq k
          exact Finset.card_le_one.mp hcard1.le
            (d.vert (3 + k + 1)) hd_mem (u.vert (3 + k + 1)) hc_mem
    · rintro rfl
      exact ⟨3, rfl⟩
  have hanc_eq : strictAncestorFinset hG o (u.vert 3) =
      {u.vert 2, u.vert 1, u.vert 0} := by
    rw [strictAncestorFinset_of_isChild hG o (u.isChild_succ 2),
      strictAncestorFinset_of_isChild hG o (u.isChild_succ 1),
      strictAncestorFinset_of_isChild hG o (u.isChild_succ 0),
      u.vert_zero, strictAncestorFinset_root]
    ext x
    simp
  have hmass : (inheritanceMeasure hG o hne).real {u} = 1 / 18 := by
    rw [← hc3, inheritanceMeasure_real_sectorCylinder, hanc_eq]
    have h21 : u.vert 2 ≠ u.vert 1 := by
      intro h; have := congrArg (fun x ↦ x.1.length) h; simp [u, figureAtomWord] at this
    have h20 : u.vert 2 ≠ u.vert 0 := by
      intro h; have := congrArg (fun x ↦ x.1.length) h; simp [u, figureAtomWord] at this
    have h10 : u.vert 1 ≠ u.vert 0 := by
      intro h; have := congrArg (fun x ↦ x.1.length) h; simp [u, figureAtomWord] at this
    rw [Finset.prod_insert (by simp [h21, h20]),
      Finset.prod_insert (by simp [h10]), Finset.prod_singleton]
    rw [ulamHarris_childrenFinset_card, ulamHarris_childrenFinset_card,
      ulamHarris_childrenFinset_card]
    change (((figureUnaryAtomConfig [1, 0] : ℕ) : ℝ)⁻¹) *
        ((((figureUnaryAtomConfig [1] : ℕ) : ℝ)⁻¹) *
          (((figureUnaryAtomConfig [] : ℕ) : ℝ)⁻¹)) = 1 / 18
    norm_num [figureUnaryAtomConfig]
  refine ⟨_, _, hG, o, inferInstance, hne, u, ?_, hmass⟩
  rw [treeDist_self, hmass]
  norm_num

/-- Constant branching configuration $Q(v) = q$ for the infinite regular $q$-ary tree. -/
@[expose]
def regularTreeConfig (q : ℕ) : List ℕ → ℕ :=
  fun _ ↦ q

theorem regularChildren_nonempty (q : ℕ) (hq : 1 ≤ q)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    ((isTree_aliveTreeGraph (regularTreeConfig q)).children
      (aliveRoot (regularTreeConfig q)) v).Nonempty :=
  ulamHarris_children_nonempty (regularTreeConfig q) (fun _ ↦ hq) v

theorem regularChildrenFinset_card (q : ℕ) (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    ((isTree_aliveTreeGraph (regularTreeConfig q)).childrenFinset
      (aliveRoot (regularTreeConfig q)) v).card = q :=
  ulamHarris_childrenFinset_card (regularTreeConfig q) v

theorem regular_inheritanceMeasure_sectorCylinder (q : ℕ) (hq : 1 ≤ q)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq)
      (sectorCylinder _ _ v) = ((q : ℝ≥0∞)⁻¹) ^ v.1.length := by
  classical
  rw [inheritanceMeasure_sectorCylinder]
  have hcard : ∀ a ∈ strictAncestorFinset (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q)) v,
      ((isTree_aliveTreeGraph (regularTreeConfig q)).childrenFinset
        (aliveRoot (regularTreeConfig q)) a).card = q :=
    fun a _ ↦ regularChildrenFinset_card q a
  rw [Finset.prod_congr rfl fun a ha ↦ by rw [hcard a ha]]
  rw [Finset.prod_const, card_strictAncestorFinset, vertexLength_def, dist_aliveRoot]

theorem regular_inheritanceMeasure_real_sectorCylinder (q : ℕ) (hq : 1 ≤ q)
    (v : ulamHarrisAliveSet (regularTreeConfig q)) :
    (inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q hq)).real
      (sectorCylinder _ _ v) = ((q : ℝ)⁻¹) ^ v.1.length := by
  rw [Measure.real, regular_inheritanceMeasure_sectorCylinder q hq v, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem noAtoms_regularInheritanceMeasure (q : ℕ) (hq : 2 ≤ q) :
    NullSingletonClass (inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q (by omega))) := by
  refine ⟨fun c ↦ ?_⟩
  let μ := inheritanceMeasure (isTree_aliveTreeGraph (regularTreeConfig q))
    (aliveRoot (regularTreeConfig q)) (regularChildren_nonempty q (by omega))
  have hlt_top : μ {c} ≠ ⊤ := measure_ne_top μ {c}
  have hle_pow : ∀ n : ℕ, μ.real {c} ≤ ((q : ℝ)⁻¹) ^ n := by
    intro n
    have hsub : {c} ⊆ sectorCylinder (isTree_aliveTreeGraph (regularTreeConfig q))
        (aliveRoot (regularTreeConfig q)) (c.vert n) :=
      Set.singleton_subset_iff.mpr ⟨n, rfl⟩
    have hlen : (c.vert n).1.length = n := by
      rw [← dist_aliveRoot, ← vertexLength_def, c.vertexLength_vert]
    exact (measureReal_mono hsub).trans
      (by rw [regular_inheritanceMeasure_real_sectorCylinder q (by omega), hlen])
  have ht : Tendsto (fun n : ℕ ↦ ((q : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < q)))
  have hle0 : μ.real {c} ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle_pow
  have hreal0 : μ.real {c} = 0 := le_antisymm hle0 measureReal_nonneg
  change (μ {c}).toReal = 0 at hreal0
  rcases (ENNReal.toReal_eq_zero_iff (μ {c})).mp hreal0 with h0 | htop
  · exact h0
  · exact (hlt_top htop).elim

theorem regular_treeDist_eq_of_ne (q : ℕ) (hq : 1 ≤ q)
    {c₁ c₂ : DescendantChain (isTree_aliveTreeGraph (regularTreeConfig q))
      (aliveRoot (regularTreeConfig q))} (hne : c₁ ≠ c₂) :
    treeDist _ _ (regularChildren_nonempty q hq) c₁ c₂ =
      ((q : ℝ)⁻¹) ^ (lcaDepth _ _ hne) := by
  rw [treeDist_eq_measureReal_lca _ _ _ hne,
    regular_inheritanceMeasure_real_sectorCylinder q hq]
  have hlen : (lcaVert _ _ hne).1.length = lcaDepth _ _ hne := by
    rw [lcaVert_eq, ← dist_aliveRoot, ← vertexLength_def, c₁.vertexLength_vert]
  rw [hlen]

end Examples

end Papers.arxiv_2407_06433
