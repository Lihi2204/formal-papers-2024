module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Paz, Camilo Rocha, Luis Tobòn, Frank
   Valencia, "Consensus in Models for Opinion Dynamics with Generalized-Bias", arXiv:2409.10809
   (v1), https://arxiv.org/abs/2409.10809. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10809.Defs

/-!
# Expressiveness of Generalized-Bias Models

Formalization of Section 4 (`expr.tex:7-118`) of Paz, Rocha, Tobón, and Valencia
(`arXiv:2409.10809v1`), comparing disagreement-bias opinion models against generalized-bias
opinion models under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.10809».disagreementRegion`: the region `R ⊆ [-1, 1]²` of admissible
  disagreement-bias pairs `(d, β(d))`.
* `Papers.«arxiv-2409.10809».InfluenceGraph.IsDisagreementBiasFunction`: continuity on `[-1, 1]`
  and membership in `disagreementRegion` (`expr.tex:20-24`).
* `Papers.«arxiv-2409.10809».InfluenceGraph.disagreementBiasCoord`,
  `Papers.«arxiv-2409.10809».InfluenceGraph.disagreementBiasUpdate`,
  `Papers.«arxiv-2409.10809».OpinionModel.IsDisagreementBiasModel`,
  `Papers.«arxiv-2409.10809».OpinionModel.IsContinuousRegionDisagreementBiasModel`: general
  disagreement-bias dynamics (`expr.tex:7-18`) and its continuous `disagreementRegion`-valued
  subclass (`expr.tex:20-24, 34-36, 51-52`).
* `Papers.«arxiv-2409.10809».disagreementBias_consensus`: consensus convergence for continuous
  `disagreementRegion`-valued disagreement-bias models on strongly connected influence graphs
  (`thm.expr.forte`).
* `Papers.«arxiv-2409.10809».expressiveness_inclusion_of_continuousQuotient`: realization of
  disagreement-bias updates with continuous difference quotients as generalized-bias updates
  (`thm.expr.strictincl` Part (1)).
* `Papers.«arxiv-2409.10809».expressiveness_strict_separation`: explicit 2-agent generalized-bias
  update not realizable by any disagreement-bias model (`thm.expr.strictincl` Part (2)).
-/

public section

namespace Papers.arxiv_2409_10809

open Filter Finset Set
open scoped Matrix Topology

/-! ### Disagreement-bias region and update dynamics -/

/-- The disagreement-bias region `R = {(x, y) ∈ [-1, 1]² : x y > 0 ∧ |y| < |x|} ∪ {(0, 0)}`
from `expr.tex:22-24`. -/
@[expose] def disagreementRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < p.1 * p.2 ∧ |p.2| < |p.1|} ∪
    {(0, 0)}

/-- Characterization of membership in `disagreementRegion`. -/
@[simp]
lemma mem_disagreementRegion_iff (p : ℝ × ℝ) :
    p ∈ disagreementRegion ↔
      (p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < p.1 * p.2 ∧ |p.2| < |p.1|) ∨
        p = (0, 0) :=
  Iff.rfl

private lemma eq_zero_of_zero_mem_disagreementRegion {y : ℝ}
    (hy : (0, y) ∈ disagreementRegion) : y = 0 := by
  rcases hy with ⟨_, _, hpos, _⟩ | h0
  · simp at hpos
  · exact (Prod.mk.inj h0).2

private lemma div_pos_and_lt_one_of_mem_disagreementRegion {d y : ℝ}
    (hmem : (d, y) ∈ disagreementRegion) (hd : d ≠ 0) :
    0 < y / d ∧ y / d < 1 := by
  rcases hmem with ⟨_, _, hmul, habs⟩ | h0
  · have hpos : 0 < y / d := by
      rw [div_pos_iff]
      rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
      · right
        exact ⟨by nlinarith, hd_neg⟩
      · left
        exact ⟨by nlinarith, hd_pos⟩
    have hlt : y / d < 1 := by
      have habs_div : |y / d| < 1 := by
        rw [abs_div, div_lt_one (abs_pos.mpr hd)]
        exact habs
      rwa [abs_of_pos hpos] at habs_div
    exact ⟨hpos, hlt⟩
  · exact False.elim (hd (Prod.mk.inj h0).1)

private lemma diff_mem_Icc_neg_one_one {V : Type*} (x : OpinionState V) (i j : V) :
    (x j : ℝ) - (x i : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hi0 := (x i).2.1
  have hi1 := (x i).2.2
  have hj0 := (x j).2.1
  have hj1 := (x j).2.2
  exact ⟨by linarith, by linarith⟩

namespace InfluenceGraph

/-- Conditions defining a family of disagreement-bias functions `β_{i,j} : [-1, 1] → [-1, 1]`
that are continuous on `[-1, 1]` and take graph values in `disagreementRegion`
(`expr.tex:20-24, 34-36, 51-52`). -/
structure IsDisagreementBiasFunction {V : Type*} [Fintype V] [DecidableEq V]
    (_G : InfluenceGraph V) (β : V → V → ℝ → ℝ) : Prop where
  /-- Each disagreement-bias function `β_{i,j}` is continuous on `[-1, 1]`. -/
  continuous : ∀ i j, ContinuousOn (β i j) (Set.Icc (-1 : ℝ) 1)
  /-- Each graph point `(d, β_{i,j}(d))` for `d ∈ [-1, 1]` belongs to `disagreementRegion`. -/
  in_region : ∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → (d, β i j d) ∈ disagreementRegion

lemma IsDisagreementBiasFunction.mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    {G : InfluenceGraph V} {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {i j : V} {d : ℝ} (hd : d ∈ Set.Icc (-1 : ℝ) 1) :
    β i j d ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hβ.in_region i j d hd with ⟨_, hmem, _, _⟩ | h0
  · exact hmem
  · rw [(Prod.mk.inj h0).2]
    exact ⟨by norm_num, by norm_num⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : InfluenceGraph V)

private noncomputable def effectiveQuot (β : V → V → ℝ → ℝ) (i j : V) (x : OpinionState V) : ℝ :=
  let d := (x j : ℝ) - (x i : ℝ)
  if d = 0 then 0 else β i j d / d

private lemma effectiveQuot_mul_diff {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (i j : V) (x : OpinionState V) :
    effectiveQuot β i j x * ((x j : ℝ) - (x i : ℝ)) = β i j ((x j : ℝ) - (x i : ℝ)) := by
  dsimp only [effectiveQuot]
  split_ifs with hd
  · have hmem := hβ.in_region i j ((x j : ℝ) - (x i : ℝ)) (diff_mem_Icc_neg_one_one x i j)
    rw [hd] at hmem ⊢
    simp [eq_zero_of_zero_mem_disagreementRegion hmem]
  · exact div_mul_cancel₀ _ hd

private lemma effectiveQuot_mem_Icc {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (i j : V) (x : OpinionState V) :
    effectiveQuot β i j x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [effectiveQuot]
  split_ifs with hd
  · exact ⟨le_rfl, zero_le_one⟩
  · have h := div_pos_and_lt_one_of_mem_disagreementRegion
      (hβ.in_region i j _ (diff_mem_Icc_neg_one_one x i j)) hd
    exact ⟨h.1.le, h.2.le⟩

private lemma effectiveQuot_lt_one {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (i j : V) (x : OpinionState V) :
    effectiveQuot β i j x < 1 := by
  dsimp only [effectiveQuot]
  split_ifs with hd
  · exact zero_lt_one
  · exact (div_pos_and_lt_one_of_mem_disagreementRegion
      (hβ.in_region i j _ (diff_mem_Icc_neg_one_one x i j)) hd).2

private lemma effectiveQuot_pos_of_ne {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (i j : V) (x : OpinionState V) (hne : (x i : ℝ) ≠ (x j : ℝ)) :
    0 < effectiveQuot β i j x := by
  have hd : (x j : ℝ) - (x i : ℝ) ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [effectiveQuot]
  split_ifs with h0
  · exact False.elim (hd h0)
  · exact (div_pos_and_lt_one_of_mem_disagreementRegion
      (hβ.in_region i j _ (diff_mem_Icc_neg_one_one x i j)) hd).1

/-- Real-valued coordinate formula for the disagreement-bias update (`expr.tex:12`). -/
@[expose] noncomputable def disagreementBiasCoord (β : V → V → ℝ → ℝ) (x : OpinionState V) (i : V) :
    ℝ :=
  (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * β i j ((x j : ℝ) - (x i : ℝ))

private lemma disagreementBiasCoord_eq_generalizedBiasCoord {β : V → V → ℝ → ℝ}
    (hβ : G.IsDisagreementBiasFunction β) (x : OpinionState V) (i : V) :
    G.disagreementBiasCoord β x i = G.generalizedBiasCoord (effectiveQuot β) x i := by
  change G.disagreementBiasCoord β x i =
    (G.generalizedBiasUpdate (effectiveQuot β) (effectiveQuot_mem_Icc G hβ) x i : ℝ)
  rw [generalizedBiasUpdate_apply]
  simp only [disagreementBiasCoord]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← effectiveQuot_mul_diff G hβ i j x]
  ring

/-- The disagreement-bias coordinate update stays in `[0, 1]` when `β` takes values in
`disagreementRegion`. -/
lemma disagreementBiasCoord_mem_Icc {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (x : OpinionState V) (i : V) :
    G.disagreementBiasCoord β x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [disagreementBiasCoord_eq_generalizedBiasCoord G hβ x i]
  exact G.generalizedBiasCoord_mem_Icc (effectiveQuot_mem_Icc G hβ) x i

/-- The disagreement-bias opinion update function `μ_G : [0, 1]^V → [0, 1]^V` (`expr.tex:12`)
for a family `β` satisfying `IsDisagreementBiasFunction`. -/
@[expose] noncomputable def disagreementBiasUpdate (β : V → V → ℝ → ℝ)
    (hβ : G.IsDisagreementBiasFunction β) (x : OpinionState V) : OpinionState V :=
  fun i ↦ ⟨G.disagreementBiasCoord β x i, G.disagreementBiasCoord_mem_Icc hβ x i⟩

/-- Coordinate evaluation of `disagreementBiasUpdate`. -/
@[simp]
lemma disagreementBiasUpdate_apply (β : V → V → ℝ → ℝ) (hβ : G.IsDisagreementBiasFunction β)
    (x : OpinionState V) (i : V) :
    (G.disagreementBiasUpdate β hβ x i : ℝ) =
      (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * β i j ((x j : ℝ) - (x i : ℝ)) :=
  rfl

end InfluenceGraph

/-- An opinion model `M = (G, x⁰, μ_G)` is a general disagreement-bias model if there exists a
family of disagreement-bias functions `β_{i,j} : [-1, 1] → [-1, 1]` such that
`μ_G(x)_i = x_i + ∑_{j ∈ A_i} \overline{I_{j,i}} β_{i,j}(x_j - x_i)` for all `x, i`
(`expr.tex:7-18`). -/
@[expose] def OpinionModel.IsDisagreementBiasModel {V : Type*} [Fintype V] [DecidableEq V]
    (M : OpinionModel V) : Prop :=
  ∃ β : V → V → ℝ → ℝ,
    (∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → β i j d ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∀ x i, (M.update x i : ℝ) = M.graph.disagreementBiasCoord β x i

/-- An opinion model `M = (G, x⁰, μ_G)` is a continuous, `disagreementRegion`-valued
disagreement-bias model if `μ_G` arises from a family `β` satisfying
`InfluenceGraph.IsDisagreementBiasFunction` (`expr.tex:20-24, 34-36, 51-52`). -/
@[expose] def OpinionModel.IsContinuousRegionDisagreementBiasModel {V : Type*} [Fintype V]
    [DecidableEq V] (M : OpinionModel V) : Prop :=
  ∃ (β : V → V → ℝ → ℝ) (hβ : M.graph.IsDisagreementBiasFunction β),
    M.update = M.graph.disagreementBiasUpdate β hβ

lemma OpinionModel.IsContinuousRegionDisagreementBiasModel.isDisagreementBiasModel
    {V : Type*} [Fintype V] [DecidableEq V] {M : OpinionModel V}
    (hM : M.IsContinuousRegionDisagreementBiasModel) :
    M.IsDisagreementBiasModel := by
  obtain ⟨β, hβ, hupd⟩ := hM
  refine ⟨β, fun i j d hd ↦ hβ.mem_Icc hd, fun x i ↦ ?_⟩
  rw [hupd, InfluenceGraph.disagreementBiasUpdate_apply]
  rfl

/-! ### Consensus for disagreement-bias models (`thm.expr.forte`) -/

section ConsensusProof

variable {V : Type*} [Fintype V]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous fun x ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_disagreementBiasUpdate [DecidableEq V] (G : InfluenceGraph V)
    {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β) :
    Continuous (G.disagreementBiasUpdate β hβ) := by
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  have hxi : Continuous fun x : OpinionState V ↦ (x i : ℝ) :=
    continuous_subtype_val.comp (continuous_apply i)
  refine hxi.add (continuous_sum_finset (G.inNeighbors i) _ fun j _ ↦ ?_)
  have hxj : Continuous fun x : OpinionState V ↦ (x j : ℝ) :=
    continuous_subtype_val.comp (continuous_apply j)
  have hdiff : Continuous fun x : OpinionState V ↦ (x j : ℝ) - (x i : ℝ) := hxj.sub hxi
  exact continuous_const.mul
    ((hβ.continuous i j).comp_continuous hdiff fun x ↦ diff_mem_Icc_neg_one_one x i j)

private def minOp [Nonempty V] (x : OpinionState V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ (x i : ℝ)

private def maxOp [Nonempty V] (x : OpinionState V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (x i : ℝ)

private lemma minOp_le [Nonempty V] (x : OpinionState V) (i : V) : minOp x ≤ (x i : ℝ) :=
  Finset.inf'_le (fun j ↦ (x j : ℝ)) (Finset.mem_univ i)

private lemma le_maxOp [Nonempty V] (x : OpinionState V) (i : V) : (x i : ℝ) ≤ maxOp x :=
  Finset.le_sup' (fun j ↦ (x j : ℝ)) (Finset.mem_univ i)

private lemma minOp_le_maxOp [Nonempty V] (x : OpinionState V) : minOp x ≤ maxOp x :=
  (minOp_le x (Classical.arbitrary V)).trans (le_maxOp x (Classical.arbitrary V))

private lemma zero_le_minOp [Nonempty V] (x : OpinionState V) : 0 ≤ minOp x :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (x i).2.1

private lemma maxOp_le_one [Nonempty V] (x : OpinionState V) : maxOp x ≤ 1 :=
  (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (x i).2.2

private lemma exists_eq_maxOp [Nonempty V] (x : OpinionState V) : ∃ i, (x i : ℝ) = maxOp x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : V ↦ (x i : ℝ))
  exact ⟨i, hi.symm⟩

private lemma exists_eq_minOp [Nonempty V] (x : OpinionState V) : ∃ i, (x i : ℝ) = minOp x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : V ↦ (x i : ℝ))
  exact ⟨i, hi.symm⟩

private lemma continuous_minOp [Nonempty V] : Continuous (minOp (V := V)) := by
  have h : ∀ (s : Finset V) (hs : s.Nonempty),
      Continuous fun x : OpinionState V ↦ s.inf' hs fun i ↦ (x i : ℝ) := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => intro hs; simp at hs
    | cons a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · have h_eq :
            (fun x : OpinionState V ↦ (Finset.cons a ∅ ha).inf' hs fun i ↦ (x i : ℝ)) =
              fun x ↦ (x a : ℝ) := by
          ext x
          simp
        rw [h_eq]
        exact continuous_subtype_val.comp (continuous_apply a)
      · have h_eq :
            (fun x : OpinionState V ↦ (Finset.cons a s ha).inf' hs fun i ↦ (x i : ℝ)) =
              fun x ↦ min (x a : ℝ) (s.inf' hs' fun i ↦ (x i : ℝ)) := by
          ext x
          exact Finset.inf'_cons hs' fun i ↦ (x i : ℝ)
        rw [h_eq]
        exact (continuous_subtype_val.comp (continuous_apply a)).min (ih hs')
  exact h Finset.univ Finset.univ_nonempty

private lemma continuous_maxOp [Nonempty V] : Continuous (maxOp (V := V)) := by
  have h : ∀ (s : Finset V) (hs : s.Nonempty),
      Continuous fun x : OpinionState V ↦ s.sup' hs fun i ↦ (x i : ℝ) := by
    intro s
    induction s using Finset.cons_induction_on with
    | empty => intro hs; simp at hs
    | cons a s ha ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · have h_eq :
            (fun x : OpinionState V ↦ (Finset.cons a ∅ ha).sup' hs fun i ↦ (x i : ℝ)) =
              fun x ↦ (x a : ℝ) := by
          ext x
          simp
        rw [h_eq]
        exact continuous_subtype_val.comp (continuous_apply a)
      · have h_eq :
            (fun x : OpinionState V ↦ (Finset.cons a s ha).sup' hs fun i ↦ (x i : ℝ)) =
              fun x ↦ max (x a : ℝ) (s.sup' hs' fun i ↦ (x i : ℝ)) := by
          ext x
          exact Finset.sup'_cons hs' fun i ↦ (x i : ℝ)
        rw [h_eq]
        exact (continuous_subtype_val.comp (continuous_apply a)).max (ih hs')
  exact h Finset.univ Finset.univ_nonempty

private lemma disagreementBiasUpdate_sub_eq [DecidableEq V] (G : InfluenceGraph V)
    {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β) (x : OpinionState V)
    (i : V) (c : ℝ) :
    (G.disagreementBiasUpdate β hβ x i : ℝ) - c =
      (1 - ∑ j ∈ G.inNeighbors i, G.normWeight j i * InfluenceGraph.effectiveQuot β i j x) *
          ((x i : ℝ) - c) +
        ∑ j ∈ G.inNeighbors i,
          (G.normWeight j i * InfluenceGraph.effectiveQuot β i j x) * ((x j : ℝ) - c) := by
  have hcoord :
      (G.disagreementBiasUpdate β hβ x i : ℝ) =
        (x i : ℝ) + ∑ j ∈ G.inNeighbors i,
          G.normWeight j i * InfluenceGraph.effectiveQuot β i j x * ((x j : ℝ) - (x i : ℝ)) := by
    change G.disagreementBiasCoord β x i = _
    rw [InfluenceGraph.disagreementBiasCoord_eq_generalizedBiasCoord G hβ x i]
    rfl
  rw [hcoord]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

private lemma selfWeight_pos [DecidableEq V] (G : InfluenceGraph V) (hG : G.IsStronglyConnected)
    {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β) (x : OpinionState V) (i : V) :
    0 < 1 - ∑ j ∈ G.inNeighbors i, G.normWeight j i * InfluenceGraph.effectiveQuot β i j x := by
  have hne := InfluenceGraph.IsStronglyConnected.inNeighbors_nonempty G hG i
  have hlt :
      ∑ j ∈ G.inNeighbors i, G.normWeight j i * InfluenceGraph.effectiveQuot β i j x <
        ∑ j ∈ G.inNeighbors i, G.normWeight j i := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    have hwpos : 0 < G.normWeight j i := (G.normWeight_pos_iff hne j).mpr hj
    exact mul_lt_of_lt_one_right hwpos (InfluenceGraph.effectiveQuot_lt_one G hβ i j x)
  rw [G.sum_normWeight_inNeighbors hne] at hlt
  linarith

private lemma minOp_le_update [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (x : OpinionState V) :
    minOp x ≤ minOp (G.disagreementBiasUpdate β hβ x) := by
  refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
  rw [← sub_nonneg, disagreementBiasUpdate_sub_eq G hβ x i (minOp x)]
  refine add_nonneg
    (mul_nonneg (selfWeight_pos G hG hβ x i).le (sub_nonneg.mpr (minOp_le x i))) ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (G.normWeight_nonneg j i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i j x).1)
    (sub_nonneg.mpr (minOp_le x j))

private lemma update_le_maxOp [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (x : OpinionState V) :
    maxOp (G.disagreementBiasUpdate β hβ x) ≤ maxOp x := by
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
  rw [← sub_nonpos, disagreementBiasUpdate_sub_eq G hβ x i (maxOp x)]
  refine add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (selfWeight_pos G hG hβ x i).le (sub_nonpos.mpr (le_maxOp x i)))
    ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (G.normWeight_nonneg j i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i j x).1)
    (sub_nonpos.mpr (le_maxOp x j))

private lemma gt_minOp_update_of_gt_minOp [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {c : ℝ} {x : OpinionState V} (hc : c ≤ minOp x) {i : V} (hi : c < (x i : ℝ)) :
    c < (G.disagreementBiasUpdate β hβ x i : ℝ) := by
  rw [← sub_pos, disagreementBiasUpdate_sub_eq G hβ x i c]
  refine add_pos_of_pos_of_nonneg
    (mul_pos (selfWeight_pos G hG hβ x i) (sub_pos.mpr hi)) ?_
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg
    (mul_nonneg (G.normWeight_nonneg j i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i j x).1)
    (sub_nonneg.mpr (hc.trans (minOp_le x j)))

private lemma gt_minOp_update_of_neighbor [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {c : ℝ} {x : OpinionState V} (hc : c ≤ minOp x) {i j : V} (hj_in : j ∈ G.inNeighbors i)
    (hj : c < (x j : ℝ)) :
    c < (G.disagreementBiasUpdate β hβ x i : ℝ) := by
  rcases lt_or_eq_of_le (hc.trans (minOp_le x i)) with hi_gt | hi_eq
  · exact gt_minOp_update_of_gt_minOp G hG hβ hc hi_gt
  · rw [← sub_pos, disagreementBiasUpdate_sub_eq G hβ x i c]
    have hself_nonneg :
        0 ≤ (1 - ∑ k ∈ G.inNeighbors i, G.normWeight k i * InfluenceGraph.effectiveQuot β i k x) *
          ((x i : ℝ) - c) :=
      mul_nonneg (selfWeight_pos G hG hβ x i).le (sub_nonneg.mpr (hc.trans (minOp_le x i)))
    have hsum_pos :
        0 < ∑ k ∈ G.inNeighbors i,
          (G.normWeight k i * InfluenceGraph.effectiveQuot β i k x) * ((x k : ℝ) - c) := by
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨j, hj_in, ?_⟩
      · exact mul_nonneg
          (mul_nonneg (G.normWeight_nonneg k i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i k x).1)
          (sub_nonneg.mpr (hc.trans (minOp_le x k)))
      · have hwpos : 0 < G.normWeight j i :=
          (G.normWeight_pos_iff
            (InfluenceGraph.IsStronglyConnected.inNeighbors_nonempty G hG i) j).mpr hj_in
        have hne : (x i : ℝ) ≠ (x j : ℝ) := by linarith
        have hqpos := InfluenceGraph.effectiveQuot_pos_of_ne G hβ i j x hne
        exact mul_pos (mul_pos hwpos hqpos) (sub_pos.mpr hj)
    linarith

private lemma lt_maxOp_update_of_lt_maxOp [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {c : ℝ} {x : OpinionState V} (hc : maxOp x ≤ c) {i : V} (hi : (x i : ℝ) < c) :
    (G.disagreementBiasUpdate β hβ x i : ℝ) < c := by
  rw [← sub_neg, disagreementBiasUpdate_sub_eq G hβ x i c]
  refine add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (selfWeight_pos G hG hβ x i) (sub_neg.mpr hi)) ?_
  refine Finset.sum_nonpos fun j _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (G.normWeight_nonneg j i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i j x).1)
    (sub_nonpos.mpr ((le_maxOp x j).trans hc))

private lemma lt_maxOp_update_of_neighbor [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {c : ℝ} {x : OpinionState V} (hc : maxOp x ≤ c) {i j : V} (hj_in : j ∈ G.inNeighbors i)
    (hj : (x j : ℝ) < c) :
    (G.disagreementBiasUpdate β hβ x i : ℝ) < c := by
  rcases lt_or_eq_of_le ((le_maxOp x i).trans hc) with hi_lt | hi_eq
  · exact lt_maxOp_update_of_lt_maxOp G hG hβ hc hi_lt
  · rw [← sub_neg, disagreementBiasUpdate_sub_eq G hβ x i c]
    have hself_nonpos :
        (1 - ∑ k ∈ G.inNeighbors i, G.normWeight k i * InfluenceGraph.effectiveQuot β i k x) *
          ((x i : ℝ) - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (selfWeight_pos G hG hβ x i).le
        (sub_nonpos.mpr ((le_maxOp x i).trans hc))
    have hsum_neg :
        ∑ k ∈ G.inNeighbors i,
          (G.normWeight k i * InfluenceGraph.effectiveQuot β i k x) * ((x k : ℝ) - c) < 0 := by
      refine Finset.sum_neg' (fun k _ ↦ ?_) ⟨j, hj_in, ?_⟩
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (G.normWeight_nonneg k i) (InfluenceGraph.effectiveQuot_mem_Icc G hβ i k x).1)
          (sub_nonpos.mpr ((le_maxOp x k).trans hc))
      · have hwpos : 0 < G.normWeight j i :=
          (G.normWeight_pos_iff
            (InfluenceGraph.IsStronglyConnected.inNeighbors_nonempty G hG i) j).mpr hj_in
        have hne : (x i : ℝ) ≠ (x j : ℝ) := by linarith
        have hqpos := InfluenceGraph.effectiveQuot_pos_of_ne G hβ i j x hne
        exact mul_neg_of_pos_of_neg (mul_pos hwpos hqpos) (sub_neg.mpr hj)
    linarith

private lemma exists_crossing_edge [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) (S : Finset V) (hS_ne : S.Nonempty)
    (hS_not_univ : S ≠ Finset.univ) :
    ∃ j ∈ S, ∃ i ∉ S, j ∈ G.inNeighbors i := by
  obtain ⟨j₀, hj₀⟩ := hS_ne
  have hcompl : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hS_not_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  obtain ⟨u, hu_diff⟩ := hcompl
  have hu : u ∉ S := (Finset.mem_sdiff.mp hu_diff).2
  let : Quiver V := G.toQuiver
  obtain ⟨p, _⟩ := hG j₀ u
  have hwalk : ∀ {a b : V}, Quiver.Path a b → a ∈ S → b ∉ S →
      ∃ j ∈ S, ∃ i ∉ S, j ∈ G.inNeighbors i := by
    intro a b q ha hb
    induction q with
    | nil => exact False.elim (hb ha)
    | @cons b' c _ e ih =>
      by_cases hb' : b' ∈ S
      · refine ⟨b', hb', c, hb, ?_⟩
        exact (G.mem_inNeighbors_iff c b').mpr ((G.mem_edges_iff_weight_pos b' c).mp e.down)
      · exact ih hb'
  exact hwalk p hj₀ hu

private lemma strict_minOp_iter_of_lt [Nonempty V] [DecidableEq V] (G : InfluenceGraph V)
    (hG : G.IsStronglyConnected) {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    {x : OpinionState V} (hlt : minOp x < maxOp x) :
    minOp x < minOp ((G.disagreementBiasUpdate β hβ)^[Fintype.card V - 1] x) := by
  let T := G.disagreementBiasUpdate β hβ
  let c := minOp x
  let S : ℕ → Finset V := fun k ↦ Finset.univ.filter fun i ↦ c < (T^[k] x i : ℝ)
  have hc_le : ∀ k, c ≤ minOp (T^[k] x) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (minOp_le_update G hG hβ _)
  have hS0 : (S 0).Nonempty := by
    obtain ⟨i_max, hi_max⟩ := exists_eq_maxOp x
    refine ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [c, hi_max] using hlt
  have hcard : ∀ k, S k = Finset.univ ∨ k + 1 ≤ (S k).card := by
    intro k
    induction k with
    | zero =>
      right
      exact Finset.one_le_card.mpr hS0
    | succ k ih =>
      rcases ih with huniv | hle
      · left
        ext i
        simp only [Finset.mem_univ, iff_true, S, Finset.mem_filter, true_and]
        rw [Function.iterate_succ_apply']
        have hi : c < (T^[k] x i : ℝ) := by
          have : i ∈ S k := by rw [huniv]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2
        exact gt_minOp_update_of_gt_minOp G hG hβ (hc_le k) hi
      · by_cases hSk_univ : S k = Finset.univ
        · left
          ext i
          simp only [Finset.mem_univ, iff_true, S, Finset.mem_filter, true_and]
          rw [Function.iterate_succ_apply']
          have hi : c < (T^[k] x i : ℝ) := by
            have : i ∈ S k := by rw [hSk_univ]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp this).2
          exact gt_minOp_update_of_gt_minOp G hG hβ (hc_le k) hi
        · right
          have hSk_ne : (S k).Nonempty := Finset.card_pos.mp (by omega)
          have hsub : S k ⊆ S (k + 1) := by
            intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [Function.iterate_succ_apply']
            exact gt_minOp_update_of_gt_minOp G hG hβ (hc_le k) hi
          obtain ⟨j, hjS, i, hi_not, hj_in⟩ := exists_crossing_edge G hG (S k) hSk_ne hSk_univ
          have hiS' : i ∈ S (k + 1) := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS ⊢
            rw [Function.iterate_succ_apply']
            exact gt_minOp_update_of_neighbor G hG hβ (hc_le k) hj_in hjS
          have hssub : S k ⊂ S (k + 1) := ⟨hsub, fun h ↦ hi_not (h hiS')⟩
          have hlt_card : (S k).card < (S (k + 1)).card := Finset.card_lt_card hssub
          omega
  have hfinal : S (Fintype.card V - 1) = Finset.univ := by
    rcases hcard (Fintype.card V - 1) with huniv | hle
    · exact huniv
    · have hle_univ := Finset.card_le_univ (S (Fintype.card V - 1))
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hcard_eq : (S (Fintype.card V - 1)).card = Fintype.card V := by omega
      exact Finset.eq_univ_of_card _ hcard_eq
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
  have hi : i ∈ S (Fintype.card V - 1) := by rw [hfinal]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end ConsensusProof

/-- Every continuous, `disagreementRegion`-valued disagreement-bias model on a strongly
connected influence graph converges to consensus (`expr.tex:32-38`, Theorem `thm.expr.forte`). -/
theorem disagreementBias_consensus {V : Type*} [Fintype V] [DecidableEq V]
    (M : OpinionModel V) (hG : M.graph.IsStronglyConnected)
    (hM : M.IsContinuousRegionDisagreementBiasModel) :
    M.ConvergesToConsensus Set.univ := by
  obtain ⟨β, hβ, hupd⟩ := hM
  let G := M.graph
  let T := G.disagreementBiasUpdate β hβ
  have hstate : ∀ t, M.state t = T^[t] M.init := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [OpinionModel.state_succ, ih, hupd, Function.iterate_succ_apply']
  rcases isEmpty_or_nonempty V with hemp | hne
  · exact ⟨0, fun i _ ↦ isEmptyElim i⟩
  · rcases subsingleton_or_nontrivial V with hsub | hnt
    · let i₀ := Classical.arbitrary V
      have hfix : ∀ t, T^[t] M.init i₀ = M.init i₀ := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          apply Subtype.ext
          rw [InfluenceGraph.disagreementBiasUpdate_apply]
          have hsum0 :
              ∑ j ∈ G.inNeighbors i₀,
                G.normWeight j i₀ * β i₀ j ((T^[t] M.init j : ℝ) - (T^[t] M.init i₀ : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj : j = i₀ := Subsingleton.elim j i₀
            subst hj
            have h0 := eq_zero_of_zero_mem_disagreementRegion
              (hβ.in_region i₀ i₀ 0 ⟨by norm_num, by norm_num⟩)
            simp [h0]
          rw [hsum0, add_zero, ih]
      refine ⟨(M.init i₀ : ℝ), fun i _ ↦ ?_⟩
      have hi : i = i₀ := Subsingleton.elim i i₀
      subst hi
      have hev : (fun t ↦ (M.state t i₀ : ℝ)) = fun _ ↦ (M.init i₀ : ℝ) := by
        ext t
        rw [hstate, hfix]
      rw [hev]
      exact tendsto_const_nhds
    · let N := Fintype.card V - 1
      have hN_pos : 0 < N := by
        have h2 : 1 < Fintype.card V := Fintype.one_lt_card
        omega
      have hmin_mono : Monotone fun t ↦ minOp (T^[t] M.init) := by
        refine monotone_nat_of_le_succ fun t ↦ ?_
        rw [Function.iterate_succ_apply']
        exact minOp_le_update G hG hβ _
      have hmax_anti : Antitone fun t ↦ maxOp (T^[t] M.init) := by
        refine antitone_nat_of_succ_le fun t ↦ ?_
        rw [Function.iterate_succ_apply']
        exact update_le_maxOp G hG hβ _
      let mSeq : ℕ → ℝ := fun k ↦ minOp (T^[k * N] M.init)
      let MSeq : ℕ → ℝ := fun k ↦ maxOp (T^[k * N] M.init)
      have hm_mono : Monotone mSeq := fun a b hab ↦ hmin_mono (Nat.mul_le_mul_right N hab)
      have hM_anti : Antitone MSeq := fun a b hab ↦ hmax_anti (Nat.mul_le_mul_right N hab)
      have hm_bdd : BddAbove (Set.range mSeq) :=
        ⟨1, by rintro _ ⟨k, rfl⟩; exact (minOp_le_maxOp _).trans (maxOp_le_one _)⟩
      have hM_bdd : BddBelow (Set.range MSeq) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact (zero_le_minOp _).trans (minOp_le_maxOp _)⟩
      let Lmin := ⨆ k, mSeq k
      let Lmax := ⨅ k, MSeq k
      have hLmin : Tendsto mSeq atTop (𝓝 Lmin) := tendsto_atTop_ciSup hm_mono hm_bdd
      have hLmax : Tendsto MSeq atTop (𝓝 Lmax) := tendsto_atTop_ciInf hM_anti hM_bdd
      obtain ⟨y, _, φ, hφ_mono, hφ_tendsto⟩ :=
        isCompact_univ.tendsto_subseq (x := fun k ↦ T^[k * N] M.init) fun k ↦ Set.mem_univ _
      have hy_min : minOp y = Lmin :=
        tendsto_nhds_unique (continuous_minOp.continuousAt.tendsto.comp hφ_tendsto)
          (hLmin.comp hφ_mono.tendsto_atTop)
      have hy_max : maxOp y = Lmax :=
        tendsto_nhds_unique (continuous_maxOp.continuousAt.tendsto.comp hφ_tendsto)
          (hLmax.comp hφ_mono.tendsto_atTop)
      have hTN_cont : Continuous (T^[N]) := (continuous_disagreementBiasUpdate G hβ).iterate N
      have hstep_tendsto :
          Tendsto (fun r ↦ minOp (T^[N] (T^[φ r * N] M.init))) atTop (𝓝 (minOp (T^[N] y))) :=
        (continuous_minOp.comp hTN_cont).continuousAt.tendsto.comp hφ_tendsto
      have hstep_eq :
          (fun r ↦ minOp (T^[N] (T^[φ r * N] M.init))) = fun r ↦ mSeq (φ r + 1) := by
        ext r
        dsimp only [mSeq]
        rw [← Function.iterate_add_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hstep_eq] at hstep_tendsto
      have hy_step_min : minOp (T^[N] y) = Lmin :=
        tendsto_nhds_unique hstep_tendsto
          (hLmin.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
      have hL_eq : Lmin = Lmax := by
        by_contra hne_L
        have hlt_L : Lmin < Lmax :=
          lt_of_le_of_ne (hy_min ▸ hy_max ▸ minOp_le_maxOp y) hne_L
        have hlt_y : minOp y < maxOp y := by rwa [hy_min, hy_max]
        have hstrict := strict_minOp_iter_of_lt G hG hβ hlt_y
        linarith
      refine ⟨Lmin, fun i _ ↦ ?_⟩
      have hdiv_tendsto : Tendsto (fun t : ℕ ↦ t / N) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b * N, fun t ht ↦ (Nat.le_div_iff_mul_le hN_pos).mpr ht⟩
      have h_low : Tendsto (fun t ↦ mSeq (t / N)) atTop (𝓝 Lmin) :=
        hLmin.comp hdiv_tendsto
      have h_high : Tendsto (fun t ↦ MSeq (t / N)) atTop (𝓝 Lmin) := by
        rw [hL_eq]
        exact hLmax.comp hdiv_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
      · refine Eventually.of_forall fun t ↦ ?_
        rw [hstate]
        exact (hmin_mono (Nat.div_mul_le_self t N)).trans (minOp_le _ i)
      · refine Eventually.of_forall fun t ↦ ?_
        rw [hstate]
        exact (le_maxOp _ i).trans (hmax_anti (Nat.div_mul_le_self t N))

/-! ### Expressiveness inclusion (`thm.expr.strictincl` Part (1)) -/

/-- Every disagreement-bias update whose difference quotients `d ↦ β_{i,j}(d) / d` extend
continuously to `[-1, 1]` with `q_{i,j}(0) < 1` on nonempty neighbor sets is realized as a
generalized-bias update (`expr.tex:51-54, 59-77`, Theorem `thm.expr.strictincl` Part (1)). -/
theorem expressiveness_inclusion_of_continuousQuotient {V : Type*} [Fintype V] [DecidableEq V]
    (G : InfluenceGraph V) (hIn : ∀ i, (G.inNeighbors i).Nonempty)
    {β : V → V → ℝ → ℝ} (hβ : G.IsDisagreementBiasFunction β)
    (q : V → V → ℝ → ℝ)
    (hq_cont : ∀ i j, ContinuousOn (q i j) (Set.Icc (-1 : ℝ) 1))
    (hq_eq : ∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → d ≠ 0 → q i j d = β i j d / d)
    (hq_mem : ∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → q i j d ∈ Set.Icc (0 : ℝ) 1)
    (hq_zero : ∀ i, (G.inNeighbors i).Nonempty → ∀ j ∈ G.inNeighbors i, q i j 0 < 1) :
    ∃ (α : V → V → OpinionState V → ℝ) (hα : G.IsGeneralizedBiasFactor α),
      (∀ i j x, α i j x = q i j ((x j : ℝ) - (x i : ℝ))) ∧
      G.generalizedBiasUpdate α hα.mem_Icc = G.disagreementBiasUpdate β hβ := by
  let α : V → V → OpinionState V → ℝ := fun i j x ↦ q i j ((x j : ℝ) - (x i : ℝ))
  have hα : G.IsGeneralizedBiasFactor α :=
    { continuous := fun i j ↦ by
        have hxi : Continuous fun x : OpinionState V ↦ (x i : ℝ) :=
          continuous_subtype_val.comp (continuous_apply i)
        have hxj : Continuous fun x : OpinionState V ↦ (x j : ℝ) :=
          continuous_subtype_val.comp (continuous_apply j)
        exact (hq_cont i j).comp_continuous (hxj.sub hxi) fun x ↦ diff_mem_Icc_neg_one_one x i j
      mem_Icc := fun i j x ↦ hq_mem i j _ (diff_mem_Icc_neg_one_one x i j)
      pos_of_ne := fun i j x hne ↦ by
        have hd : (x j : ℝ) - (x i : ℝ) ≠ 0 := sub_ne_zero.mpr hne.symm
        dsimp only [α]
        rw [hq_eq i j _ (diff_mem_Icc_neg_one_one x i j) hd]
        exact (div_pos_and_lt_one_of_mem_disagreementRegion
          (hβ.in_region i j _ (diff_mem_Icc_neg_one_one x i j)) hd).1
      exists_lt_one := fun i x ↦ by
        obtain ⟨j, hj⟩ := hIn i
        refine ⟨j, hj, ?_⟩
        by_cases hd : (x j : ℝ) - (x i : ℝ) = 0
        · dsimp only [α]
          rw [hd]
          exact hq_zero i (hIn i) j hj
        · dsimp only [α]
          rw [hq_eq i j _ (diff_mem_Icc_neg_one_one x i j) hd]
          exact (div_pos_and_lt_one_of_mem_disagreementRegion
            (hβ.in_region i j _ (diff_mem_Icc_neg_one_one x i j)) hd).2 }
  refine ⟨α, hα, fun _ _ _ ↦ rfl, ?_⟩
  ext x i
  simp only [InfluenceGraph.generalizedBiasUpdate_apply,
    InfluenceGraph.disagreementBiasUpdate_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd : (x j : ℝ) - (x i : ℝ) = 0
  · have hmem := hβ.in_region i j ((x j : ℝ) - (x i : ℝ)) (diff_mem_Icc_neg_one_one x i j)
    rw [hd] at hmem ⊢
    simp [eq_zero_of_zero_mem_disagreementRegion hmem]
  · dsimp only [α]
    rw [hq_eq i j _ (diff_mem_Icc_neg_one_one x i j) hd, mul_assoc, div_mul_cancel₀ _ hd]

/-- Model-level corollary of `expressiveness_inclusion_of_continuousQuotient`
(`expr.tex:51-54`, Theorem `thm.expr.strictincl` Part (1)). -/
theorem expressiveness_inclusion_model {V : Type*} [Fintype V] [DecidableEq V]
    (M : OpinionModel V) (hIn : ∀ i, (M.graph.inNeighbors i).Nonempty)
    {β : V → V → ℝ → ℝ} (hβ : M.graph.IsDisagreementBiasFunction β)
    (hupd : M.update = M.graph.disagreementBiasUpdate β hβ)
    (q : V → V → ℝ → ℝ)
    (hq_cont : ∀ i j, ContinuousOn (q i j) (Set.Icc (-1 : ℝ) 1))
    (hq_eq : ∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → d ≠ 0 → q i j d = β i j d / d)
    (hq_mem : ∀ i j d, d ∈ Set.Icc (-1 : ℝ) 1 → q i j d ∈ Set.Icc (0 : ℝ) 1)
    (hq_zero : ∀ i, (M.graph.inNeighbors i).Nonempty → ∀ j ∈ M.graph.inNeighbors i, q i j 0 < 1) :
    M.IsGeneralizedBiasModel := by
  obtain ⟨α, hα, _, heq⟩ := expressiveness_inclusion_of_continuousQuotient M.graph hIn hβ q
    hq_cont hq_eq hq_mem hq_zero
  exact ⟨α, hα, hupd.trans heq.symm⟩

/-! ### Strict separation (`thm.expr.strictincl` Part (2)) -/

/-- Explicit 2-agent symmetric influence graph on `Fin 2` with edges `(0, 1)` and `(1, 0)` of
weight `1` (`expr.tex:80-82`). -/
@[expose] def twoAgentGraph : InfluenceGraph (Fin 2) where
  edges := {(0, 1), (1, 0)}
  weight i j := if i ≠ j then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_le_one i j := by split_ifs <;> norm_num
  weight_eq_zero_iff i j := by fin_cases i <;> fin_cases j <;> simp

private lemma twoAgentGraph_inNeighbors_zero : twoAgentGraph.inNeighbors 0 = {1} := by
  ext j
  rw [twoAgentGraph.mem_inNeighbors_iff]
  fin_cases j <;> simp [twoAgentGraph]

private lemma twoAgentGraph_inNeighbors_one : twoAgentGraph.inNeighbors 1 = {0} := by
  ext j
  rw [twoAgentGraph.mem_inNeighbors_iff]
  fin_cases j <;> simp [twoAgentGraph]

private lemma twoAgentGraph_normWeight_one_zero : twoAgentGraph.normWeight 1 0 = 1 := by
  have hsum := twoAgentGraph.sum_normWeight_inNeighbors (i := 0)
    ⟨1, by simp [twoAgentGraph_inNeighbors_zero]⟩
  simpa [twoAgentGraph_inNeighbors_zero] using hsum

private lemma twoAgentGraph_normWeight_zero_one : twoAgentGraph.normWeight 0 1 = 1 := by
  have hsum := twoAgentGraph.sum_normWeight_inNeighbors (i := 1)
    ⟨0, by simp [twoAgentGraph_inNeighbors_one]⟩
  simpa [twoAgentGraph_inNeighbors_one] using hsum

/-- Bias factor `α_{i,j}(x) = 1.8 (x_0 - x_0^2 + 0.25) (1 - 0.9 |x_0 - x_1|)` on `Fin 2`, taking
values in `[0.045, 0.9] ⊂ (0, 1)` everywhere (`expr.tex:89-98`). -/
@[expose] noncomputable def twoAgentAlpha (_ _ : Fin 2) (x : OpinionState (Fin 2)) : ℝ :=
  (9 / 5 : ℝ) * ((x 0 : ℝ) - (x 0 : ℝ) ^ 2 + (1 / 4 : ℝ)) *
    (1 - (9 / 10 : ℝ) * |(x 0 : ℝ) - (x 1 : ℝ)|)

private lemma twoAgentAlpha_mem_Icc_sub (i j : Fin 2) (x : OpinionState (Fin 2)) :
    twoAgentAlpha i j x ∈ Set.Icc (9 / 200 : ℝ) (9 / 10) := by
  have hx0_0 : 0 ≤ (x 0 : ℝ) := (x 0).2.1
  have hx0_1 : (x 0 : ℝ) ≤ 1 := (x 0).2.2
  have hx1_0 : 0 ≤ (x 1 : ℝ) := (x 1).2.1
  have hx1_1 : (x 1 : ℝ) ≤ 1 := (x 1).2.2
  have hf_low : (1 / 4 : ℝ) ≤ (x 0 : ℝ) - (x 0 : ℝ) ^ 2 + (1 / 4 : ℝ) := by nlinarith
  have hsq : 0 ≤ ((x 0 : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
  have hf_high : (x 0 : ℝ) - (x 0 : ℝ) ^ 2 + (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) := by linarith
  have habs_le : |(x 0 : ℝ) - (x 1 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_nonneg : 0 ≤ |(x 0 : ℝ) - (x 1 : ℝ)| := abs_nonneg _
  have hg_low : (1 / 10 : ℝ) ≤ 1 - (9 / 10 : ℝ) * |(x 0 : ℝ) - (x 1 : ℝ)| := by linarith
  have hg_high : 1 - (9 / 10 : ℝ) * |(x 0 : ℝ) - (x 1 : ℝ)| ≤ 1 := by linarith
  dsimp only [twoAgentAlpha]
  constructor <;> nlinarith

/-- `twoAgentAlpha` is a valid family of generalized-bias factors for `twoAgentGraph`. -/
lemma twoAgentGraph_isGeneralizedBiasFactor :
    twoAgentGraph.IsGeneralizedBiasFactor twoAgentAlpha where
  continuous _ _ := by
    have hx0 : Continuous fun x : OpinionState (Fin 2) ↦ (x 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have hx1 : Continuous fun x : OpinionState (Fin 2) ↦ (x 1 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 1)
    exact (continuous_const.mul ((hx0.sub (hx0.pow 2)).add continuous_const)).mul
      (continuous_const.sub (continuous_const.mul (hx0.sub hx1).abs))
  mem_Icc i j x := by
    have h := twoAgentAlpha_mem_Icc_sub i j x
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  pos_of_ne i j x _ := by
    have h := twoAgentAlpha_mem_Icc_sub i j x
    linarith [h.1]
  exists_lt_one i x := by
    fin_cases i
    · refine ⟨1, by simp [twoAgentGraph_inNeighbors_zero], ?_⟩
      dsimp
      linarith [(twoAgentAlpha_mem_Icc_sub 0 1 x).2]
    · refine ⟨0, by simp [twoAgentGraph_inNeighbors_one], ?_⟩
      dsimp
      linarith [(twoAgentAlpha_mem_Icc_sub 1 0 x).2]

/-- The generalized-bias update on `twoAgentGraph` induced by `twoAgentAlpha` cannot be
realized by any disagreement-bias update (`expr.tex:54-57, 79-118`, Theorem `thm.expr.strictincl`
Part (2)), for arbitrary `β : Fin 2 → Fin 2 → ℝ → ℝ` (without continuity or `disagreementRegion`
assumptions). -/
theorem expressiveness_strict_separation :
    let hα := twoAgentGraph_isGeneralizedBiasFactor
    ∀ (ν : OpinionState (Fin 2) → OpinionState (Fin 2)) (β : Fin 2 → Fin 2 → ℝ → ℝ),
      (∀ x i, (ν x i : ℝ) = twoAgentGraph.disagreementBiasCoord β x i) →
      twoAgentGraph.generalizedBiasUpdate twoAgentAlpha hα.mem_Icc ≠ ν := by
  intro hα ν β hν heq
  let y : OpinionState (Fin 2) := ![⟨0, by norm_num⟩, ⟨1 / 5, by norm_num⟩]
  let z : OpinionState (Fin 2) := ![⟨1 / 2, by norm_num⟩, ⟨7 / 10, by norm_num⟩]
  have hy0 : (y 0 : ℝ) = 0 := rfl
  have hy1 : (y 1 : ℝ) = 1 / 5 := rfl
  have hz0 : (z 0 : ℝ) = 1 / 2 := rfl
  have hz1 : (z 1 : ℝ) = 7 / 10 := rfl
  have hαy : twoAgentAlpha 0 1 y = 369 / 1000 := by
    dsimp only [twoAgentAlpha]
    rw [hy0, hy1]
    have habs : |(0 : ℝ) - 1 / 5| = 1 / 5 := by norm_num
    rw [habs]
    norm_num
  have hαz : twoAgentAlpha 0 1 z = 369 / 500 := by
    dsimp only [twoAgentAlpha]
    rw [hz0, hz1]
    have habs : |(1 / 2 : ℝ) - 7 / 10| = 1 / 5 := by norm_num
    rw [habs]
    norm_num
  have hcoord_y := congr_arg (fun f : OpinionState (Fin 2) ↦ (f 0 : ℝ)) (congr_fun heq y)
  have hcoord_z := congr_arg (fun f : OpinionState (Fin 2) ↦ (f 0 : ℝ)) (congr_fun heq z)
  rw [hν y 0] at hcoord_y
  rw [hν z 0] at hcoord_z
  simp only [InfluenceGraph.generalizedBiasUpdate_apply,
    InfluenceGraph.disagreementBiasCoord, twoAgentGraph_inNeighbors_zero,
    Finset.sum_singleton, twoAgentGraph_normWeight_one_zero] at hcoord_y hcoord_z
  rw [hy0, hy1, hαy] at hcoord_y
  rw [hz0, hz1, hαz] at hcoord_z
  norm_num at hcoord_y hcoord_z
  linarith

/-- Model-level corollary of `expressiveness_strict_separation` (`expr.tex:54-57`,
Theorem `thm.expr.strictincl` Part (2)), quantifying over all general disagreement-bias models. -/
theorem expressiveness_strict_separation_model (x₀ : OpinionState (Fin 2)) :
    ∃ μ : OpinionState (Fin 2) → OpinionState (Fin 2),
      (⟨twoAgentGraph, x₀, μ⟩ : OpinionModel (Fin 2)).IsGeneralizedBiasModel ∧
      ∀ ν : OpinionState (Fin 2) → OpinionState (Fin 2),
        (⟨twoAgentGraph, x₀, ν⟩ : OpinionModel (Fin 2)).IsDisagreementBiasModel → μ ≠ ν := by
  let hα := twoAgentGraph_isGeneralizedBiasFactor
  refine ⟨twoAgentGraph.generalizedBiasUpdate twoAgentAlpha hα.mem_Icc,
    ⟨twoAgentAlpha, hα, rfl⟩, ?_⟩
  rintro ν ⟨β, _, hν⟩
  exact expressiveness_strict_separation ν β hν

example (x₀ : OpinionState (Fin 2)) :
    (⟨twoAgentGraph, x₀, twoAgentGraph.degrootUpdate⟩ :
      OpinionModel (Fin 2)).IsDisagreementBiasModel :=
  ⟨fun _ _ d ↦ d, fun _ _ _ hd ↦ hd, fun _ _ ↦ rfl⟩

end Papers.arxiv_2409_10809
