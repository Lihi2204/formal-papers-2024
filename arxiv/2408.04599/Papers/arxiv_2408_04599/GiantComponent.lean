module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.Defs

import PaperLib.Probability.Percolation.ThinningSprinkling
import Papers.arxiv_2408_04599.ComponentGap
import Papers.arxiv_2408_04599.FarFromCycles
import Papers.arxiv_2408_04599.Merge
import Papers.arxiv_2408_04599.TreeCoupling
import Papers.arxiv_2408_04599.Uniqueness

/-!
# Unique Giant Component and Logarithmic Second-Largest Component in Supercritical Percolation

This module formalizes Theorem `\label{th: main}` of Diskin and Krivelevich (`arXiv:2408.04599`):
for every fixed integer `d ≥ 3`, supercritical parameter `1 < λ < d - 1` with `p = λ / (d - 1)`,
and constants `b, α > 0`, there exist constants `c, C > 0` such that for any `d`-regular graph `G`
on `n` vertices satisfying global edge expansion `(P1)` with constant `b` and local edge sparsity
`(P2)` with constants `(c, C)`, with high probability as `n → ∞`, `G_p` contains a unique giant
component `L₁` satisfying `|1 - |L₁| / (y * n)| ≤ α` (where `y = treeSurvivalProb d p`), and every
other component of `G_p` has order at most `5 * λ * log n / (λ - 1)^2`.

## Main declarations

- `Papers.arxiv_2408_04599.exists_unique_giant_component_supercritical`: main theorem
  (`\label{th: main}` in `arXiv:2408.04599`).

## Source correspondence

- `main.tex`, Theorem `\label{th: main}` (lines 103–110) and its
  proof (lines 302–321): `exists_unique_giant_component_supercritical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04599

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### 1. Bounded-Differences Concentration for Cluster-Size Range Counts -/

section ClusterRangeConcentration

/-- Number of vertices whose open bond cluster has cardinality in `[lo, hi]`. -/
private noncomputable def clusterRangeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lo hi : ℕ) (ω : G.edgeSet → Bool) : ℝ := by
  classical
  exact ((Finset.univ.filter fun v : V ↦
    lo ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ hi).card : ℝ)

private lemma reach_of_avoid_edge {V : Type*} {G : SimpleGraph V} {x x' : G.edgeSet → Bool}
    {i : G.edgeSet} (hdiff : ∀ j, j ≠ i → x j = x' j) {u₀ v₀ : V} (hi_eq : i.1 = s(u₀, v₀))
    {w z : V} (hreach : (G.bondOpenGraph x').Reachable w z)
    (hnot_u : ¬ (G.bondOpenGraph x').Reachable w u₀) :
    (G.bondOpenGraph x).Reachable w z := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj q ih =>
    have hadj_raw : ∃ h : G.Adj a b, x' ⟨s(a, b), G.mem_edgeSet.mpr h⟩ = true :=
      (G.bondOpenGraph_adj x' a b).mp hadj
    have hadj_x : (G.bondOpenGraph x).Adj a b := by
      rw [G.bondOpenGraph_adj]
      refine ⟨hadj_raw.1, ?_⟩
      have hne_i : (⟨s(a, b), G.mem_edgeSet.mpr hadj_raw.1⟩ : G.edgeSet) ≠ i := by
        intro heq
        have hs : s(a, b) = s(u₀, v₀) := (congrArg Subtype.val heq).trans hi_eq
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_u (Reachable.refl _)
        · exact hnot_u hadj.reachable
      rw [hdiff _ hne_i]
      exact hadj_raw.2
    refine hadj_x.reachable.trans (ih ?_)
    intro hb_u
    exact hnot_u (hadj.reachable.trans hb_u)

private lemma reach_endpoints_of_walk_flip {V : Type*} {G : SimpleGraph V}
    {x x' : G.edgeSet → Bool} {i : G.edgeSet}
    (hdiff : ∀ j, j ≠ i → x j = x' j) {u₀ v₀ : V} (hi_eq : i.1 = s(u₀, v₀))
    {a w : V} (p : (G.bondOpenGraph x').Walk a w) :
    (G.bondOpenGraph x).Reachable a w ∨
      (G.bondOpenGraph x).Reachable u₀ w ∨ (G.bondOpenGraph x).Reachable v₀ w := by
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons a b c hadj q ih =>
    have hadj_raw : ∃ h : G.Adj a b, x' ⟨s(a, b), G.mem_edgeSet.mpr h⟩ = true :=
      (G.bondOpenGraph_adj x' a b).mp hadj
    by_cases hne_i : (⟨s(a, b), G.mem_edgeSet.mpr hadj_raw.1⟩ : G.edgeSet) = i
    · have hs : s(a, b) = s(u₀, v₀) := (congrArg Subtype.val hne_i).trans hi_eq
      rcases ih with hbw | huw | hvw
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr hbw)
        · exact Or.inr (Or.inl hbw)
      · exact Or.inr (Or.inl huw)
      · exact Or.inr (Or.inr hvw)
    · have hadj_x : (G.bondOpenGraph x).Adj a b := by
        rw [G.bondOpenGraph_adj]
        exact ⟨hadj_raw.1, by rw [hdiff _ hne_i]; exact hadj_raw.2⟩
      rcases ih with hbw | huw | hvw
      · exact Or.inl (hadj_x.reachable.trans hbw)
      · exact Or.inr (Or.inl huw)
      · exact Or.inr (Or.inr hvw)

private lemma cluster_flip_partition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {x x' : G.edgeSet → Bool} {i : G.edgeSet} (hxi : x i = false) (hx'i : x' i = true)
    (hdiff : ∀ j, j ≠ i → x j = x' j) {u₀ v₀ : V} (hi_eq : i.1 = s(u₀, v₀)) :
    (∀ w ∉ bondClusterFinset G x' u₀, bondClusterFinset G x' w = bondClusterFinset G x w) ∧
      bondClusterFinset G x' u₀ ⊆ bondClusterFinset G x u₀ ∪ bondClusterFinset G x v₀ := by
  have hle : x ≤ x' := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [hxi, hx'i]
    · simp [hdiff j hji]
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · ext z
    simp only [mem_bondClusterFinset]
    refine ⟨fun hr ↦ reach_of_avoid_edge hdiff hi_eq hr ?_,
      fun hr ↦ hr.mono (G.bondOpenGraph_mono hle)⟩
    intro hwu
    exact hw ((mem_bondClusterFinset G x' u₀ w).mpr hwu.symm)
  · rw [mem_bondClusterFinset] at hw
    obtain ⟨p⟩ := hw
    rcases reach_endpoints_of_walk_flip hdiff hi_eq p with huw | huw | hvw
    · exact Finset.mem_union_left _ ((mem_bondClusterFinset G x u₀ w).mpr huw)
    · exact Finset.mem_union_left _ ((mem_bondClusterFinset G x u₀ w).mpr huw)
    · exact Finset.mem_union_right _ ((mem_bondClusterFinset G x v₀ w).mpr hvw)

private lemma abs_clusterRangeCount_sub_le_of_false_true {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lo hi : ℕ) {x x' : G.edgeSet → Bool} {i : G.edgeSet}
    (hxi : x i = false) (hx'i : x' i = true) (hdiff : ∀ j, j ≠ i → x j = x' j) :
    |clusterRangeCount G lo hi x - clusterRangeCount G lo hi x'| ≤ 2 * (hi : ℝ) := by
  classical
  obtain ⟨u₀, v₀, hi_eq⟩ : ∃ u₀ v₀, i.1 = s(u₀, v₀) := by
    rcases Quot.exists_rep i.1 with ⟨⟨u₀, v₀⟩, heq⟩; exact ⟨u₀, v₀, heq.symm⟩
  obtain ⟨houtside, hinside⟩ := cluster_flip_partition G hxi hx'i hdiff hi_eq
  let S : Finset V := Finset.univ.filter fun v ↦
    lo ≤ bondClusterCard G x v ∧ bondClusterCard G x v ≤ hi
  let S' : Finset V := Finset.univ.filter fun v ↦
    lo ≤ bondClusterCard G x' v ∧ bondClusterCard G x' v ≤ hi
  let B : Finset V := bondClusterFinset G x' u₀
  have hS_sub : S ⊆ S' ∪ (S ∩ B) := by
    intro w hw
    by_cases hwB : w ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwB⟩)
    · refine Finset.mem_union_left _ ?_
      have hcard : bondClusterCard G x' w = bondClusterCard G x w := by
        simp only [bondClusterCard_def]; rw [houtside w hwB]
      have hw' := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw'.1, by rw [hcard]; exact hw'.2⟩
  have hS'_sub : S' ⊆ S ∪ (S' ∩ B) := by
    intro w hw
    by_cases hwB : w ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwB⟩)
    · refine Finset.mem_union_left _ ?_
      have hcard : bondClusterCard G x' w = bondClusterCard G x w := by
        simp only [bondClusterCard_def]; rw [houtside w hwB]
      have hw' := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw'.1, by rw [← hcard]; exact hw'.2⟩
  have hSB_le : (S ∩ B).card ≤ 2 * hi := by
    have hsub2 : S ∩ B ⊆ (S ∩ bondClusterFinset G x u₀) ∪ (S ∩ bondClusterFinset G x v₀) := by
      intro w hw
      obtain ⟨hwS, hwB⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_union.mp (hinside hwB) with hwu | hwv
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwS, hwu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwS, hwv⟩)
    have hterm : ∀ z : V, (S ∩ bondClusterFinset G x z).card ≤ hi := by
      intro z
      rcases (S ∩ bondClusterFinset G x z).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
      · simp [hemp]
      · obtain ⟨hwS, hwz⟩ := Finset.mem_inter.mp hw
        have hw_hi : bondClusterCard G x w ≤ hi := (Finset.mem_filter.mp hwS).2.2
        have hz_eq : bondClusterCard G x z = bondClusterCard G x w :=
          bondClusterCard_eq_of_reachable ((mem_bondClusterFinset G x z w).mp hwz).symm
        calc (S ∩ bondClusterFinset G x z).card
            ≤ (bondClusterFinset G x z).card := Finset.card_le_card Finset.inter_subset_right
          _ = bondClusterCard G x z := (bondClusterCard_def G x z).symm
          _ ≤ hi := hz_eq ▸ hw_hi
    calc (S ∩ B).card
        ≤ ((S ∩ bondClusterFinset G x u₀) ∪ (S ∩ bondClusterFinset G x v₀)).card :=
          Finset.card_le_card hsub2
      _ ≤ (S ∩ bondClusterFinset G x u₀).card + (S ∩ bondClusterFinset G x v₀).card :=
          Finset.card_union_le _ _
      _ ≤ hi + hi := Nat.add_le_add (hterm u₀) (hterm v₀)
      _ = 2 * hi := by omega
  have hS'B_le : (S' ∩ B).card ≤ 2 * hi := by
    rcases (S' ∩ B).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · simp [hemp]
    · obtain ⟨hwS', hwB⟩ := Finset.mem_inter.mp hw
      have hw_hi : bondClusterCard G x' w ≤ hi := (Finset.mem_filter.mp hwS').2.2
      have hu_eq : bondClusterCard G x' u₀ = bondClusterCard G x' w :=
        bondClusterCard_eq_of_reachable ((mem_bondClusterFinset G x' u₀ w).mp hwB).symm
      calc (S' ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
        _ = bondClusterCard G x' u₀ := (bondClusterCard_def G x' u₀).symm
        _ ≤ hi := hu_eq ▸ hw_hi
        _ ≤ 2 * hi := by omega
  have hc1 : S.card ≤ S'.card + 2 * hi :=
    (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hSB_le _))
  have hc2 : S'.card ≤ S.card + 2 * hi :=
    (Finset.card_le_card hS'_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hS'B_le _))
  have hc1R : (S.card : ℝ) ≤ (S'.card : ℝ) + 2 * (hi : ℝ) := by exact_mod_cast hc1
  have hc2R : (S'.card : ℝ) ≤ (S.card : ℝ) + 2 * (hi : ℝ) := by exact_mod_cast hc2
  have hdiff1 : clusterRangeCount G lo hi x - clusterRangeCount G lo hi x' ≤ 2 * (hi : ℝ) := by
    change (S.card : ℝ) - (S'.card : ℝ) ≤ 2 * (hi : ℝ); linarith
  have hdiff2 : -(2 * (hi : ℝ)) ≤ clusterRangeCount G lo hi x - clusterRangeCount G lo hi x' := by
    change -(2 * (hi : ℝ)) ≤ (S.card : ℝ) - (S'.card : ℝ); linarith
  exact abs_le.mpr ⟨hdiff2, hdiff1⟩

private lemma abs_clusterRangeCount_sub_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (lo hi : ℕ) (i : G.edgeSet) (x x' : G.edgeSet → Bool)
    (hdiff : ∀ j, j ≠ i → x j = x' j) :
    |clusterRangeCount G lo hi x - clusterRangeCount G lo hi x'| ≤ 2 * (hi : ℝ) := by
  cases hxi : x i <;> cases hx'i : x' i
  · have heq : x = x' := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hxi, hx'i]
      · exact hdiff j hji
    subst heq; simp
  · exact abs_clusterRangeCount_sub_le_of_false_true G lo hi hxi hx'i hdiff
  · rw [abs_sub_comm]
    exact abs_clusterRangeCount_sub_le_of_false_true G lo hi hx'i hxi
      fun j hj ↦ (hdiff j hj).symm
  · have heq : x = x' := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hxi, hx'i]
      · exact hdiff j hji
    subst heq; simp

private lemma integral_clusterRangeCount_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : unitInterval) (lo hi : ℕ) :
    ∫ ω, clusterRangeCount G lo hi ω ∂(G.bondMeasure p) =
      ∑ v : V, (G.bondMeasure p).real
        {ω | lo ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ hi} := by
  classical
  have hfun : clusterRangeCount G lo hi = fun ω ↦
      ∑ v : V, ({ω : G.edgeSet → Bool |
        lo ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ hi}).indicator
        (1 : (G.edgeSet → Bool) → ℝ) ω := by
    ext ω
    simp only [clusterRangeCount, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hfun, MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmeas : MeasurableSet
      {ω : G.edgeSet → Bool | lo ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ hi} := by
    rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
  exact integral_indicator_one hmeas

private lemma bondMeasure_clusterRangeCount_abs_sub_ge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hn : 0 < Fintype.card V) (p : unitInterval) (lo hi : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (G.bondMeasure p).real
        {ω | t ≤ |clusterRangeCount G lo hi ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | lo ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ hi}|} ≤
      2 * Real.exp (-(t ^ 2 / (4 * ((hi : ℝ) + 1) ^ 2 * ((d : ℝ) * (Fintype.card V : ℝ))))) := by
  classical
  rw [← integral_clusterRangeCount_eq]
  have hbd : ∀ (i : G.edgeSet) (x x' : G.edgeSet → Bool),
      (∀ j, j ≠ i → x j = x' j) →
      |clusterRangeCount G lo hi x - clusterRangeCount G lo hi x'| ≤ 2 * ((hi : ℝ) + 1) := by
    intro i x x' hdiff
    exact (abs_clusterRangeCount_sub_le G lo hi i x x' hdiff).trans (by linarith)
  refine (azuma_hoeffding_bondMeasure G p (clusterRangeCount G lo hi)
    (2 * ((hi : ℝ) + 1)) hbd ht).trans ?_
  have h2m_nat : 2 * Fintype.card G.edgeSet = d * Fintype.card V :=
    two_mul_card_edgeSet_eq_of_isRegularOfDegree hreg
  have hdn_pos : 0 < d * Fintype.card V := Nat.mul_pos (by omega) hn
  have hm_pos : 0 < Fintype.card G.edgeSet := by nlinarith
  have h2m : (2 : ℝ) * (Fintype.card G.edgeSet : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast h2m_nat
  have hden_eq :
      2 * (2 * ((hi : ℝ) + 1)) ^ 2 * (Fintype.card G.edgeSet : ℝ) =
        4 * ((hi : ℝ) + 1) ^ 2 * ((d : ℝ) * (Fintype.card V : ℝ)) := by
    calc 2 * (2 * ((hi : ℝ) + 1)) ^ 2 * (Fintype.card G.edgeSet : ℝ)
        = 4 * ((hi : ℝ) + 1) ^ 2 * ((2 : ℝ) * (Fintype.card G.edgeSet : ℝ)) := by ring
      _ = 4 * ((hi : ℝ) + 1) ^ 2 * ((d : ℝ) * (Fintype.card V : ℝ)) := by rw [h2m]
  rw [hden_eq]

private lemma clusterRangeCount_one_add_ge_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (K : ℕ) (hK : 1 ≤ K) (ω : G.edgeSet → Bool) :
    clusterRangeCount G 1 (K - 1) ω +
      ((Finset.univ.filter fun v : V ↦ K ≤ bondClusterCard G ω v).card : ℝ) =
        (Fintype.card V : ℝ) := by
  classical
  have hsum :
      (Finset.univ.filter fun v : V ↦
        1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K - 1).card +
      (Finset.univ.filter fun v : V ↦ K ≤ bondClusterCard G ω v).card =
        Fintype.card V := by
    rw [← Finset.card_univ]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v : V ↦ bondClusterCard G ω v ≤ K - 1)
    have heq1 : (Finset.univ.filter fun v : V ↦
        1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K - 1) =
        (Finset.univ.filter fun v : V ↦ bondClusterCard G ω v ≤ K - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro _
      exact bondClusterCard_pos G ω v
    have heq2 : (Finset.univ.filter fun v : V ↦ K ≤ bondClusterCard G ω v) =
        (Finset.univ.filter fun v : V ↦ ¬ bondClusterCard G ω v ≤ K - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      omega
    rw [heq1, heq2]
    exact hpart
  dsimp only [clusterRangeCount]
  exact_mod_cast hsum

private lemma bondMeasure_compl_clusterRange_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : unitInterval) (v : V) (K : ℕ) (hK : 1 ≤ K) :
    (G.bondMeasure p).real {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K - 1} +
      (G.bondMeasure p).real {ω | K ≤ bondClusterCard G ω v} = 1 := by
  let S_v : Set (G.edgeSet → Bool) :=
    {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K - 1}
  have hcomp : S_vᶜ = {ω | K ≤ bondClusterCard G ω v} := by
    ext ω
    simp only [S_v, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
    have hpos := bondClusterCard_pos G ω v
    omega
  have hm2 : MeasurableSet S_vᶜ := by
    rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
  rw [← hcomp]
  have h := measureReal_union_add_inter (μ := G.bondMeasure p) (s := S_v) (t := S_vᶜ) hm2
  rw [Set.union_compl_self, probReal_univ, Set.inter_compl_self, measureReal_empty, add_zero] at h
  exact h.symm

end ClusterRangeConcentration

/-! ### 2. High-Probability Giant and Second-Largest Component Bounds -/

section MainTheorem

private lemma tendsto_exp_neg_linear_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * Real.exp (-(a * (n : ℝ)))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ -(a * (n : ℝ))) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 : ℝ)
  simpa using h2

private lemma tendsto_exp_neg_div_log_rpow_atTop (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (2 : ℝ) * Real.exp (-(a * (n : ℝ) / ((Real.log (n : ℝ)) ^ C + 1) ^ 2)))
      Filter.atTop (nhds 0) := by
  have hlog_pos : ∀ᶠ x : ℝ in Filter.atTop, 0 < Real.log x :=
    Filter.tendsto_atTop.mp Real.tendsto_log_atTop 1 |>.mono fun _ hx ↦ by linarith
  have hratio_real :
      Filter.Tendsto (fun x : ℝ ↦ ((Real.log x) ^ C + 1) ^ 2 / x) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (2 * C) / x ^ (1 : ℝ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_rpow_atTop (2 * C) zero_lt_one).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (4 : ℝ) * ((Real.log x) ^ (2 * C) / x ^ (1 : ℝ)))
        Filter.atTop (nhds 0) := by simpa using h1.const_mul 4
    have h3 : Filter.Tendsto (fun x : ℝ ↦ (4 : ℝ) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum : Filter.Tendsto
        (fun x : ℝ ↦ (4 : ℝ) * ((Real.log x) ^ (2 * C) / x ^ (1 : ℝ)) + 4 / x)
        Filter.atTop (nhds 0) := by simpa using h2.add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hx_nn : 0 ≤ x := hx.le
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hlog_pos] with x hx1 hlogx
      have hrpow_nonneg : 0 ≤ (Real.log x) ^ C := Real.rpow_nonneg hlogx.le C
      have hsq1 : ((Real.log x) ^ C + 1) ^ 2 ≤ 2 * (((Real.log x) ^ C) ^ 2 + 1) := by
        nlinarith [sq_nonneg ((Real.log x) ^ C - 1)]
      have hsq2 : ((Real.log x) ^ C) ^ 2 = (Real.log x) ^ (2 * C) := by
        rw [← Real.rpow_natCast ((Real.log x) ^ C) 2, ← Real.rpow_mul hlogx.le]
        congr 1; ring
      have hx_pos : 0 < x := by linarith
      calc ((Real.log x) ^ C + 1) ^ 2 / x
          ≤ (2 * ((Real.log x) ^ (2 * C) + 1)) / x := by
            rw [hsq2] at hsq1; exact div_le_div_of_nonneg_right hsq1 hx_pos.le
        _ ≤ (4 * (Real.log x) ^ (2 * C) + 4) / x := by
            refine div_le_div_of_nonneg_right ?_ hx_pos.le
            linarith [Real.rpow_nonneg hlogx.le (2 * C)]
        _ = 4 * ((Real.log x) ^ (2 * C) / x ^ (1 : ℝ)) + 4 / x := by
            rw [Real.rpow_one]; ring
  have hratio_nat :
      Filter.Tendsto (fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ C + 1) ^ 2 / (n : ℝ))
        Filter.atTop (nhds 0) :=
    hratio_real.comp tendsto_natCast_atTop_atTop
  have hpos_nat : ∀ᶠ n : ℕ in Filter.atTop,
      0 < ((Real.log (n : ℝ)) ^ C + 1) ^ 2 / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hrpow_nn : 0 ≤ (Real.log (n : ℝ)) ^ C := Real.rpow_nonneg hlog_nn C
    positivity
  have hinv_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((Real.log (n : ℝ)) ^ C + 1) ^ 2)
        Filter.atTop Filter.atTop := by
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio_nat hpos_nat)
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 1] with n hn
    dsimp only [Pi.inv_apply]
    rw [inv_div]
  have hexp_bot :
      Filter.Tendsto
        (fun n : ℕ ↦ -(a * (n : ℝ) / ((Real.log (n : ℝ)) ^ C + 1) ^ 2))
        Filter.atTop Filter.atBot := by
    have hmul := hinv_atTop.const_mul_atTop ha
    have hneg := Filter.tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  simpa using (Real.tendsto_exp_atBot.comp hexp_bot).const_mul (2 : ℝ)

private lemma exists_small_sparsity_const {d : ℕ} (hd : 3 ≤ d) {lam lam₁ ε₁ : ℝ}
    (hlam_gt : 1 < lam) (hlam₁ : 1 < lam₁) (hε₁ : 0 < ε₁) :
    ∃ c : ℝ, 0 < c ∧ c ≤ min (1 / 16) ((lam₁ - 1) / 8) ∧
      1 / ((d : ℝ) - 1) ^ ⌊1 / (16 * c)⌋₊ ≤ ε₁ / 4 ∧
      Real.exp (-(((lam - 1) ^ 2 / (4 * lam)) * ((⌊1 / (16 * c)⌋₊ : ℝ) + 1))) /
        (1 - Real.exp (-((lam - 1) ^ 2 / (4 * lam)))) ≤ ε₁ / 4 := by
  let a : ℝ := (lam - 1) ^ 2 / (4 * lam)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd_sub : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_nonneg : 0 ≤ 1 / ((d : ℝ) - 1) := by positivity
  have hq_lt1 : 1 / ((d : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have htend1 : Filter.Tendsto (fun R : ℕ ↦ 1 / ((d : ℝ) - 1) ^ R) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
    refine h.congr fun R ↦ ?_
    rw [one_div, one_div, inv_pow]
  have hden_pos : 0 < 1 - Real.exp (-a) := by
    have hexp_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have htend2 : Filter.Tendsto
      (fun R : ℕ ↦ Real.exp (-(a * ((R : ℝ) + 1))) / (1 - Real.exp (-a)))
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun R : ℕ ↦ -(a * ((R : ℝ) + 1))) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun R : ℕ ↦ (R : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      exact Filter.tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop ha)
    have h := (Real.tendsto_exp_atBot.comp hlin).div_const (1 - Real.exp (-a))
    simpa using h
  have hev1 : ∀ᶠ R : ℕ in Filter.atTop, 1 / ((d : ℝ) - 1) ^ R ≤ ε₁ / 4 :=
    htend1.eventually (Iic_mem_nhds (by linarith))
  have hev2 : ∀ᶠ R : ℕ in Filter.atTop,
      Real.exp (-(a * ((R : ℝ) + 1))) / (1 - Real.exp (-a)) ≤ ε₁ / 4 :=
    htend2.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨R₁, hR₁_all⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and (hev1.and hev2))
  obtain ⟨hR₁_ge1, hR₁_b1, hR₁_b2⟩ := hR₁_all R₁ le_rfl
  let c : ℝ := min ((lam₁ - 1) / 8) (1 / (16 * (R₁ : ℝ) + 16))
  have hc0 : 0 < c := lt_min (by linarith) (by positivity)
  have hc_le16 : c ≤ 1 / 16 := by
    refine (min_le_right _ _).trans ?_
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (1 : ℝ) ≤ (R₁ : ℝ) by exact_mod_cast hR₁_ge1])
  have hc_le_lam : c ≤ (lam₁ - 1) / 8 := min_le_left _ _
  have hR₁_le_floor : R₁ ≤ ⌊1 / (16 * c)⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hc_bound : c ≤ 1 / (16 * (R₁ : ℝ) + 16) := min_le_right _ _
    have hmul : (R₁ : ℝ) * (16 * c) ≤ (R₁ : ℝ) * (16 * (1 / (16 * (R₁ : ℝ) + 16))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_bound (by norm_num))
        (Nat.cast_nonneg _)
    have hpos_den : (0 : ℝ) < 16 * (R₁ : ℝ) + 16 := by positivity
    have hfrac : (R₁ : ℝ) * (16 * (1 / (16 * (R₁ : ℝ) + 16))) ≤ 1 := by
      rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ hpos_den]
      linarith
    exact hmul.trans hfrac
  refine ⟨c, hc0, le_min hc_le16 hc_le_lam, ?_, ?_⟩
  · calc 1 / ((d : ℝ) - 1) ^ ⌊1 / (16 * c)⌋₊
        ≤ 1 / ((d : ℝ) - 1) ^ R₁ := by
          refine one_div_le_one_div_of_le (pow_pos (by linarith) _) ?_
          exact pow_le_pow_right₀ (by linarith) hR₁_le_floor
      _ ≤ ε₁ / 4 := hR₁_b1
  · have hR₁_cast : (R₁ : ℝ) ≤ (⌊1 / (16 * c)⌋₊ : ℝ) := by exact_mod_cast hR₁_le_floor
    have hexp_le :
        Real.exp (-(a * ((⌊1 / (16 * c)⌋₊ : ℝ) + 1))) ≤ Real.exp (-(a * ((R₁ : ℝ) + 1))) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    exact (div_le_div_of_nonneg_right hexp_le hden_pos.le).trans hR₁_b2

/-- **Main theorem of Diskin--Krivelevich (`\label{th: main}` in `arXiv:2408.04599`)**:
fix an integer `d ≥ 3`, `1 < λ < d - 1`, `p = λ / (d - 1)`, and constants `b, α > 0`. Then there
exist constants `c, C > 0` such that for any `ε > 0` and all sufficiently large `d`-regular graphs
`G` satisfying global edge expansion `(P1)` with constant `b` and local edge sparsity `(P2)` with
constants `(c, C)`, with `G.bondMeasure p`-probability at least `1 - ε`, `G_p` contains a unique
giant component `L₁` satisfying `|1 - |L₁| / (y * n)| ≤ α` (where `y = treeSurvivalProb d p`),
and every other component of `G_p` has order at most `5 * λ * log n / (λ - 1)^2`. -/
theorem exists_unique_giant_component_supercritical {d : ℕ} (hd : 3 ≤ d)
    {lam : ℝ} (hlam_gt : 1 < lam) (hlam_lt : lam < (d : ℝ) - 1)
    (p : unitInterval) (hp_eq : (p : ℝ) = lam / ((d : ℝ) - 1))
    {b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₀ ≤ Fintype.card V → G.IsRegularOfDegree d →
        HasGlobalEdgeExpansion G b → HasLocalEdgeSparsity G c C →
        1 - ε ≤ (G.bondMeasure p).real
          {ω | ∃ v₀ : V,
            5 * lam * Real.log (Fintype.card V) / (lam - 1) ^ 2 <
              (bondClusterCard G ω v₀ : ℝ) ∧
            |1 - (bondClusterCard G ω v₀ : ℝ) /
              (treeSurvivalProb d (p : ℝ) * (Fintype.card V : ℝ))| ≤ α ∧
            ∀ u : V, (G.bondOpenGraph ω).Reachable v₀ u ∨
              (bondClusterCard G ω u : ℝ) ≤
                5 * lam * Real.log (Fintype.card V) / (lam - 1) ^ 2} := by
  classical
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hp_gt : 1 / ((d : ℝ) - 1) < (p : ℝ) := by
    rw [hp_eq]; exact div_lt_div_of_pos_right hlam_gt hd1_pos
  have hp_lt : (p : ℝ) < 1 := by
    rw [hp_eq, div_lt_one hd1_pos]; exact hlam_lt
  let lam₁ : ℝ := (lam + 1) / 2
  have hlam₁_gt : 1 < lam₁ := by dsimp only [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp only [lam₁]; linarith
  have hp₁_nonneg : 0 ≤ lam₁ / ((d : ℝ) - 1) := by positivity
  have hp₁_lt_p : lam₁ / ((d : ℝ) - 1) < (p : ℝ) := by
    rw [hp_eq]; exact div_lt_div_of_pos_right hlam₁_lt hd1_pos
  let p₁ : unitInterval := ⟨lam₁ / ((d : ℝ) - 1), hp₁_nonneg, hp₁_lt_p.le.trans p.2.2⟩
  have hp₁_lt_p_ui : p₁ < p := Subtype.coe_lt_coe.mp hp₁_lt_p
  let p₂ : unitInterval := ProbabilityTheory.sprinklingProb p₁ p
  have hp₂_pos : 0 < (p₂ : ℝ) := ProbabilityTheory.sprinklingProb_pos hp₁_lt_p_ui
  have hp_sprinkle : (p₁ : ℝ) + (1 - (p₁ : ℝ)) * (p₂ : ℝ) = (p : ℝ) :=
    ProbabilityTheory.add_one_sub_mul_sprinklingProb hp₁_lt_p_ui.le
      (hp₁_lt_p.trans hp_lt)
  let y : ℝ := treeSurvivalProb d (p : ℝ)
  have hy_pos : 0 < y := treeSurvivalProb_pos hd hp_gt hp_lt
  have hy_lt1 : y < 1 := treeSurvivalProb_lt_one hd hp_gt hp_lt
  let α' : ℝ := min α (1 / 2)
  have hα'_pos : 0 < α' := lt_min hα (by norm_num)
  have hα'_le_α : α' ≤ α := min_le_left _ _
  have hα'_le_half : α' ≤ 1 / 2 := min_le_right _ _
  let ε₁ : ℝ := α' * y / 4
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  obtain ⟨c, hc0, hc_le, hc_cyc, hc_gap⟩ := exists_small_sparsity_const hd hlam_gt hlam₁_gt hε₁_pos
  have hc16 : c ≤ 1 / 16 := hc_le.trans (min_le_left _ _)
  have hc_lam₁ : c ≤ (lam₁ - 1) / 8 := hc_le.trans (min_le_right _ _)
  have hc_lam : c ≤ min (1 / 9) ((lam - 1) / 8) :=
    le_min (hc16.trans (by norm_num)) (by linarith)
  have hp₁_le_lam : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1) := hp₁_lt_p.le.trans hp_eq.le
  obtain ⟨C₀, hC₀_gt3, hmerge⟩ := large_components_merge hd hlam₁_gt hlam₁_lt.le hlam_lt
    p₁ p₂ (le_refl _) hp₁_le_lam hp₂_pos hb hc0 (le_min (hc16.trans (by norm_num)) hc_lam₁)
  let C : ℝ := max C₀ 4
  have hC_ge_C₀ : C₀ ≤ C := le_max_left _ _
  have hC_ge4 : 4 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := by linarith
  refine ⟨c, C, hc0, hC_pos, fun {ε} hε ↦ ?_⟩
  have hε6 : 0 < ε / 6 := by linarith
  obtain ⟨N_cyc, hN_cyc⟩ := exists_large_set_acyclic_metricBall hd hc0 hc16 hC_pos
  obtain ⟨K, hK⟩ := bondMeasure_clusterCard_ge_le_add_eps hd hp_gt hp_lt (by linarith : 0 < ε₁ / 2)
  obtain ⟨N_merge, hN_merge⟩ := hmerge hC_ge_C₀ hε6
  obtain ⟨N_uniq, hN_uniq⟩ := no_large_component_disjoint_W hd hlam₁_gt hlam₁_lt.le hlam_lt
    p₁ p₂ (le_refl _) hp₁_le_lam hC_ge4 hc0
    (le_min (hc16.trans (by norm_num)) hc_lam₁) hε6
  let R₁ : ℕ := ⌊1 / (16 * c)⌋₊
  have hev_az_high : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) * Real.exp
        (-((((ε₁ / 2) ^ 2 / (4 * ((K : ℝ) + 1) ^ 2 * (d : ℝ))) * (n : ℝ)))) ≤ ε / 6 :=
    (tendsto_exp_neg_linear_atTop (by positivity)).eventually (Iic_mem_nhds hε6)
  have hev_az_Z₁ : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) * Real.exp
        (-((((ε₁ / 4) ^ 2 / (4 * ((R₁ : ℝ) + 1) ^ 2 * (d : ℝ))) * (n : ℝ)))) ≤ ε / 6 :=
    (tendsto_exp_neg_linear_atTop (by positivity)).eventually (Iic_mem_nhds hε6)
  have hev_az_Z₂ : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) * Real.exp
        (-((((ε₁ / 4) ^ 2 / (4 * (d : ℝ))) * (n : ℝ)) /
          ((Real.log (n : ℝ)) ^ C + 1) ^ 2)) ≤ ε / 6 :=
    (tendsto_exp_neg_div_log_rpow_atTop C (by positivity)).eventually (Iic_mem_nhds hε6)
  have hev_gap : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (Real.log (n : ℝ)) ^ C * Real.exp (-(5 / 4 * Real.log (n : ℝ))) ≤ ε / 6 :=
    (tendsto_card_mul_log_rpow_mul_exp_neg C).eventually (Iic_mem_nhds hε6)
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    Filter.tendsto_atTop.mp hlim_log 1
  have hev_K_le : ∀ᶠ n : ℕ in Filter.atTop, max 1 (K : ℝ) ≤ (1 - α') * y * (n : ℝ) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 - α') * y * (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by nlinarith)
    exact Filter.tendsto_atTop.mp hlim (max 1 (K : ℝ))
  have hev_log_lt_giant : ∀ᶠ n : ℕ in Filter.atTop,
      5 * lam * Real.log (n : ℝ) / (lam - 1) ^ 2 < (1 - α') * y * (n : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop 1 zero_lt_one).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (5 * lam / (lam - 1) ^ 2) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (5 * lam / (lam - 1) ^ 2)
    have hpos_slope : 0 < (1 - α') * y := by nlinarith
    filter_upwards [Filter.eventually_gt_atTop 0, h2.eventually (Iio_mem_nhds hpos_slope)] with
      n hn0 hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    rw [Real.rpow_one, ← mul_div_assoc] at hlt
    have hmul := (div_lt_iff₀ hn_pos).mp hlt
    calc 5 * lam * Real.log (n : ℝ) / (lam - 1) ^ 2
        = (5 * lam / (lam - 1) ^ 2) * Real.log (n : ℝ) := by ring
      _ < (1 - α') * y * (n : ℝ) := hmul
  let N_base : ℕ := max (max N_cyc N_merge) (max N_uniq 16)
  have hev_all := (Filter.eventually_ge_atTop N_base).and
    (hev_az_high.and (hev_az_Z₁.and (hev_az_Z₂.and
      (hev_gap.and (hev_log1.and (hev_K_le.and hev_log_lt_giant))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₀, fun {V} _ G _ hn hreg hexp hsp ↦ ?_⟩
  obtain ⟨hn_base, haz_high, haz_Z₁, haz_Z₂, hgap_n, hlog1, hK_le, hlog_lt_giant⟩ :=
    hN₀ (Fintype.card V) hn
  have hn_cyc : N_cyc ≤ Fintype.card V :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn_base
  have hn_merge : N_merge ≤ Fintype.card V :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn_base
  have hn_uniq : N_uniq ≤ Fintype.card V :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn_base
  have hn16 : 16 ≤ Fintype.card V :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn_base
  have hn_pos : 0 < Fintype.card V := by omega
  let nR : ℝ := (Fintype.card V : ℝ)
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log nR := by linarith only [hlog1]
  have hdeg_le : ∀ u : V, G.degree u ≤ d := fun u ↦ (hreg u).le
  -- Event 1: upper bound on number of vertices in clusters of size ≥ K
  let K₁ : ℕ := max 1 K
  have hK₁_pos : 1 ≤ K₁ := le_max_left _ _
  have hK₁_ge : K ≤ K₁ := le_max_right _ _
  let EvHigh : Set (G.edgeSet → Bool) :=
    {ω | ((Finset.univ.filter fun v : V ↦ K₁ ≤ bondClusterCard G ω v).card : ℝ) ≤
      (y + ε₁) * nR}
  have hEvHigh_bad : (G.bondMeasure p).real EvHighᶜ ≤ ε / 6 := by
    have hmean_ge : (1 - (y + ε₁ / 2)) * nR ≤
        ∑ v : V, (G.bondMeasure p).real
          {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K₁ - 1} := by
      have hterm : ∀ v : V, 1 - (y + ε₁ / 2) ≤
          (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K₁ - 1} := by
        intro v
        have hsum1 := bondMeasure_compl_clusterRange_eq_one G p v K₁ hK₁_pos
        have hupper : (G.bondMeasure p).real {ω | K₁ ≤ bondClusterCard G ω v} ≤ y + ε₁ / 2 := by
          refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hK G hdeg_le v)
          intro ω hω
          exact hK₁_ge.trans hω
        linarith only [hsum1, hupper]
      calc (1 - (y + ε₁ / 2)) * nR
          = ∑ _v : V, (1 - (y + ε₁ / 2)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, (G.bondMeasure p).real
              {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K₁ - 1} :=
            Finset.sum_le_sum fun v _ ↦ hterm v
    have hsub : EvHighᶜ ⊆
        {ω | (ε₁ / 2) * nR ≤ |clusterRangeCount G 1 (K₁ - 1) ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K₁ - 1}|} := by
      intro ω hω
      simp only [EvHigh, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      have htot := clusterRangeCount_one_add_ge_eq G K₁ hK₁_pos ω
      have hdiff : (ε₁ / 2) * nR ≤
          ∑ v : V, (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ K₁ - 1} -
          clusterRangeCount G 1 (K₁ - 1) ω := by
        linarith only [hω, htot, hmean_ge]
      rw [abs_sub_comm]
      exact hdiff.trans (le_abs_self _)
    have haz := bondMeasure_clusterRangeCount_abs_sub_ge_le G hd hreg hn_pos p 1 (K₁ - 1)
      (by positivity : 0 ≤ (ε₁ / 2) * nR)
    have hexp_le :
        2 * Real.exp (-(((ε₁ / 2) * nR) ^ 2 /
          (4 * (((K₁ - 1 : ℕ) : ℝ) + 1) ^ 2 * ((d : ℝ) * nR)))) ≤ ε / 6 := by
      refine (le_trans ?_ haz_high)
      gcongr
      have hK₁_le : ((K₁ - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) + 1 := by
        have : K₁ - 1 ≤ K := by dsimp only [K₁]; omega
        have : ((K₁ - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
        linarith only [this]
      have hden_pos : 0 < 4 * (((K₁ - 1 : ℕ) : ℝ) + 1) ^ 2 * ((d : ℝ) * nR) := by positivity
      have hden2_pos : 0 < 4 * ((K : ℝ) + 1) ^ 2 * (d : ℝ) := by positivity
      have hleft_eq :
          ((ε₁ / 2) ^ 2 / (4 * ((K : ℝ) + 1) ^ 2 * (d : ℝ))) * nR =
            ((ε₁ / 2) * nR) ^ 2 / (4 * ((K : ℝ) + 1) ^ 2 * ((d : ℝ) * nR)) := by
        field_simp [hnR_pos.ne', hden2_pos.ne']
      rw [hleft_eq]
      refine div_le_div_of_nonneg_left (sq_nonneg _) hden_pos ?_
      gcongr
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans haz).trans hexp_le
  -- Event 2: lower bound on number of vertices in clusters of size ≥ R₁ + 1
  let EvLow : Set (G.edgeSet → Bool) :=
    {ω | (y - ε₁ / 2) * nR ≤
      ((Finset.univ.filter fun v : V ↦ R₁ + 1 ≤ bondClusterCard G ω v).card : ℝ)}
  have hEvLow_bad : (G.bondMeasure p).real EvLowᶜ ≤ ε / 6 := by
    obtain ⟨X, hX_card, hX_acyc⟩ := hN_cyc G hn_cyc hreg hsp
    have hsum_ge : (y - ε₁ / 4) * nR ≤
        ∑ v : V, (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} := by
      have hX_sum : (X.card : ℝ) * y ≤
          ∑ v : V, (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} := by
        calc (X.card : ℝ) * y
            = ∑ _v ∈ X, y := by simp [nsmul_eq_mul]
          _ ≤ ∑ v ∈ X, (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} :=
              Finset.sum_le_sum fun v hv ↦
                treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic G hd hreg
                  hp_gt hp_lt v R₁ (hX_acyc v hv)
          _ ≤ ∑ v : V, (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
                fun _ _ _ ↦ measureReal_nonneg
      have hX_lb : (y - ε₁ / 4) * nR ≤ (X.card : ℝ) * y := by
        have h1 : (1 - ε₁ / 4) * nR ≤ (X.card : ℝ) := by
          have hsub_le : 1 - ε₁ / 4 ≤ 1 - 1 / ((d : ℝ) - 1) ^ R₁ := by linarith only [hc_cyc]
          exact (mul_le_mul_of_nonneg_right hsub_le hnR_pos.le).trans hX_card
        have h2 : (y - ε₁ / 4) * nR ≤ (1 - ε₁ / 4) * nR * y := by
          have h3 : y - ε₁ / 4 ≤ (1 - ε₁ / 4) * y := by
            have hmul : (ε₁ / 4) * y ≤ ε₁ / 4 :=
              mul_le_of_le_one_right (by positivity) hy_lt1.le
            linarith only [hmul]
          calc (y - ε₁ / 4) * nR ≤ ((1 - ε₁ / 4) * y) * nR :=
                mul_le_mul_of_nonneg_right h3 hnR_pos.le
            _ = (1 - ε₁ / 4) * nR * y := by ring
        calc (y - ε₁ / 4) * nR ≤ (1 - ε₁ / 4) * nR * y := h2
          _ ≤ (X.card : ℝ) * y := mul_le_mul_of_nonneg_right h1 hy_pos.le
      exact hX_lb.trans hX_sum
    have hmean_le :
        ∑ v : V, (G.bondMeasure p).real
          {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ R₁} ≤
        (1 - (y - ε₁ / 4)) * nR := by
      have hpair :
          ∑ v : V, (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ R₁} +
          ∑ v : V, (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} = nR := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ v : V,
            (G.bondMeasure p).real
              {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ R₁} +
            (G.bondMeasure p).real {ω | R₁ + 1 ≤ bondClusterCard G ω v} = 1 := fun v ↦
          bondMeasure_compl_clusterRange_eq_one G p v (R₁ + 1) (by omega)
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, nR]
      linarith only [hpair, hsum_ge]
    have hsub : EvLowᶜ ⊆
        {ω | (ε₁ / 4) * nR ≤ |clusterRangeCount G 1 R₁ ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ R₁}|} := by
      intro ω hω
      simp only [EvLow, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      have htot := clusterRangeCount_one_add_ge_eq G (R₁ + 1) (by omega) ω
      have hdiff : (ε₁ / 4) * nR ≤ clusterRangeCount G 1 R₁ ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ R₁} := by
        have htot' : clusterRangeCount G 1 R₁ ω +
            ((Finset.univ.filter fun v : V ↦ R₁ + 1 ≤ bondClusterCard G ω v).card : ℝ) = nR := by
          simpa [nR] using htot
        linarith only [hω, htot', hmean_le]
      exact hdiff.trans (le_abs_self _)
    have haz := bondMeasure_clusterRangeCount_abs_sub_ge_le G hd hreg hn_pos p 1 R₁
      (by positivity : 0 ≤ (ε₁ / 4) * nR)
    have hexp_le :
        2 * Real.exp (-(((ε₁ / 4) * nR) ^ 2 /
          (4 * ((R₁ : ℝ) + 1) ^ 2 * ((d : ℝ) * nR)))) ≤ ε / 6 := by
      refine (le_trans ?_ haz_Z₁)
      have heq_exp :
          ((ε₁ / 4) * nR) ^ 2 / (4 * ((R₁ : ℝ) + 1) ^ 2 * ((d : ℝ) * nR)) =
          ((ε₁ / 4) ^ 2 / (4 * ((R₁ : ℝ) + 1) ^ 2 * (d : ℝ))) * nR := by
        field_simp [hnR_pos.ne', show (0 : ℝ) < (d : ℝ) by positivity]
      rw [heq_exp]
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans haz).trans hexp_le
  -- Event 3: upper bound on number of vertices in clusters of size in [R₁ + 1, ⌊(log n)^C⌋₊]
  let kHi : ℕ := ⌊(Real.log nR) ^ C⌋₊
  let EvMid : Set (G.edgeSet → Bool) :=
    {ω | clusterRangeCount G (R₁ + 1) kHi ω ≤ (ε₁ / 2) * nR}
  have hEvMid_bad : (G.bondMeasure p).real EvMidᶜ ≤ ε / 6 := by
    have hmean_le :
        ∑ v : V, (G.bondMeasure p).real
          {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ kHi} ≤
        (ε₁ / 4) * nR := by
      have hsub_term : ∀ v : V,
          (G.bondMeasure p).real
            {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ kHi} ≤
          (G.bondMeasure p).real
            {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧
              (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} := by
        intro v
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h2R : (bondClusterCard G ω v : ℝ) ≤ (kHi : ℝ) := by exact_mod_cast h2
        exact h2R.trans (Nat.floor_le (Real.rpow_nonneg hlog_nn C))
      have hsum_bound := sum_bondMeasure_clusterCard_Icc_le G hd hlam_gt le_rfl hlam_lt p
        (by rw [hp_eq]) (by rw [hp_eq]) hc0 hc_lam hreg hsp (k₀ := R₁ + 1) (by omega)
      have hgap_cast :
          Real.exp (-((lam - 1) ^ 2 * ((R₁ + 1 : ℕ) : ℝ) / (4 * lam))) /
            (1 - Real.exp (-((lam - 1) ^ 2 / (4 * lam)))) ≤ ε₁ / 4 := by
        have hR1_eq : (lam - 1) ^ 2 * ((R₁ + 1 : ℕ) : ℝ) / (4 * lam) =
            (lam - 1) ^ 2 / (4 * lam) * ((⌊1 / (16 * c)⌋₊ : ℝ) + 1) := by
          change (lam - 1) ^ 2 * ((⌊1 / (16 * c)⌋₊ + 1 : ℕ) : ℝ) / (4 * lam) = _
          push_cast; ring
        rw [hR1_eq]
        exact hc_gap
      calc ∑ v : V, (G.bondMeasure p).real
              {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ kHi}
          ≤ ∑ v : V, (G.bondMeasure p).real
              {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧
                (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} :=
            Finset.sum_le_sum fun v _ ↦ hsub_term v
        _ ≤ nR *
              (Real.exp (-((lam - 1) ^ 2 * ((R₁ + 1 : ℕ) : ℝ) / (4 * lam))) /
                (1 - Real.exp (-((lam - 1) ^ 2 / (4 * lam))))) := hsum_bound
        _ ≤ nR * (ε₁ / 4) := mul_le_mul_of_nonneg_left hgap_cast hnR_pos.le
        _ = (ε₁ / 4) * nR := mul_comm _ _
    have hsub : EvMidᶜ ⊆
        {ω | (ε₁ / 4) * nR ≤ |clusterRangeCount G (R₁ + 1) kHi ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ kHi}|} := by
      intro ω hω
      simp only [EvMid, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      have hdiff : (ε₁ / 4) * nR ≤ clusterRangeCount G (R₁ + 1) kHi ω -
          ∑ v : V, (G.bondMeasure p).real
            {ω | R₁ + 1 ≤ bondClusterCard G ω v ∧ bondClusterCard G ω v ≤ kHi} := by
        linarith only [hω, hmean_le]
      exact hdiff.trans (le_abs_self _)
    have haz := bondMeasure_clusterRangeCount_abs_sub_ge_le G hd hreg hn_pos p (R₁ + 1) kHi
      (by positivity : 0 ≤ (ε₁ / 4) * nR)
    have hexp_le :
        2 * Real.exp (-(((ε₁ / 4) * nR) ^ 2 /
          (4 * ((kHi : ℝ) + 1) ^ 2 * ((d : ℝ) * nR)))) ≤ ε / 6 := by
      refine (le_trans ?_ haz_Z₂)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
      have hkHi_le : (kHi : ℝ) + 1 ≤ (Real.log nR) ^ C + 1 := by
        have hkHi0 : (kHi : ℝ) ≤ (Real.log nR) ^ C := Nat.floor_le (Real.rpow_nonneg hlog_nn C)
        linarith only [hkHi0]
      have hden_pos : 0 < 4 * ((kHi : ℝ) + 1) ^ 2 * ((d : ℝ) * nR) := by positivity
      have hbig_pos : 0 < ((Real.log nR) ^ C + 1) ^ 2 := by positivity
      have hleft_eq :
          (((ε₁ / 4) ^ 2 / (4 * (d : ℝ))) * (Fintype.card V : ℝ)) / ((Real.log nR) ^ C + 1) ^ 2 =
            ((ε₁ / 4) * nR) ^ 2 / (4 * ((Real.log nR) ^ C + 1) ^ 2 * ((d : ℝ) * nR)) := by
        change (((ε₁ / 4) ^ 2 / (4 * (d : ℝ))) * nR) / ((Real.log nR) ^ C + 1) ^ 2 =
          ((ε₁ / 4) * nR) ^ 2 / (4 * ((Real.log nR) ^ C + 1) ^ 2 * ((d : ℝ) * nR))
        field_simp [hnR_pos.ne', hbig_pos.ne', show (0 : ℝ) < (d : ℝ) by positivity]
      rw [hleft_eq]
      refine div_le_div_of_nonneg_left (sq_nonneg _) hden_pos ?_
      gcongr
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans haz).trans hexp_le
  -- Event 4: component size gap in G_p
  let thresh : ℝ := 5 * lam * Real.log nR / (lam - 1) ^ 2
  let EvGap : Set (G.edgeSet → Bool) :=
    {ω | ∀ v : V, ¬ (thresh ≤ (bondClusterCard G ω v : ℝ) ∧
      (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C)}
  have hEvGap_bad : (G.bondMeasure p).real EvGapᶜ ≤ ε / 6 := by
    have hset_eq : EvGapᶜ =
        {ω | ∃ v : V, thresh ≤ (bondClusterCard G ω v : ℝ) ∧
          (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} := by
      ext ω; simp [EvGap]
    rw [hset_eq]
    exact (bondMeasure_exists_intermediate_cluster_le G hd hlam_gt le_rfl hlam_lt p
      (by rw [hp_eq]) (by rw [hp_eq]) hc0 hc_lam hreg hsp).trans hgap_n
  -- Lift to product sprinkling space (G.bondMeasure p₁).prod (G.bondMeasure p₂)
  let μ₁₂ : Measure ((G.edgeSet → Bool) × (G.edgeSet → Bool)) :=
    (G.bondMeasure p₁).prod (G.bondMeasure p₂)
  let φ : ((G.edgeSet → Bool) × (G.edgeSet → Bool)) → (G.edgeSet → Bool) :=
    fun z e ↦ z.1 e || z.2 e
  have hmap_φ : μ₁₂.map φ = G.bondMeasure p := by
    dsimp only [μ₁₂, φ]
    rw [G.bondMeasure_def, G.bondMeasure_def, G.bondMeasure_def,
      bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact ProbabilityTheory.map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦ hp_sprinkle
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let thresh₁ : ℝ := 5 * lam * Real.log nR / (lam₁ - 1) ^ 2
  let EvMerge : Set ((G.edgeSet → Bool) × (G.edgeSet → Bool)) :=
    {z | ∃ w₀ ∈ largeComponentVertices G z.1 thresh₁,
      ∀ w ∈ largeComponentVertices G z.1 thresh₁,
        (G.bondOpenGraph (φ z)).Reachable w₀ w}
  let EvUniq : Set ((G.edgeSet → Bool) × (G.edgeSet → Bool)) :=
    {z | ∀ v : V, (Real.log nR) ^ C ≤ (bondClusterCard G (φ z) v : ℝ) →
      ∃ w ∈ largeComponentVertices G z.1 thresh₁,
        (G.bondOpenGraph (φ z)).Reachable v w}
  have hEvMerge_bad : μ₁₂.real EvMergeᶜ ≤ ε / 6 := by
    have h1 : μ₁₂.real Set.univ = 1 := probReal_univ
    have h2 : 1 - ε / 6 ≤ μ₁₂.real EvMerge := hN_merge G hn_merge hreg hexp hsp
    have hadd := measureReal_union_add_inter (μ := μ₁₂) (s := EvMerge) (t := EvMergeᶜ)
      (.of_discrete)
    rw [Set.union_compl_self, h1, Set.inter_compl_self, measureReal_empty, add_zero] at hadd
    linarith only [h2, hadd]
  have hEvUniq_bad : μ₁₂.real EvUniqᶜ ≤ ε / 6 := by
    have h1 : μ₁₂.real Set.univ = 1 := probReal_univ
    have h2 : 1 - ε / 6 ≤ μ₁₂.real EvUniq := hN_uniq G hn_uniq hreg hsp
    have hadd := measureReal_union_add_inter (μ := μ₁₂) (s := EvUniq) (t := EvUniqᶜ)
      (.of_discrete)
    rw [Set.union_compl_self, h1, Set.inter_compl_self, measureReal_empty, add_zero] at hadd
    linarith only [h2, hadd]
  let Target : Set (G.edgeSet → Bool) :=
    {ω | ∃ v₀ : V,
      thresh < (bondClusterCard G ω v₀ : ℝ) ∧
      |1 - (bondClusterCard G ω v₀ : ℝ) / (y * nR)| ≤ α ∧
      ∀ u : V, (G.bondOpenGraph ω).Reachable v₀ u ∨
        (bondClusterCard G ω u : ℝ) ≤ thresh}
  have hTarget_meas : MeasurableSet Target := by
    rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
  have hgood_sub :
      EvMerge ∩ EvUniq ∩ (φ ⁻¹' EvHigh) ∩ (φ ⁻¹' EvLow) ∩ (φ ⁻¹' EvMid) ∩ (φ ⁻¹' EvGap) ⊆
        φ ⁻¹' Target := by
    intro z ⟨⟨⟨⟨⟨hM, hU⟩, hHi⟩, hLo⟩, hMi⟩, hGa⟩
    simp only [Set.mem_preimage, Target, EvHigh, EvLow, EvMid, EvGap, EvMerge, EvUniq,
      Set.mem_ofPred_eq] at hM hU hHi hLo hMi hGa ⊢
    obtain ⟨w₀, hw₀W, hW_conn⟩ := hM
    -- Every vertex in a cluster of size > kHi is reachable from w₀ in G.bondOpenGraph (φ z)
    have hbig_reach : ∀ u : V, kHi < bondClusterCard G (φ z) u →
        (G.bondOpenGraph (φ z)).Reachable w₀ u := by
      intro u hu
      have hu_rpow : (Real.log nR) ^ C < (bondClusterCard G (φ z) u : ℝ) := by
        by_contra hle; push Not at hle
        have : bondClusterCard G (φ z) u ≤ kHi := Nat.le_floor hle
        omega
      obtain ⟨w, hwW, huw⟩ := hU u hu_rpow.le
      exact (hW_conn w hwW).trans huw.symm
    -- Count vertices in clusters of size > kHi: at least (y - ε₁) * nR
    let S_low : Finset V := Finset.univ.filter fun v ↦ R₁ + 1 ≤ bondClusterCard G (φ z) v
    let S_mid : Finset V := Finset.univ.filter fun v ↦
      R₁ + 1 ≤ bondClusterCard G (φ z) v ∧ bondClusterCard G (φ z) v ≤ kHi
    let S_big : Finset V := Finset.univ.filter fun v ↦ kHi < bondClusterCard G (φ z) v
    have hS_sub : S_low \ S_mid ⊆ S_big := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
      simp only [S_low, S_mid, S_big, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and_or, not_le] at hv1 hv2 ⊢
      rcases hv2 with hlt | hgt
      · omega
      · exact hgt
    have hS_big_ge : (y - ε₁) * nR ≤ (S_big.card : ℝ) := by
      have hcard_diff : S_low.card ≤ S_mid.card + S_big.card := by
        calc S_low.card ≤ (S_low \ S_mid).card + S_mid.card := by
              rw [Finset.card_sdiff_add_card]; exact Finset.card_le_card (Finset.subset_union_left)
          _ ≤ S_big.card + S_mid.card := Nat.add_le_add_right (Finset.card_le_card hS_sub) _
          _ = S_mid.card + S_big.card := add_comm _ _
      have hcard_diffR : (S_low.card : ℝ) ≤ (S_mid.card : ℝ) + (S_big.card : ℝ) := by
        exact_mod_cast hcard_diff
      have hLo' : (y - ε₁ / 2) * nR ≤ (S_low.card : ℝ) := hLo
      have hMi' : (S_mid.card : ℝ) ≤ (ε₁ / 2) * nR := hMi
      linarith only [hLo', hMi', hcard_diffR]
    have hS_big_sub_C : S_big ⊆ bondClusterFinset G (φ z) w₀ := by
      intro u hu
      rw [mem_bondClusterFinset]
      exact hbig_reach u (Finset.mem_filter.mp hu).2
    have hL₁_ge : (y - ε₁) * nR ≤ (bondClusterCard G (φ z) w₀ : ℝ) := by
      rw [bondClusterCard_def]
      exact hS_big_ge.trans (Nat.cast_le.mpr (Finset.card_le_card hS_big_sub_C))
    -- Upper bound |L₁| ≤ (y + ε₁) * nR using EvHigh
    have hε₁_ub : ε₁ ≤ α' * y := by
      change α' * y / 4 ≤ α' * y
      have hmul : 0 ≤ α' * y := mul_nonneg hα'_pos.le hy_pos.le
      linarith only [hmul]
    have hL₁_ge_giant : (1 - α') * y * nR ≤ (bondClusterCard G (φ z) w₀ : ℝ) := by
      have hy_diff : (1 - α') * y = y - α' * y := by ring
      have hsub : (1 - α') * y ≤ y - ε₁ := by linarith only [hy_diff, hε₁_ub]
      have h1 : (1 - α') * y * nR ≤ (y - ε₁) * nR := by
        rw [show (1 - α') * y * nR = ((1 - α') * y) * nR from rfl]
        exact mul_le_mul_of_nonneg_right hsub hnR_pos.le
      exact h1.trans hL₁_ge
    have hL₁_gt_K₁ : (K₁ : ℝ) ≤ (bondClusterCard G (φ z) w₀ : ℝ) := by
      have h2 : (K₁ : ℝ) ≤ (1 - α') * y * nR := by
        have hcast : (K₁ : ℝ) = max (1 : ℝ) (K : ℝ) := by
          dsimp only [K₁]; push_cast; rfl
        rw [hcast]
        exact hK_le
      linarith only [h2, hL₁_ge_giant]
    have hC_sub_High : bondClusterFinset G (φ z) w₀ ⊆
        Finset.univ.filter fun v : V ↦ K₁ ≤ bondClusterCard G (φ z) v := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      have hreach := (mem_bondClusterFinset G (φ z) w₀ u).mp hu
      have hcard_eq := bondClusterCard_eq_of_reachable hreach
      have hK₁_u : (K₁ : ℝ) ≤ (bondClusterCard G (φ z) u : ℝ) := by
        rw [hcard_eq]; exact hL₁_gt_K₁
      exact Nat.cast_le.mp hK₁_u
    have hL₁_le : (bondClusterCard G (φ z) w₀ : ℝ) ≤ (y + ε₁) * nR := by
      rw [bondClusterCard_def]
      exact (Nat.cast_le.mpr (Finset.card_le_card hC_sub_High)).trans hHi
    -- Combine bounds into |1 - |L₁| / (y * n)| ≤ α
    have hyn_pos : 0 < y * nR := mul_pos hy_pos hnR_pos
    have habs_le : |1 - (bondClusterCard G (φ z) w₀ : ℝ) / (y * nR)| ≤ α := by
      rw [abs_le]
      have hε₁_mul : ε₁ * nR ≤ α' * (y * nR) := by
        calc ε₁ * nR ≤ (α' * y) * nR := mul_le_mul_of_nonneg_right hε₁_ub hnR_pos.le
          _ = α' * (y * nR) := by ring
      refine ⟨?_, ?_⟩
      · have hL_div : (bondClusterCard G (φ z) w₀ : ℝ) ≤ (1 + α') * (y * nR) := by
          have hadd : (y + ε₁) * nR = y * nR + ε₁ * nR := by ring
          have hadd2 : (1 + α') * (y * nR) = y * nR + α' * (y * nR) := by ring
          linarith only [hL₁_le, hadd, hadd2, hε₁_mul]
        have h1 : (bondClusterCard G (φ z) w₀ : ℝ) / (y * nR) ≤ 1 + α' :=
          (div_le_iff₀ hyn_pos).mpr hL_div
        linarith only [h1, hα'_le_α]
      · have hL_div : (1 - α') * (y * nR) ≤ (bondClusterCard G (φ z) w₀ : ℝ) := by
          have hsub1 : (y - ε₁) * nR = y * nR - ε₁ * nR := by ring
          have hsub2 : (1 - α') * (y * nR) = y * nR - α' * (y * nR) := by ring
          linarith only [hL₁_ge, hsub1, hsub2, hε₁_mul]
        have h1 : 1 - α' ≤ (bondClusterCard G (φ z) w₀ : ℝ) / (y * nR) :=
          (le_div_iff₀ hyn_pos).mpr hL_div
        linarith only [h1, hα'_le_α]
    have hL₁_gt_thresh : thresh < (bondClusterCard G (φ z) w₀ : ℝ) :=
      lt_of_lt_of_le hlog_lt_giant hL₁_ge_giant
    refine ⟨w₀, hL₁_gt_thresh, habs_le, fun u ↦ ?_⟩
    by_cases hu_big : kHi < bondClusterCard G (φ z) u
    · exact Or.inl (hbig_reach u hu_big)
    · right
      by_contra hgt
      push Not at hgt
      have hu_rpow : (bondClusterCard G (φ z) u : ℝ) ≤ (Real.log nR) ^ C := by
        have h1 : (bondClusterCard G (φ z) u : ℝ) ≤ (kHi : ℝ) := by
          exact_mod_cast Nat.not_lt.mp hu_big
        exact h1.trans (Nat.floor_le (Real.rpow_nonneg hlog_nn C))
      exact hGa u ⟨hgt.le, hu_rpow⟩
  have hbad_sub : (φ ⁻¹' Target)ᶜ ⊆
      EvMergeᶜ ∪ EvUniqᶜ ∪ (φ ⁻¹' EvHigh)ᶜ ∪ (φ ⁻¹' EvLow)ᶜ ∪
        (φ ⁻¹' EvMid)ᶜ ∪ (φ ⁻¹' EvGap)ᶜ := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hz (hgood_sub ⟨⟨⟨⟨⟨hnot.1.1.1.1.1, hnot.1.1.1.1.2⟩, hnot.1.1.1.2⟩,
      hnot.1.1.2⟩, hnot.1.2⟩, hnot.2⟩)
  have hbad_le : μ₁₂.real (φ ⁻¹' Target)ᶜ ≤ ε := by
    have hpre_high : μ₁₂.real (φ ⁻¹' EvHigh)ᶜ = (G.bondMeasure p).real EvHighᶜ := by
      have hm : MeasurableSet EvHighᶜ := by
        rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
      rw [← Set.preimage_compl, ← hmap_φ, map_measureReal_apply hφ_meas hm]
    have hpre_low : μ₁₂.real (φ ⁻¹' EvLow)ᶜ = (G.bondMeasure p).real EvLowᶜ := by
      have hm : MeasurableSet EvLowᶜ := by
        rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
      rw [← Set.preimage_compl, ← hmap_φ, map_measureReal_apply hφ_meas hm]
    have hpre_mid : μ₁₂.real (φ ⁻¹' EvMid)ᶜ = (G.bondMeasure p).real EvMidᶜ := by
      have hm : MeasurableSet EvMidᶜ := by
        rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
      rw [← Set.preimage_compl, ← hmap_φ, map_measureReal_apply hφ_meas hm]
    have hpre_gap : μ₁₂.real (φ ⁻¹' EvGap)ᶜ = (G.bondMeasure p).real EvGapᶜ := by
      have hm : MeasurableSet EvGapᶜ := by
        rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top
      rw [← Set.preimage_compl, ← hmap_φ, map_measureReal_apply hφ_meas hm]
    have hu1 := measureReal_union_le (μ := μ₁₂) (EvMergeᶜ ∪ EvUniqᶜ ∪ (φ ⁻¹' EvHigh)ᶜ ∪
      (φ ⁻¹' EvLow)ᶜ ∪ (φ ⁻¹' EvMid)ᶜ) (φ ⁻¹' EvGap)ᶜ
    have hu2 := measureReal_union_le (μ := μ₁₂) (EvMergeᶜ ∪ EvUniqᶜ ∪ (φ ⁻¹' EvHigh)ᶜ ∪
      (φ ⁻¹' EvLow)ᶜ) (φ ⁻¹' EvMid)ᶜ
    have hu3 := measureReal_union_le (μ := μ₁₂) (EvMergeᶜ ∪ EvUniqᶜ ∪ (φ ⁻¹' EvHigh)ᶜ)
      (φ ⁻¹' EvLow)ᶜ
    have hu4 := measureReal_union_le (μ := μ₁₂) (EvMergeᶜ ∪ EvUniqᶜ) (φ ⁻¹' EvHigh)ᶜ
    have hu5 := measureReal_union_le (μ := μ₁₂) EvMergeᶜ EvUniqᶜ
    have hmono := measureReal_mono hbad_sub (measure_ne_top μ₁₂ _)
    linarith only [hEvMerge_bad, hEvUniq_bad, hEvHigh_bad, hEvLow_bad, hEvMid_bad, hEvGap_bad,
      hpre_high, hpre_low, hpre_mid, hpre_gap, hu1, hu2, hu3, hu4, hu5, hmono]
  have htarget_eq : (G.bondMeasure p).real Target = μ₁₂.real (φ ⁻¹' Target) := by
    rw [← hmap_φ, map_measureReal_apply hφ_meas hTarget_meas]
  have huniv : (1 : ℝ) ≤ μ₁₂.real (φ ⁻¹' Target) + μ₁₂.real (φ ⁻¹' Target)ᶜ := by
    have h1 : μ₁₂.real Set.univ = 1 := probReal_univ
    rw [← h1, ← Set.union_compl_self (φ ⁻¹' Target)]
    exact measureReal_union_le (φ ⁻¹' Target) (φ ⁻¹' Target)ᶜ
  rw [htarget_eq]
  linarith only [hbad_le, huniv]

end MainTheorem

end Papers.arxiv_2408_04599
