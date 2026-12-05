module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2411_02898.Branching
public import Papers.arxiv_2411_02898.Exploration
public import Papers.arxiv_2411_02898.LargeDeviations
public import Papers.arxiv_2411_02898.Model
public import Papers.arxiv_2411_02898.Subcritical

import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Papers.arxiv_2411_02898.ConnectivitySupercritical
import Papers.arxiv_2411_02898.MultiBlockConnectivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Counterexample Witnesses for Source Discrepancies in `arXiv:2411.02898`

Genuine-carrier counterexamples and exact repair quantities under standard Lean axioms for the
source discrepancies in `MultiGraph.tex`.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators Topology

/-! ### 1. Extinction vs. Survival Probabilities (`q_k` vs. `1 - q_k`) -/

/-- On `homogeneousParams` with `lam = 2`, `2 * μ = 2 > 1` and `2 * ‖Λ‖_a = 2 > 1`, while
`q₀ ≤ exp (-1) < 1 / 2`, so `q₀ ≠ 1 - q₀` and `∑ k, a k * q k ≠ ∑ k, a k * (1 - q k)`. -/
theorem witness_homogeneous_extinction_ne_survival :
    let k0 : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
    2 * homogeneousParams.perronRoot = 2 ∧ 1 < 2 * homogeneousParams.perronRoot ∧
      2 * homogeneousParams.weightedOpNorm homogeneousParams.lambdaMatrix = 2 ∧
      1 < 2 * homogeneousParams.weightedOpNorm homogeneousParams.lambdaMatrix ∧
      let q := poissonExtinctionProb homogeneousParams.lambdaMatrix
        homogeneousParams.lambdaMatrix_nonneg 2
      q k0 ≤ Real.exp (-1) ∧ q k0 < 1 / 2 ∧ q k0 ≠ 1 - q k0 ∧
        ∑ k, homogeneousParams.a k * q k ≠ ∑ k, homogeneousParams.a k * (1 - q k) := by
  let k0 : Fin homogeneousParams.m := ⟨0, homogeneousParams.hm⟩
  have huniv : (Finset.univ : Finset (Fin homogeneousParams.m)) = {k0} := by
    ext ⟨i, hi⟩; rw [homogeneousParams_m] at hi
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; interval_cases i; rfl
  have hroot := perronRoot_homogeneousParams
  have hop : homogeneousParams.weightedOpNorm homogeneousParams.lambdaMatrix = 1 := by
    rw [← homogeneousParams.perronRoot_eq_weightedOperatorNorm, hroot]
  let F := poissonOffspring ((2 : ℝ) • homogeneousParams.lambdaMatrix) fun k l ↦
    mul_nonneg (by norm_num) (homogeneousParams.lambdaMatrix_nonneg k l)
  let s : Fin homogeneousParams.m → ℝ := fun _ ↦ 1 / 2
  have hs : ∀ l, s l ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by dsimp [s]; norm_num
  have hpgf : ∀ k, pgf F s k = Real.exp (-1) := fun k ↦ by
    rw [pgf_poissonOffspring _ _ (fun _ ↦ by dsimp [s]; norm_num) k, huniv, Finset.sum_singleton]
    simp only [Matrix.smul_apply, smul_eq_mul, lambdaMatrix_homogeneousParams, s]; norm_num
  have hexp : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hq0 : extinctionProb F k0 ≤ Real.exp (-1) := by
    have hle := extinctionProb_le_of_pgf_le F hs fun k ↦ (hpgf k).symm ▸ hexp.le
    linarith [congrFun (pgf_extinctionProb F) k0,
      pgf_mono F (extinctionProb_mem_Icc F) hs hle k0, hpgf k0]
  have hq_eq := poissonExtinctionProb_of_nonneg homogeneousParams.lambdaMatrix
    homogeneousParams.lambdaMatrix_nonneg (by norm_num : (0 : ℝ) ≤ 2) k0
  refine ⟨by rw [hroot]; norm_num, by rw [hroot]; norm_num, by rw [hop]; norm_num,
    by rw [hop]; norm_num, hq_eq ▸ hq0, hq_eq ▸ hq0.trans_lt hexp, by linarith, ?_⟩
  simp only [huniv, Finset.sum_singleton, homogeneousParams_a, one_mul]; linarith

/-! ### 2. Lower Exploration Vertex Choice, Active-Set Monotonicity, and Stopping Times -/

private abbrev k0 : Fin sampleTwoTypeParams.m := ⟨0, sampleTwoTypeParams.hm⟩
private abbrev k1 : Fin sampleTwoTypeParams.m := ⟨1, by decide⟩
private abbrev V4 := sampleTwoTypeParams.Vertex 4
private noncomputable def lsd4 := lowerSubsetDelta sampleTwoTypeParams 4 (1 / 2)
private noncomputable def ts4 := sampleTwoTypeParams.typeSet 4
private lemma floor_s0 : ⌊sampleTwoTypeParams.a k0 * ((4 : ℕ) : ℝ)⌋₊ = 4 := by
  change ⌊(![1, 2] : Fin 2 → ℝ) 0 * ((4 : ℕ) : ℝ)⌋₊ = 4; norm_num
private lemma floor_s1 : ⌊sampleTwoTypeParams.a k1 * ((4 : ℕ) : ℝ)⌋₊ = 8 := by
  change ⌊(![1, 2] : Fin 2 → ℝ) 1 * ((4 : ℕ) : ℝ)⌋₊ = 8; norm_num
private lemma cut0 : lowerCutoff sampleTwoTypeParams 4 (1 / 2) k0 = 2 := by
  rw [lowerCutoff_def, GraphModelParams.typeCard_def, floor_s0]; norm_num
private lemma cut1 : lowerCutoff sampleTwoTypeParams 4 (1 / 2) k1 = 4 := by
  rw [lowerCutoff_def, GraphModelParams.typeCard_def, floor_s1]; norm_num
private noncomputable def mk0 (i : Fin 4) : V4 :=
  sampleTwoTypeParams.mkVertex 4 k0 ⟨i.1, by rw [floor_s0]; exact i.2⟩
private noncomputable def mk1 (i : Fin 8) : V4 :=
  sampleTwoTypeParams.mkVertex 4 k1 ⟨i.1, by rw [floor_s1]; exact i.2⟩
private lemma mk0_ne_mk1 {i : Fin 4} {j : Fin 8} : mk0 i ≠ mk1 j := fun h ↦
  (by decide : k0 ≠ k1) (congrArg GraphModelParams.Vertex.type h)
private lemma mk0_eq_iff {i j : Fin 4} : mk0 i = mk0 j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (fun w : V4 ↦ (w.idx : ℕ)) h), (· ▸ rfl)⟩
private lemma mk1_eq_iff {i j : Fin 8} : mk1 i = mk1 j ↔ i = j :=
  ⟨fun h ↦ Fin.ext (congrArg (fun w : V4 ↦ (w.idx : ℕ)) h), (· ▸ rfl)⟩
private lemma lsdt_eq (U : Finset V4) (k : Fin sampleTwoTypeParams.m) :
    lowerSubsetDeltaType sampleTwoTypeParams 4 (1 / 2) U k =
      takeSmallest (U ∩ ts4 k) (lowerCutoff sampleTwoTypeParams 4 (1 / 2) k) := rfl

private lemma mem_takeSmallest_iff {P : GraphModelParams} {n : ℕ}
    {S : Finset (P.Vertex n)} {k : ℕ} {x : P.Vertex n} :
    x ∈ takeSmallest S k ↔ x ∈ S ∧ (S.filter (· < x)).card < k := by
  set L := S.sort (· ≤ ·); refine ⟨fun hx ↦ ?_, fun ⟨hxS, hlt⟩ ↦ ?_⟩
  · obtain ⟨m, hm, hxm⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.length_take] at hm; rw [List.getElem_take] at hxm
    have hmL := hm.trans_le (min_le_right _ _)
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp (hxm ▸ List.getElem_mem hmL),
      (Finset.card_le_card (t := (L.take m).toFinset) fun y hy ↦ by
        obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
        obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hyS)
        exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨j, by
          rw [List.length_take, min_eq_left hmL.le]
          exact S.sortedLT_sort.getElem_lt_getElem_iff.mp (hxm ▸ hyx),
          by rw [List.getElem_take]⟩)).trans_lt ((List.toFinset_card_le _).trans_lt
        ((List.length_take_le _ _).trans_lt (hm.trans_le (min_le_left _ _))))⟩
  · obtain ⟨m, hmL, hxm⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
    have hcard := Finset.card_le_card (s := (L.take m).toFinset) (t := S.filter (· < x))
      fun y hy ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
        rw [List.length_take, min_eq_left hmL.le] at hj; rw [List.getElem_take, ← hxm]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp
          (List.getElem_mem (hj.trans hmL)), S.sortedLT_sort.getElem_lt_getElem_iff.mpr hj⟩
    rw [List.toFinset_card_of_nodup (S.sort_nodup (· ≤ ·)).take, List.length_take,
      min_eq_left hmL.le] at hcard
    exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨m, by
      rw [List.length_take]; exact lt_min (hcard.trans_lt hlt) hmL,
      by rw [List.getElem_take]; exact hxm⟩)

private lemma mem_lsd4_mk1 {U : Finset V4} {m : Fin 8} (hm4 : (m : ℕ) < 4) (hxU : mk1 m ∈ U) :
    mk1 m ∈ lsd4 U := by
  dsimp only [lsd4]
  have hsub : ((U ∩ ts4 k1).filter (· < mk1 m)) ⊆
      (Finset.univ : Finset (Fin m.1)).image (fun j ↦ mk1 ⟨j.1, by omega⟩) := fun y hy ↦ by
    obtain ⟨hyI, hlt⟩ := Finset.mem_filter.mp hy
    dsimp only [ts4] at hyI
    have hy1 := (sampleTwoTypeParams.mem_typeSet_iff 4 k1 y).mp (Finset.mem_inter.mp hyI).2
    rw [GraphModelParams.vertex_lt_iff] at hlt; rcases y with ⟨yt, yi⟩; obtain rfl : yt = k1 := hy1
    cases hlt <;> [exact absurd ‹k1 < k1› (lt_irrefl _);
      exact Finset.mem_image.mpr ⟨⟨yi.1, ‹_›⟩, Finset.mem_univ _, rfl⟩]
  have hcard := (Finset.card_le_card hsub).trans_lt
    (Finset.card_image_le.trans_lt (by simpa using hm4))
  have hx_in : mk1 m ∈ lowerSubsetDeltaType sampleTwoTypeParams 4 (1 / 2) U k1 := by
    rw [lsdt_eq, cut1, mem_takeSmallest_iff]; dsimp only [ts4]
    exact ⟨Finset.mem_inter.mpr ⟨hxU, (sampleTwoTypeParams.mem_typeSet_iff 4 k1 _).mpr rfl⟩, hcard⟩
  exact (Finset.mem_inter.mp ((lowerSubsetDelta_inter_typeSet _ _ _).symm ▸ hx_in)).1

private lemma cut_le_sdiff {S : Finset V4} (hS : S.card ≤ 2) (k : Fin sampleTwoTypeParams.m) :
    lowerCutoff sampleTwoTypeParams 4 (1 / 2) k ≤ ((Finset.univ \ S) ∩ ts4 k).card := by
  dsimp only [ts4]
  rw [show (Finset.univ \ S) ∩ sampleTwoTypeParams.typeSet 4 k =
    sampleTwoTypeParams.typeSet 4 k \ S by ext x; simp; tauto]
  have hc := Finset.card_le_card_sdiff_add_card (s := sampleTwoTypeParams.typeSet 4 k) (t := S)
  rw [GraphModelParams.card_typeSet, GraphModelParams.typeCard_def] at hc
  fin_cases k <;> [rw [cut0, floor_s0] at *; rw [cut1, floor_s1] at *] <;> omega

private def edgeRel (u v : V4) : Prop :=
  (u = mk1 7 ∧ (v = mk0 2 ∨ v = mk1 0)) ∨ (u = mk1 0 ∧ (v = mk1 1 ∨ v = mk1 2))

/-- Concrete 12-vertex simple graph on `sampleTwoTypeParams.Vertex 4` with edges
`v₀ ~ w₁`, `v₀ ~ w₂`, `w₂ ~ z₁`, and `w₂ ~ z₂`. -/
noncomputable def lowerComparisonCounterexampleGraph :
    SimpleGraph (sampleTwoTypeParams.Vertex 4) := SimpleGraph.fromRel edgeRel

private lemma adj_v0_iff (y : V4) :
    lowerComparisonCounterexampleGraph.Adj (mk1 7) y ↔ y = mk0 2 ∨ y = mk1 0 := by
  rw [lowerComparisonCounterexampleGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ⟨by rcases h with rfl | rfl <;>
    [exact mk0_ne_mk1.symm; simp [mk1_eq_iff]], Or.inl (Or.inl ⟨rfl, h⟩)⟩⟩
  rcases h with ⟨⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨⟨h, _⟩ | ⟨_, h | h⟩⟩ <;>
    first | exact h | exact absurd h hne.symm | simp [mk1_eq_iff] at h
private lemma adj_w1_iff (y : V4) :
    lowerComparisonCounterexampleGraph.Adj (mk0 2) y ↔ y = mk1 7 := by
  rw [lowerComparisonCounterexampleGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨h ▸ mk0_ne_mk1, Or.inr (Or.inl ⟨h, Or.inl rfl⟩)⟩⟩
  rcases h with ⟨⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨⟨h, _⟩ | ⟨_, h | h⟩⟩ <;>
    first | exact h | exact absurd h mk0_ne_mk1
private lemma adj_w2_iff (y : V4) :
    lowerComparisonCounterexampleGraph.Adj (mk1 0) y ↔ y = mk1 7 ∨ y = mk1 1 ∨ y = mk1 2 := by
  rw [lowerComparisonCounterexampleGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨by rcases h with rfl | rfl | rfl <;> simp [mk1_eq_iff],
    h.elim (fun h ↦ Or.inr (Or.inl ⟨h, Or.inr rfl⟩)) (fun h ↦ Or.inl (Or.inr ⟨rfl, h⟩))⟩⟩
  rcases h with ⟨⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨⟨h, _⟩ | ⟨_, h | h⟩⟩ <;>
    first | exact Or.inl h | exact Or.inr h | simp [mk1_eq_iff] at h

/-- **Erratum**: on `lowerComparisonCounterexampleGraph` with
`A₀ = {v₀}` and `δ = 1 / 2`, we have `1 < T_W`, yet `v̂₂ ≠ v₂`, `¬ (Â₂ ⊆ A₂)`, and
`|(A₂ ∩ V^{(1)})| < |(Â₂ ∩ V^{(1)})|`. -/
theorem witness_lowerExploration_not_le_upper :
    let G := lowerComparisonCounterexampleGraph
    let v₀ : sampleTwoTypeParams.Vertex 4 := sampleTwoTypeParams.mkVertex 4 ⟨1, by decide⟩
      ⟨7, by change 7 < ⌊(![1, 2] : Fin 2 → ℝ) 1 * ((4 : ℕ) : ℝ)⌋₊; norm_num⟩
    let A₀ : Finset (sampleTwoTypeParams.Vertex 4) := {v₀}
    1 < lowerStopTime G A₀ (1 / 2) ∧
      lowerChosenVertex G A₀ (1 / 2) 1 ≠ upperChosenVertex G A₀ 1 ∧
      ¬ (lowerActive G A₀ (1 / 2) 2 ⊆ upperActive G A₀ 2) ∧
      (upperActive G A₀ 2 ∩ sampleTwoTypeParams.typeSet 4 ⟨1, by decide⟩).card <
        (lowerActive G A₀ (1 / 2) 2 ∩ sampleTwoTypeParams.typeSet 4 ⟨1, by decide⟩).card := by
  classical
  dsimp only
  let G := lowerComparisonCounterexampleGraph; let A₀ : Finset _ := {mk1 7}
  have hA0_eq : ({sampleTwoTypeParams.mkVertex 4 ⟨1, by decide⟩ ⟨7, by
      change 7 < ⌊(![1, 2] : Fin 2 → ℝ) 1 * ((4 : ℕ) : ℝ)⌋₊; norm_num⟩} :
        Finset (sampleTwoTypeParams.Vertex 4)) = A₀ := rfl
  simp_rw [hA0_eq]
  have hc0 : canContinueLower G A₀ (1 / 2) 0 = true := (canContinueLower_eq_true_iff _ _ _ _).mpr
    ⟨Finset.singleton_nonempty _, cut_le_sdiff (by simp [A₀])⟩
  have hw1_not : mk0 2 ∉ lsd4 (Finset.univ \ A₀) := by
    intro hm; dsimp only [lsd4] at hm
    have hm0 := lowerSubsetDelta_inter_typeSet (1 / 2) (Finset.univ \ A₀) k0 ▸
      Finset.mem_inter.mpr ⟨hm, (sampleTwoTypeParams.mem_typeSet_iff 4 k0 _).mpr rfl⟩
    rw [lsdt_eq, cut0, mem_takeSmallest_iff] at hm0
    have hsub : ({mk0 0, mk0 1} : Finset _) ⊆
        ((Finset.univ \ A₀) ∩ ts4 k0).filter (· < mk0 2) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨by simp [A₀, mk0_ne_mk1], by
          dsimp only [ts4]; exact (sampleTwoTypeParams.mem_typeSet_iff 4 k0 _).mpr rfl⟩,
        (sampleTwoTypeParams.vertex_lt_iff 4 _ _).mpr (Sigma.Lex.right _ _ (by decide))⟩
    linarith [hm0.2, (Finset.card_pair (mk0_eq_iff.not.mpr (by decide))).symm.trans_le
      (Finset.card_le_card hsub)]
  have hnbh_u0 : ((Finset.univ \ A₀).filter (fun y ↦ G.Adj (mk1 7) y)) = {mk0 2, mk1 0} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and, Finset.mem_insert, adj_v0_iff, A₀, G]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;>
      [exact mk0_ne_mk1; simp [mk1_eq_iff]], h⟩⟩
  have hnbh_l0 : ((lowerSubsetDelta sampleTwoTypeParams 4 (1 / 2) (Finset.univ \ A₀)).filter
      (fun y ↦ G.Adj (mk1 7) y)) = {mk1 0} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton, adj_v0_iff, G]
    exact ⟨fun ⟨hy, h⟩ ↦ h.resolve_left fun h1 ↦ hw1_not (h1 ▸ hy),
      by rintro rfl; exact ⟨mem_lsd4_mk1 (by decide) (by simp [A₀, mk1_eq_iff]), Or.inr rfl⟩⟩
  have hU1 : upperExplore G A₀ 1 =
      ⟨insert (mk1 7) ∅, {mk0 2, mk1 0}, (Finset.univ \ A₀) \ {mk0 2, mk1 0}⟩ := by
    rw [upperExplore_succ, upperStep_of_nonempty G (Finset.singleton_nonempty _)]
    simp only [upperExplore_zero, upperInit_def, A₀, Finset.min'_singleton, Finset.erase_singleton,
      Finset.empty_union, hnbh_u0]
  have hL1 : lowerExplore G A₀ (1 / 2) 1 =
      ⟨insert (mk1 7) ∅, {mk1 0}, (Finset.univ \ A₀) \ {mk1 0}⟩ := by
    rw [lowerExplore_succ, lowerStep_of_true G (1 / 2) hc0]
    simp only [lowerExplore_zero, upperInit_def, A₀, Finset.min'_singleton, Finset.erase_singleton,
      Finset.empty_union, hnbh_l0]
  have hA1_u : upperActive G A₀ 1 = {mk0 2, mk1 0} := by rw [upperActive_def, hU1]
  have hA1_l : lowerActive G A₀ (1 / 2) 1 = {mk1 0} := by rw [lowerActive_def, hL1]
  have hU1_l : lowerUnexplored G A₀ (1 / 2) 1 = Finset.univ \ {mk1 7, mk1 0} := by
    rw [lowerUnexplored_def, hL1]; ext x; simp [A₀]
  have hc1 : canContinueLower G A₀ (1 / 2) 1 = true := (canContinueLower_eq_true_iff _ _ _ _).mpr
    ⟨by rw [hA1_l]; exact Finset.singleton_nonempty _, fun k ↦ hU1_l ▸
      cut_le_sdiff (Finset.card_pair (mk1_eq_iff.not.mpr (by decide))).le k⟩
  have h1_lt : 1 < lowerStopTime G A₀ (1 / 2) := (lt_lowerStopTime_iff G A₀ (1 / 2) 1).mpr hc1
  have h1_lt_u : 1 < upperStopTime G A₀ := h1_lt.trans_le (lowerStopTime_le_upperStopTime G A₀ _)
  have hmin_u1 : (upperActive G A₀ 1).min' ((lt_upperStopTime_iff G A₀ 1).mp h1_lt_u) = mk0 2 :=
    le_antisymm (Finset.min'_le _ _ (by simp only [hA1_u, Finset.mem_insert, true_or]))
      (Finset.le_min' _ _ (mk0 2) fun y hy ↦ by
        simp only [hA1_u, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> [exact le_rfl; exact
          ((sampleTwoTypeParams.vertex_lt_iff 4 _ _).mpr (Sigma.Lex.left _ _ (by decide))).le])
  have hmin_l1 : (lowerActive G A₀ (1 / 2) 1).min'
      ((canContinueLower_eq_true_iff G A₀ (1 / 2) 1).mp hc1).1 = mk1 0 := by
    simp only [hA1_l, Finset.min'_singleton]
  have hchoice_ne : lowerChosenVertex G A₀ (1 / 2) 1 ≠ upperChosenVertex G A₀ 1 := by
    rw [lowerChosenVertex_of_lt G A₀ (1 / 2) h1_lt, upperChosenVertex_of_lt G A₀ h1_lt_u, hmin_u1,
      ne_eq, Option.some.injEq]; simpa only [hmin_l1] using (mk0_ne_mk1.symm : mk1 0 ≠ mk0 2)
  have hnbh_u1 : (upperUnexplored G A₀ 1).filter (fun y ↦ G.Adj (mk0 2) y) = ∅ := by
    rw [upperUnexplored_def, hU1]; simp only [Finset.filter_eq_empty_iff]
    intro y hy hadj; dsimp only [G] at hadj; rw [adj_w1_iff] at hadj; subst hadj; simp [A₀] at hy
  have hA2_u : upperActive G A₀ 2 = {mk1 0} := by
    rw [upperActive_def, upperExplore_succ,
      congrArg UpperState.A (upperStep_of_nonempty G ((lt_upperStopTime_iff G A₀ 1).mp h1_lt_u))]
    change (upperActive G A₀ 1).erase ((upperActive G A₀ 1).min' _) ∪
      (upperUnexplored G A₀ 1).filter (fun y ↦ G.Adj ((upperActive G A₀ 1).min' _) y) = {mk1 0}
    rw [hmin_u1, hnbh_u1, Finset.union_empty, hA1_u]
    exact Finset.erase_insert (by simp [mk0_ne_mk1])
  have hnbh_l1 : ((lsd4 (lowerUnexplored G A₀ (1 / 2) 1)).filter
      (fun y ↦ G.Adj (mk1 0) y)) = {mk1 1, mk1 2} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, adj_w2_iff, G]
    refine ⟨fun ⟨hy, h⟩ ↦ h.resolve_left fun h0 ↦ ?_, fun h ↦ ?_⟩
    · have hyU := lowerSubsetDelta_subset _ _ hy
      dsimp only [lsd4] at hy; rw [hU1_l, h0] at hyU; simp at hyU
    · rcases h with rfl | rfl <;> exact ⟨mem_lsd4_mk1 (by decide)
        (by rw [hU1_l]; simp [mk1_eq_iff]), by simp⟩
  have hA2_l : lowerActive G A₀ (1 / 2) 2 = {mk1 1, mk1 2} := by
    rw [lowerActive_def, lowerExplore_succ, congrArg UpperState.A (lowerStep_of_true G (1 / 2) hc1)]
    change (lowerActive G A₀ (1 / 2) 1).erase ((lowerActive G A₀ (1 / 2) 1).min' _) ∪
      (lsd4 (lowerUnexplored G A₀ (1 / 2) 1)).filter
        (fun y ↦ G.Adj ((lowerActive G A₀ (1 / 2) 1).min' _) y) = {mk1 1, mk1 2}
    rw [hmin_l1, hnbh_l1, hA1_l, Finset.erase_singleton, Finset.empty_union]
  have hnot_sub : ¬ (lowerActive G A₀ (1 / 2) 2 ⊆ upperActive G A₀ 2) := fun hsub ↦ by
    have hz1 := hsub (x := mk1 1) (by rw [hA2_l]; simp); rw [hA2_u, Finset.mem_singleton] at hz1
    simp [mk1_eq_iff] at hz1
  have hcard_lt : (upperActive G A₀ 2 ∩ ts4 k1).card <
      (lowerActive G A₀ (1 / 2) 2 ∩ ts4 k1).card := by
    dsimp only [ts4]
    have hu_le : (upperActive G A₀ 2 ∩ sampleTwoTypeParams.typeSet 4 k1).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hA2_u]; simp)
    have hl_eq : lowerActive G A₀ (1 / 2) 2 ∩ sampleTwoTypeParams.typeSet 4 k1 =
        {mk1 1, mk1 2} := by
      rw [hA2_l, Finset.inter_eq_left, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(sampleTwoTypeParams.mem_typeSet_iff 4 k1 _).mpr rfl,
        (sampleTwoTypeParams.mem_typeSet_iff 4 k1 _).mpr rfl⟩
    rw [hl_eq, Finset.card_pair (mk1_eq_iff.not.mpr (by decide))]; omega
  exact ⟨h1_lt, hchoice_ne, hnot_sub, hcard_lt⟩

/-- **Erratum**: on `G = ⊤` over `sampleTwoTypeParams.Vertex 4` with
`A₀ = {mkVertex 4 ⟨0, _⟩ ⟨0, _⟩}` and `δ = 1 / 2`, `T_W < τ` and `Â_{T_W}` is nonempty. -/
theorem witness_lowerStopTime_lt_upperStopTime_nonempty_active :
    let G : SimpleGraph (sampleTwoTypeParams.Vertex 4) := ⊤
    let v₀ : sampleTwoTypeParams.Vertex 4 := sampleTwoTypeParams.mkVertex 4
      ⟨0, sampleTwoTypeParams.hm⟩
      ⟨0, by change 0 < ⌊(![1, 2] : Fin 2 → ℝ) 0 * ((4 : ℕ) : ℝ)⌋₊; norm_num⟩
    let A₀ : Finset (sampleTwoTypeParams.Vertex 4) := {v₀}
    lowerStopTime G A₀ (1 / 2) < upperStopTime G A₀ ∧
      (lowerActive G A₀ (1 / 2) (lowerStopTime G A₀ (1 / 2))).Nonempty := by
  classical
  dsimp only
  let G : SimpleGraph V4 := ⊤; let A₀ : Finset _ := {mk0 0}
  change lowerStopTime G A₀ (1 / 2) < upperStopTime G A₀ ∧
    (lowerActive G A₀ (1 / 2) (lowerStopTime G A₀ (1 / 2))).Nonempty
  have hcard_U0 : ((Finset.univ \ A₀) ∩ ts4 k0).card = 3 := by
    dsimp only [ts4]
    rw [show (Finset.univ \ A₀) ∩ sampleTwoTypeParams.typeSet 4 k0 =
      sampleTwoTypeParams.typeSet 4 k0 \ A₀ by ext x; simp; tauto,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((sampleTwoTypeParams.mem_typeSet_iff 4 k0 _).mpr rfl)),
      GraphModelParams.card_typeSet, GraphModelParams.typeCard_def, floor_s0, Finset.card_singleton]
  have hc0 : canContinueLower G A₀ (1 / 2) 0 = true := (canContinueLower_eq_true_iff _ _ _ _).mpr
    ⟨Finset.singleton_nonempty _, cut_le_sdiff (by simp [A₀])⟩
  have h0_lt : 0 < lowerStopTime G A₀ (1 / 2) := (lt_lowerStopTime_iff G A₀ (1 / 2) 0).mpr hc0
  have hnbh : ((lowerSubsetDelta sampleTwoTypeParams 4 (1 / 2) (Finset.univ \ {mk0 0})).filter
      (fun y ↦ G.Adj (mk0 0) y)) = lsd4 (Finset.univ \ {mk0 0}) := by
    ext y; refine ⟨fun h ↦ (Finset.mem_filter.mp h).1, fun hy ↦ Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    dsimp only [lsd4] at hy
    have hyU := lowerSubsetDelta_subset (1 / 2) (Finset.univ \ {mk0 0}) hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hyU
    exact (SimpleGraph.top_adj (mk0 0) y).mpr (Ne.symm hyU)
  have hL1 : lowerExplore G A₀ (1 / 2) 1 = ⟨insert (mk0 0) ∅, lsd4 (Finset.univ \ {mk0 0}),
      (Finset.univ \ {mk0 0}) \ lsd4 (Finset.univ \ {mk0 0})⟩ := by
    rw [lowerExplore_succ, lowerStep_of_true G (1 / 2) hc0]
    simp only [lowerExplore_zero, upperInit_def, A₀, Finset.min'_singleton, Finset.erase_singleton,
      Finset.empty_union, hnbh]
  have hA1_ne : (lowerActive G A₀ (1 / 2) 1).Nonempty := by
    rw [lowerActive_def, hL1, ← Finset.card_pos]
    dsimp only [lsd4]
    have hsub := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := lowerSubsetDelta sampleTwoTypeParams 4 (1 / 2) (Finset.univ \ {mk0 0}))
      (s₂ := ts4 k0))
    dsimp only [ts4] at hsub hcard_U0
    rw [lowerSubsetDelta_inter_typeSet, card_lowerSubsetDeltaType (U := Finset.univ \ {mk0 0})
      (by rw [cut0, hcard_U0]; norm_num), cut0] at hsub
    exact lt_of_lt_of_le (by omega) hsub
  have hc1_false : canContinueLower G A₀ (1 / 2) 1 = false := by
    rw [Bool.eq_false_iff]; intro h
    have h0 := ((canContinueLower_eq_true_iff G A₀ (1 / 2) 1).mp h).2 k0
    rw [lowerUnexplored_def, hL1] at h0; dsimp only [lsd4] at h0
    have hcard_U0' : ((Finset.univ \ {mk0 0}) ∩ sampleTwoTypeParams.typeSet 4 k0).card = 3 :=
      hcard_U0
    rw [show ((Finset.univ \ {mk0 0}) \
          lowerSubsetDelta sampleTwoTypeParams 4 (1 / 2) (Finset.univ \ {mk0 0})) ∩
          sampleTwoTypeParams.typeSet 4 k0 =
        ((Finset.univ \ {mk0 0}) ∩ sampleTwoTypeParams.typeSet 4 k0) \
          lowerSubsetDeltaType sampleTwoTypeParams 4 (1 / 2) (Finset.univ \ {mk0 0}) k0 by
        rw [← lowerSubsetDelta_inter_typeSet]; ext x; simp; tauto,
      Finset.card_sdiff_of_subset (lowerSubsetDeltaType_subset _ _ _), hcard_U0',
      card_lowerSubsetDeltaType (by rw [cut0, hcard_U0']; norm_num), cut0] at h0; omega
  have hTw_eq : lowerStopTime G A₀ (1 / 2) = 1 := by
    have hle := (canContinueLower_eq_false_iff G A₀ (1 / 2) 1).mp hc1_false; omega
  have h1_lt_tau : 1 < upperStopTime G A₀ := by
    rw [lt_upperStopTime_iff]; refine ⟨mk0 1, ?_⟩
    have hA0_ne := (lt_upperStopTime_iff G A₀ 0).mp
      (h0_lt.trans_le (lowerStopTime_le_upperStopTime G A₀ _))
    rw [upperActive_def, upperExplore_succ, upperStep_of_nonempty G hA0_ne]
    simp only [upperExplore_zero, upperInit_def, A₀, Finset.min'_singleton, Finset.mem_union,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    exact Or.inr ⟨mk0_eq_iff.not.mpr (by decide),
      (SimpleGraph.top_adj (mk0 0) (mk0 1)).mpr (mk0_eq_iff.not.mpr (by decide))⟩
  rw [hTw_eq]; exact ⟨h1_lt_tau, hA1_ne⟩

/-! ### 3. Third Derivative of `g(x)` and Comparison near `1⁻` -/

/-- Function `g(x)` from the proof of `\label{lemma: large deviation}`. -/
@[expose] noncomputable def paperG (A B x : ℝ) : ℝ := (A - B) * (1 - x) *
  Real.exp ((A - B) * (1 - x) + 1 - (A - B) * (1 - x) / (1 - Real.exp (-(A - B) * (1 - x))))
/-- Smooth extension `paperG_ext` of `paperG` with `paperG_ext A B 1 = 0`. -/
@[expose] noncomputable def paperG_ext (A B x : ℝ) : ℝ := if x = 1 then 0 else paperG A B x
/-- Definitional unfolding of `paperG`. -/
theorem paperG_def (A B x : ℝ) : paperG A B x = (A - B) * (1 - x) * Real.exp ((A - B) * (1 - x) +
  1 - (A - B) * (1 - x) / (1 - Real.exp (-(A - B) * (1 - x)))) := rfl
/-- Definitional unfolding of `paperG_ext`. -/
theorem paperG_ext_def (A B x : ℝ) :
    paperG_ext A B x = if x = 1 then 0 else paperG A B x := rfl

private noncomputable def kernelEta (u : ℝ) : ℝ := 1 - (Real.expDivSubOne u)⁻¹
private noncomputable def kernelPsi (u : ℝ) : ℝ := Real.exp (kernelEta u)

private lemma paperG_ext_eq_kernel (A B x : ℝ) :
    paperG_ext A B x = ((A - B) * (1 - x)) * kernelPsi ((A - B) * (1 - x)) := by
  by_cases hx : x = 1; · subst hx; simp [paperG_ext_def]
  simp only [paperG_ext_def, hx, ↓reduceIte, paperG_def, kernelPsi, kernelEta, neg_mul]
  set u := (A - B) * (1 - x); by_cases hu : u = 0; · simp [hu]
  have hne := Real.expDivSubOne_ne_zero u
  have h1m : 1 - Real.exp (-u) = Real.exp (-u) * (Real.exp u - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show u + 1 - u / (1 - Real.exp (-u)) = 1 - (Real.expDivSubOne u)⁻¹ by
    rw [h1m, ← Real.mul_expDivSubOne u, Real.exp_neg]
    have := Real.mul_expDivSubOne u; field_simp [hu, hne, (Real.exp_pos u).ne']; linarith]

/-- **Erratum**: `iteratedDeriv 3 (paperG_ext A B) 1` equals
`-(A - B) ^ 3 / 4` for all `A, B : ℝ`. -/
theorem iteratedDeriv_three_paperG_ext (A B : ℝ) :
    iteratedDeriv 3 (paperG_ext A B) 1 = -(A - B) ^ 3 / 4 := by
  have hφ0_cd : ∀ n : ℕ, ContDiff ℝ n Real.expDivSubOne := fun n ↦
    Real.contDiff_expDivSubOne.of_le (by exact_mod_cast le_top)
  have hη_cd : ∀ n : ℕ, ContDiff ℝ n kernelEta := fun n ↦
    contDiff_const.sub ((hφ0_cd n).inv Real.expDivSubOne_ne_zero)
  have hψ_cd : ∀ n : ℕ, ContDiff ℝ n kernelPsi := fun n ↦ Real.contDiff_exp.comp (hη_cd n)
  have hφ0_2 : iteratedDeriv 2 Real.expDivSubOne 0 = 1 / 3 := by
    have hm := iteratedDeriv_fun_mul (n := 3) (x := (0 : ℝ)) contDiffAt_id (hφ0_cd 3).contDiffAt
    have hexp3 : iteratedDeriv 3 (fun u : ℝ ↦ Real.exp u - 1) 0 = 1 := by
      rw [iteratedDeriv_fun_sub Real.contDiff_exp.contDiffAt contDiffAt_const, iteratedDeriv_const,
        show Real.exp = fun u : ℝ ↦ Real.exp (1 * u) by ext; simp, iteratedDeriv_exp_const_mul]
      norm_num
    rw [show (fun u : ℝ ↦ id u * Real.expDivSubOne u) = fun u ↦ Real.exp u - 1 from
        funext Real.mul_expDivSubOne, hexp3] at hm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_id, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceSub, mul_zero, zero_mul, zero_add] at hm
    norm_num at hm; linarith
  have hprod : (fun u : ℝ ↦ Real.expDivSubOne u * kernelEta u) =
      fun u ↦ Real.expDivSubOne u - 1 := funext fun u ↦ by
    simp [kernelEta, mul_sub, Real.expDivSubOne_ne_zero]
  have hη0 : kernelEta 0 = 0 := by simp [kernelEta]
  have hη1 : deriv kernelEta 0 = 1 / 2 := by
    have hm := iteratedDeriv_fun_mul (n := 1) (x := (0 : ℝ))
      (hφ0_cd 1).contDiffAt (hη_cd 1).contDiffAt
    rw [hprod, iteratedDeriv_fun_sub (hφ0_cd 1).contDiffAt contDiffAt_const, iteratedDeriv_const]
      at hm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ↓reduceIte, one_ne_zero, sub_zero,
      Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, Real.expDivSubOne_zero,
      Real.deriv_expDivSubOne_zero, hη0, zero_add] at hm; norm_num at hm; linarith
  have hη2 : iteratedDeriv 2 kernelEta 0 = -(1 / 6) := by
    have hm := iteratedDeriv_fun_mul (n := 2) (x := (0 : ℝ))
      (hφ0_cd 2).contDiffAt (hη_cd 2).contDiffAt
    rw [hprod, iteratedDeriv_fun_sub (hφ0_cd 2).contDiffAt contDiffAt_const, iteratedDeriv_const]
      at hm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ↓reduceIte, OfNat.ofNat_ne_zero,
      sub_zero, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, iteratedDeriv_zero, iteratedDeriv_one,
      Real.expDivSubOne_zero, Real.deriv_expDivSubOne_zero, hφ0_2, hη0, hη1, zero_add] at hm
    norm_num at hm; linarith
  have hψ2 : iteratedDeriv 2 kernelPsi 0 = 1 / 12 := by
    have hψ_d : ∀ u, HasDerivAt kernelPsi (kernelPsi u * deriv kernelEta u) u := fun u ↦
      (Real.hasDerivAt_exp (kernelEta u)).comp u ((hη_cd 1).differentiable one_ne_zero u).hasDerivAt
    have hd2 : HasDerivAt (fun u ↦ kernelPsi u * deriv kernelEta u)
        (kernelPsi 0 * deriv kernelEta 0 * deriv kernelEta 0 +
          kernelPsi 0 * deriv (deriv kernelEta) 0) 0 := (hψ_d 0).mul
      (((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp
        (hη_cd 2)).2.2.differentiable one_ne_zero 0).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (fun u ↦ (hψ_d u).deriv), hd2.deriv,
      show deriv (deriv kernelEta) 0 = iteratedDeriv 2 kernelEta 0 by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show kernelPsi 0 = 1 by simp [kernelPsi, hη0], hη1, hη2]; norm_num
  let φ : ℝ → ℝ := fun u ↦ id u * kernelPsi u
  have hφ3 : iteratedDeriv 3 φ 0 = 1 / 4 := by
    rw [iteratedDeriv_fun_mul (n := 3) (x := (0 : ℝ)) contDiffAt_id (hψ_cd 3).contDiffAt]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_id, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceSub, mul_zero, zero_mul, zero_add, hψ2]; norm_num
  have hshift : (fun y ↦ paperG_ext A B (1 + y)) = fun y ↦ φ (-(A - B) * y) := by
    ext y; rw [paperG_ext_eq_kernel]; dsimp only [φ]
    rw [show (A - B) * (1 - (1 + y)) = -(A - B) * y by ring]; rfl
  have h1 := (congrFun
    (iteratedDeriv_comp_const_add (n := 3) (f := paperG_ext A B) (s := 1)) 0).symm
  rw [show iteratedDeriv 3 (paperG_ext A B) 1 = iteratedDeriv 3 (fun y ↦ paperG_ext A B (1 + y)) 0
      by simpa using h1, hshift,
    congrFun (iteratedDeriv_comp_const_mul (contDiff_id.mul (hψ_cd 3)) (-(A - B))) 0, mul_zero,
    hφ3]; ring

/-- At `A = 2, B = 0`, `iteratedDeriv 3 (paperG_ext 2 0) 1 = -2 ≠ -8 = -(2 - 0)^3`, and on
`(0, 1)`, `0 < g(x) < exp (2 * (1 - x)) - 1`, so the ratio `h(x) / g(x)` exceeds `1`. -/
theorem witness_paperG_thirdDeriv_and_ratio_exceeds_one :
    iteratedDeriv 3 (paperG_ext 2 0) 1 = -2 ∧
      iteratedDeriv 3 (paperG_ext 2 0) 1 ≠ -((2 - 0 : ℝ) ^ 3) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ Set.Ioo (1 - δ) 1,
        0 < paperG 2 0 x ∧ paperG 2 0 x < Real.exp (2 * (1 - x)) - 1 ∧
          1 < (Real.exp (2 * (1 - x)) - 1) / paperG 2 0 x := by
  have hg3 : iteratedDeriv 3 (paperG_ext 2 0) 1 = -2 := by
    rw [iteratedDeriv_three_paperG_ext]; norm_num
  refine ⟨hg3, by rw [hg3]; norm_num, 1, zero_lt_one, fun x hx ↦ ?_⟩
  set u := 2 * (1 - x); have hu : 0 < u := by linarith [hx.2]
  set t := Real.expDivSubOne u
  have ht1 : 1 < t := by simpa [t] using Real.strictMono_expDivSubOne hu
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < t))
    fun h ↦ by have := inv_injective (h.trans inv_one.symm); linarith
  rw [Real.log_inv] at hlog
  have hexp_lt : Real.exp (1 - t⁻¹) < t :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
  have hg_eq : paperG 2 0 x = u * Real.exp (1 - t⁻¹) := by
    have hke := paperG_ext_eq_kernel 2 0 x
    simp only [paperG_ext_def, hx.2.ne, ↓reduceIte, kernelPsi, kernelEta] at hke; simpa [u, t]
      using hke
  have hg_pos : 0 < paperG 2 0 x := by rw [hg_eq]; exact mul_pos hu (Real.exp_pos _)
  have hg_lt : paperG 2 0 x < Real.exp (2 * (1 - x)) - 1 := by
    rw [hg_eq, ← Real.mul_expDivSubOne u]; exact mul_lt_mul_of_pos_left hexp_lt hu
  exact ⟨hg_pos, hg_lt, (one_lt_div hg_pos).mpr hg_lt⟩

/-! ### 4. Exponent Discrepancy (`t^(2δ')` vs. `t^(1/2 + δ')`) -/

/-- **Erratum**: for every `t > 1` and `δ' < 1 / 2`,
`t ^ (2 * δ') < t ^ (1 / 2 + δ')`, instantiated at `t = 4, δ' = 1 / 4` (`2 < 4 ^ (3 / 4)`). -/
theorem witness_exponent_strictly_smaller :
    (∀ t δ' : ℝ, 1 < t → δ' < 1 / 2 → t ^ (2 * δ') < t ^ (1 / 2 + δ')) ∧
      ((4 : ℝ) ^ (2 * (1 / 4 : ℝ)) = 2 ∧ (2 : ℝ) < (4 : ℝ) ^ (1 / 2 + 1 / 4 : ℝ)) := by
  have hgen : ∀ t δ' : ℝ, 1 < t → δ' < 1 / 2 → t ^ (2 * δ') < t ^ (1 / 2 + δ') :=
    fun t δ' ht hδ ↦ Real.rpow_lt_rpow_of_exponent_lt ht (by linarith)
  have hval : (4 : ℝ) ^ (2 * (1 / 4 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hgen, hval, hval.symm.trans_lt (hgen 4 (1 / 4) (by norm_num) (by norm_num))⟩

/-! ### 5. Missing Minus Sign in Upper-Tail Exponent -/

/-- **Erratum**: on `sampleTwoTypeParams` with `y = 2`,
`μ = sampleTwoTypeParams.perronRoot`, `lam = 2`, `δ = 1 / 2`, `U = sampleTwoTypeParams.uMax`, and
`t = 1`, `1 < exp (+gammaRate 2 * μ * lam * (1 - δ) * U * t)`, whereas the true bound has
`exp (-gammaRate 2 * μ * lam * (1 - δ) * U * t) < 1`. -/
theorem witness_missing_minus_sign_upper_tail :
    let μ := sampleTwoTypeParams.perronRoot; let lam : ℝ := 2; let δ : ℝ := 1 / 2
    let U := sampleTwoTypeParams.uMax; let t : ℝ := 1
    1 < Real.exp (gammaRate 2 * μ * lam * (1 - δ) * U * t) ∧
      Real.exp (-(gammaRate 2 * μ * lam * (1 - δ) * U * t)) < 1 := by
  have hgamma := gammaRate_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hmu := perronRoot_pos_sampleTwoTypeParams; have hU := sampleTwoTypeParams.uMax_pos
  have hpos : 0 < gammaRate 2 * sampleTwoTypeParams.perronRoot * 2 * (1 - 1 / 2) *
      sampleTwoTypeParams.uMax * 1 := by positivity
  exact ⟨Real.one_lt_exp_iff.mpr hpos, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)⟩

/-! ### 6. Multi-Block Index Typo and Implicit `0 ≤ p'(n)` -/

/-- **Erratum**: writing `∑_{j=1}^i m_i` instead of `∑_{j=1}^i m_j`
gives `4 ≠ 3` on `m = ![1, 2]` at `i = 1`. -/
theorem witness_multiBlock_index_typo :
    let m : Fin 2 → ℕ := ![1, 2]
    (∑ _j ∈ Finset.Iic (1 : Fin 2), m 1) = 4 ∧ (∑ j ∈ Finset.Iic (1 : Fin 2), m j) = 3 ∧
      (∑ _j ∈ Finset.Iic (1 : Fin 2), m 1) ≠ ∑ j ∈ Finset.Iic (1 : Fin 2), m j := by
  dsimp only; rw [show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.sum_pair (by decide)]
  norm_num

/-- **Totalization guard check**: without `0 ≤ p'(n)`,
`p' n = -(n : ℝ)⁻¹` and `p n = log n / n` satisfy `p'(n) / p(n) → 0` and `n^2 * |p'(n)| → ∞`
(`n^2 * p'(n) → -∞`), yet `sampleTwoBlockParams.measure p p' n` is disconnected a.s. for every
`n ≥ 1` under `clampedProb`. (Standing asymptotics in the paper are nonnegative.) -/
theorem witness_negative_crossBlock_prob :
    let p : ℕ → ℝ := fun n ↦ Real.log n / n; let p' : ℕ → ℝ := fun n ↦ -(n : ℝ)⁻¹
    Tendsto (fun n ↦ p' n / p n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |p' n|) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop atBot ∧
      (∀ n : ℕ, 1 ≤ n → p' n < 0 ∧ ∀ d : ℝ, 0 ≤ d → clampedProb (d * p' n) = 0) ∧
      ∀ n : ℕ, 1 ≤ n → (sampleTwoBlockParams.measure p p' n).real
        {G : SimpleGraph (sampleTwoBlockParams.Vertex n) | ¬ G.Connected} = 1 := by
  classical
  let p : ℕ → ℝ := fun n ↦ Real.log n / n; let p' : ℕ → ℝ := fun n ↦ -(n : ℝ)⁻¹
  have hdiv_lim : Tendsto (fun n ↦ p' n / p n) atTop (𝓝 0) := by
    simpa only [neg_zero] using ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).neg).congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
      simp only [p, p', Function.comp_apply]; field_simp [hn0, hlog])
  have habs_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * |p' n|) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [p', abs_neg, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n))]
    field_simp [hn0]
  have hneg_bot : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop atBot := by
    refine (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [p', Function.comp_apply]; field_simp [hn0]
  have hneg_clamp : ∀ n : ℕ, 1 ≤ n →
      p' n < 0 ∧ ∀ d : ℝ, 0 ≤ d → clampedProb (d * p' n) = 0 := fun n hn ↦ by
    have hp'_neg : p' n < 0 := neg_neg_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    refine ⟨hp'_neg, fun d hd ↦ Subtype.ext ?_⟩
    rw [clampedProb_def]; have hdp := mul_nonpos_of_nonneg_of_nonpos hd hp'_neg.le
    simp [min_eq_left (hdp.trans zero_le_one), max_eq_left hdp]
  have hdisconn : ∀ n : ℕ, 1 ≤ n → (sampleTwoBlockParams.measure p p' n).real
      {G : SimpleGraph (sampleTwoBlockParams.Vertex n) | ¬ G.Connected} = 1 := fun n hn ↦ by
    have h0_card : 0 < ⌊sampleTwoTypeParams.a k0 * (n : ℝ)⌋₊ := Nat.floor_pos.mpr (by
      change 1 ≤ (![1, 2] : Fin 2 → ℝ) 0 * (n : ℝ); norm_num; exact_mod_cast hn)
    let x0 : sampleTwoBlockParams.Vertex n := sampleTwoBlockParams.mkVertex n
      ⟨0, sampleTwoBlockParams.hr⟩ (sampleTwoTypeParams.mkVertex n k0 ⟨0, h0_card⟩)
    let x1 : sampleTwoBlockParams.Vertex n := sampleTwoBlockParams.mkVertex n
      ⟨1, by decide⟩ (sampleTwoTypeParams.mkVertex n k0 ⟨0, h0_card⟩)
    let E : Finset (Sym2 (sampleTwoBlockParams.Vertex n)) :=
      Finset.univ.filter fun f ↦ ∃ a b, f = s(a, b) ∧ a.block = b.block
    have hzero : ∀ e : Sym2 (sampleTwoBlockParams.Vertex n), ¬ e.IsDiag → e ∉ E →
        sampleTwoBlockParams.edgeProb (p n) (p' n) n e = 0 := fun e _ he ↦ by
      induction e using Sym2.ind with | _ u v =>
      have huv : u.block ≠ v.block := fun hb ↦
        he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, rfl, hb⟩)
      obtain ⟨i, a, rfl⟩ : ∃ i a, u = sampleTwoBlockParams.mkVertex n i a := ⟨u.1, u.2, rfl⟩
      obtain ⟨j, b, rfl⟩ : ∃ j b, v = sampleTwoBlockParams.mkVertex n j b := ⟨v.1, v.2, rfl⟩
      simp only [MultiBlockParams.vertexBlock_mk] at huv
      rw [MultiBlockParams.edgeProb_mk_ne _ _ _ _ huv]
      exact (hneg_clamp n hn).2 _ (sampleTwoBlockParams.hd_nonneg i j _ _)
    have hae : ∀ᵐ G ∂(sampleTwoBlockParams.measure p p' n), ¬ G.Connected := by
      rw [MultiBlockParams.measure_def]
      filter_upwards [SimpleGraph.ae_edgeSet_subset_inhomogeneousRandomMeasure hzero] with
        G hG hconn
      obtain ⟨w⟩ := hconn.preconnected x0 x1
      have hblk : ∀ {u v : sampleTwoBlockParams.Vertex n}, G.Walk u v → u.block = v.block := by
        intro u v pw; induction pw with
        | nil => rfl
        | @cons a b c hab _ ih =>
          obtain ⟨_, x, y, hxy, hxy_blk⟩ := Finset.mem_filter.mp
            (hG s(a, b) ((SimpleGraph.mem_edgeSet G).mpr hab))
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact hxy_blk.trans ih; exact hxy_blk.symm.trans ih]
      have h01 : (⟨0, sampleTwoBlockParams.hr⟩ : Fin sampleTwoBlockParams.r) = ⟨1, by decide⟩ :=
        hblk w
      exact absurd h01 (by decide)
    let S : Set (SimpleGraph (sampleTwoBlockParams.Vertex n)) := {G | ¬ G.Connected}
    have hadd := measureReal_add_measureReal_compl
      (μ := sampleTwoBlockParams.measure p p' n) (Set.toFinite S).measurableSet
    have hcompl0 : (sampleTwoBlockParams.measure p p' n).real Sᶜ = 0 := by
      change (sampleTwoBlockParams.measure p p' n).real {G | ¬ ¬ G.Connected} = 0
      rw [Measure.real, ae_iff.mp hae]; simp
    have huniv : (sampleTwoBlockParams.measure p p' n).real Set.univ = 1 := by simp [Measure.real]
    linarith
  exact ⟨hdiv_lim, habs_top, hneg_bot, hneg_clamp, hdisconn⟩

/-- **Erratum (`\label{main thm: connectivity 2}` (i))**: when `r = 1`, all assumptions of
`\label{main thm: connectivity 2}` (`IsConnectedBlocks`, `IsConnectedBlockGraph`,
`p'(n) = o(p(n))`, `0 ≤ p'(n)`, and `n^2 p'(n) = o(1)`) hold for `Q` over `sampleTwoTypeParams`
with `α = 1`, `p(n) = log n / n`, `p'(n) = 0`, yet `Q.measure p p'` is connected w.h.p. and
therefore not disconnected w.h.p., proving `2 ≤ Q.r` is necessary. -/
theorem witness_singleBlock_connected_when_crossProb_zero :
    let Q : MultiBlockParams :=
      { r := 1
        hr := zero_lt_one
        blocks := fun _ ↦ sampleTwoTypeParams
        d := fun _ _ ↦ 0
        hd_symm := fun _ _ _ _ ↦ rfl
        hd_nonneg := fun _ _ _ _ ↦ le_rfl }
    let p : ℕ → ℝ := fun n ↦ (1 : ℝ) * Real.log n / n
    let p' : ℕ → ℝ := fun _ ↦ 0
    Q.r = 1 ∧ Q.IsConnectedBlocks ∧ Q.IsConnectedBlockGraph ∧
      (∀ (i : Fin Q.r) (k : Fin (Q.blocks i).m), 1 < (1 : ℝ) * (Q.blocks i).bVec k) ∧
      Tendsto (fun n ↦ p' n / p n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p' n) atTop (𝓝 0) ∧
      Whp (Q.measure p p') (fun _ ↦ {G | G.Connected}) ∧
      ¬ Whp (Q.measure p p') (fun _ ↦ {G | ¬ G.Connected}) := by
  classical
  let Q : MultiBlockParams :=
    { r := 1
      hr := zero_lt_one
      blocks := fun _ ↦ sampleTwoTypeParams
      d := fun _ _ ↦ 0
      hd_symm := fun _ _ _ _ ↦ rfl
      hd_nonneg := fun _ _ _ _ ↦ le_rfl }
  let p : ℕ → ℝ := fun n ↦ (1 : ℝ) * Real.log n / n
  let p' : ℕ → ℝ := fun _ ↦ 0
  have hblocks : Q.IsConnectedBlocks := fun _ ↦ isConnectedCollapsed_sampleTwoTypeParams
  have hbg : Q.IsConnectedBlockGraph := by
    have : Nonempty (Fin Q.r) := Q.nonempty_fin
    refine ⟨fun i j ↦ ?_⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
  have hb0 : sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩ = 2 := by
    rw [GraphModelParams.bVec_def]
    change ∑ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 0 l = 2
    simp [Fin.sum_univ_two]
  have hb1 : sampleTwoTypeParams.bVec ⟨1, by decide⟩ = 3 := by
    rw [GraphModelParams.bVec_def]
    change ∑ l : Fin 2, (![1, 2] : Fin 2 → ℝ) l * ![![0, 1], ![1, 1]] 1 l = 3
    simp [Fin.sum_univ_two]; norm_num
  have hsup : ∀ (i : Fin Q.r) (k : Fin (Q.blocks i).m), 1 < (1 : ℝ) * (Q.blocks i).bVec k := by
    intro i k; dsimp only [Q] at k ⊢
    fin_cases k
    · change (1 : ℝ) < 1 * sampleTwoTypeParams.bVec ⟨0, sampleTwoTypeParams.hm⟩; linarith [hb0]
    · change (1 : ℝ) < 1 * sampleTwoTypeParams.bVec ⟨1, by decide⟩; linarith [hb1]
  have hb_min : 1 < (1 : ℝ) * sampleTwoTypeParams.bMin := by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' sampleTwoTypeParams.univ_nonempty
      sampleTwoTypeParams.bVec
    rw [GraphModelParams.bMin_def, hk0]
    exact hsup ⟨0, Q.hr⟩ k0
  have hconn_whp : Whp (Q.measure p p') (fun _ ↦ {G | G.Connected}) := by
    let i0 : Fin Q.r := ⟨0, Q.hr⟩
    have h1 := main_thm_connectivity_1_supercritical sampleTwoTypeParams
      isConnectedCollapsed_sampleTwoTypeParams hb_min
    have hcomap : Whp (Q.measure p p') fun n ↦
        {G : SimpleGraph (Q.Vertex n) | (G.comap (Q.mkVertex n i0)).Connected} := by
      rw [whp_def] at h1 ⊢
      refine h1.congr fun n ↦ ?_
      rw [← multiBlock_map_comap_block Q p p' n i0, measureReal_def, measureReal_def,
        Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet]
      rfl
    refine hcomap.mono (Eventually.of_forall fun n G hG ↦ ?_)
    have hne : Nonempty (Q.Vertex n) := hG.nonempty.map (Q.mkVertex n i0)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨i, x, rfl⟩ : ∃ i x, u = Q.mkVertex n i x := ⟨u.1, u.2, rfl⟩
    obtain ⟨j, y, rfl⟩ : ∃ j y, v = Q.mkVertex n j y := ⟨v.1, v.2, rfl⟩
    obtain rfl : i = i0 := Fin.eq_zero i
    obtain rfl : j = i0 := Fin.eq_zero j
    exact (hG.preconnected x y).map ⟨Q.mkVertex n i0, fun h ↦ h⟩
  have hnot_dis : ¬ Whp (Q.measure p p') (fun _ ↦ {G | ¬ G.Connected}) := by
    intro hdis
    have h0 := (whp_iff_compl_tendsto_zero (Q.measure p p') (fun _ ↦ {G | G.Connected})
      (fun _ ↦ (Set.toFinite _).measurableSet)).mp hconn_whp
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hdis h0
    norm_num at h10
  exact ⟨rfl, hblocks, hbg, hsup, by simp, by simp, hconn_whp, hnot_dis⟩

end Papers.arxiv_2411_02898
