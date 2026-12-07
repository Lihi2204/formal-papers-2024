module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.HeckelCoupling

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Percolation.ThinningSprinkling
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sprinkling Coupling, Smooth Probability Telescoping, and Degree Control

This module formalizes the edge-sprinkling coupling connecting `maxTriangleMatchingSize` in
`G(Fin n', q(n))` and `G(Fin n', q(n'))` (`n' = nextVertCount ε q n`) for smooth probability
sequences `q` (`arXiv:2405.13914v2`, Section 7.2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.13914».maxDeg`, `Papers.«arxiv-2405.13914».newTriangleNum`: classical maximum
  degree and new-triangle count under sprinkling `H ⊔ G'`.
- `Papers.«arxiv-2405.13914».integral_newTriangleNum_binomialRandom_le`,
  `Papers.«arxiv-2405.13914».whpBinomialRandom_newTriangleNum_le`: expectation and high-probability
  upper bounds on new triangles under sprinkling.
- `Papers.«arxiv-2405.13914».sub_nextVertCount_isLittleO_of_isSmoothProb`,
  `Papers.«arxiv-2405.13914».tendsto_div_nextVertCount_one_of_isSmoothProb`: multi-step smooth
  probability difference and ratio estimates across `[n, nextVertCount ε q n]`.
- `Papers.«arxiv-2405.13914».tendsto_binomialRandom_nextVertCount_maxDegree_le`: high-probability
  maximum-degree bound `2 n q(n)` on `G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))`.
- `Papers.«arxiv-2405.13914».exists_isCoupling_sprinkling_nextVertCount`: monotone/sprinkling
  coupling between `G(Fin n', q(n))` and `G(Fin n', q(n'))`.

## Source correspondence

- Section 7 (`\label{section6}`, `\label{lem:coupling2}`, `\label{eq:coupling2}`):
  `exists_isCoupling_sprinkling_nextVertCount`.
- Subsection 7.2 (`\label{sec:pf:lem:coupling2}`, `\label{lem:DeltaH}`, `\label{eq:qn-qn'}`,
  `\label{eq:qn-qn':cor}`, `\label{obs:dGnq}`): `newTriangleNum`,
  `integral_newTriangleNum_binomialRandom_le`, `whpBinomialRandom_newTriangleNum_le`,
  `sub_nextVertCount_isLittleO_of_isSmoothProb`, `tendsto_div_nextVertCount_one_of_isSmoothProb`,
  `tendsto_binomialRandom_nextVertCount_maxDegree_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Classical maximum degree and new triangles under random sprinkling -/

/-- Classical `ℕ`-valued maximum degree of a finite simple graph `G`, requiring no `DecidableRel`
instance on `G.Adj`. -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.maxDegree

/-- Unfolding lemma equating `maxDeg G` to `G.maxDegree`. -/
@[simp, grind =]
theorem maxDeg_eq_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDeg G = G.maxDegree := by classical unfold maxDeg; convert rfl

/-- Number of triangles (`3`-cliques) in `H ⊔ G'` that are not already triangles in `H`. -/
noncomputable def newTriangleNum {V : Type*} [Fintype V] (H G' : SimpleGraph V) : ℕ := by
  classical exact #((H ⊔ G').cliqueFinset 3 \ H.cliqueFinset 3)

/-- Unfolding lemma for `newTriangleNum`. -/
theorem newTriangleNum_def {V : Type*} [Fintype V] [DecidableEq V]
    (H G' : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (H ⊔ G').Adj] :
    newTriangleNum H G' = #((H ⊔ G').cliqueFinset 3 \ H.cliqueFinset 3) := by
  classical unfold newTriangleNum; convert rfl

/-- Sprinkling the edgeless graph `⊥` creates zero new triangles. -/
@[simp, grind =]
theorem newTriangleNum_bot_right {V : Type*} [Fintype V] (H : SimpleGraph V) :
    newTriangleNum H ⊥ = 0 := by classical rw [newTriangleNum_def]; simp

/-- Pointwise bound `s(H ⊔ G') ≤ s(H) + newTriangleNum H G'`. -/
theorem maxTriangleMatchingSize_sup_le_add_newTriangleNum {V : Type*} [Fintype V]
    (H G' : SimpleGraph V) :
    maxTriangleMatchingSize (H ⊔ G') ≤ maxTriangleMatchingSize H + newTriangleNum H G' := by
  classical rw [newTriangleNum_def]; exact maxTriangleMatchingSize_le_add_card_sdiff

private lemma finsetCliqueGraph_le_sup_iff {V : Type*} {T : Finset V} {H G' : SimpleGraph V} :
    finsetCliqueGraph T ≤ H ⊔ G' ↔ finsetCliqueGraph T \ H ≤ G' := by
  refine ⟨fun h u v hadj ↦ ?_, fun h u v hadj ↦ ?_⟩
  · rw [sdiff_adj] at hadj; exact ((sup_adj H G' u v).mp (h hadj.1)).resolve_left hadj.2
  · rw [sup_adj]; by_cases hH : H.Adj u v
    · exact Or.inl hH
    · exact Or.inr (h ((sdiff_adj _ H u v).mpr ⟨hadj, hH⟩))

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = (√x) ^ 3 := by
  nth_rw 1 [← Real.sq_sqrt hx]
  rw [← rpow_natCast (√x), ← rpow_mul (Real.sqrt_nonneg x),
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

private lemma card_filter_sdiff_two_le (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    #((((Finset.univ : Finset (Fin n)).powersetCard 3 \ H.cliqueFinset 3).filter
      fun T ↦ (finsetCliqueGraph T \ H).edgeSet.ncard = 2)) ≤ n ^ 2 * H.maxDegree := by
  let E1 : Finset ((Fin n × Fin n) × Fin n) :=
    (Finset.univ.biUnion fun u : Fin n ↦ (H.neighborFinset u).image (fun v ↦ (u, v))) ×ˢ
      Finset.univ
  have hsub2 : (((Finset.univ : Finset (Fin n)).powersetCard 3 \ H.cliqueFinset 3).filter
      fun T ↦ (finsetCliqueGraph T \ H).edgeSet.ncard = 2) ⊆
      E1.image (fun p ↦ ({p.1.1, p.1.2, p.2} : Finset (Fin n))) := fun T hT ↦ by
    obtain ⟨hTW, hr2⟩ := Finset.mem_filter.mp hT
    have hT3 : #T = 3 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hTW).1).2
    have hnot_sub : ¬ (finsetCliqueGraph T).edgeSet ⊆ (finsetCliqueGraph T \ H).edgeSet :=
      fun hsub_e ↦ by
        have hle := Set.ncard_le_ncard hsub_e (Set.toFinite _)
        rw [edgeSet_finsetCliqueGraph_ncard, hT3, show (3 : ℕ).choose 2 = 3 by decide] at hle
        omega
    obtain ⟨e, heT, henot⟩ := Set.not_subset.mp hnot_sub
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, huT, hvT⟩ := (finsetCliqueGraph_adj T u v).mp ((mem_edgeSet _).mp heT)
    have hHuv : H.Adj u v := by
      by_contra hna
      exact henot ((mem_edgeSet _).mpr
        ((sdiff_adj _ H u v).mpr ⟨(finsetCliqueGraph_adj T u v).mpr ⟨huv, huT, hvT⟩, hna⟩))
    have hsub_uv : ({u, v} : Finset (Fin n)) ⊆ T :=
      Finset.insert_subset huT (Finset.singleton_subset_iff.mpr hvT)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hsub_uv, hT3, Finset.card_pair huv]; omega)
    obtain ⟨hwT, hw_not⟩ := Finset.mem_sdiff.mp hw
    have hTeq : ({u, v, w} : Finset (Fin n)) = T := by
      rw [← show insert w ({u, v} : Finset (Fin n)) = {u, v, w} by
        ext z; simp [or_left_comm, or_comm]]
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hwT hsub_uv)
        (by rw [hT3, Finset.card_insert_of_notMem hw_not, Finset.card_pair huv])
    exact Finset.mem_image.mpr ⟨((u, v), w), Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_image.mpr ⟨v, (H.mem_neighborFinset u v).mpr hHuv, rfl⟩⟩,
        Finset.mem_univ w⟩, hTeq⟩
  have hcard_E1 : #E1 ≤ n ^ 2 * H.maxDegree := by
    rw [Finset.card_product, Finset.card_fin]
    have hbi : #(Finset.univ.biUnion fun u : Fin n ↦
        (H.neighborFinset u).image (fun v ↦ (u, v))) ≤ n * H.maxDegree :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ ↦
        Finset.card_image_le.trans (H.degree_le_maxDegree u)).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]))
    exact (Nat.mul_le_mul_right n hbi).trans_eq (by ring)
  exact (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans hcard_E1)

/-- **Expected new-triangle bound under sprinkling**: for any deterministic graph
`H : SimpleGraph (Fin n)` with `(maxDeg H : ℝ) ≤ d` and any `x : unitInterval`,
`𝔼_{G' ~ G(Fin n, x)}[newTriangleNum H G'] ≤ C(n, 3) x³ + n² d x² + n d² x`. -/
theorem integral_newTriangleNum_binomialRandom_le (n : ℕ) (H : SimpleGraph (Fin n))
    {d : ℝ} (hdeg : (maxDeg H : ℝ) ≤ d) (x : unitInterval) :
    ∫ G' : SimpleGraph (Fin n), (newTriangleNum H G' : ℝ) ∂G(Fin n, x) ≤
      (n.choose 3 : ℝ) * (x : ℝ) ^ 3 + (n : ℝ) ^ 2 * d * (x : ℝ) ^ 2 +
        (n : ℝ) * d ^ 2 * (x : ℝ) := by
  classical
  rw [maxDeg_eq_maxDegree] at hdeg
  let U := (Finset.univ : Finset (Fin n)).powersetCard 3
  let W := U \ H.cliqueFinset 3
  let r (T : Finset (Fin n)) : ℕ := (finsetCliqueGraph T \ H).edgeSet.ncard
  let ind (T : Finset (Fin n)) : SimpleGraph (Fin n) → ℝ :=
    ({G'' : SimpleGraph (Fin n) | finsetCliqueGraph T \ H ≤ G''} : Set _).indicator fun _ ↦ 1
  have hfun : (fun G' : SimpleGraph (Fin n) ↦ (newTriangleNum H G' : ℝ)) =
      fun G' ↦ ∑ T ∈ W, ind T G' := by
    ext G'; rw [newTriangleNum_def]
    have hfilt : W.filter (fun T ↦ finsetCliqueGraph T \ H ≤ G') =
        (H ⊔ G').cliqueFinset 3 \ H.cliqueFinset 3 := by
      ext T; simp only [Finset.mem_filter, W, U, Finset.mem_sdiff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, mem_cliqueFinset_iff, isNClique_iff,
        ← finsetCliqueGraph_le_iff, finsetCliqueGraph_le_sup_iff]; tauto
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : finsetCliqueGraph T \ H ≤ G' <;>
      simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, hT, ↓reduceIte, Nat.cast_one,
        Nat.cast_zero]
  have hint_eq : ∫ G' : SimpleGraph (Fin n), (newTriangleNum H G' : ℝ) ∂G(Fin n, x) =
      ∑ T ∈ W, (x : ℝ) ^ r T := by
    have hsum : ∀ S : Finset (Finset (Fin n)),
        (∫ G', (∑ T ∈ S, ind T G') ∂G(Fin n, x)) = ∑ T ∈ S, ∫ G', ind T G' ∂G(Fin n, x) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
    rw [hfun, hsum W]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      binomialRandom_real_le (H := finsetCliqueGraph T \ H) x (Set.toFinite _)]
  rw [hint_eq]
  have hr_range : ∀ T ∈ W, r T ∈ ({1, 2, 3} : Finset ℕ) := fun T hTW ↦ by
    obtain ⟨hTU, hTnotH⟩ := Finset.mem_sdiff.mp hTW
    have hT3 := (Finset.mem_powersetCard.mp hTU).2
    have hle3 : r T ≤ 3 :=
      (Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr sdiff_le) (Set.toFinite _)).trans_eq
        (by rw [edgeSet_finsetCliqueGraph_ncard, hT3]; decide)
    have hge1 : 1 ≤ r T := by
      by_contra h0; dsimp only [r] at h0
      have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega :
        (finsetCliqueGraph T \ H).edgeSet.ncard = 0)
      have hleH : finsetCliqueGraph T ≤ H := fun u v hadj ↦ by
        by_contra hna
        have hm : s(u, v) ∈ (finsetCliqueGraph T \ H).edgeSet :=
          (mem_edgeSet _).mpr ((sdiff_adj _ H u v).mpr ⟨hadj, hna⟩)
        rw [hemp] at hm; exact hm
      exact hTnotH (H.mem_cliqueFinset_iff.mpr ⟨finsetCliqueGraph_le_iff.mp hleH, hT3⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hr_range (fun T ↦ (x : ℝ) ^ r T)]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  have hterm3 : ∑ T ∈ W.filter (fun T ↦ r T = 3), (x : ℝ) ^ r T ≤
      (n.choose 3 : ℝ) * (x : ℝ) ^ 3 := by
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcard : #(W.filter (fun T ↦ r T = 3)) ≤ n.choose 3 :=
      (Finset.card_le_card ((Finset.filter_subset _ W).trans Finset.sdiff_subset)).trans_eq
        (by rw [Finset.card_powersetCard, Finset.card_fin])
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg x.2.1 3)
  have hterm2 : ∑ T ∈ W.filter (fun T ↦ r T = 2), (x : ℝ) ^ r T ≤
      (n : ℝ) ^ 2 * d * (x : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
      Finset.sum_const, nsmul_eq_mul]
    have hnat := card_filter_sdiff_two_le n H
    exact mul_le_mul_of_nonneg_right
      ((by exact_mod_cast hnat : _ ≤ (n : ℝ) ^ 2 * (H.maxDegree : ℝ)).trans
        (mul_le_mul_of_nonneg_left hdeg (sq_nonneg _))) (sq_nonneg _)
  have hterm1 : ∑ T ∈ W.filter (fun T ↦ r T = 1), (x : ℝ) ^ r T ≤
      (n : ℝ) * d ^ 2 * (x : ℝ) := by
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2, pow_one],
      Finset.sum_const, nsmul_eq_mul]
    let E2 : Finset (Fin n × (Fin n × Fin n)) := Finset.univ.biUnion fun u : Fin n ↦
      (H.neighborFinset u ×ˢ H.neighborFinset u).image (fun p ↦ (u, p))
    have hsub1 : W.filter (fun T ↦ r T = 1) ⊆
        E2.image (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin n))) := fun T hT ↦ by
      obtain ⟨hTW, hr1⟩ := Finset.mem_filter.mp hT
      have hT3 : #T = 3 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hTW).1).2
      obtain ⟨e₀, he₀_eq⟩ := Set.ncard_eq_one.mp hr1
      induction e₀ using Sym2.ind with | _ v w =>
      have hv_mem : s(v, w) ∈ (finsetCliqueGraph T \ H).edgeSet := by rw [he₀_eq]; rfl
      rw [mem_edgeSet, sdiff_adj, finsetCliqueGraph_adj] at hv_mem
      obtain ⟨⟨hvw, hvT, hwT⟩, _⟩ := hv_mem
      have hsub_vw : ({v, w} : Finset (Fin n)) ⊆ T :=
        Finset.insert_subset hvT (Finset.singleton_subset_iff.mpr hwT)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hsub_vw, hT3, Finset.card_pair hvw]; omega)
      obtain ⟨huT, hu_not⟩ := Finset.mem_sdiff.mp hu
      have huv : u ≠ v := fun h ↦ hu_not (by simp [h])
      have huw : u ≠ w := fun h ↦ hu_not (by simp [h])
      have hadj_u : ∀ z ∈ ({v, w} : Finset (Fin n)), H.Adj u z := fun z hz ↦ by
        have hzu : u ≠ z := by rcases Finset.mem_insert.mp hz with rfl | hzw <;> simp_all
        by_contra hna
        have hm : s(u, z) ∈ (finsetCliqueGraph T \ H).edgeSet := (mem_edgeSet _).mpr
          ((sdiff_adj _ H u z).mpr
            ⟨(finsetCliqueGraph_adj T u z).mpr ⟨hzu, huT, hsub_vw hz⟩, hna⟩)
        rw [he₀_eq, Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact huv rfl; exact huw rfl]
      have hHuv := hadj_u v (Finset.mem_insert_self v {w})
      have hHuw := hadj_u w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hTeq : ({u, v, w} : Finset (Fin n)) = T :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset huT hsub_vw)
          (by rw [hT3, Finset.card_insert_of_notMem hu_not, Finset.card_pair hvw])
      exact Finset.mem_image.mpr ⟨(u, (v, w)), Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
        Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr
          ⟨(H.mem_neighborFinset u v).mpr hHuv, (H.mem_neighborFinset u w).mpr hHuw⟩,
          rfl⟩⟩, hTeq⟩
    have hcard_E2 : #E2 ≤ n * H.maxDegree ^ 2 := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]))
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, ← sq]; exact Nat.pow_le_pow_left (H.degree_le_maxDegree u) 2
    have hnat := (Finset.card_le_card hsub1).trans (Finset.card_image_le.trans hcard_E2)
    exact mul_le_mul_of_nonneg_right
      ((by exact_mod_cast hnat : _ ≤ (n : ℝ) * (H.maxDegree : ℝ) ^ 2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg 2)
          (Nat.cast_nonneg _))) x.2.1
  linarith

private lemma measureReal_ge_le_integral_div {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    μ.real {x : X | t ≤ f x} ≤ (∫ x, f x ∂μ) / t := by
  let S : Set X := {x | t ≤ f x}
  have hle : S.indicator (fun _ ↦ t) ≤ f := fun x ↦ by
    by_cases hx : x ∈ S <;> [rw [Set.indicator_of_mem hx]; rw [Set.indicator_of_notMem hx]]
    · exact hx
    · exact hf x
  have hint := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hle
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at hint
  exact (le_div_iff₀ ht).mpr (by linarith)

private lemma binomialRandom_real_not_newTriangleNum_le {m : ℕ} {c d ε : ℝ}
    (hc_pos : 0 < c) (hcd : c ≤ d) (hε : 0 < ε)
    {H : SimpleGraph (Fin m)} (hdeg : (maxDeg H : ℝ) ≤ d) (x : unitInterval) :
    let u := (m : ℝ) * (x : ℝ) * √d
    (G(Fin m, x)).real {G' : SimpleGraph (Fin m) |
      ¬ (newTriangleNum H G' : ℝ) ≤ ε ^ 3 * d ^ ((3 : ℝ) / 2)} ≤
      (u ^ 3 / (√c) ^ 6 + u ^ 2 / (√c) ^ 3 + u) / ε ^ 3 := by
  intro u
  have hd_pos : 0 < d := lt_of_lt_of_le hc_pos hcd
  have hrc_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
  let rd : ℝ := √d
  have hrd_pos : 0 < rd := Real.sqrt_pos.mpr hd_pos
  have hrd_ge : √c ≤ rd := Real.sqrt_le_sqrt hcd
  have hrd_sq : rd ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hd_32 : d ^ ((3 : ℝ) / 2) = rd ^ 3 := rpow_three_halves hd_pos.le
  have ht_pos : 0 < ε ^ 3 * d ^ ((3 : ℝ) / 2) := by positivity
  have hsub_ev : {G' : SimpleGraph (Fin m) |
      ¬ (newTriangleNum H G' : ℝ) ≤ ε ^ 3 * d ^ ((3 : ℝ) / 2)} ⊆
      {G' | ε ^ 3 * d ^ ((3 : ℝ) / 2) ≤ (newTriangleNum H G' : ℝ)} := fun _ h ↦ le_of_not_ge h
  have hmx : (m : ℝ) * (x : ℝ) = u / rd := by dsimp only [u, rd]; field_simp [hrd_pos.ne']
  have hch : (m.choose 3 : ℝ) ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast (Nat.choose_le_descFactorial m 3).trans (Nat.descFactorial_le_pow m 3)
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) x.2.1) (Real.sqrt_nonneg d)
  have h1 : (m.choose 3 : ℝ) * (x : ℝ) ^ 3 ≤ (u ^ 3 / (√c) ^ 6) * rd ^ 3 := by
    have ha : (m.choose 3 : ℝ) * (x : ℝ) ^ 3 ≤ (u ^ 3 / rd ^ 6) * rd ^ 3 :=
      (mul_le_mul_of_nonneg_right hch (pow_nonneg x.2.1 3)).trans_eq
        (by rw [show (m : ℝ) ^ 3 * (x : ℝ) ^ 3 = ((m : ℝ) * (x : ℝ)) ^ 3 by ring, hmx]
            field_simp [hrd_pos.ne'])
    exact ha.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pow_nonneg hu_nn 3) (pow_pos hrc_pos 6)
        (pow_le_pow_left₀ hrc_pos.le hrd_ge 6)) (pow_nonneg hrd_pos.le 3))
  have h2 : (m : ℝ) ^ 2 * d * (x : ℝ) ^ 2 ≤ (u ^ 2 / (√c) ^ 3) * rd ^ 3 := by
    have ha : (m : ℝ) ^ 2 * d * (x : ℝ) ^ 2 = (u ^ 2 / rd ^ 3) * rd ^ 3 := by
      rw [← hrd_sq, show (m : ℝ) ^ 2 * rd ^ 2 * (x : ℝ) ^ 2 =
        ((m : ℝ) * (x : ℝ)) ^ 2 * rd ^ 2 by ring, hmx]
      field_simp [hrd_pos.ne']
    exact ha.trans_le (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg u) (pow_pos hrc_pos 3)
        (pow_le_pow_left₀ hrc_pos.le hrd_ge 3)) (pow_nonneg hrd_pos.le 3))
  have h3 : (m : ℝ) * d ^ 2 * (x : ℝ) = u * rd ^ 3 := by
    rw [← hrd_sq, show (m : ℝ) * (rd ^ 2) ^ 2 * (x : ℝ) = ((m : ℝ) * (x : ℝ)) * rd ^ 4 by ring,
      hmx]
    field_simp [hrd_pos.ne']
  have hnum_le : (m.choose 3 : ℝ) * (x : ℝ) ^ 3 + (m : ℝ) ^ 2 * d * (x : ℝ) ^ 2 +
      (m : ℝ) * d ^ 2 * (x : ℝ) ≤ (u ^ 3 / (√c) ^ 6 + u ^ 2 / (√c) ^ 3 + u) * rd ^ 3 := by
    rw [add_mul, add_mul]; linarith
  calc
    (G(Fin m, x)).real {G' | ¬ (newTriangleNum H G' : ℝ) ≤ ε ^ 3 * d ^ ((3 : ℝ) / 2)}
      ≤ (∫ G', (newTriangleNum H G' : ℝ) ∂G(Fin m, x)) / (ε ^ 3 * d ^ ((3 : ℝ) / 2)) :=
        (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
          (measureReal_ge_le_integral_div _ (fun _ ↦ Nat.cast_nonneg _) ht_pos)
    _ ≤ ((u ^ 3 / (√c) ^ 6 + u ^ 2 / (√c) ^ 3 + u) * rd ^ 3) / (ε ^ 3 * rd ^ 3) := by
        rw [hd_32]
        exact div_le_div_of_nonneg_right
          ((integral_newTriangleNum_binomialRandom_le m H hdeg x).trans hnum_le)
          (mul_nonneg (pow_nonneg hε.le 3) (pow_nonneg hrd_pos.le 3))
    _ = (u ^ 3 / (√c) ^ 6 + u ^ 2 / (√c) ^ 3 + u) / ε ^ 3 := by field_simp [hε.ne', hrd_pos.ne']

/-- **High-probability new-triangle bound under sprinkling**: if `d : ℕ → ℝ` is
eventually bounded away from `0` (`∃ c > 0, ∀ᶠ n, c ≤ d n`), `H n : SimpleGraph (Fin n)` satisfies
`(maxDeg (H n) : ℝ) ≤ d n` eventually, and `(x n : ℝ) = o((d n) ^ (-1 / 2) * n⁻¹)`, then for
every `ε > 0`, `newTriangleNum (H n) G' ≤ ε ^ 3 * (d n) ^ (3 / 2)` holds `whp` for
`G' ~ G(Fin n, x n)`. -/
theorem whpBinomialRandom_newTriangleNum_le {d : ℕ → ℝ}
    (hd_lo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ d n)
    {H : ∀ n : ℕ, SimpleGraph (Fin n)} (hdeg : ∀ᶠ n : ℕ in atTop, (maxDeg (H n) : ℝ) ≤ d n)
    {x : ℕ → unitInterval}
    (hx : (fun n : ℕ ↦ (x n : ℝ)) =o[atTop] (fun n : ℕ ↦ (d n) ^ (-(1 / 2 : ℝ)) * (n : ℝ)⁻¹))
    {ε : ℝ} (hε : 0 < ε) :
    WhpBinomialRandom x
      (fun n G' ↦ (newTriangleNum (H n) G' : ℝ) ≤ ε ^ 3 * (d n) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨c, hc_pos, hcd⟩ := hd_lo
  rw [whpBinomialRandom_iff_tendsto_compl_zero]
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * (x n : ℝ) * √(d n)
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    refine hx.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hcd, eventually_ge_atTop 1] with n hdn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hd_pos : 0 < d n := lt_of_lt_of_le hc_pos hdn
    rw [rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
    dsimp only [u]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
  have h1 : Tendsto (fun n ↦ (u n) ^ 3 / (√c) ^ 6) atTop (𝓝 0) := by
    simpa using (hu_zero.pow 3).div_const ((√c) ^ 6)
  have h2 : Tendsto (fun n ↦ (u n) ^ 2 / (√c) ^ 3) atTop (𝓝 0) := by
    simpa using (hu_zero.pow 2).div_const ((√c) ^ 3)
  have hB_zero : Tendsto
      (fun n ↦ ((u n) ^ 3 / (√c) ^ 6 + (u n) ^ 2 / (√c) ^ 3 + u n) / ε ^ 3) atTop (𝓝 0) := by
    simpa using ((h1.add h2).add hu_zero).div_const (ε ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hB_zero
  filter_upwards [hcd, hdeg] with n hdn hdegn
  exact binomialRandom_real_not_newTriangleNum_le hc_pos hdn hε hdegn (x n)

/-! ### 2. Multi-step smoothness bounds across `[n, nextVertCount ε q n]` -/

/-- When `n⁻¹ log n = o(q n)`, `(n : ℝ) * (q n : ℝ)` tends to `∞`. -/
theorem tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hq_lo.bound one_pos, eventually_ge_atTop 2] with n hn _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
    hlog_nn), abs_of_nonneg (q n).2.1] at hn
  have hmul := mul_le_mul_of_nonneg_left hn hn_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul

/-- When `n⁻¹ log n = o(q n)` and `0 < ε`, eventually `3 ≤ stepAlpha ε q n` and
`2 * ε * n ^ (3 / 2) * q(n) ^ (3 / 2) ≤ stepAlpha ε q n`. -/
theorem eventually_two_mul_le_stepAlpha {ε : ℝ} (hε : 0 < ε) {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ stepAlpha ε q n ∧
      2 * ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤ (stepAlpha ε q n : ℝ) := by
  have htend := tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO hq_lo
  have htend_32 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))
      atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp htend)
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Function.comp_apply, mul_rpow (Nat.cast_nonneg n) (q n).2.1]
  filter_upwards [htend_32.eventually_ge_atTop (3 / ε)] with n hn
  have hge3 : 3 ≤ ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hn hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul; linarith
  have hfl_ge1 : 1 ≤ ⌊ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)⌋₊ :=
    Nat.le_floor (by linarith)
  refine ⟨by rw [stepAlpha_def]; omega, ?_⟩
  rw [stepAlpha_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.lt_floor_add_one (ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))]

/-- **Multi-step smooth probability bound**: if `IsSmoothProb q` and `n⁻¹ log n = o(q n)`, then
for every `ε : ℝ`, `q(n) - q(nextVertCount ε q n) = o(n ^ (-3 / 2) * q(n) ^ (-1 / 2))`. -/
theorem sub_nextVertCount_isLittleO_of_isSmoothProb {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (ε : ℝ) :
    (fun n : ℕ ↦ (q n : ℝ) - (q (nextVertCount ε q n) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  by_cases hε : ε ≤ 0
  · have hzero : ∀ n : ℕ, (q n : ℝ) - (q (nextVertCount ε q n) : ℝ) = 0 := fun n ↦ by
      have h1 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _) (rpow_nonneg (q n).2.1 _)
      have hsa : stepAlpha ε q n = 0 := by
        rw [stepAlpha_def,
          Nat.floor_eq_zero.mpr (by linarith [mul_nonpos_of_nonpos_of_nonneg hε h1]), mul_zero]
      rw [nextVertCount_def, hsa, add_zero, sub_self]
    simp [hzero]
  · push Not at hε; rw [Asymptotics.isLittleO_iff]; intro c hc
    let η : ℝ := min (c / (12 * ε)) (1 / (24 * ε))
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((isSmoothProb_def q).mp hsmooth |>.bound hη_pos)
    have htend := tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO hq_lo
    filter_upwards [eventually_ge_atTop (max N₁ 1), htend.eventually_ge_atTop 1] with n hn hnq1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_of_max_le_right hn)
    have hqn_pos : 0 < (q n : ℝ) := by nlinarith [(q n).2.1]
    let rn : ℝ := √(n : ℝ)
    let rq : ℝ := √(q n : ℝ)
    have hrn_pos : 0 < rn := Real.sqrt_pos.mpr hn_pos
    have hrq_pos : 0 < rq := Real.sqrt_pos.mpr hqn_pos
    have hrn_sq : rn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hrq_sq : rq ^ 2 = (q n : ℝ) := Real.sq_sqrt hqn_pos.le
    have hrnrq_ge1 : 1 ≤ rn * rq := by
      rw [← Real.sqrt_mul hn_pos.le]
      exact (Real.le_sqrt zero_le_one (mul_nonneg hn_pos.le hqn_pos.le)).mpr (by linarith)
    have hn_32 : (n : ℝ) ^ ((3 : ℝ) / 2) = rn ^ 3 := rpow_three_halves hn_pos.le
    have hq_32 : (q n : ℝ) ^ ((3 : ℝ) / 2) = rq ^ 3 := rpow_three_halves hqn_pos.le
    have hrhs_eq : (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ)) =
        1 / (rn ^ 3 * rq) := by
      rw [rpow_neg hn_pos.le, hn_32, rpow_neg hqn_pos.le, ← Real.sqrt_eq_rpow]
      dsimp only [rq]; field_simp [hrn_pos.ne', hrq_pos.ne']
    have htelesc : ∀ k ≤ stepAlpha ε q n,
        |(q (n + k) : ℝ) - (q n : ℝ)| ≤
          (4 * η * (k : ℝ)) / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) := by
      intro k hk; induction k with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ stepAlpha ε q n := Nat.le_of_succ_le hk
        have hih := ih hj_le
        have hj_step : (j : ℝ) ≤ 3 * ε * rn ^ 3 * rq ^ 3 := by
          rw [← hn_32, ← hq_32]
          exact (by exact_mod_cast hj_le : (j : ℝ) ≤ _).trans (stepAlpha_le_three_mul hε.le q n)
        have hdiff_half : |(q (n + j) : ℝ) - (q n : ℝ)| ≤ (q n : ℝ) / 2 := by
          have h12 : 12 * η * ε ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 12))
              hε.le).trans_eq (by field_simp [hε.ne']; ring)
          calc
            |(q (n + j) : ℝ) - (q n : ℝ)|
              ≤ (4 * η * (3 * ε * rn ^ 3 * rq ^ 3)) / ((rq ^ 2) ^ 2 * (rn ^ 2) ^ 3) := by
                rw [hrq_sq, hrn_sq]
                exact hih.trans (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hj_step (by positivity)) (by positivity))
            _ = (12 * η * ε) * (rq ^ 2 / (rn * rq) ^ 3) := by
                field_simp [hrn_pos.ne', hrq_pos.ne']; ring
            _ ≤ (1 / 2) * (rq ^ 2 / 1) :=
                mul_le_mul h12 (div_le_div_of_nonneg_left (sq_nonneg rq) zero_lt_one
                  (one_le_pow₀ hrnrq_ge1)) (by positivity) (by norm_num)
            _ = (q n : ℝ) / 2 := by rw [div_one, hrq_sq]; ring
        have hqnj_ge : (q n : ℝ) / 2 ≤ (q (n + j) : ℝ) := by linarith [(abs_le.mp hdiff_half).1]
        have hstep_m := hN₁ (n + j) (le_trans (le_trans (le_max_left N₁ 1) hn)
          (Nat.le_add_right n j))
        simp only [Real.norm_eq_abs] at hstep_m
        have hden_pos : 0 < (q (n + j) : ℝ) ^ 2 * ((n + j : ℕ) : ℝ) ^ 3 :=
          mul_pos (pow_pos (by linarith) 2) (pow_pos (by exact_mod_cast (by omega : 0 < n + j)) 3)
        rw [abs_of_pos (one_div_pos.mpr hden_pos)] at hstep_m
        have hden_ge : ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) / 4 ≤
            (q (n + j) : ℝ) ^ 2 * ((n + j : ℕ) : ℝ) ^ 3 :=
          (show ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) / 4 = ((q n : ℝ) / 2) ^ 2 * (n : ℝ) ^ 3 by
            ring).trans_le (mul_le_mul (pow_le_pow_left₀ (by positivity) hqnj_ge 2)
              (pow_le_pow_left₀ hn_pos.le (by exact_mod_cast Nat.le_add_right n j) 3)
              (by positivity) (by positivity))
        have hstep_le : |(q (n + j + 1) : ℝ) - (q (n + j) : ℝ)| ≤
            (4 * η) / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) :=
          (hstep_m.trans_eq (by ring)).trans
            ((div_le_div_of_nonneg_left hη_pos.le (by positivity) hden_ge).trans_eq (by ring))
        calc
          |(q (n + (j + 1)) : ℝ) - (q n : ℝ)|
            = |((q (n + j + 1) : ℝ) - (q (n + j) : ℝ)) + ((q (n + j) : ℝ) - (q n : ℝ))| := by
              rw [show n + (j + 1) = n + j + 1 by omega]; ring_nf
          _ ≤ (4 * η) / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) +
                (4 * η * (j : ℝ)) / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) :=
              (abs_add_le _ _).trans (add_le_add hstep_le hih)
          _ = (4 * η * ((j + 1 : ℕ) : ℝ)) / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3) := by push_cast; ring
    have hfin := htelesc (stepAlpha ε q n) le_rfl
    rw [← nextVertCount_def, abs_sub_comm] at hfin
    have hstep_le : (stepAlpha ε q n : ℝ) ≤ 3 * ε * rn ^ 3 * rq ^ 3 := by
      rw [← hn_32, ← hq_32]; exact stepAlpha_le_three_mul hε.le q n
    have hη_c : 12 * η * ε ≤ c :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 12))
        hε.le).trans_eq (by field_simp [hε.ne'])
    have hrnrq_pos : 0 < 1 / (rn ^ 3 * rq) := one_div_pos.mpr (mul_pos (pow_pos hrn_pos 3) hrq_pos)
    simp only [Real.norm_eq_abs]
    rw [hrhs_eq, abs_of_pos hrnrq_pos]
    calc
      |(q n : ℝ) - (q (nextVertCount ε q n) : ℝ)|
        ≤ (4 * η * (3 * ε * rn ^ 3 * rq ^ 3)) / ((rq ^ 2) ^ 2 * (rn ^ 2) ^ 3) := by
          rw [hrq_sq, hrn_sq]
          exact hfin.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep_le (by positivity)) (by positivity))
      _ = (12 * η * ε) * (1 / (rn ^ 3 * rq)) := by field_simp [hrn_pos.ne', hrq_pos.ne']; ring
      _ ≤ c * (1 / (rn ^ 3 * rq)) := mul_le_mul_of_nonneg_right hη_c hrnrq_pos.le

/-- **Asymptotic ratio `q(n') / q(n) → 1`**: if `IsSmoothProb q` and `n⁻¹ log n = o(q n)`, then
`(q (nextVertCount ε q n) : ℝ) / (q n : ℝ) → 1` as `n → ∞`. -/
theorem tendsto_div_nextVertCount_one_of_isSmoothProb {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (ε : ℝ) :
    Tendsto (fun n : ℕ ↦ (q (nextVertCount ε q n) : ℝ) / (q n : ℝ)) atTop (𝓝 1) := by
  have hsub := sub_nextVertCount_isLittleO_of_isSmoothProb hsmooth hq_lo ε
  have htend := tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO hq_lo
  have hrhs_o : (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (q n : ℝ)) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [htend.eventually_ge_atTop 1] with n hn h0
      rw [h0, mul_zero] at hn; norm_num at hn
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp htend).congr' ?_
      filter_upwards [htend.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hnq hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hq_pos : 0 < (q n : ℝ) := by nlinarith [(q n).2.1]
      dsimp only [Function.comp_apply]
      rw [mul_rpow hn_pos.le hq_pos.le, mul_div_assoc]
      nth_rw 3 [← rpow_one (q n : ℝ)]
      rw [← rpow_sub hq_pos]; congr 2; norm_num
  have hdiff_zero := (hsub.trans hrhs_o).tendsto_div_nhds_zero
  have heq : (fun n : ℕ ↦ 1 - ((q n : ℝ) - (q (nextVertCount ε q n) : ℝ)) / (q n : ℝ)) =ᶠ[atTop]
      fun n ↦ (q (nextVertCount ε q n) : ℝ) / (q n : ℝ) := by
    filter_upwards [htend.eventually_ge_atTop 1] with n hnq
    have hq_pos : 0 < (q n : ℝ) := by nlinarith [(q n).2.1]
    field_simp [hq_pos.ne']; ring
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_zero).congr' heq

/-! ### 3. Typical maximum degree of `G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))` -/

/-- **Typical maximum degree at `nextVertCount`**: if `IsSmoothProb q`,
`n⁻¹ log n = o(q n)`, and `q n = o(n ^ (-2 / 3))`, then
`ℙ(maxDeg G ≤ 2 n q(n)) → 1` for `G ~ G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))`. -/
theorem tendsto_binomialRandom_nextVertCount_maxDegree_le {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    (ε : ℝ) :
    Tendsto (fun n : ℕ ↦ (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
      {H : SimpleGraph (Fin (nextVertCount ε q n)) | (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)})
      atTop (𝓝 1) := by
  classical
  have hstep_o := (stepAlpha_isLittleO_natCast ε hq_hi).bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hratio := (tendsto_div_nextVertCount_one_of_isSmoothProb hsmooth hq_lo ε).eventually
    (Ioo_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1) (by norm_num : (1 : ℝ) < 6 / 5))
  have hlog_large : ∀ᶠ n : ℕ in atTop, 80 * Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by
    filter_upwards [hq_lo.bound (by norm_num : (0 : ℝ) < 1 / 80), eventually_ge_atTop 2]
      with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlhs_pos : 0 < (n : ℝ)⁻¹ * Real.log (n : ℝ) :=
      mul_pos (inv_pos.mpr hn_pos) (Real.log_pos (by exact_mod_cast hn2))
    simp only [Real.norm_eq_abs, abs_of_pos hlhs_pos, abs_of_nonneg (q n).2.1] at hn
    have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 80 * (n : ℝ))
    rw [show 80 * (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = 80 * Real.log (n : ℝ) by
      field_simp [hn_pos.ne']] at hm; linarith
  have hbad_zero : Tendsto (fun n : ℕ ↦
      (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
        {H : SimpleGraph (Fin (nextVertCount ε q n)) | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)})
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound
    filter_upwards [hstep_o, hratio, hlog_large, eventually_ge_atTop 4]
      with n hstep hrat hlog hn4
    let n' := nextVertCount ε q n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hqn_pos : 0 < (q n : ℝ) := by
      nlinarith [(q n).2.1, Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)]
    have _ : Nonempty (Fin n') := ⟨⟨0, lt_of_lt_of_le (by omega : 0 < n) (le_nextVertCount ε q n)⟩⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hstep
    have hn'_hi : (n' : ℝ) ≤ (5 / 4) * (n : ℝ) := by
      have heq : (n' : ℝ) = (n : ℝ) + (stepAlpha ε q n : ℝ) := by
        dsimp only [n']; rw [nextVertCount_def, Nat.cast_add]
      linarith
    have hqn'_lo : (3 / 4) * (q n : ℝ) ≤ (q n' : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hrat.1.le hqn_pos.le
      rwa [div_mul_cancel₀ _ hqn_pos.ne'] at hm
    have hqn'_hi : (q n' : ℝ) ≤ (6 / 5) * (q n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hrat.2.le hqn_pos.le
      rwa [div_mul_cancel₀ _ hqn_pos.ne'] at hm
    let μ' : ℝ := ((Fintype.card (Fin n') - 1 : ℕ) : ℝ) * (q n' : ℝ)
    have hμ'_hi : (1 + (1 / 3 : ℝ)) * μ' ≤ 2 * (n : ℝ) * (q n : ℝ) := by
      have hcard_le : ((Fintype.card (Fin n') - 1 : ℕ) : ℝ) ≤ (n' : ℝ) := by
        rw [Fintype.card_fin]; exact_mod_cast Nat.sub_le n' 1
      have hm1 : (1 + (1 / 3 : ℝ)) * μ' ≤ (4 / 3) * ((n' : ℝ) * (q n' : ℝ)) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (q n').2.1)
          (by norm_num)).trans_eq (by ring)
      exact hm1.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul hn'_hi hqn'_hi (q n').2.1 (by positivity : 0 ≤ (5 / 4 : ℝ) * n))
        (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_eq (by ring))
    have hμ'_lo : (9 / 16) * (n : ℝ) * (q n : ℝ) ≤ μ' := by
      have hcard_ge : (3 / 4) * (n : ℝ) ≤ ((Fintype.card (Fin n') - 1 : ℕ) : ℝ) := by
        rw [Fintype.card_fin]
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((n' - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right (le_nextVertCount ε q n) 1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
        linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
      exact (show (9 / 16) * (n : ℝ) * (q n : ℝ) =
        ((3 / 4) * (n : ℝ)) * ((3 / 4) * (q n : ℝ)) by ring).trans_le
        (mul_le_mul hcard_ge hqn'_lo (by positivity) (by positivity))
    have hsub_ev : {H : SimpleGraph (Fin n') | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)} ⊆
        {H | (1 + (1 / 3 : ℝ)) * μ' ≤ (H.maxDegree : ℝ)} := fun H hH ↦ by
      simp only [Set.mem_ofPred_eq, maxDeg_eq_maxDegree] at hH ⊢
      exact hμ'_hi.trans (le_of_not_ge hH)
    have hchern := binomialRandom_real_maxDegree_ge_le_exp (V := Fin n') (q n')
      (δ := 1 / 3) (by norm_num)
    have hexp_le : Real.exp (-μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3)) ≤
        (n : ℝ) ^ (-2 : ℝ) := by
      have hexp_bound : 2 * Real.log (n : ℝ) ≤
          μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3) := by
        rw [show μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3) = μ' / 20 by ring]
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
      calc
        Real.exp (-μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3))
          = Real.exp (-(μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3))) := by ring_nf
        _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_bound)
        _ = (n : ℝ) ^ (-2 : ℝ) := by rw [rpow_def_of_pos hn_pos]; ring_nf
    calc
      (G(Fin n', q n')).real {H | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)}
        ≤ (Fintype.card (Fin n') : ℝ) *
            Real.exp (-μ' * (1 / 3 : ℝ) ^ 2 / (2 + 2 * (1 / 3 : ℝ) / 3)) :=
          (measureReal_mono hsub_ev (measure_ne_top _ _)).trans hchern
      _ ≤ (2 * (n : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := by
          rw [Fintype.card_fin]
          exact mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ (-1 : ℝ) := by
          rw [mul_assoc]; nth_rw 1 [← rpow_one (n : ℝ)]; rw [← rpow_add hn_pos]; congr 2; norm_num
  have heq : ∀ n : ℕ, (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
      {H | (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)} =
      1 - (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
        {H | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)} := fun n ↦ by
    have hc : ({H : SimpleGraph (Fin (nextVertCount ε q n)) |
        (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)})ᶜ =
        {H | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)} := by ext; simp
    rw [← hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring
  have hlim : Tendsto (fun n : ℕ ↦ 1 -
      (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
        {H | ¬ (maxDeg H : ℝ) ≤ 2 * (n : ℝ) * (q n : ℝ)}) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  exact hlim.congr fun n ↦ (heq n).symm

/-! ### 4. Monotone and sprinkling graph couplings (`Lemma 7.2`) -/

private def configToGraph {V : Type*} (ω : Sym2 V → Bool) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ω e = true}

private lemma measurable_configToGraph {V : Type*} : Measurable (configToGraph (V := V)) :=
  measurable_fromEdgeSet.comp (trueSetMeasurableEquiv (Sym2 V)).measurable

private lemma configToGraph_mono {V : Type*} : Monotone (configToGraph (V := V)) :=
  fun _ _ h ↦ fromEdgeSet_mono fun e he ↦ Bool.eq_true_of_true_le (he ▸ h e)

private lemma configToGraph_or {V : Type*} (ω₁ ω₂ : Sym2 V → Bool) :
    configToGraph (fun e ↦ ω₁ e || ω₂ e) = configToGraph ω₁ ⊔ configToGraph ω₂ := by
  ext u v; simp only [configToGraph, sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, Bool.or_eq_true]
  tauto

private lemma map_configToGraph_bernoulliHomMeasure {V : Type*} [Countable V] (p : unitInterval) :
    (bernoulliHomMeasure (Sym2 V) p).map configToGraph = G(V, p) := by
  have hcomp : configToGraph (V := V) = fromEdgeSet ∘ trueSetMeasurableEquiv (Sym2 V) := rfl
  have hdiag : (fromEdgeSet : Set (Sym2 V) → SimpleGraph V) =
      fromEdgeSet ∘ fun S : Set (Sym2 V) ↦ S ∩ Sym2.diagSetᶜ := by
    ext S u v; simp only [Function.comp_apply, fromEdgeSet_adj, Set.mem_inter_iff,
      Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]; tauto
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (trueSetMeasurableEquiv (Sym2 V)).measurable,
    map_trueSetMeasurableEquiv_bernoulliHomMeasure, hdiag,
    ← Measure.map_map measurable_fromEdgeSet (measurable_inter_const _),
    map_inter_setBernoulli, Set.univ_inter, ← binomialRandom_eq_map]

private lemma isCoupling_map_bernoulliMonotoneCoupling {V : Type*} [Countable V]
    {q₁ q₂ : unitInterval} (hle : q₁ ≤ q₂) :
    IsCoupling
      ((bernoulliMonotoneCoupling (fun _ : Sym2 V ↦ q₁) (fun _ : Sym2 V ↦ q₂)).map
        (Prod.map configToGraph configToGraph))
      G(V, q₁) G(V, q₂) := by
  have hpq : (fun _ : Sym2 V ↦ q₁) ≤ (fun _ : Sym2 V ↦ q₂) := fun _ ↦ hle
  have hμc : IsCoupling (bernoulliMonotoneCoupling (fun _ : Sym2 V ↦ q₁) (fun _ : Sym2 V ↦ q₂))
      (bernoulliHomMeasure (Sym2 V) q₁) (bernoulliHomMeasure (Sym2 V) q₂) :=
    ⟨by rw [Measure.fst, map_fst_bernoulliMonotoneCoupling hpq, bernoulliHomMeasure_def],
     by rw [Measure.snd, map_snd_bernoulliMonotoneCoupling hpq, bernoulliHomMeasure_def]⟩
  have hm := hμc.map measurable_configToGraph measurable_configToGraph
  rwa [map_configToGraph_bernoulliHomMeasure, map_configToGraph_bernoulliHomMeasure] at hm

private lemma exists_isCoupling_le_binomialRandom {V : Type*} [Finite V]
    {q₁ q₂ : unitInterval} (hle : q₁ ≤ q₂) :
    ∃ γ : Measure (SimpleGraph V × SimpleGraph V),
      IsCoupling γ G(V, q₁) G(V, q₂) ∧ γ.real {g | g.1 ≤ g.2} = 1 := by
  have hpq : (fun _ : Sym2 V ↦ q₁) ≤ (fun _ : Sym2 V ↦ q₂) := fun _ ↦ hle
  let μc := bernoulliMonotoneCoupling (fun _ : Sym2 V ↦ q₁) (fun _ : Sym2 V ↦ q₂)
  let γ := μc.map (Prod.map configToGraph configToGraph)
  have hγ : IsCoupling γ G(V, q₁) G(V, q₂) := isCoupling_map_bernoulliMonotoneCoupling hle
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  refine ⟨γ, hγ, ?_⟩
  have hzero : γ {g : SimpleGraph V × SimpleGraph V | ¬ g.1 ≤ g.2} = 0 := by
    rw [Measure.map_apply (measurable_configToGraph.prodMap measurable_configToGraph)
      (Set.toFinite _).measurableSet]
    refine measure_mono_null ?_ (ae_iff.mp (ae_le_bernoulliMonotoneCoupling hpq))
    exact fun z hz hle_z ↦ hz (configToGraph_mono hle_z)
  have hc : ({g : SimpleGraph V × SimpleGraph V | g.1 ≤ g.2})ᶜ = {g | ¬ g.1 ≤ g.2} := by ext; simp
  have hr0 : γ.real {g | ¬ g.1 ≤ g.2} = 0 := by rw [measureReal_def, hzero, ENNReal.toReal_zero]
  rw [← hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hr0; linarith

private lemma isCoupling_sprinkling_binomialRandom {V : Type*} [Countable V]
    {q p : unitInterval} (hqp : q ≤ p) (hq1 : (q : ℝ) < 1) :
    IsCoupling
      (((G(V, q)).prod G(V, sprinklingProb q p)).map (fun g ↦ (g.1 ⊔ g.2, g.1)))
      G(V, p) G(V, q) := by
  let x := sprinklingProb q p
  have hγ_ord : IsCoupling
      ((bernoulliMonotoneCoupling (fun _ : Sym2 V ↦ q) (fun _ : Sym2 V ↦ p)).map
        (Prod.map configToGraph configToGraph)) G(V, q) G(V, p) :=
    isCoupling_map_bernoulliMonotoneCoupling hqp
  have hm_sup : Measurable (fun g : SimpleGraph V × SimpleGraph V ↦ (g.1, g.1 ⊔ g.2)) :=
    measurable_fst.prodMk (measurable_iff_adj.mpr fun u v ↦ by
      simp only [sup_adj]
      exact (measurable_iff_adj.mp measurable_fst u v).or
        (measurable_iff_adj.mp measurable_snd u v))
  have hprod_eq : ((G(V, q)).prod G(V, x)).map (fun g ↦ (g.1, g.1 ⊔ g.2)) =
      (bernoulliMonotoneCoupling (fun _ : Sym2 V ↦ q) (fun _ : Sym2 V ↦ p)).map
        (Prod.map configToGraph configToGraph) := by
    rw [← map_configToGraph_bernoulliHomMeasure (V := V) q,
      ← map_configToGraph_bernoulliHomMeasure (V := V) x,
      Measure.map_prod_map _ _ measurable_configToGraph measurable_configToGraph,
      Measure.map_map hm_sup (measurable_configToGraph.prodMap measurable_configToGraph)]
    have hcomp : (fun g : SimpleGraph V × SimpleGraph V ↦ (g.1, g.1 ⊔ g.2)) ∘
        Prod.map configToGraph configToGraph =
        Prod.map configToGraph configToGraph ∘ sprinklingMap := by
      ext ⟨ω₁, ω₂⟩ <;> simp [sprinklingMap_def, configToGraph_or]
    rw [hcomp, ← Measure.map_map (measurable_configToGraph.prodMap measurable_configToGraph)
      measurable_sprinklingMap, map_sprinklingMap_bernoulliHomMeasure hqp hq1]
  have hswap := hγ_ord.swap
  rwa [← hprod_eq, Measure.map_map measurable_swap hm_sup] at hswap

private lemma prod_real_compl_le_add {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (B : Set (X × Y)) {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ x ∈ A, ν.real {y : Y | (x, y) ∉ B} ≤ c) :
    (μ.prod ν).real Bᶜ ≤ μ.real Aᶜ + c := by
  classical
  let _ := Fintype.ofFinite X
  have hprod_sum : (μ.prod ν).real Bᶜ = ∑ x : X, μ.real {x} * ν.real {y | (x, y) ∉ B} := by
    have hu : Bᶜ = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) ×ˢ {y : Y | (x, y) ∉ B} := by
      ext ⟨x, y⟩; simp
    rw [hu, measureReal_biUnion_finset
      (fun x₁ _ x₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (hp₁.1.symm ▸ hp₂.1))
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [hprod_sum, ← Finset.sum_add_sum_compl A.toFinset]
  have huniv : ∑ x : X, μ.real {x} = 1 := by
    have hu : (Set.univ : Set X) = ⋃ x ∈ (Finset.univ : Finset X), ({x} : Set X) := by ext x; simp
    rw [← probReal_univ (μ := μ), hu]
    exact (measureReal_biUnion_finset (s := Finset.univ)
      (fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)).symm
  have hpart1 : ∑ x ∈ A.toFinset, μ.real {x} * ν.real {y | (x, y) ∉ B} ≤ c :=
    ((Finset.sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (hB x (Set.mem_toFinset.mp hx)) measureReal_nonneg).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg measureReal_nonneg hc)).trans_eq
      (by rw [← Finset.sum_mul, huniv, one_mul])
  have hpart2 : ∑ x ∈ A.toFinsetᶜ, μ.real {x} * ν.real {y | (x, y) ∉ B} ≤ μ.real Aᶜ := by
    have hAc : Aᶜ = ⋃ x ∈ A.toFinsetᶜ, ({x} : Set X) := by ext x; simp
    refine (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left measureReal_le_one measureReal_nonneg).trans_eq ?_
    simp only [mul_one]; rw [hAc]
    exact (measureReal_biUnion_finset (s := A.toFinsetᶜ)
      (fun x₁ _ x₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)).symm
  linarith

private lemma measurable_sup_fst {V : Type*} :
    Measurable (fun g : SimpleGraph V × SimpleGraph V ↦ (g.1 ⊔ g.2, g.1)) :=
  (measurable_iff_adj.mpr fun u v ↦ by
    simp only [sup_adj]
    exact (measurable_iff_adj.mp measurable_fst u v).or
      (measurable_iff_adj.mp measurable_snd u v)).prodMk measurable_fst

/-- **Sprinkling coupling between `G(Fin n', q(n))` and `G(Fin n', q(n'))`**: if
`IsSmoothProb q`, `n⁻¹ log n = o(q n)`, `q n = o(n ^ (-2 / 3))`, and `0 < ε ≤ 1 / 2`, then
eventually there exists a coupling `γ` of `G(Fin (nextVertCount ε q n), q n)` and
`G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))` under which
`s(G₁) ≤ s(G₂) + ε * stepAlpha ε q n` holds with probability at least `1 - ε`. -/
theorem exists_isCoupling_sprinkling_nextVertCount {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      let n' := nextVertCount ε q n
      ∃ γ : Measure (SimpleGraph (Fin n') × SimpleGraph (Fin n')),
        IsCoupling γ G(Fin n', q n) G(Fin n', q n') ∧
          1 - ε ≤ γ.real {p | (maxTriangleMatchingSize p.1 : ℝ) ≤
            (maxTriangleMatchingSize p.2 : ℝ) + ε * (stepAlpha ε q n : ℝ)} := by
  have hdeg_whp := (tendsto_binomialRandom_nextVertCount_maxDegree_le hsmooth hq_lo hq_hi ε)
    |>.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1))
  have hstep_o := (stepAlpha_isLittleO_natCast ε hq_hi).bound one_pos
  have hstep_lo := eventually_two_mul_le_stepAlpha hε_pos hq_lo
  have hq_lt_half : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hq_hi.bound (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [Real.norm_eq_abs, abs_of_nonneg (q n).2.1,
      abs_of_pos (rpow_pos_of_pos hn_pos _)] at hn
    exact hn.trans (mul_le_of_le_one_right (by norm_num)
      (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)))
  have hnq_ge1 := (tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO hq_lo).eventually_ge_atTop 1
  let η : ℝ := min (1 / 16 : ℝ) (ε ^ 4 / 64)
  have hsub_o := (sub_nextVertCount_isLittleO_of_isSmoothProb hsmooth hq_lo ε).bound
    (by positivity : 0 < η)
  filter_upwards [hdeg_whp, hstep_o, hstep_lo, hq_lt_half, hnq_ge1, hsub_o, eventually_ge_atTop 1]
    with n hdeg_n hstep_hi hstep_2 hqn_half hnq1 hq_diff hn1
  intro n'
  by_cases hle : q n ≤ q n'
  · obtain ⟨γ, hγ, hγ_le⟩ := exists_isCoupling_le_binomialRandom (V := Fin n') hle
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    refine ⟨γ, hγ, ?_⟩
    have hsub_ev : {g : SimpleGraph (Fin n') × SimpleGraph (Fin n') | g.1 ≤ g.2} ⊆
        {p | (maxTriangleMatchingSize p.1 : ℝ) ≤
          (maxTriangleMatchingSize p.2 : ℝ) + ε * (stepAlpha ε q n : ℝ)} := fun p hp ↦ by
      rw [Set.mem_ofPred_eq]
      have hm : (maxTriangleMatchingSize p.1 : ℝ) ≤ (maxTriangleMatchingSize p.2 : ℝ) := by
        exact_mod_cast maxTriangleMatchingSize_mono hp
      linarith [show 0 ≤ ε * (stepAlpha ε q n : ℝ) by positivity]
    have h1 := measureReal_mono hsub_ev (measure_ne_top γ _)
    rw [hγ_le] at h1; linarith
  · push Not at hle
    have hle_real : (q n' : ℝ) < (q n : ℝ) := hle
    have hqn'_lt1 : (q n' : ℝ) < 1 := by linarith
    let x := sprinklingProb (q n') (q n)
    let γ := ((G(Fin n', q n')).prod G(Fin n', x)).map (fun g ↦ (g.1 ⊔ g.2, g.1))
    have hγ : IsCoupling γ G(Fin n', q n) G(Fin n', q n') :=
      isCoupling_sprinkling_binomialRandom hle.le hqn'_lt1
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    refine ⟨γ, hγ, ?_⟩
    let d : ℝ := 2 * (n : ℝ) * (q n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hqn_pos : 0 < (q n : ℝ) := by nlinarith [(q n).2.1]
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith
    have hx_le : (x : ℝ) ≤ 2 * η * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [coe_sprinklingProb hle.le hqn'_lt1]
      simp only [Real.norm_eq_abs,
        abs_of_pos (mul_pos (rpow_pos_of_pos hn_pos _) (rpow_pos_of_pos hqn_pos _))] at hq_diff
      have hnum : (q n : ℝ) - (q n' : ℝ) ≤
          η * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        (le_abs_self _).trans hq_diff
      calc
        ((q n : ℝ) - (q n' : ℝ)) / (1 - (q n' : ℝ))
          ≤ ((q n : ℝ) - (q n' : ℝ)) / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        _ = 2 * ((q n : ℝ) - (q n' : ℝ)) := by ring
        _ ≤ 2 * η * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hstep_hi
    have hn'_le : (n' : ℝ) ≤ 2 * (n : ℝ) := by
      have heq : (n' : ℝ) = (n : ℝ) + (stepAlpha ε q n : ℝ) := by
        dsimp only [n']; rw [nextVertCount_def, Nat.cast_add]
      linarith
    have hd32_le_step : ε ^ 3 * d ^ ((3 : ℝ) / 2) ≤ ε * (stepAlpha ε q n : ℝ) := by
      have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add zero_lt_two, rpow_one,
          ← Real.sqrt_eq_rpow]
        have hs2 : √(2 : ℝ) ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        linarith
      have hd_32 : d ^ ((3 : ℝ) / 2) ≤
          3 * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
        dsimp only [d]
        rw [mul_assoc, mul_rpow zero_le_two (by positivity), mul_rpow hn_pos.le hqn_pos.le]
        exact mul_le_mul_of_nonneg_right h2_32 (by positivity)
      have h3ε3 : 3 * ε ^ 3 ≤ 2 * ε ^ 2 := by nlinarith
      calc
        ε ^ 3 * d ^ ((3 : ℝ) / 2)
          ≤ (3 * ε ^ 3) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
            linarith [mul_le_mul_of_nonneg_left hd_32 (pow_nonneg hε_pos.le 3)]
        _ ≤ ε * (2 * ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) :=
            (mul_le_mul_of_nonneg_right h3ε3 (by positivity)).trans_eq (by ring)
        _ ≤ ε * (stepAlpha ε q n : ℝ) := mul_le_mul_of_nonneg_left hstep_2.2 hε_pos.le
    let A : Set (SimpleGraph (Fin n')) := {H | (maxDeg H : ℝ) ≤ d}
    let B : Set (SimpleGraph (Fin n') × SimpleGraph (Fin n')) :=
      {g | (newTriangleNum g.1 g.2 : ℝ) ≤ ε ^ 3 * d ^ ((3 : ℝ) / 2)}
    have hfiber : ∀ H ∈ A,
        (G(Fin n', x)).real {G' : SimpleGraph (Fin n') | (H, G') ∉ B} ≤ ε / 2 := fun H hHA ↦ by
      have htail := binomialRandom_real_not_newTriangleNum_le zero_lt_one hd_ge1 hε_pos hHA x
      dsimp only at htail
      rw [Real.sqrt_one, one_pow, one_pow, div_one, div_one] at htail
      let u := (n' : ℝ) * (x : ℝ) * √d
      have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg (Nat.cast_nonneg n') x.2.1) (Real.sqrt_nonneg d)
      have hu_le : u ≤ 8 * η := by
        have hs2 : √(2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        have hrd : √d ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (q n : ℝ) ^ ((1 : ℝ) / 2) := by
          dsimp only [d]
          rw [mul_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_mul hn_pos.le,
            Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_eq_rpow (q n : ℝ), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs2 (rpow_nonneg hn_pos.le _)) (rpow_nonneg hqn_pos.le _)
        have h1 : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
          nth_rw 1 [← rpow_one (n : ℝ)]
          rw [← rpow_add hn_pos, ← rpow_add hn_pos]; norm_num
        have h2 : (q n : ℝ) ^ (-(1 / 2 : ℝ)) * (q n : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
          rw [← rpow_add hqn_pos]; norm_num
        calc
          u ≤ (2 * (n : ℝ)) * (2 * η * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (q n : ℝ) ^ (-(1 / 2 : ℝ))) *
                (2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (q n : ℝ) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul (mul_le_mul hn'_le hx_le x.2.1 (by positivity)) hrd
                (Real.sqrt_nonneg _) (by positivity)
          _ = 8 * η * ((n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
                ((q n : ℝ) ^ (-(1 / 2 : ℝ)) * (q n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 8 * η := by rw [h1, h2]; ring
      have hu_le1 : u ≤ 1 := hu_le.trans (by linarith [min_le_left (1 / 16 : ℝ) (ε ^ 4 / 64)])
      have hsum_u : u ^ 3 + u ^ 2 + u ≤ 24 * η := by
        have hu2 : u ^ 2 ≤ u := by nlinarith
        have hu3 : u ^ 3 ≤ u := by nlinarith
        linarith
      have hη_ε : 24 * η ≤ (ε ^ 4) / 2 := by linarith [min_le_right (1 / 16 : ℝ) (ε ^ 4 / 64)]
      exact htail.trans ((div_le_div_of_nonneg_right (hsum_u.trans hη_ε) (by positivity)).trans_eq
        (by field_simp [hε_pos.ne']))
    have hprod_bad : ((G(Fin n', q n')).prod G(Fin n', x)).real Bᶜ ≤ ε := by
      have h1 := prod_real_compl_le_add G(Fin n', q n') G(Fin n', x) A B (by positivity) hfiber
      have hAc : (G(Fin n', q n')).real Aᶜ ≤ ε / 2 := by
        rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]
        linarith [show 1 - ε / 2 < (G(Fin n', q n')).real A from hdeg_n]
      linarith
    have hB_imp : B ⊆ (fun g : SimpleGraph (Fin n') × SimpleGraph (Fin n') ↦ (g.1 ⊔ g.2, g.1)) ⁻¹'
        {p | (maxTriangleMatchingSize p.1 : ℝ) ≤
          (maxTriangleMatchingSize p.2 : ℝ) + ε * (stepAlpha ε q n : ℝ)} := fun g hg ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hm : (maxTriangleMatchingSize (g.1 ⊔ g.2) : ℝ) ≤
          (maxTriangleMatchingSize g.1 : ℝ) + (newTriangleNum g.1 g.2 : ℝ) := by
        exact_mod_cast maxTriangleMatchingSize_sup_le_add_newTriangleNum g.1 g.2
      have hgB : (newTriangleNum g.1 g.2 : ℝ) ≤ ε ^ 3 * d ^ ((3 : ℝ) / 2) := hg
      linarith
    dsimp only [γ]; rw [map_measureReal_apply measurable_sup_fst MeasurableSet.of_discrete]
    have hB_good : 1 - ε ≤ ((G(Fin n', q n')).prod G(Fin n', x)).real B := by
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hprod_bad; linarith
    exact hB_good.trans (measureReal_mono hB_imp (measure_ne_top _ _))

end Papers.arxiv_2405_13914
