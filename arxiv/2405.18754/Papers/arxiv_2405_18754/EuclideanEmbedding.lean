module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.Defs
public import Papers.arxiv_2405_18754.BoundedDegreeMIS
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacency Embedding in Euclidean Space (Lemma 4.4) and Euclidean Linear MDMS Instances

This module formalizes **Lemma 4.4** (`lem:adjacency_embedding`) of Fahrbach et al.
(`arXiv:2405.18754`) together with the real-space Euclidean gap calculation (`main.tex`
Appendix C.3) and the explicit encoded instance structure `EuclideanLinearMDMSInstance` for
**Theorem 4.5** (`EuclideanHardness.lean`).

## Main definitions

* `Papers.arxiv_2405_18754.adjacencyEmbedding`: degree-normalized self-loop + incidence
  embedding `h_G : V → EuclideanSpace ℝ (Fin (|V| + |E|))`.
* `Papers.arxiv_2405_18754.EuclideanLinearMDMSInstance`,
  `Papers.arxiv_2405_18754.encEuclideanLinearMDMSInstance`: explicit finite Euclidean linear
  MDMS instance with exact integer coordinates in `ℝ^dim`.
* `Papers.arxiv_2405_18754.EuclideanLinearMDMSInstance.pointReal`, `.IsValid`, `.groundSet`,
  `.utility`, `.obj`, `.opt`, `.sqDistNat`, `.divSqNat`, `.weightSumNat`.

## Main results

* `Papers.arxiv_2405_18754.dist_adjacencyEmbedding_of_not_adj`,
  `Papers.arxiv_2405_18754.dist_adjacencyEmbedding_of_adj`: **Lemma 4.4**.
* `Papers.arxiv_2405_18754.diversity_adjacencyEmbedding_of_isIndepSet`,
  `Papers.arxiv_2405_18754.diversity_adjacencyEmbedding_of_not_isIndepSet`.
* `Papers.arxiv_2405_18754.mdmsOpt_adjacencyEmbedding_degThree_gap`: real-space gap reduction
  from max-degree-3 MIS (`main.tex` Appendix C.3).
-/

public section

namespace Papers.arxiv_2405_18754

open Turing.MultiTapeTM

/-! ### Lemma 4.4 (`lem:adjacency_embedding`): Euclidean adjacency embedding -/

section AdjacencyEmbedding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical coordinate equivalence indexing `V ⊕ G.edgeFinset` by
`Fin (Fintype.card V + G.edgeFinset.card)`. -/
noncomputable def adjacencyEmbeddingEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    V ⊕ G.edgeFinset ≃ Fin (Fintype.card V + G.edgeFinset.card) :=
  ((Fintype.equivFin V).sumCongr
    ((Fintype.equivFin G.edgeFinset).trans (finCongr (Fintype.card_coe G.edgeFinset)))).trans
    finSumFinEquiv

/-- Degree-normalized adjacency embedding `h_G : V → ℝ^{n + m}` from **Lemma 4.4**
(`lem:adjacency_embedding`): coordinate `e ∈ E' = V ∪ E` takes value `√(1 / (2 (deg v + 1)))`
whenever `v ∈ e` and `0` otherwise. -/
noncomputable def adjacencyEmbedding (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    EuclideanSpace ℝ (Fin (Fintype.card V + G.edgeFinset.card)) :=
  WithLp.toLp 2 fun i ↦
    match (adjacencyEmbeddingEquiv G).symm i with
    | Sum.inl w => if w = v then Real.sqrt (1 / (2 * ((G.degree v : ℝ) + 1))) else 0
    | Sum.inr e => if v ∈ e.1 then Real.sqrt (1 / (2 * ((G.degree v : ℝ) + 1))) else 0

private theorem sum_incidence_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (c : ℝ) :
    (∑ e : G.edgeFinset, if v ∈ e.1 then c else 0) = (G.degree v : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1).card =
      (G.incidenceFinset v).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨SimpleGraph.mem_edgeFinset.1 e.2, (Finset.mem_filter.1 he).2⟩
    · intro e1 _ e2 _ h; exact Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_incidenceFinset] at he
      exact ⟨⟨e, SimpleGraph.mem_edgeFinset.2 he.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩, rfl⟩
  rw [hcard, SimpleGraph.card_incidenceFinset_eq_degree]

/-- Exact squared Euclidean distance formula for `adjacencyEmbedding G`: for distinct vertices
`u ≠ v`, `‖h_G(u) - h_G(v)‖₂² = 1` if `¬ G.Adj u v`, and
`1 - 1 / √((deg u + 1) · (deg v + 1))` if `G.Adj u v`. -/
theorem dist_sq_adjacencyEmbedding (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) ^ 2 =
      1 - if G.Adj u v then
        1 / Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) else 0 := by
  let a : ℝ := Real.sqrt (1 / (2 * ((G.degree u : ℝ) + 1)))
  let b : ℝ := Real.sqrt (1 / (2 * ((G.degree v : ℝ) + 1)))
  have hdu : (0 : ℝ) < (G.degree u : ℝ) + 1 := by positivity
  have hdv : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
  have ha_sq : a ^ 2 = 1 / (2 * ((G.degree u : ℝ) + 1)) :=
    Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 1 / (2 * ((G.degree v : ℝ) + 1)) :=
    Real.sq_sqrt (by positivity)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hreindex :
      (∑ i : Fin (Fintype.card V + G.edgeFinset.card),
        dist (adjacencyEmbedding G u i) (adjacencyEmbedding G v i) ^ 2) =
      (∑ w : V, ((if w = u then a else 0) - (if w = v then b else 0)) ^ 2) +
      (∑ e : G.edgeFinset, ((if u ∈ e.1 then a else 0) - (if v ∈ e.1 then b else 0)) ^ 2) := by
    rw [← Equiv.sum_comp (adjacencyEmbeddingEquiv G)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [adjacencyEmbedding, Equiv.symm_apply_apply, Real.dist_eq, sq_abs, a, b]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [adjacencyEmbedding, Equiv.symm_apply_apply, Real.dist_eq, sq_abs, a, b]
  rw [hreindex]
  have hself :
      (∑ w : V, ((if w = u then a else 0) - (if w = v then b else 0)) ^ 2) = a ^ 2 + b ^ 2 := by
    have hsplit : ∀ w : V, ((if w = u then a else 0) - (if w = v then b else 0)) ^ 2 =
        (if w = u then a ^ 2 else 0) + (if w = v then b ^ 2 else 0) := by
      intro w
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp
  have hedges :
      (∑ e : G.edgeFinset, ((if u ∈ e.1 then a else 0) - (if v ∈ e.1 then b else 0)) ^ 2) =
      (G.degree u : ℝ) * a ^ 2 + (G.degree v : ℝ) * b ^ 2 -
        2 * (∑ e : G.edgeFinset, if u ∈ e.1 ∧ v ∈ e.1 then a * b else 0) := by
    have hexp : ∀ e : G.edgeFinset,
        ((if u ∈ e.1 then a else 0) - (if v ∈ e.1 then b else 0)) ^ 2 =
        (if u ∈ e.1 then a ^ 2 else 0) + (if v ∈ e.1 then b ^ 2 else 0) -
          2 * (if u ∈ e.1 ∧ v ∈ e.1 then a * b else 0) := by
      intro e
      by_cases h1 : u ∈ e.1 <;> by_cases h2 : v ∈ e.1 <;> simp [h1, h2]
      ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_incidence_indicator G u (a ^ 2), sum_incidence_indicator G v (b ^ 2)]
  have hcross :
      (∑ e : G.edgeFinset, if u ∈ e.1 ∧ v ∈ e.1 then a * b else 0) =
      if G.Adj u v then a * b else 0 := by
    have hiff : ∀ e : G.edgeFinset, (u ∈ e.1 ∧ v ∈ e.1) ↔ e.1 = s(u, v) := by
      intro ⟨e', _⟩
      dsimp only
      constructor
      · rintro ⟨hu, hv⟩
        induction e' using Sym2.ind with
        | _ x y =>
          rw [Sym2.eq_iff]
          simp only [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl huv
      · intro heq; rw [heq]; simp
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
      let e0 : G.edgeFinset := ⟨s(u, v), hmem⟩
      have hsub : ∀ e : G.edgeFinset,
          (if u ∈ e.1 ∧ v ∈ e.1 then a * b else 0) = if e = e0 then a * b else 0 := by
        intro e
        have hEq : (u ∈ e.1 ∧ v ∈ e.1) ↔ e = e0 := by
          rw [hiff e, Subtype.ext_iff]
        simp only [hEq]
      simp_rw [hsub]
      simp
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : ¬ (u ∈ e.1 ∧ v ∈ e.1) := by
        rw [hiff e]
        intro heq
        exact hadj (SimpleGraph.mem_edgeFinset.1 (heq ▸ e.2))
      simp [hnot]
  rw [hself, hedges, hcross]
  have hdiag : a ^ 2 + b ^ 2 + ((G.degree u : ℝ) * a ^ 2 + (G.degree v : ℝ) * b ^ 2) = 1 := by
    rw [ha_sq, hb_sq]
    field_simp [hdu.ne', hdv.ne']
    ring
  have h2ab : 2 * (a * b) = 1 / Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) := by
    dsimp only [a, b]
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (1 / (2 * ((G.degree u : ℝ) + 1))) * (1 / (2 * ((G.degree v : ℝ) + 1))) =
        1 / (4 * (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1))) := by
      field_simp [hdu.ne', hdv.ne']; ring
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    have hsq_pos : 0 < Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) := by
      positivity
    field_simp [hsq_pos.ne']
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte]
    linarith
  · simp only [hadj, ↓reduceIte, mul_zero, sub_zero]
    linarith

/-- **Lemma 4.4 (`lem:adjacency_embedding`, non-adjacent case)**: If `u ≠ v` and `{u, v} ∉ E`, then
`‖h_G(u) - h_G(v)‖₂ = 1`. -/
theorem dist_adjacencyEmbedding_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) = 1 := by
  have hsq := dist_sq_adjacencyEmbedding G huv
  simp only [hnot, ↓reduceIte, sub_zero] at hsq
  have hnn : 0 ≤ dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) := dist_nonneg
  nlinarith

/-- **Lemma 4.4 (`lem:adjacency_embedding`, adjacent case)**: If `G` has maximum degree at most `Δ`
and `{u, v} ∈ E`, then `‖h_G(u) - h_G(v)‖₂ ≤ 1 - 1 / (2 · (Δ + 1))`. -/
theorem dist_adjacencyEmbedding_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ w : V, G.degree w ≤ Δ) {u v : V} (hadj : G.Adj u v) :
    dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) ≤ 1 - 1 / (2 * ((Δ : ℝ) + 1)) := by
  have hsq := dist_sq_adjacencyEmbedding G hadj.ne
  simp only [hadj, ↓reduceIte] at hsq
  have hdu : (G.degree u : ℝ) + 1 ≤ (Δ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hΔ u)
  have hdv : (G.degree v : ℝ) + 1 ≤ (Δ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hΔ v)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hprod_le : ((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1) ≤ ((Δ : ℝ) + 1) ^ 2 := by
    nlinarith
  have hsqrt_le : Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) ≤ (Δ : ℝ) + 1 := by
    calc Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1))
        ≤ Real.sqrt (((Δ : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = (Δ : ℝ) + 1 := Real.sqrt_sq hΔpos.le
  have hsqrt_pos : 0 < Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) := by
    positivity
  have hinv_ge : 1 / ((Δ : ℝ) + 1) ≤
      1 / Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) :=
    one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have hdist_sq_le : dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) ^ 2 ≤
      (1 - 1 / (2 * ((Δ : ℝ) + 1))) ^ 2 := by
    have hquad : 1 - 1 / ((Δ : ℝ) + 1) ≤ (1 - 1 / (2 * ((Δ : ℝ) + 1))) ^ 2 := by
      have : (1 - 1 / (2 * ((Δ : ℝ) + 1))) ^ 2 - (1 - 1 / ((Δ : ℝ) + 1)) =
          (1 / (2 * ((Δ : ℝ) + 1))) ^ 2 := by
        field_simp [hΔpos.ne']; ring
      nlinarith [sq_nonneg (1 / (2 * ((Δ : ℝ) + 1)))]
    linarith
  have hrhs_nn : 0 ≤ 1 - 1 / (2 * ((Δ : ℝ) + 1)) := by
    have : 1 / (2 * ((Δ : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  nlinarith [dist_nonneg (x := adjacencyEmbedding G u) (y := adjacencyEmbedding G v)]

/-- The adjacency embedding `adjacencyEmbedding G` is always injective on `V`. -/
theorem adjacencyEmbedding_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (adjacencyEmbedding G) := by
  intro u v heq
  by_contra huv
  have h0 : dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) ^ 2 = 0 := by
    simp [heq]
  have hsq := dist_sq_adjacencyEmbedding G huv
  rw [h0] at hsq
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte] at hsq
    have hdu : 1 ≤ G.degree u := by
      have hmem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).2 hadj
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨v, hmem⟩
    have hdv : 1 ≤ G.degree v := by
      have hmem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 hadj.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨u, hmem⟩
    have hprod : (4 : ℝ) ≤ ((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1) := by
      have h1 : (2 : ℝ) ≤ (G.degree u : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hdu
      have h2 : (2 : ℝ) ≤ (G.degree v : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hdv
      nlinarith
    have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) := Real.sqrt_le_sqrt hprod
    have hinv_le : 1 / Real.sqrt (((G.degree u : ℝ) + 1) * ((G.degree v : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hsqrt_ge
    linarith
  · simp only [hadj, ↓reduceIte, sub_zero] at hsq
    linarith

/-- For any independent set `S` with `2 ≤ |S|`, the embedded diversity is exactly `1`. -/
theorem diversity_adjacencyEmbedding_of_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hcard : 2 ≤ S.card) (hind : G.IsIndepSet (S : Set V)) :
    diversity (Finset.univ.image (adjacencyEmbedding G)) (S.image (adjacencyEmbedding G)) = 1 := by
  have hinj := adjacencyEmbedding_injective G
  have hcard' : 2 ≤ (S.image (adjacencyEmbedding G)).card := by
    rwa [Finset.card_image_of_injective _ hinj]
  have hle : diversity (Finset.univ.image (adjacencyEmbedding G))
      (S.image (adjacencyEmbedding G)) ≤ 1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    have hnot : ¬ G.Adj x y := hind hx hy hxy
    have hdist := dist_adjacencyEmbedding_of_not_adj G hxy hnot
    calc diversity (Finset.univ.image (adjacencyEmbedding G)) (S.image (adjacencyEmbedding G))
        ≤ dist (adjacencyEmbedding G x) (adjacencyEmbedding G y) :=
          diversity_le_dist (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
            (fun h ↦ hxy (hinj h))
      _ = 1 := hdist
  have hge : 1 ≤ diversity (Finset.univ.image (adjacencyEmbedding G))
      (S.image (adjacencyEmbedding G)) := by
    refine le_diversity_of_card_ge_two hcard' fun a ha b hb hab ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    have huv : u ≠ v := fun h ↦ hab (congrArg _ h)
    rw [dist_adjacencyEmbedding_of_not_adj G huv (hind hu hv huv)]
  linarith

/-- For any non-independent set `S` in a graph of max degree `≤ Δ`, the embedded diversity is at
most `1 - 1 / (2 · (Δ + 1))`. -/
theorem diversity_adjacencyEmbedding_of_not_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ w : V, G.degree w ≤ Δ) {S : Finset V} (hnot : ¬ G.IsIndepSet (S : Set V)) :
    diversity (Finset.univ.image (adjacencyEmbedding G)) (S.image (adjacencyEmbedding G)) ≤
      1 - 1 / (2 * ((Δ : ℝ) + 1)) := by
  have hinj := adjacencyEmbedding_injective G
  have hex : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.Adj u v := by
    by_contra hall
    apply hnot
    intro u hu v hv huv hadj
    exact hall ⟨u, hu, v, hv, huv, hadj⟩
  obtain ⟨u, hu, v, hv, huv, hadj⟩ := hex
  calc diversity (Finset.univ.image (adjacencyEmbedding G)) (S.image (adjacencyEmbedding G))
      ≤ dist (adjacencyEmbedding G u) (adjacencyEmbedding G v) :=
        diversity_le_dist (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
          (fun h ↦ huv (hinj h))
    _ ≤ 1 - 1 / (2 * ((Δ : ℝ) + 1)) := dist_adjacencyEmbedding_of_adj G hΔ hadj

/-- Real-space Euclidean gap theorem (`main.tex`, Appendix C.3, lines 1343–1378): embedding a
max-degree-3 graph via `adjacencyEmbedding G` with `α = 1 / (1 + 8 ε₀)`, uniform weights `α / k`,
and `λ = 1 - α` maps `α(G) ≥ k` to `OPT = 1` and `α(G) ≤ (1 - ε₀) k` to
`OPT ≤ 1 - ε₀ / (1 + 8 ε₀) ≤ 1 - ε₀ / (1 / ε₀ + 8)`. -/
theorem mdmsOpt_adjacencyEmbedding_degThree_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ w : V, G.degree w ≤ 3) {k : ℕ} (hk : 2 ≤ k) {ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1) :
    let α : ℝ := 1 / (1 + 8 * ε₀)
    let V_E := Finset.univ.image (adjacencyEmbedding G)
    let g : Finset (EuclideanSpace ℝ (Fin (Fintype.card V + G.edgeFinset.card))) → ℝ :=
      fun T ↦ ∑ _x ∈ T, α / (k : ℝ)
    ((∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k) →
      mdmsOpt V_E g (1 - α) k = 1) ∧
    ((∀ S : Finset V, G.IsIndepSet (S : Set V) → (S.card : ℝ) ≤ (1 - ε₀) * (k : ℝ)) →
      mdmsOpt V_E g (1 - α) k ≤ 1 - ε₀ / (1 + 8 * ε₀) ∧
      mdmsOpt V_E g (1 - α) k ≤ 1 - ε₀ / (1 / ε₀ + 8)) := by
  intro α V_E g
  have hinj := adjacencyEmbedding_injective G
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    linarith
  have hlam_nn : 0 ≤ 1 - α := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiam_le : diameter V_E ≤ 1 := by
    by_cases hVne : V_E.Nonempty
    · refine (diameter_le_iff hVne).2 fun a ha b hb ↦ ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hadj : G.Adj u v
        · have h1 := dist_adjacencyEmbedding_of_adj G hdeg hadj
          linarith
        · rw [dist_adjacencyEmbedding_of_not_adj G huv hadj]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hVne
      rw [hVne, diameter_empty]; norm_num
  have hobj_le1 : ∀ T ⊆ V_E, T.card ≤ k → mdmsObj V_E g (1 - α) T ≤ 1 := by
    intro T hTV hTcard
    rw [mdmsObj_eq_add]
    have hg_le : g T ≤ α := by
      dsimp only [g]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardR : (T.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hTcard
      calc (T.card : ℝ) * (α / (k : ℝ))
          ≤ (k : ℝ) * (α / (k : ℝ)) := mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = α := mul_div_cancel₀ α hk_pos.ne'
    have hdiv_le : diversity V_E T ≤ 1 := (diversity_le_diameter hTV).trans hdiam_le
    nlinarith
  constructor
  · rintro ⟨S, hSind, hScard⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨T, hTV, hTcard, hopt⟩ := exists_mdmsOpt_eq V_E g (1 - α) k
      rw [← hopt]
      exact hobj_le1 T hTV hTcard
    · let T := S.image (adjacencyEmbedding G)
      have hTV : T ⊆ V_E := Finset.image_subset_image (Finset.subset_univ S)
      have hTcard : T.card = k := by rw [Finset.card_image_of_injective _ hinj, hScard]
      have hdiv : diversity V_E T = 1 :=
        diversity_adjacencyEmbedding_of_isIndepSet G (by omega) hSind
      have hge := mdmsObj_le_mdmsOpt (V := V_E) (g := g) (lam := 1 - α) hTV hTcard.le
      rw [mdmsObj_eq_add, hdiv] at hge
      have hgT : g T = α := by
        dsimp only [g]
        rw [Finset.sum_const, nsmul_eq_mul, hTcard, mul_div_cancel₀ α hk_pos.ne']
      linarith
  · intro hno
    have hmain : mdmsOpt V_E g (1 - α) k ≤ 1 - ε₀ / (1 + 8 * ε₀) := by
      obtain ⟨T, hTV, hTcard, hopt⟩ := exists_mdmsOpt_eq V_E g (1 - α) k
      rw [← hopt, mdmsObj_eq_add]
      let S : Finset V := Finset.univ.filter fun v ↦ adjacencyEmbedding G v ∈ T
      have hST : T = S.image (adjacencyEmbedding G) := by
        ext x
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxT
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (hTV hxT)
          exact ⟨v, hxT, rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact hv
      have hScard : S.card = T.card := by
        rw [hST, Finset.card_image_of_injective _ hinj]
      have hgT : g T = (S.card : ℝ) * (α / (k : ℝ)) := by
        dsimp only [g]; rw [Finset.sum_const, nsmul_eq_mul, hScard]
      by_cases hSind : G.IsIndepSet (S : Set V)
      · have hSle : (S.card : ℝ) ≤ (1 - ε₀) * (k : ℝ) := hno S hSind
        have hg_le : g T ≤ (1 - ε₀) * α := by
          rw [hgT]
          calc (S.card : ℝ) * (α / (k : ℝ))
              ≤ ((1 - ε₀) * (k : ℝ)) * (α / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right hSle (by positivity)
            _ = (1 - ε₀) * α := by field_simp [hk_pos.ne']
        have hdiv_le : diversity V_E T ≤ 1 := (diversity_le_diameter hTV).trans hdiam_le
        have heq : 1 - ε₀ * α = 1 - ε₀ / (1 + 8 * ε₀) := by dsimp [α]; ring
        nlinarith
      · have hdiv_le : diversity V_E T ≤ 7 / 8 := by
          rw [hST]
          have h1 := diversity_adjacencyEmbedding_of_not_isIndepSet G hdeg hSind
          norm_num at h1
          exact h1
        have hg_le : g T ≤ α := by
          rw [hgT]
          have hcardR : (S.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (hScard.symm ▸ hTcard)
          calc (S.card : ℝ) * (α / (k : ℝ))
              ≤ (k : ℝ) * (α / (k : ℝ)) := mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = α := mul_div_cancel₀ α hk_pos.ne'
        have heq : α + (1 - α) * (7 / 8 : ℝ) = 1 - ε₀ / (1 + 8 * ε₀) := by
          dsimp [α]
          field_simp [show (1 + 8 * ε₀ : ℝ) ≠ 0 by positivity]
          ring
        nlinarith
    refine ⟨hmain, hmain.trans ?_⟩
    have hcomp : ε₀ / (1 / ε₀ + 8) ≤ ε₀ / (1 + 8 * ε₀) := by
      have hrew : ε₀ / (1 / ε₀ + 8) = ε₀ ^ 2 / (1 + 8 * ε₀) := by
        field_simp [hε0.ne', show (1 + 8 * ε₀ : ℝ) ≠ 0 by positivity]
      rw [hrew]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith

end AdjacencyEmbedding

/-! ### Explicit finite Euclidean Linear MDMS instances -/

/-- An explicit finite instance of Max-Min Diversification with Monotone Linear Utility in
Euclidean space `ℝ^dim` with exact nonnegative integer coordinates, integer weights, integer
trade-off `λ`, cardinality budget `k`, and gap threshold `target`. -/
@[ext]
structure EuclideanLinearMDMSInstance where
  /-- Ambient Euclidean dimension `d`. -/
  dim : ℕ
  /-- Point coordinates (`coords[i]` is the `d`-vector of point `i`). -/
  coords : List (List ℕ)
  /-- Nonnegative integer vertex weights `w(i)`. -/
  weights : List ℕ
  /-- Nonnegative integer diversity trade-off parameter `λ`. -/
  lam : ℕ
  /-- Cardinality budget `k`. -/
  k : ℕ
  /-- Objective threshold for the gap promise problem. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `EuclideanLinearMDMSInstance`. -/
enc_structure encEuclideanLinearMDMSInstance : EuclideanLinearMDMSInstance where
  dim : encUnary,
  coords : (encList (encList encNat)),
  weights : (encList encNat),
  lam : encNat,
  k : encUnary,
  target : encNat

namespace EuclideanLinearMDMSInstance

/-- Number of points in the instance. -/
@[expose] def size (inst : EuclideanLinearMDMSInstance) : ℕ :=
  inst.weights.length

theorem size_eq_weights_length (inst : EuclideanLinearMDMSInstance) :
    inst.size = inst.weights.length := rfl

/-- Real coordinate vector of point `i` in `EuclideanSpace ℝ (Fin inst.dim)`. -/
@[expose] noncomputable def pointReal (inst : EuclideanLinearMDMSInstance) (i : Fin inst.size) :
    EuclideanSpace ℝ (Fin inst.dim) :=
  WithLp.toLp 2 fun j ↦ ((inst.coords.getD i.1 []).getD j.1 0 : ℝ)

/-- Validity predicate: matching lengths, uniform row dimension `dim`, and pairwise distinct
Euclidean points. -/
@[expose] def IsValid (inst : EuclideanLinearMDMSInstance) : Prop :=
  inst.coords.length = inst.weights.length ∧
  (∀ row ∈ inst.coords, row.length = inst.dim) ∧
  (∀ i < inst.size, ∀ j < inst.size, i ≠ j → inst.coords.getD i [] ≠ inst.coords.getD j [])

theorem pointReal_injective {inst : EuclideanLinearMDMSInstance} (h : inst.IsValid) :
    Function.Injective inst.pointReal := by
  intro i j heq
  by_contra hij
  have hne : inst.coords.getD i.1 [] ≠ inst.coords.getD j.1 [] :=
    h.2.2 i.1 i.2 j.1 j.2 (fun hval ↦ hij (Fin.ext hval))
  have hi_lt : i.1 < inst.coords.length := by rw [h.1]; exact i.2
  have hj_lt : j.1 < inst.coords.length := by rw [h.1]; exact j.2
  have hi_mem : inst.coords.getD i.1 [] ∈ inst.coords := by
    simp [List.getD_eq_getElem?_getD, hi_lt]
  have hj_mem : inst.coords.getD j.1 [] ∈ inst.coords := by
    simp [List.getD_eq_getElem?_getD, hj_lt]
  have hi_len : (inst.coords.getD i.1 []).length = inst.dim := h.2.1 _ hi_mem
  have hj_len : (inst.coords.getD j.1 []).length = inst.dim := h.2.1 _ hj_mem
  apply hne
  refine List.ext_getElem (hi_len.trans hj_len.symm) fun m hm1 hm2 ↦ ?_
  have hm : m < inst.dim := hi_len ▸ hm1
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin inst.dim) ↦ x ⟨m, hm⟩) heq
  dsimp only [pointReal] at hcoord
  have hnat : (inst.coords.getD i.1 []).getD m 0 = (inst.coords.getD j.1 []).getD m 0 := by
    exact_mod_cast hcoord
  have h1 : (inst.coords.getD i.1 []).getD m 0 = (inst.coords.getD i.1 [])[m]?.getD 0 :=
    List.getD_eq_getElem?_getD
  have h2 : (inst.coords.getD j.1 []).getD m 0 = (inst.coords.getD j.1 [])[m]?.getD 0 :=
    List.getD_eq_getElem?_getD
  rw [h1, h2, List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
    Option.getD_some, Option.getD_some] at hnat
  exact hnat

/-- The finite ground set of points in `EuclideanSpace ℝ (Fin inst.dim)`. -/
@[expose] noncomputable def groundSet (inst : EuclideanLinearMDMSInstance) :
    Finset (EuclideanSpace ℝ (Fin inst.dim)) :=
  Finset.univ.image inst.pointReal

/-- Linear weight function on `EuclideanSpace ℝ (Fin inst.dim)` supported on `inst.groundSet`. -/
@[expose] noncomputable def pointWeight (inst : EuclideanLinearMDMSInstance)
    (x : EuclideanSpace ℝ (Fin inst.dim)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin inst.size ↦ inst.pointReal i = x),
    (inst.weights.getD i.1 0 : ℝ)

/-- Monotone linear utility function `g(T) = ∑ x ∈ T, pointWeight x`. -/
@[expose] noncomputable def utility (inst : EuclideanLinearMDMSInstance)
    (T : Finset (EuclideanSpace ℝ (Fin inst.dim))) : ℝ :=
  ∑ x ∈ T, inst.pointWeight x

theorem utility_image_eq {inst : EuclideanLinearMDMSInstance} (h : inst.IsValid)
    (S : Finset (Fin inst.size)) :
    inst.utility (S.image inst.pointReal) = ∑ i ∈ S, (inst.weights.getD i.1 0 : ℝ) := by
  have hinj := pointReal_injective h
  unfold utility pointWeight
  rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ.filter fun j : Fin inst.size ↦ inst.pointReal j = inst.pointReal i) =
      {i} := by
    ext j; simp [hinj.eq_iff]
  rw [hfilt]; simp

/-- MDMS objective value of a vertex subset `S ⊆ Fin inst.size` in `EuclideanSpace ℝ (Fin dim)`. -/
@[expose] noncomputable def obj (inst : EuclideanLinearMDMSInstance)
    (S : Finset (Fin inst.size)) : ℝ :=
  mdmsObj inst.groundSet inst.utility (inst.lam : ℝ) (S.image inst.pointReal)

theorem obj_eq_add (inst : EuclideanLinearMDMSInstance) (S : Finset (Fin inst.size)) :
    inst.obj S =
      inst.utility (S.image inst.pointReal) +
        (inst.lam : ℝ) * diversity inst.groundSet (S.image inst.pointReal) := by
  unfold obj
  exact mdmsObj_eq_add ..

/-- Optimal Euclidean linear MDMS value `OPT` over subsets of `inst.groundSet` of size `≤ k`. -/
@[expose] noncomputable def opt (inst : EuclideanLinearMDMSInstance) : ℝ := by
  classical
  exact if inst.IsValid then
    mdmsOpt inst.groundSet inst.utility (inst.lam : ℝ) inst.k
  else 0

theorem opt_eq_of_isValid {inst : EuclideanLinearMDMSInstance} (h : inst.IsValid) :
    inst.opt = mdmsOpt inst.groundSet inst.utility (inst.lam : ℝ) inst.k := by
  classical
  simp [opt, h]

theorem obj_le_opt {inst : EuclideanLinearMDMSInstance} (h : inst.IsValid)
    {S : Finset (Fin inst.size)} (hcard : S.card ≤ inst.k) :
    inst.obj S ≤ inst.opt := by
  rw [opt_eq_of_isValid h]
  unfold obj
  exact mdmsObj_le_mdmsOpt (Finset.image_subset_image (Finset.subset_univ S))
    ((Finset.card_image_le).trans hcard)

theorem exists_opt_subset {inst : EuclideanLinearMDMSInstance} (h : inst.IsValid) :
    ∃ S : Finset (Fin inst.size), S.card ≤ inst.k ∧ inst.obj S = inst.opt := by
  rw [opt_eq_of_isValid h]
  obtain ⟨T, hTV, hTcard, hopt⟩ := exists_mdmsOpt_eq inst.groundSet inst.utility (inst.lam : ℝ)
    inst.k
  let S : Finset (Fin inst.size) := Finset.univ.filter fun i ↦ inst.pointReal i ∈ T
  have hST : S.image inst.pointReal = T := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hxT
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hTV hxT)
      exact ⟨i, hxT, rfl⟩
  have hScard : S.card ≤ inst.k := by
    rw [← Finset.card_image_of_injective S (pointReal_injective h), hST]
    exact hTcard
  exact ⟨S, hScard, by unfold obj; rw [hST, hopt]⟩

/-! ### Exact integer squared distances and objective evaluators -/

/-- Convert a list of candidate vertex indices to a `Finset (Fin inst.size)`. -/
@[expose] def toFinset (inst : EuclideanLinearMDMSInstance) (S : List ℕ) : Finset (Fin inst.size) :=
  Finset.univ.filter fun i ↦ i.1 ∈ S

theorem mem_toFinset_iff (inst : EuclideanLinearMDMSInstance) (S : List ℕ) (i : Fin inst.size) :
    i ∈ inst.toFinset S ↔ i.1 ∈ S := by
  simp [toFinset]

/-- Deduplicated in-range vertex indices selected by `S`. -/
@[expose] def selectedIndices (inst : EuclideanLinearMDMSInstance) (S : List ℕ) : List ℕ :=
  (List.range inst.size).filter fun i ↦ S.any fun x ↦ x == i

theorem mem_selectedIndices_iff (inst : EuclideanLinearMDMSInstance) (S : List ℕ) (i : ℕ) :
    i ∈ inst.selectedIndices S ↔ i < inst.size ∧ i ∈ S := by
  simp only [selectedIndices, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, x, hx, h2⟩ ↦ ⟨h1, h2 ▸ hx⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, i, h2, rfl⟩⟩

theorem nodup_selectedIndices (inst : EuclideanLinearMDMSInstance) (S : List ℕ) :
    (inst.selectedIndices S).Nodup :=
  (List.nodup_range (n := inst.size)).filter _

/-- Exact integer squared Euclidean distance between coordinate rows `p` and `q` in dimension `d`.
-/
@[expose] def sqDistNat (d : ℕ) (p q : List ℕ) : ℕ :=
  ((List.range d).map fun j ↦
    let a := p.getD j 0
    let b := q.getD j 0
    let diff := if a ≤ b then b - a else a - b
    diff * diff).sum

/-- Exact integer squared Euclidean distance between points `i` and `j` of `inst`. -/
@[expose] def ptSqDistNat (inst : EuclideanLinearMDMSInstance) (i j : ℕ) : ℕ :=
  sqDistNat inst.dim (inst.coords.getD i []) (inst.coords.getD j [])

theorem ptSqDistNat_eq_sqDistNat (inst : EuclideanLinearMDMSInstance) (i j : ℕ) :
    inst.ptSqDistNat i j =
      sqDistNat inst.dim (inst.coords.getD i []) (inst.coords.getD j []) := rfl

theorem sqDistNat_eq_sum_zip {l1 l2 : List ℕ} {d : ℕ} (h1 : l1.length = d) (h2 : l2.length = d) :
    sqDistNat d l1 l2 =
      ((l1.zip l2).map fun p ↦
        let diff := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
        diff * diff).sum := by
  unfold sqDistNat
  congr 1
  refine List.ext_getElem (by simp [h1, h2]) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  simp [List.getD_eq_getElem?_getD, hi1, h1, h2]

theorem cast_ptSqDistNat_eq_dist_sq (inst : EuclideanLinearMDMSInstance)
    (i j : Fin inst.size) :
    (inst.ptSqDistNat i.1 j.1 : ℝ) = dist (inst.pointReal i) (inst.pointReal j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  unfold ptSqDistNat sqDistNat pointReal
  rw [← List.sum_toFinset _ (List.nodup_range (n := inst.dim)), Nat.cast_sum]
  refine Finset.sum_bij (fun m hm ↦ ⟨m, by
      simp only [List.mem_toFinset, List.mem_range] at hm; exact hm⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun m _ ↦ ⟨m.1, by simp [m.2], rfl⟩)
    fun m hm ↦ ?_
  dsimp only
  rw [Real.dist_eq, sq_abs]
  set a := (inst.coords.getD i.1 []).getD m 0
  set b := (inst.coords.getD j.1 []).getD m 0
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte, Nat.cast_mul, Nat.cast_sub hab]
    ring
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    simp only [hab, ↓reduceIte, Nat.cast_mul, Nat.cast_sub hba]
    ring

theorem sqrt_ptSqDistNat_eq_dist (inst : EuclideanLinearMDMSInstance)
    (i j : Fin inst.size) :
    Real.sqrt (inst.ptSqDistNat i.1 j.1 : ℝ) = dist (inst.pointReal i) (inst.pointReal j) := by
  rw [cast_ptSqDistNat_eq_dist_sq, Real.sqrt_sq dist_nonneg]

/-- Exact integer squared diameter of `inst.groundSet`. -/
@[expose] def diamSqNat (inst : EuclideanLinearMDMSInstance) : ℕ :=
  ((List.range inst.size).flatMap fun i ↦
    (List.range inst.size).map fun j ↦ inst.ptSqDistNat i j).foldl max 0

/-- Exact integer squared diversity of a candidate index list `S`. -/
@[expose] def divSqNat (inst : EuclideanLinearMDMSInstance) (S : List ℕ) : ℕ :=
  let T := inst.selectedIndices S
  if T.length < 2 then inst.diamSqNat
  else
    (T.flatMap fun i ↦ (T.filter fun j ↦ decide (i ≠ j)).map fun j ↦
      inst.ptSqDistNat i j).foldl min inst.diamSqNat

/-- Exact integer total weight of a candidate index list `S`. -/
@[expose] def weightSumNat (inst : EuclideanLinearMDMSInstance) (S : List ℕ) : ℕ :=
  ((inst.selectedIndices S).map fun i ↦ inst.weights.getD i 0).sum

private theorem foldl_max_eq_init_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a x) with h | h
    · rw [h]
      rcases max_choice a x with hm | hm
      · exact Or.inl hm
      · right; rw [hm]; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

private theorem mem_le_foldl_max {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (le_max_right a x).trans (le_foldl_max_init ys (max a x))
    · exact ih hx'

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  rcases foldl_max_eq_init_or_mem l a with h | h
  · rw [h]; exact ha
  · exact hl _ h

theorem ptSqDistNat_le_diamSqNat (inst : EuclideanLinearMDMSInstance) {i j : ℕ}
    (hi : i < inst.size) (hj : j < inst.size) :
    inst.ptSqDistNat i j ≤ inst.diamSqNat := by
  unfold diamSqNat
  refine mem_le_foldl_max ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨i, hi, j, hj, rfl⟩

theorem diamSqNat_le_of_forall (inst : EuclideanLinearMDMSInstance) {b : ℕ}
    (h : ∀ i < inst.size, ∀ j < inst.size, inst.ptSqDistNat i j ≤ b) :
    inst.diamSqNat ≤ b := by
  unfold diamSqNat
  refine foldl_max_le (Nat.zero_le _) fun x hx ↦ ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, j, hj, rfl⟩ := hx
  exact h i hi j hj

private theorem foldl_min_eq_init_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min a x) with h | h
    · rw [h]
      rcases min_choice a x with hm | hm
      · exact Or.inl hm
      · right; rw [hm]; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min a x)).trans (min_le_left a x)

private theorem foldl_min_le_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (foldl_min_le_init ys (min a x)).trans (min_le_right a x)
    · exact ih hx'

private theorem le_foldl_min {l : List ℕ} {a b : ℕ} (ha : b ≤ a) (hl : ∀ x ∈ l, b ≤ x) :
    b ≤ l.foldl min a := by
  rcases foldl_min_eq_init_or_mem l a with h | h
  · rw [h]; exact ha
  · exact hl _ h

theorem sqrt_diamSqNat_eq_diameter (inst : EuclideanLinearMDMSInstance) :
    Real.sqrt (inst.diamSqNat : ℝ) = diameter inst.groundSet := by
  rcases Nat.eq_zero_or_pos inst.size with hsize | hsize
  · have hgs : inst.groundSet = ∅ := by
      ext x; simp only [groundSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨i, _⟩; exact absurd i.2 (by omega)
    simp [diamSqNat, hsize, hgs, diameter_empty]
  · have hVne : inst.groundSet.Nonempty :=
      ⟨inst.pointReal ⟨0, hsize⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine le_antisymm ?_ ?_
    · rcases foldl_max_eq_init_or_mem _ 0 with h0 | hmem
      · rw [diamSqNat, h0]; simp [diameter_nonneg]
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
        obtain ⟨i, hi, j, hj, heq⟩ := hmem
        rw [diamSqNat, ← heq, sqrt_ptSqDistNat_eq_dist inst ⟨i, hi⟩ ⟨j, hj⟩]
        exact dist_le_diameter
          (Finset.mem_image_of_mem inst.pointReal (Finset.mem_univ (⟨i, hi⟩ : Fin inst.size)))
          (Finset.mem_image_of_mem inst.pointReal (Finset.mem_univ (⟨j, hj⟩ : Fin inst.size)))
    · refine (diameter_le_iff hVne).2 fun a ha b hb ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      rw [← sqrt_ptSqDistNat_eq_dist inst i j]
      refine Real.sqrt_le_sqrt (Nat.cast_le.2 (mem_le_foldl_max ?_))
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i.1, i.2, j.1, j.2, rfl⟩

theorem sqrt_divSqNat_eq_diversity (inst : EuclideanLinearMDMSInstance) (h : inst.IsValid)
    (S : List ℕ) :
    Real.sqrt (inst.divSqNat S : ℝ) =
      diversity inst.groundSet ((inst.toFinset S).image inst.pointReal) := by
  have hinj := pointReal_injective h
  have hTcard : (inst.selectedIndices S).length = (inst.toFinset S).card := by
    rw [← List.toFinset_card_of_nodup (nodup_selectedIndices inst S)]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i, ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).1⟩)
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).2⟩)
      (fun _ _ _ _ he ↦ congrArg Fin.val he)
      fun i hi ↦ ⟨i.1, List.mem_toFinset.2 ((mem_selectedIndices_iff inst S i.1).2
        ⟨i.2, (Finset.mem_filter.1 hi).2⟩), rfl⟩
  have himg_card : ((inst.toFinset S).image inst.pointReal).card =
      (inst.selectedIndices S).length := by
    rw [Finset.card_image_of_injective _ hinj, hTcard]
  unfold divSqNat
  by_cases hlt : (inst.selectedIndices S).length < 2
  · simp only [hlt, ↓reduceIte]
    rw [sqrt_diamSqNat_eq_diameter, diversity_eq_diameter_of_card_le_one (by omega)]
  · simp only [hlt, ↓reduceIte]
    have hge2 : 2 ≤ ((inst.toFinset S).image inst.pointReal).card := by omega
    refine le_antisymm ?_ ?_
    · refine le_diversity_of_card_ge_two hge2 fun a ha b hb hab ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      have hij : i.1 ≠ j.1 := fun heq ↦ hab (congrArg inst.pointReal (Fin.ext heq))
      rw [← sqrt_ptSqDistNat_eq_dist inst i j]
      refine Real.sqrt_le_sqrt (Nat.cast_le.2 (foldl_min_le_mem ?_))
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨i.1, (mem_selectedIndices_iff inst S i.1).2 ⟨i.2, (Finset.mem_filter.1 hi).2⟩,
        j.1, ⟨(mem_selectedIndices_iff inst S j.1).2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩, hij⟩, rfl⟩
    · rcases foldl_min_eq_init_or_mem _ inst.diamSqNat with hinit | hmem
      · rw [hinit, sqrt_diamSqNat_eq_diameter]
        exact diversity_le_diameter (Finset.image_subset_image (Finset.subset_univ _))
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
        obtain ⟨i, hi, j, ⟨hj, hij⟩, heq⟩ := hmem
        have hi' := (mem_selectedIndices_iff inst S i).1 hi
        have hj' := (mem_selectedIndices_iff inst S j).1 hj
        rw [← heq, sqrt_ptSqDistNat_eq_dist inst ⟨i, hi'.1⟩ ⟨j, hj'.1⟩]
        exact diversity_le_dist
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'.2⟩))
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'.2⟩))
          (fun hEq ↦ hij (congrArg Fin.val (hinj hEq)))

theorem cast_weightSumNat_eq_utility (inst : EuclideanLinearMDMSInstance) (h : inst.IsValid)
    (S : List ℕ) :
    (inst.weightSumNat S : ℝ) = inst.utility ((inst.toFinset S).image inst.pointReal) := by
  rw [utility_image_eq h]
  unfold weightSumNat
  rw [← List.sum_toFinset _ (nodup_selectedIndices inst S), Nat.cast_sum]
  refine Finset.sum_bij
    (fun i hi ↦ ⟨i, ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).1⟩)
    (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).2⟩)
    (fun _ _ _ _ he ↦ congrArg Fin.val he)
    (fun i hi ↦ ⟨i.1, List.mem_toFinset.2 ((mem_selectedIndices_iff inst S i.1).2
      ⟨i.2, (Finset.mem_filter.1 hi).2⟩), rfl⟩)
    fun _ _ ↦ rfl

theorem obj_toFinset_eq (inst : EuclideanLinearMDMSInstance) (h : inst.IsValid) (S : List ℕ) :
    inst.obj (inst.toFinset S) =
      (inst.weightSumNat S : ℝ) + (inst.lam : ℝ) * Real.sqrt (inst.divSqNat S : ℝ) := by
  unfold obj
  rw [mdmsObj_eq_add, cast_weightSumNat_eq_utility inst h S, sqrt_divSqNat_eq_diversity inst h S]

/-! ### Polynomial-time computability of `sqDistNat`, `diamSqNat`, `divSqNat`, `weightSumNat` -/

private theorem computableInPolyTime_binary_max :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat := by
  have heq : (fun p : ℕ × ℕ ↦ max p.1 p.2) =
      fun p ↦ if decide (p.1 < p.2) then p.2 else p.1 := by
    funext p
    by_cases h : p.1 < p.2
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  rw [heq]
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact hcond.ite' (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)

private theorem computableInPolyTime_binary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.1 p.2) (encPair encNat encNat) encNat := by
  have heq : (fun p : ℕ × ℕ ↦ min p.1 p.2) =
      fun p ↦ if decide (p.1 < p.2) then p.1 else p.2 := by
    funext p
    by_cases h : p.1 < p.2
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (Nat.le_of_not_lt h)]
  rw [heq]
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact hcond.ite' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)

private theorem computableInPolyTime_listFoldlMax :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 0) (encList encNat) encNat := by
  refine ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) computableInPolyTime_binary_max
    (B := fun l ↦ (encList encNat l).length) .self (fun l i _ ↦ ?_)
  rcases foldl_max_eq_init_or_mem (l.take i) 0 with h0 | hmem
  · rw [h0]; simp [encNat_apply]
  · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      l _ (List.mem_of_mem_take hmem))

private theorem computableInPolyTime_listFoldlMin :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.foldl min p.1)
      (encPair encNat (encList encNat)) encNat := by
  refine ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
    (ComputableInPolyTime.snd encNat (encList encNat))
    (ComputableInPolyTime.fst encNat (encList encNat))
    computableInPolyTime_binary_min
    (B := fun p ↦ (encPair encNat (encList encNat) p).length) .self (fun p i _ ↦ ?_)
  rcases foldl_min_eq_init_or_mem (p.2.take i) p.1 with h0 | hmem
  · rw [h0]
    simp only [length_encPair]; omega
  · have h1 := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      p.2 _ (List.mem_of_mem_take hmem)
    simp only [length_encPair]; omega

theorem computableInPolyTime_sqDistNat :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ sqDistNat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList encNat)) encNat := by
  unfold sqDistNat
  let encIn := encPair (encPair encUnary (encList encNat)) (encList encNat)
  have hd : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) (encList encNat)).trans
      (ComputableInPolyTime.fst encUnary (encList encNat))
  have hp : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) (encList encNat)).trans
      (ComputableInPolyTime.snd encUnary (encList encNat))
  have hq : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd (encPair encUnary (encList encNat)) (encList encNat)
  refine ComputableInPolyTime.binary_sum.comp ?_
  refine ComputableInPolyTime.mapWithInput (hd.trans ComputableInPolyTime.range) ?_
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have hj := ComputableInPolyTime.snd encIn encUnary
  have ha := ComputableInPolyTime.listGetDWithInput (h1.trans hp) hj 0
  have hb := ComputableInPolyTime.listGetDWithInput (h1.trans hq) hj 0
  have hle : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        decide ((q.1.1.2.getD q.2 0) ≤ (q.1.2.getD q.2 0)))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.binary_le' ha hb
  have hdiff_dec := ComputableInPolyTime.ite' hle
    (ComputableInPolyTime.binary_sub' hb ha) (ComputableInPolyTime.binary_sub' ha hb)
  have hdiff : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        if q.1.1.2.getD q.2 0 ≤ q.1.2.getD q.2 0 then q.1.2.getD q.2 0 - q.1.1.2.getD q.2 0
        else q.1.1.2.getD q.2 0 - q.1.2.getD q.2 0)
      (encPair encIn encUnary) encNat :=
    hdiff_dec.of_enc_eq fun q ↦ by
      by_cases h : q.1.1.2.getD q.2 0 ≤ q.1.2.getD q.2 0 <;> simp
  exact ComputableInPolyTime.binary_mul' hdiff hdiff

theorem computableInPolyTime_ptSqDistNat :
    ComputableInPolyTime (fun p : (EuclideanLinearMDMSInstance × ℕ) × ℕ ↦
        p.1.1.ptSqDistNat p.1.2 p.2)
      (encPair (encPair encEuclideanLinearMDMSInstance encUnary) encUnary) encNat := by
  unfold ptSqDistNat
  let encIn := encPair (encPair encEuclideanLinearMDMSInstance encUnary) encUnary
  have hinst : ComputableInPolyTime (fun p : (EuclideanLinearMDMSInstance × ℕ) × ℕ ↦ p.1.1)
      encIn encEuclideanLinearMDMSInstance :=
    (ComputableInPolyTime.fst (encPair encEuclideanLinearMDMSInstance encUnary) encUnary).trans
      (ComputableInPolyTime.fst encEuclideanLinearMDMSInstance encUnary)
  have hi : ComputableInPolyTime (fun p : (EuclideanLinearMDMSInstance × ℕ) × ℕ ↦ p.1.2)
      encIn encUnary :=
    (ComputableInPolyTime.fst (encPair encEuclideanLinearMDMSInstance encUnary) encUnary).trans
      (ComputableInPolyTime.snd encEuclideanLinearMDMSInstance encUnary)
  have hj : ComputableInPolyTime (fun p : (EuclideanLinearMDMSInstance × ℕ) × ℕ ↦ p.2)
      encIn encUnary :=
    ComputableInPolyTime.snd (encPair encEuclideanLinearMDMSInstance encUnary) encUnary
  have hdim := encEuclideanLinearMDMSInstance_dim_polyTime hinst
  have hcoords := encEuclideanLinearMDMSInstance_coords_polyTime hinst
  have hri := ComputableInPolyTime.listGetDWithInput hcoords hi []
  have hrj := ComputableInPolyTime.listGetDWithInput hcoords hj []
  exact ((hdim.prod hri).prod hrj).trans computableInPolyTime_sqDistNat

theorem computableInPolyTime_selectedIndices :
    ComputableInPolyTime (fun p : EuclideanLinearMDMSInstance × List ℕ ↦
        p.1.selectedIndices p.2)
      (encPair encEuclideanLinearMDMSInstance (encList encUnary)) (encList encUnary) := by
  unfold selectedIndices size
  let encIn := encPair encEuclideanLinearMDMSInstance (encList encUnary)
  have hinst := ComputableInPolyTime.fst encEuclideanLinearMDMSInstance (encList encUnary)
  have hS := ComputableInPolyTime.snd encEuclideanLinearMDMSInstance (encList encUnary)
  have hsz := (encEuclideanLinearMDMSInstance_weights_polyTime hinst).trans
    (ComputableInPolyTime.length_list _)
  refine ComputableInPolyTime.filterWithInput (hsz.trans ComputableInPolyTime.range) ?_
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  refine ComputableInPolyTime.anyWithInput (h1.trans hS) ?_
  have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
  have hx := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
  exact ComputableInPolyTime.unary_beq hx (h2.trans hi)

theorem computableInPolyTime_diamSqNat :
    ComputableInPolyTime diamSqNat encEuclideanLinearMDMSInstance encNat := by
  unfold diamSqNat size
  have hinst : ComputableInPolyTime (fun x : EuclideanLinearMDMSInstance ↦ x)
      encEuclideanLinearMDMSInstance encEuclideanLinearMDMSInstance := .id'
  have hsz := (encEuclideanLinearMDMSInstance_weights_polyTime hinst).trans
    (ComputableInPolyTime.length_list _)
  refine computableInPolyTime_listFoldlMax.comp ?_
  refine ComputableInPolyTime.flatMapWithInput (hsz.trans ComputableInPolyTime.range) ?_
  have h1 := ComputableInPolyTime.fst encEuclideanLinearMDMSInstance encUnary
  exact ComputableInPolyTime.mapWithInput ((h1.trans hsz).trans ComputableInPolyTime.range)
    computableInPolyTime_ptSqDistNat

theorem computableInPolyTime_divSqNat :
    ComputableInPolyTime (fun p : EuclideanLinearMDMSInstance × List ℕ ↦ p.1.divSqNat p.2)
      (encPair encEuclideanLinearMDMSInstance (encList encUnary)) encNat := by
  unfold divSqNat
  let encIn := encPair encEuclideanLinearMDMSInstance (encList encUnary)
  have hinst := ComputableInPolyTime.fst encEuclideanLinearMDMSInstance (encList encUnary)
  have hT := computableInPolyTime_selectedIndices
  have hdiam := hinst.trans computableInPolyTime_diamSqNat
  have hcond : ComputableInPolyTime
      (fun p : EuclideanLinearMDMSInstance × List ℕ ↦
        decide ((p.1.selectedIndices p.2).length < 2)) encIn encBool :=
    ComputableInPolyTime.unary_lt' (hT.trans (ComputableInPolyTime.length_list _)) (.const 2)
  have hpairs : ComputableInPolyTime
      (fun p : EuclideanLinearMDMSInstance × List ℕ ↦
        (p.1.selectedIndices p.2).flatMap fun i ↦
          ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map fun j ↦
            p.1.ptSqDistNat i j)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hT ?_
    have h1 := ComputableInPolyTime.fst encIn encUnary
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hfilt : ComputableInPolyTime
        (fun q : (EuclideanLinearMDMSInstance × List ℕ) × ℕ ↦
          (q.1.1.selectedIndices q.1.2).filter fun j ↦ decide (q.2 ≠ j))
        (encPair encIn encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (h1.trans hT) ?_
      have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
      have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
      exact ComputableInPolyTime.decide_ne (h2.trans hi) hj
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have h2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
    have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    exact (((h2.trans (h1.trans hinst)).prod (h2.trans hi)).prod hj).trans
      computableInPolyTime_ptSqDistNat
  have hmin := (hdiam.prod hpairs).trans computableInPolyTime_listFoldlMin
  have heq : (fun p : EuclideanLinearMDMSInstance × List ℕ ↦
      if (p.1.selectedIndices p.2).length < 2 then p.1.diamSqNat
      else ((p.1.selectedIndices p.2).flatMap fun i ↦
        ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map fun j ↦
          p.1.ptSqDistNat i j).foldl min p.1.diamSqNat) =
      fun p ↦ if decide ((p.1.selectedIndices p.2).length < 2) then p.1.diamSqNat
      else ((p.1.selectedIndices p.2).flatMap fun i ↦
        ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map fun j ↦
          p.1.ptSqDistNat i j).foldl min p.1.diamSqNat := by
    funext p; simp
  rw [heq]
  exact hcond.ite' hdiam hmin

theorem computableInPolyTime_weightSumNat :
    ComputableInPolyTime (fun p : EuclideanLinearMDMSInstance × List ℕ ↦ p.1.weightSumNat p.2)
      (encPair encEuclideanLinearMDMSInstance (encList encUnary)) encNat := by
  unfold weightSumNat
  let encIn := encPair encEuclideanLinearMDMSInstance (encList encUnary)
  have hinst := ComputableInPolyTime.fst encEuclideanLinearMDMSInstance (encList encUnary)
  refine ComputableInPolyTime.binary_sum.comp ?_
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_selectedIndices ?_
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  exact ComputableInPolyTime.listGetDWithInput
    (encEuclideanLinearMDMSInstance_weights_polyTime (h1.trans hinst)) hi 0

end EuclideanLinearMDMSInstance

end Papers.arxiv_2405_18754
