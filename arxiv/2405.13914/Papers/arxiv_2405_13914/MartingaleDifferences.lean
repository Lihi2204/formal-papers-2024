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

public import Papers.arxiv_2405_13914.VertexExposure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backwards-Degree Regularity and Vertex-Exposure Martingale Differences

This module formalizes the backwards-degree regularity family `\mathcal{N}_j`, the step-triangle
subfamily `\mathcal{N}_i^*`, the step-fiber resplicing decomposition `\mathcal{E}_i`, and the
sharp `7 n² q³` martingale-difference bound outside `\mathcal{N}_i^*` for the vertex-exposure
martingale of `maxTriangleMatchingSize` in `G(Fin n, q)` (`arXiv:2405.13914v2`, Section 6):

1. **Backwards-degree regularity `\mathcal{N}_j` and prefix edge bound**:
   backwards neighbor finsets `backwardsNeighbors`, prefix regularity `IsBackwardsRegular`, and
   the prefix edge-count bound `e(G_j) ≤ 3 q n²`.
2. **Step-triangle subfamily `\mathcal{N}_i^*` and conditional probability bound**:
   `HasStepTriangle` and the conditional upper bound `3 n² q³` given
   `G_{i - 1} ∈ \mathcal{N}_{i - 1}`.
3. **Fiber resplicing, necessary triangle condition, and `7 n² q³` difference bound**:
   step edge set `stepEdgeSet`, step resplicing `respliceStep`, fiber relation `InStepFiber`,
   double-integral difference inequality, necessary triangle dichotomy (`\mathcal{L}_1` vs
   `\mathcal{L}_2`), conditional probability bounds `3 n² q³` and `4 n² q³`, and the `7 n² q³`
   deterministic bound on `|X_i(F) - X_{i - 1}(F)|` for
   `F ∈ \mathcal{N}_i \setminus \mathcal{N}_i^*`.

## Main declarations

- `Papers.«arxiv-2405.13914».backwardsNeighbors`, `Papers.«arxiv-2405.13914».IsBackwardsRegular`,
  `Papers.«arxiv-2405.13914».ncard_edgeSet_prefixGraph_le`
- `Papers.«arxiv-2405.13914».HasStepTriangle`,
  `Papers.«arxiv-2405.13914».measureReal_hasStepTriangle_splicePrefix_le`
- `Papers.«arxiv-2405.13914».stepEdgeSet`, `Papers.«arxiv-2405.13914».respliceStep`,
  `Papers.«arxiv-2405.13914».InStepFiber`,
  `Papers.«arxiv-2405.13914».abs_vertexExposureMartingale_sub_le_integral`
- `Papers.«arxiv-2405.13914».HasCrossingStepTriangle`,
  `Papers.«arxiv-2405.13914».HasBackwardsIncidentTriangle`,
  `Papers.«arxiv-2405.13914».exists_step_triangle_of_maxTriangleMatchingSize_ne`,
  `Papers.«arxiv-2405.13914».measureReal_hasCrossingStepTriangle_splicePrefix_le`,
  `Papers.«arxiv-2405.13914».measureReal_hasBackwardsIncidentTriangle_splicePrefix_le`,
  `Papers.«arxiv-2405.13914».abs_vertexExposureMartingale_sub_le_of_not_hasStepTriangle`

## Source correspondence

- Section 6 (`\label{NNN}`): `backwardsNeighbors`, `IsBackwardsRegular`,
  `ncard_edgeSet_prefixGraph_le`.
- Section 6 (`\label{cN*}`, Lemma 6.5 `\label{diff1'}`): `HasStepTriangle`,
  `measureReal_hasStepTriangle_splicePrefix_le`.
- Section 6 (`\label{partition}`, Lemma 6.7 `\label{lem:differences}`): `stepEdgeSet`,
  `respliceStep`, `InStepFiber`, `respliceStep_splicePrefix_eq`,
  `abs_vertexExposureMartingale_sub_le_integral`.
- Section 6 (Lemma 6.8 `\label{lem:nessconditionneq0}`, Claim 6.9 `\label{22221}`,
  Claim 6.10 `\label{22222}`, Lemma 6.6 `\label{diff2}`):
  `HasCrossingStepTriangle`, `HasBackwardsIncidentTriangle`,
  `exists_step_triangle_of_maxTriangleMatchingSize_ne`,
  `measureReal_hasCrossingStepTriangle_splicePrefix_le`,
  `measureReal_hasBackwardsIncidentTriangle_splicePrefix_le`,
  `abs_vertexExposureMartingale_sub_le_of_not_hasStepTriangle`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Backwards-degree regularity `\mathcal{N}_j` and prefix edge-count bound -/

/-- The finset of backwards neighbors of `v : Fin n` in `G`, consisting of all neighbors `u` of `v`
with `(u : ℕ) < (v : ℕ)`. -/
noncomputable def backwardsNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun u ↦ (u : ℕ) < (v : ℕ) ∧ G.Adj u v

/-- Membership characterization for `backwardsNeighbors`. -/
@[simp, grind =]
theorem mem_backwardsNeighbors {n : ℕ} {G : SimpleGraph (Fin n)} {v u : Fin n} :
    u ∈ backwardsNeighbors G v ↔ (u : ℕ) < (v : ℕ) ∧ G.Adj u v := by
  classical simp [backwardsNeighbors]

/-- In the edgeless graph `⊥`, `backwardsNeighbors ⊥ v` is empty. -/
@[simp, grind =]
theorem backwardsNeighbors_bot {n : ℕ} (v : Fin n) :
    backwardsNeighbors (⊥ : SimpleGraph (Fin n)) v = ∅ := by
  ext u; simp

/-- When `(v : ℕ) < i`, `backwardsNeighbors (splicePrefix i G H) v` depends only on `G`. -/
@[simp]
theorem backwardsNeighbors_splicePrefix_of_lt {n i : ℕ} {v : Fin n} (hv : (v : ℕ) < i)
    (G H : SimpleGraph (Fin n)) :
    backwardsNeighbors (splicePrefix i G H) v = backwardsNeighbors G v := by
  ext u
  simp only [mem_backwardsNeighbors, splicePrefix_adj]
  by_cases hu : (u : ℕ) < (v : ℕ)
  · simp [hu, lt_trans hu hv, hv]
  · simp [hu]

/-- When `i ≤ (v : ℕ)`, `backwardsNeighbors (splicePrefix i G H) v` depends only on `H`. -/
@[simp]
theorem backwardsNeighbors_splicePrefix_of_le {n i : ℕ} {v : Fin n} (hv : i ≤ (v : ℕ))
    (G H : SimpleGraph (Fin n)) :
    backwardsNeighbors (splicePrefix i G H) v = backwardsNeighbors H v := by
  ext u
  simp only [mem_backwardsNeighbors, splicePrefix_adj]
  simp [Nat.not_lt_of_ge hv]

/-- Backwards-degree regularity `\mathcal{N}_j`: every vertex `v` among the first `j` vertices has
at most `3 q n` backwards neighbors in `G`. -/
def IsBackwardsRegular {n : ℕ} (j : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (v : ℕ) < j → (#(backwardsNeighbors G v) : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ)

/-- Unfolding lemma for `IsBackwardsRegular`. -/
theorem isBackwardsRegular_def {n : ℕ} (j : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) :
    IsBackwardsRegular j q G ↔
      ∀ v : Fin n, (v : ℕ) < j → (#(backwardsNeighbors G v) : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) := by
  rfl

/-- At `j = 0`, `IsBackwardsRegular 0 q G` holds vacuously for every `G`. -/
@[simp]
theorem isBackwardsRegular_zero {n : ℕ} (q : unitInterval) (G : SimpleGraph (Fin n)) :
    IsBackwardsRegular 0 q G :=
  fun v hv ↦ False.elim (Nat.not_lt_zero (v : ℕ) hv)

/-- Antitonicity of `IsBackwardsRegular j q G` in the prefix length `j`. -/
theorem IsBackwardsRegular.anti {n i j : ℕ} (hij : i ≤ j) {q : unitInterval}
    {G : SimpleGraph (Fin n)} (hG : IsBackwardsRegular j q G) :
    IsBackwardsRegular i q G :=
  fun v hv ↦ hG v (lt_of_lt_of_le hv hij)

/-- `IsBackwardsRegular j q` depends only on `prefixGraph j G`. -/
theorem isBackwardsRegular_congr {n j : ℕ} {q : unitInterval} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : prefixGraph j G₁ = prefixGraph j G₂) :
    IsBackwardsRegular j q G₁ ↔ IsBackwardsRegular j q G₂ := by
  have hbn : ∀ v : Fin n, (v : ℕ) < j → backwardsNeighbors G₁ v = backwardsNeighbors G₂ v := by
    intro v hv; ext u; simp only [mem_backwardsNeighbors]
    by_cases hu : (u : ℕ) < (v : ℕ)
    · have hadj : (prefixGraph j G₁).Adj ⟨u, lt_trans hu hv⟩ ⟨v, hv⟩ ↔
          (prefixGraph j G₂).Adj ⟨u, lt_trans hu hv⟩ ⟨v, hv⟩ := by rw [h]
      simp only [prefixGraph_adj] at hadj
      exact and_congr_right fun _ ↦ hadj
    · simp [hu]
  exact forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [hbn v hv]

/-- For `j ≤ i`, `IsBackwardsRegular j q (splicePrefix i G H) ↔ IsBackwardsRegular j q G`. -/
@[simp]
theorem isBackwardsRegular_splicePrefix_left {n i j : ℕ} (hij : j ≤ i) (q : unitInterval)
    (G H : SimpleGraph (Fin n)) :
    IsBackwardsRegular j q (splicePrefix i G H) ↔ IsBackwardsRegular j q G :=
  isBackwardsRegular_congr (prefixGraph_splicePrefix_left hij G H)

/-- If `IsBackwardsRegular j q G`, then the induced prefix graph `prefixGraph j G` has at most
`3 q n²` edges. -/
theorem ncard_edgeSet_prefixGraph_le {n j : ℕ} {q : unitInterval} {G : SimpleGraph (Fin n)}
    (hG : IsBackwardsRegular j q G) :
    ((prefixGraph j G).edgeSet.ncard : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) ^ 2 := by
  classical
  let SubV := {v : Fin n // (v : ℕ) < j}
  let P : Finset (SubV × SubV) :=
    Finset.univ.filter fun p ↦ (p.1.1 : ℕ) < (p.2.1 : ℕ) ∧ G.Adj p.1.1 p.2.1
  have hbij : #(prefixGraph j G).edgeFinset = #P := by
    refine (Finset.card_bij (fun (p : SubV × SubV) _ ↦ s(p.1, p.2))
      (fun p hp ↦ by
        rw [mem_edgeFinset, mem_edgeSet, prefixGraph_adj]
        exact (Finset.mem_filter.mp hp).2.2)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h_a, h_b⟩ | ⟨h_a, h_b⟩
      · exact Prod.ext h_a h_b
      · rw [h_a, h_b] at h1; exfalso; omega
    · induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a.1 b.1 := (prefixGraph_adj G a b).mp (mem_edgeFinset.mp he)
      have hne : (a.1 : ℕ) ≠ (b.1 : ℕ) := fun h ↦ G.ne_of_adj hadj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩
  let Vj : Finset (Fin n) := Finset.univ.filter fun w ↦ (w : ℕ) < j
  let Q : Finset (Fin n × Fin n) :=
    Vj.biUnion fun w ↦
      (backwardsNeighbors G w).map ⟨fun u ↦ (u, w), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hPQ : #P ≤ #Q := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ Prod.ext (Subtype.ext (Prod.mk.inj heq).1)
        (Subtype.ext (Prod.mk.inj heq).2))
    obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2⟩,
      Finset.mem_map.mpr ⟨p.1.1, mem_backwardsNeighbors.mpr ⟨hlt, hadj⟩, rfl⟩⟩
  have hQ_card : #Q = ∑ w ∈ Vj, #(backwardsNeighbors G w) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    · intro w₁ _ w₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx₂
      exact (Prod.mk.inj heq).2.symm
  have hncard : (prefixGraph j G).edgeSet.ncard = #(prefixGraph j G).edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hVj : (#Vj : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ Vj).trans_eq (Fintype.card_fin n)
  have h3qn_nn : 0 ≤ 3 * (q : ℝ) * (n : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (unitInterval.nonneg q)) (Nat.cast_nonneg n)
  calc
    ((prefixGraph j G).edgeSet.ncard : ℝ) = (#P : ℝ) := by exact_mod_cast hncard.trans hbij
    _ ≤ (#Q : ℝ) := by exact_mod_cast hPQ
    _ = ∑ w ∈ Vj, (#(backwardsNeighbors G w) : ℝ) := by rw [hQ_card, Nat.cast_sum]
    _ ≤ ∑ _w ∈ Vj, (3 * (q : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum fun w hw ↦ hG w (Finset.mem_filter.mp hw).2
    _ = (#Vj : ℝ) * (3 * (q : ℝ) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (3 * (q : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_right hVj h3qn_nn
    _ = 3 * (q : ℝ) * (n : ℝ) ^ 2 := by ring

/-! ### 2. Step-triangle family `\mathcal{N}_i^*` and conditional probability bound -/

private lemma measureReal_adj_two_eq {n : ℕ} {u w v : Fin n} (huw : u ≠ w) (huv : u ≠ v)
    (hwv : w ≠ v) (q : unitInterval) :
    (G(Fin n, q)).real {H : SimpleGraph (Fin n) | H.Adj u v ∧ H.Adj w v} = (q : ℝ) ^ 2 := by
  let K : SimpleGraph (Fin n) := fromEdgeSet {s(u, v), s(w, v)}
  have hset : {H : SimpleGraph (Fin n) | H.Adj u v ∧ H.Adj w v} = {H | K ≤ H} := by
    ext H; simp only [Set.mem_ofPred_eq, K, le_iff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hle ↦ ⟨@hle u v ⟨Or.inl rfl, huv⟩, @hle w v ⟨Or.inr rfl, hwv⟩⟩⟩
    rintro ⟨h1, h2⟩ a b ⟨heq | heq, _⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; exact h1.symm]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h2; exact h2.symm]
  have hedge : K.edgeSet = {s(u, v), s(w, v)} := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    refine Set.disjoint_left.mpr fun e he hdiag ↦ ?_
    rcases he with rfl | rfl <;> [exact huv (Sym2.mk_isDiag_iff.mp hdiag);
      exact hwv (Sym2.mk_isDiag_iff.mp hdiag)]
  have hne_pair : (s(u, v) : Sym2 (Fin n)) ≠ s(w, v) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> [exact huw rfl; exact huv rfl]
  rw [hset, binomialRandom_real_le q (Set.toFinite _), hedge, Set.ncard_pair hne_pair]

private lemma measureReal_adj_three_eq {n : ℕ} {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (q : unitInterval) :
    (G(Fin n, q)).real {H : SimpleGraph (Fin n) | H.Adj u v ∧ H.Adj u w ∧ H.Adj v w} =
      (q : ℝ) ^ 3 := by
  let S : Set (Sym2 (Fin n)) := {s(u, v), s(u, w), s(v, w)}
  let K : SimpleGraph (Fin n) := fromEdgeSet S
  have hnd1 : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
  have hnd2 : ¬ (s(u, w) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huw
  have hnd3 : ¬ (s(v, w) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hvw
  have hset : {H : SimpleGraph (Fin n) | H.Adj u v ∧ H.Adj u w ∧ H.Adj v w} = {H | K ≤ H} := by
    ext H; simp only [Set.mem_ofPred_eq, K, S, le_iff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hle ↦ ⟨@hle u v ⟨Or.inl rfl, huv⟩, @hle u w ⟨Or.inr (Or.inl rfl), huw⟩,
      @hle v w ⟨Or.inr (Or.inr rfl), hvw⟩⟩⟩
    rintro ⟨h1, h2, h3⟩ a b ⟨heq | heq | heq, _⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1; exact h1.symm]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h2; exact h2.symm]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h3; exact h3.symm]
  have hedge : K.edgeSet = S := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    refine Set.disjoint_left.mpr fun e he hdiag ↦ ?_
    rcases he with rfl | rfl | rfl <;> [exact hnd1 hdiag; exact hnd2 hdiag; exact hnd3 hdiag]
  have h12 : (s(u, v) : Sym2 (Fin n)) ∉ ({s(u, w), s(v, w)} : Set (Sym2 (Fin n))) := by
    rintro (heq | heq)
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvw rfl; exact huv rfl]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> [exact huv rfl; exact huw rfl]
  have h23 : (s(u, w) : Sym2 (Fin n)) ≠ s(v, w) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> [exact huv rfl; exact huw rfl]
  rw [hset, binomialRandom_real_le q (Set.toFinite _), hedge]
  dsimp only [S]
  rw [Set.ncard_insert_of_notMem h12, Set.ncard_pair h23]

/-- Step-triangle subfamily `\mathcal{N}_i^*`: `G` is backwards-degree regular on the first `i`
vertices and the `i`-th vertex `⟨i - 1, _⟩` belongs to a triangle inside the `i`-prefix subgraph. -/
def HasStepTriangle {n : ℕ} (i : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) : Prop :=
  IsBackwardsRegular i q G ∧
    ∃ (hi : 1 ≤ i ∧ i ≤ n) (u w : Fin n),
      (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
      G.Adj u w ∧ G.Adj u ⟨i - 1, by omega⟩ ∧ G.Adj w ⟨i - 1, by omega⟩

/-- Unfolding lemma for `HasStepTriangle`. -/
theorem hasStepTriangle_def {n : ℕ} (i : ℕ) (q : unitInterval) (G : SimpleGraph (Fin n)) :
    HasStepTriangle i q G ↔
      IsBackwardsRegular i q G ∧
        ∃ (hi : 1 ≤ i ∧ i ≤ n) (u w : Fin n),
          (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
          G.Adj u w ∧ G.Adj u ⟨i - 1, by omega⟩ ∧ G.Adj w ⟨i - 1, by omega⟩ := by
  rfl

/-- `HasStepTriangle i q` depends only on `prefixGraph i G`. -/
theorem hasStepTriangle_congr {n i : ℕ} {q : unitInterval} {G₁ G₂ : SimpleGraph (Fin n)}
    (h : prefixGraph i G₁ = prefixGraph i G₂) :
    HasStepTriangle i q G₁ ↔ HasStepTriangle i q G₂ := by
  have hadj_eq : ∀ {a b : Fin n} (ha : (a : ℕ) < i) (hb : (b : ℕ) < i),
      G₁.Adj a b ↔ G₂.Adj a b := fun ha hb ↦ by
    rw [← prefixGraph_adj G₁ ⟨_, ha⟩ ⟨_, hb⟩, ← prefixGraph_adj G₂ ⟨_, ha⟩ ⟨_, hb⟩, h]
  refine and_congr (isBackwardsRegular_congr h) (exists_congr fun hi ↦
    exists_congr fun u ↦ exists_congr fun w ↦ and_congr_right fun hu ↦
    and_congr_right fun hw ↦ ?_)
  have hu' : (u : ℕ) < i := by omega
  have hw' : (w : ℕ) < i := by omega
  have hv' : (⟨i - 1, by omega⟩ : Fin n).1 < i := by simp; omega
  rw [hadj_eq hu' hw', hadj_eq hu' hv', hadj_eq hw' hv']

private lemma measureReal_exists_prefix_triangle_splicePrefix_le {n i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ n) {q : unitInterval} {F : SimpleGraph (Fin n)}
    (hF : IsBackwardsRegular (i - 1) q F) :
    (G(Fin n, q)).real {H : SimpleGraph (Fin n) |
      ∃ u w : Fin n, (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
        (splicePrefix (i - 1) F H).Adj u w ∧
        (splicePrefix (i - 1) F H).Adj u ⟨i - 1, by omega⟩ ∧
        (splicePrefix (i - 1) F H).Adj w ⟨i - 1, by omega⟩} ≤
      3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  classical
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let E := (prefixGraph (i - 1) F).edgeFinset
  have hsub : {H : SimpleGraph (Fin n) |
        ∃ u w : Fin n, (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
          (splicePrefix (i - 1) F H).Adj u w ∧
          (splicePrefix (i - 1) F H).Adj u v₀ ∧
          (splicePrefix (i - 1) F H).Adj w v₀} ⊆
      ⋃ e ∈ E, {H : SimpleGraph (Fin n) | ∀ a ∈ e, H.Adj a.1 v₀} := by
    rintro H ⟨u, w, hu, hw, hadj_uw, hadj_uv, hadj_wv⟩
    simp only [splicePrefix_adj, hu, hw, and_self, ↓reduceIte,
      show ¬ ((v₀ : ℕ) < i - 1) by simp [v₀], and_false] at hadj_uw hadj_uv hadj_wv
    have hmemE : s(⟨u, hu⟩, ⟨w, hw⟩) ∈ E :=
      mem_edgeFinset.mpr ((prefixGraph_adj F ⟨u, hu⟩ ⟨w, hw⟩).mpr hadj_uw)
    refine Set.mem_biUnion hmemE fun a ha ↦ ?_
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact hadj_uv
    · exact hadj_wv
  have hterm : ∀ e ∈ E,
      (G(Fin n, q)).real {H : SimpleGraph (Fin n) | ∀ a ∈ e, H.Adj a.1 v₀} = (q : ℝ) ^ 2 := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : F.Adj a.1 b.1 := (prefixGraph_adj F a b).mp (mem_edgeFinset.mp he)
    have hab : a.1 ≠ b.1 := F.ne_of_adj hadj
    have hav : a.1 ≠ v₀ := fun h ↦ by
      have hval : (a.1 : ℕ) = i - 1 := by simpa [v₀] using congrArg Fin.val h
      exact (by have := a.2; omega)
    have hbv : b.1 ≠ v₀ := fun h ↦ by
      have hval : (b.1 : ℕ) = i - 1 := by simpa [v₀] using congrArg Fin.val h
      exact (by have := b.2; omega)
    have hev : {H : SimpleGraph (Fin n) | ∀ x ∈ (s(a, b) : Sym2 _), H.Adj x.1 v₀} =
        {H | H.Adj a.1 v₀ ∧ H.Adj b.1 v₀} := by
      ext H; simp only [Set.mem_ofPred_eq, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    rw [hev, measureReal_adj_two_eq hab hav hbv q]
  have hcard : (#E : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) ^ 2 := by
    have hncard : (prefixGraph (i - 1) F).edgeSet.ncard = #E := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hncard ▸ ncard_edgeSet_prefixGraph_le hF
  calc
    (G(Fin n, q)).real {H | ∃ u w : Fin n, (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
        (splicePrefix (i - 1) F H).Adj u w ∧ (splicePrefix (i - 1) F H).Adj u v₀ ∧
        (splicePrefix (i - 1) F H).Adj w v₀}
      ≤ (G(Fin n, q)).real (⋃ e ∈ E, {H : SimpleGraph (Fin n) | ∀ a ∈ e, H.Adj a.1 v₀}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ E, (G(Fin n, q)).real {H : SimpleGraph (Fin n) | ∀ a ∈ e, H.Adj a.1 v₀} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _e ∈ E, (q : ℝ) ^ 2 := Finset.sum_congr rfl hterm
    _ = (#E : ℝ) * (q : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (q : ℝ) * (n : ℝ) ^ 2) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by ring

/-- **Conditional probability of `\mathcal{N}_i^*`**: for `1 ≤ i ≤ n` and any `F` satisfying
`IsBackwardsRegular (i - 1) q F`, the conditional probability that `splicePrefix (i - 1) F H`
belongs to `\mathcal{N}_i^*` is at most `3 n² q³`. -/
theorem measureReal_hasStepTriangle_splicePrefix_le {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F : SimpleGraph (Fin n)} (hF : IsBackwardsRegular (i - 1) q F) :
    (G(Fin n, q)).real {H : SimpleGraph (Fin n) | HasStepTriangle i q (splicePrefix (i - 1) F H)} ≤
      3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_exists_prefix_triangle_splicePrefix_le hi hF)
  rintro H ⟨_, _, u, w, hu, hw, h1, h2, h3⟩
  exact ⟨u, w, hu, hw, h1, h2, h3⟩

/-! ### 3. Step-fiber resplicing, triangle dichotomy, and `7 n² q³` difference bound -/

/-- The set of unordered vertex pairs revealed at step `i`, i.e., `prefixEdgeSet n i` minus
`prefixEdgeSet n (i - 1)`. -/
def stepEdgeSet (n i : ℕ) : Set (Sym2 (Fin n)) :=
  prefixEdgeSet n i \ prefixEdgeSet n (i - 1)

/-- Membership of `s(u, v)` in `stepEdgeSet n i`. -/
@[simp, grind =]
theorem mem_stepEdgeSet_mk {n i : ℕ} {u v : Fin n} :
    s(u, v) ∈ stepEdgeSet n i ↔
      ((u : ℕ) < i ∧ (v : ℕ) < i) ∧ ¬ ((u : ℕ) < i - 1 ∧ (v : ℕ) < i - 1) := by
  simp [stepEdgeSet]

/-- Replaces the step-`i` backwards edges of `F'` with those of `H''`, leaving all other edges of
`F'` unchanged. -/
def respliceStep {n : ℕ} (i : ℕ) (F' H'' : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  spliceGraphEdges (stepEdgeSet n i) H'' F'

/-- Unfolding lemma for `respliceStep`. -/
theorem respliceStep_def {n : ℕ} (i : ℕ) (F' H'' : SimpleGraph (Fin n)) :
    respliceStep i F' H'' = spliceGraphEdges (stepEdgeSet n i) H'' F' := by rfl

/-- Step-fiber equivalence `\mathcal{E}_i(F)`: `G` agrees with `F` on all unordered pairs outside
`stepEdgeSet n i`. -/
def InStepFiber {n : ℕ} (i : ℕ) (F G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, s(u, v) ∉ stepEdgeSet n i → (G.Adj u v ↔ F.Adj u v)

/-- Reflexivity of `InStepFiber i`. -/
theorem inStepFiber_refl {n : ℕ} (i : ℕ) (F : SimpleGraph (Fin n)) : InStepFiber i F F :=
  fun _ _ _ ↦ Iff.rfl

/-- `respliceStep i F' H''` always lies in the step fiber `InStepFiber i F'`. -/
theorem inStepFiber_respliceStep {n : ℕ} (i : ℕ) (F' H'' : SimpleGraph (Fin n)) :
    InStepFiber i F' (respliceStep i F' H'') := by
  intro u v huv
  rw [respliceStep_def, spliceGraphEdges_adj_iff]
  simp [huv]

/-- Key splice factorization identity partitioning the `(i - 1)`-prefix fiber into step-`i`
respliced `i`-prefix fibers. -/
theorem respliceStep_splicePrefix_eq {n : ℕ} (i : ℕ) (F H' H'' : SimpleGraph (Fin n)) :
    respliceStep i (splicePrefix i F H') H'' =
      splicePrefix (i - 1) F (splicePrefix i H'' H') := by
  ext u v
  rw [respliceStep_def, spliceGraphEdges_adj_iff, mem_stepEdgeSet_mk, splicePrefix_adj,
    splicePrefix_adj, splicePrefix_adj]
  by_cases h1 : (u : ℕ) < i - 1 ∧ (v : ℕ) < i - 1
  · have h2 : (u : ℕ) < i ∧ (v : ℕ) < i := ⟨by omega, by omega⟩
    simp [h1, h2]
  · by_cases h2 : (u : ℕ) < i ∧ (v : ℕ) < i
    · simp [h1, h2]
    · simp [h1, h2]

/-- Double expectation of any observable over `(H', H'') ↦ respliceStep i (splicePrefix i F H') H''`
equals its single expectation over `H ↦ splicePrefix (i - 1) F H`. -/
theorem integral_respliceStep_splicePrefix {n : ℕ} (i : ℕ) (q : unitInterval)
    (F : SimpleGraph (Fin n)) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ H', (∫ H'', f (respliceStep i (splicePrefix i F H') H'') ∂G(Fin n, q)) ∂G(Fin n, q) =
      ∫ H, f (splicePrefix (i - 1) F H) ∂G(Fin n, q) := by
  simp_rw [respliceStep_splicePrefix_eq]
  rw [integral_integral_swap Integrable.of_finite]
  simp_rw [splicePrefix_def i]
  exact integral_spliceGraphEdges_binomialRandom (prefixEdgeSet n i) q
    (fun H ↦ f (splicePrefix (i - 1) F H))

/-- **Fiber-difference expansion of `|X_i(F) - X_{i - 1}(F)|`**: bounded by the double expectation
of `|s(splicePrefix i F H') - s(respliceStep i (splicePrefix i F H') H'')|`. -/
theorem abs_vertexExposureMartingale_sub_le_integral {n : ℕ} (i : ℕ) (q : unitInterval)
    (F : SimpleGraph (Fin n)) :
    |vertexExposureMartingale n q i F - vertexExposureMartingale n q (i - 1) F| ≤
      ∫ H', (∫ H'',
        |(maxTriangleMatchingSize (splicePrefix i F H') : ℝ) -
          (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ)|
        ∂G(Fin n, q)) ∂G(Fin n, q) := by
  let μ := G(Fin n, q)
  have hXi : vertexExposureMartingale n q i F =
      ∫ H', (∫ _H'' : SimpleGraph (Fin n),
        (maxTriangleMatchingSize (splicePrefix i F H') : ℝ) ∂μ) ∂μ := by
    rw [vertexExposureMartingale_def]
    congr 1 with H'
    simp [μ]
  have hXim1 : vertexExposureMartingale n q (i - 1) F =
      ∫ H', (∫ H'',
        (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ) ∂μ) ∂μ := by
    dsimp only [μ]
    rw [vertexExposureMartingale_def]
    exact (integral_respliceStep_splicePrefix i q F
      (fun G ↦ (maxTriangleMatchingSize G : ℝ))).symm
  rw [hXi, hXim1, ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine integral_mono Integrable.of_finite Integrable.of_finite fun H' ↦ ?_
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun H'' : SimpleGraph (Fin n) ↦
      (maxTriangleMatchingSize (splicePrefix i F H') : ℝ) -
        (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ))

/-- Crossing step-triangle event `\mathcal{L}_1` at step `i`: `G` contains a triangle
`{u, v_{i - 1}, w}` with `(u : ℕ) < i - 1 < (w : ℕ)`. -/
def HasCrossingStepTriangle {n : ℕ} (i : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (hi : 1 ≤ i ∧ i ≤ n) (u w : Fin n),
    (u : ℕ) < i - 1 ∧ i - 1 < (w : ℕ) ∧
    G.Adj u ⟨i - 1, by omega⟩ ∧ G.Adj u w ∧ G.Adj ⟨i - 1, by omega⟩ w

/-- Backwards-incident triangle event `\mathcal{L}_2` at step `i`: `G` contains a triangle
`{u, v_{i - 1}, w}` with `(u : ℕ) < i - 1`. -/
def HasBackwardsIncidentTriangle {n : ℕ} (i : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (hi : 1 ≤ i ∧ i ≤ n) (u w : Fin n),
    (u : ℕ) < i - 1 ∧
    G.Adj u ⟨i - 1, by omega⟩ ∧ G.Adj u w ∧ G.Adj ⟨i - 1, by omega⟩ w

private lemma hasBackwardsIncidentTriangle_of_ne_resplice_bot {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {F G : SimpleGraph (Fin n)} (hfib : InStepFiber i F G)
    (hne : maxTriangleMatchingSize G ≠ maxTriangleMatchingSize (respliceStep i F ⊥)) :
    HasBackwardsIncidentTriangle i G := by
  classical
  let F₀ := respliceStep i F ⊥
  have hle : F₀ ≤ G := fun a b hadj ↦ by
    dsimp only [F₀] at hadj
    rw [respliceStep_def, spliceGraphEdges_adj_iff] at hadj
    rcases hadj with ⟨_, hbot⟩ | ⟨hnot, hF⟩
    · exact False.elim hbot
    · exact (hfib hnot).mpr hF
  have hlt : maxTriangleMatchingSize F₀ < maxTriangleMatchingSize G :=
    lt_of_le_of_ne (maxTriangleMatchingSize_mono hle) hne.symm
  have hsdiff := maxTriangleMatchingSize_le_add_card_sdiff (H := F₀) (G := G)
  have hpos : 0 < #(G.cliqueFinset 3 \ F₀.cliqueFinset 3) := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, mem_cliqueFinset_iff, mem_cliqueFinset_iff] at ht
  obtain ⟨⟨hclG, hcard⟩, hnotF₀⟩ := ht
  have hnotClF₀ : ¬ F₀.IsClique (t : Set (Fin n)) := fun h ↦ hnotF₀ ⟨h, hcard⟩
  rw [IsClique, Set.Pairwise] at hnotClF₀
  push Not at hnotClF₀
  obtain ⟨a, hat, b, hbt, hab, hnotAdj⟩ := hnotClF₀
  have hadjG : G.Adj a b := hclG hat hbt hab
  have hstep : s(a, b) ∈ stepEdgeSet n i := by
    by_contra hns
    apply hnotAdj
    dsimp only [F₀]
    rw [respliceStep_def, spliceGraphEdges_adj_iff]
    exact Or.inr ⟨hns, (hfib hns).mp hadjG⟩
  rw [mem_stepEdgeSet_mk] at hstep
  have hab_val : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  obtain ⟨u, hut, hu_lt, hv₀t⟩ : ∃ u ∈ t, (u : ℕ) < i - 1 ∧ v₀ ∈ t := by
    rcases (by omega : (a : ℕ) = i - 1 ∧ (b : ℕ) < i - 1 ∨
        (b : ℕ) = i - 1 ∧ (a : ℕ) < i - 1) with ⟨ha_eq, hb_lt⟩ | ⟨hb_eq, ha_lt⟩
    · have ha_v₀ : a = v₀ := Fin.ext ha_eq
      exact ⟨b, hbt, hb_lt, ha_v₀ ▸ hat⟩
    · have hb_v₀ : b = v₀ := Fin.ext hb_eq
      exact ⟨a, hat, ha_lt, hb_v₀ ▸ hbt⟩
  have huv₀ : u ≠ v₀ := fun h ↦ by
    have hval : (u : ℕ) = i - 1 := by simpa [v₀] using congrArg Fin.val h
    omega
  have hrem : (t \ {u, v₀}).Nonempty := by
    by_contra! hemp
    have hsub : t ⊆ ({u, v₀} : Finset (Fin n)) := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle_card : #t ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair huv₀)
    omega
  obtain ⟨w, hw⟩ := hrem
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwt, hwu, hwv₀⟩ := hw
  exact ⟨hi, u, w, hu_lt, hclG hut hv₀t huv₀, hclG hut hwt (Ne.symm hwu),
    hclG hv₀t hwt (Ne.symm hwv₀)⟩

/-- **Necessary step-triangle condition for `s(F) ≠ s(F')`**: if `F` lies in
`\mathcal{N}_i \setminus \mathcal{N}_i^*`, `InStepFiber i F F'`, and
`maxTriangleMatchingSize F ≠ maxTriangleMatchingSize F'`, then either `HasCrossingStepTriangle i F`
or `HasBackwardsIncidentTriangle i F'`. -/
theorem exists_step_triangle_of_maxTriangleMatchingSize_ne {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F F' : SimpleGraph (Fin n)}
    (hreg : IsBackwardsRegular i q F) (hnot : ¬ HasStepTriangle i q F)
    (hfib : InStepFiber i F F')
    (hne : maxTriangleMatchingSize F ≠ maxTriangleMatchingSize F') :
    HasCrossingStepTriangle i F ∨ HasBackwardsIncidentTriangle i F' := by
  by_cases hF₀ : maxTriangleMatchingSize F = maxTriangleMatchingSize (respliceStep i F ⊥)
  · exact Or.inr (hasBackwardsIncidentTriangle_of_ne_resplice_bot hi hfib
      (fun hF' ↦ hne (hF₀.trans hF'.symm)))
  · obtain ⟨_, u, w, hu, hadj_uv, hadj_uw, hadj_vw⟩ :=
      hasBackwardsIncidentTriangle_of_ne_resplice_bot hi (inStepFiber_refl i F) hF₀
    have hw_ne : (w : ℕ) ≠ i - 1 := fun h ↦
      F.ne_of_adj hadj_vw (Fin.ext (by simp [h]))
    have hw_gt : i - 1 < (w : ℕ) := by
      by_contra hle
      have hw_lt : (w : ℕ) < i - 1 := by omega
      exact hnot ⟨hreg, hi, u, w, hu, hw_lt, hadj_uw, hadj_uv, hadj_vw.symm⟩
    exact Or.inl ⟨hi, u, w, hu, hw_gt, hadj_uv, hadj_uw, hadj_vw⟩

/-- **Conditional probability bound for `\mathcal{L}_1`**: for `1 ≤ i ≤ n` and any `F` satisfying
`IsBackwardsRegular i q F`, the conditional probability that `splicePrefix i F H'` satisfies
`HasCrossingStepTriangle i` is at most `3 n² q³`. -/
theorem measureReal_hasCrossingStepTriangle_splicePrefix_le {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F : SimpleGraph (Fin n)} (hF : IsBackwardsRegular i q F) :
    (G(Fin n, q)).real {H' : SimpleGraph (Fin n) |
      HasCrossingStepTriangle i (splicePrefix i F H')} ≤
      3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  classical
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let U : Finset (Fin n) := backwardsNeighbors F v₀
  let W : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ i - 1 < (w : ℕ)
  let P : Finset (Fin n × Fin n) := U ×ˢ W
  have hsub : {H' : SimpleGraph (Fin n) | HasCrossingStepTriangle i (splicePrefix i F H')} ⊆
      ⋃ p ∈ P, {H' : SimpleGraph (Fin n) | H'.Adj p.1 p.2 ∧ H'.Adj v₀ p.2} := by
    rintro H' ⟨_, u, w, hu, hw, hadj_uv, hadj_uw, hadj_vw⟩
    have hu_i : (u : ℕ) < i := by omega
    have hv_i : i - 1 < i := by omega
    have hw_ni : ¬ ((w : ℕ) < i) := by omega
    simp only [splicePrefix_adj, hu_i, hv_i, hw_ni, and_self, and_false,
      ↓reduceIte] at hadj_uv hadj_uw hadj_vw
    have huU : u ∈ U := mem_backwardsNeighbors.mpr ⟨by simp [v₀, hu], hadj_uv⟩
    have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    exact Set.mem_biUnion (x := (u, w)) (Finset.mem_product.mpr ⟨huU, hwW⟩) ⟨hadj_uw, hadj_vw⟩
  have hterm : ∀ p ∈ P,
      (G(Fin n, q)).real {H' : SimpleGraph (Fin n) | H'.Adj p.1 p.2 ∧ H'.Adj v₀ p.2} =
        (q : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hu : (p.1 : ℕ) < i - 1 := by simpa [U, v₀] using (mem_backwardsNeighbors.mp hp1).1
    have hw : i - 1 < (p.2 : ℕ) := (Finset.mem_filter.mp hp2).2
    have h1v : p.1 ≠ v₀ := fun h ↦ by
      have hval : (p.1 : ℕ) = i - 1 := by simpa [v₀] using congrArg Fin.val h
      omega
    have h12 : p.1 ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; omega
    have hv2 : v₀ ≠ p.2 := fun h ↦ by
      have hval : i - 1 = (p.2 : ℕ) := by simpa [v₀] using congrArg Fin.val h
      omega
    exact measureReal_adj_two_eq h1v h12 hv2 q
  have hU_le : (#U : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) := hF v₀ (by simp [v₀]; omega)
  have hW_le : (#W : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ W).trans_eq (Fintype.card_fin n)
  have hP_le : (#P : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul]
    calc
      (#U : ℝ) * (#W : ℝ) ≤ (3 * (q : ℝ) * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul hU_le hW_le (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (unitInterval.nonneg q)) (Nat.cast_nonneg n))
      _ = 3 * (q : ℝ) * (n : ℝ) ^ 2 := by ring
  calc
    (G(Fin n, q)).real {H' | HasCrossingStepTriangle i (splicePrefix i F H')}
      ≤ (G(Fin n, q)).real (⋃ p ∈ P, {H' | H'.Adj p.1 p.2 ∧ H'.Adj v₀ p.2}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ P, (G(Fin n, q)).real {H' | H'.Adj p.1 p.2 ∧ H'.Adj v₀ p.2} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _p ∈ P, (q : ℝ) ^ 2 := Finset.sum_congr rfl hterm
    _ = (#P : ℝ) * (q : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (q : ℝ) * (n : ℝ) ^ 2) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_le (sq_nonneg _)
    _ = 3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by ring

/-- **Conditional probability bound for `\mathcal{L}_2`**: for `1 ≤ i ≤ n` and any `F` satisfying
`IsBackwardsRegular (i - 1) q F`, the conditional probability that `splicePrefix (i - 1) F H''`
satisfies `HasBackwardsIncidentTriangle i` is at most `4 n² q³`. -/
theorem measureReal_hasBackwardsIncidentTriangle_splicePrefix_le {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F : SimpleGraph (Fin n)} (hF : IsBackwardsRegular (i - 1) q F) :
    (G(Fin n, q)).real {H'' : SimpleGraph (Fin n) |
      HasBackwardsIncidentTriangle i (splicePrefix (i - 1) F H'')} ≤
      4 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  classical
  let v₀ : Fin n := ⟨i - 1, by omega⟩
  let A₁ : Set (SimpleGraph (Fin n)) := {H'' |
    ∃ u w : Fin n, (u : ℕ) < i - 1 ∧ (w : ℕ) < i - 1 ∧
      (splicePrefix (i - 1) F H'').Adj u w ∧
      (splicePrefix (i - 1) F H'').Adj u v₀ ∧
      (splicePrefix (i - 1) F H'').Adj w v₀}
  let P₂ : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ (p.1 : ℕ) < i - 1 ∧ i - 1 < (p.2 : ℕ)
  let A₂ : Set (SimpleGraph (Fin n)) :=
    ⋃ p ∈ P₂, {H'' : SimpleGraph (Fin n) | H''.Adj p.1 v₀ ∧ H''.Adj p.1 p.2 ∧ H''.Adj v₀ p.2}
  have hsub : {H'' : SimpleGraph (Fin n) |
      HasBackwardsIncidentTriangle i (splicePrefix (i - 1) F H'')} ⊆ A₁ ∪ A₂ := by
    rintro H'' ⟨_, u, w, hu, hadj_uv, hadj_uw, hadj_vw⟩
    have hw_ne : (w : ℕ) ≠ i - 1 := fun h ↦
      (splicePrefix (i - 1) F H'').ne_of_adj hadj_vw (Fin.ext (by simp [h]))
    rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
    · exact Or.inl ⟨u, w, hu, hw_lt, hadj_uw, hadj_uv, hadj_vw.symm⟩
    · have hnw : ¬ ((w : ℕ) < i - 1) := by omega
      simp only [splicePrefix_adj, lt_irrefl, hnw, and_false,
        ↓reduceIte] at hadj_uv hadj_uw hadj_vw
      exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, w), hu, hw_gt⟩)
        ⟨hadj_uv, hadj_uw, hadj_vw⟩)
  have hA₁ : (G(Fin n, q)).real A₁ ≤ 3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 :=
    measureReal_exists_prefix_triangle_splicePrefix_le hi hF
  have hA₂ : (G(Fin n, q)).real A₂ ≤ (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
    have hterm : ∀ p ∈ P₂,
        (G(Fin n, q)).real {H'' : SimpleGraph (Fin n) |
          H''.Adj p.1 v₀ ∧ H''.Adj p.1 p.2 ∧ H''.Adj v₀ p.2} = (q : ℝ) ^ 3 := by
      intro p hp
      obtain ⟨_, hu, hw⟩ := Finset.mem_filter.mp hp
      have h1v : p.1 ≠ v₀ := fun h ↦ by
        have hval : (p.1 : ℕ) = i - 1 := by simpa [v₀] using congrArg Fin.val h
        omega
      have h12 : p.1 ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; omega
      have hv2 : v₀ ≠ p.2 := fun h ↦ by
        have hval : i - 1 = (p.2 : ℕ) := by simpa [v₀] using congrArg Fin.val h
        omega
      exact measureReal_adj_three_eq h1v h12 hv2 q
    have hP₂_le : (#P₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : #P₂ ≤ n * n := (Finset.card_le_univ P₂).trans_eq (by simp)
      have hcast : (#P₂ : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
      linarith [sq (n : ℝ)]
    calc
      (G(Fin n, q)).real A₂
        ≤ ∑ p ∈ P₂, (G(Fin n, q)).real
            {H'' | H''.Adj p.1 v₀ ∧ H''.Adj p.1 p.2 ∧ H''.Adj v₀ p.2} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _p ∈ P₂, (q : ℝ) ^ 3 := Finset.sum_congr rfl hterm
      _ = (#P₂ : ℝ) * (q : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (q : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hP₂_le (pow_nonneg (unitInterval.nonneg q) 3)
  calc
    (G(Fin n, q)).real {H'' | HasBackwardsIncidentTriangle i (splicePrefix (i - 1) F H'')}
      ≤ (G(Fin n, q)).real (A₁ ∪ A₂) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (G(Fin n, q)).real A₁ + (G(Fin n, q)).real A₂ := measureReal_union_le A₁ A₂
    _ ≤ 3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 + (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := add_le_add hA₁ hA₂
    _ = 4 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by ring

/-- **Refined martingale-difference bound outside `\mathcal{N}_i^*`**: for `1 ≤ i ≤ n`, if
`IsBackwardsRegular i q F` and `¬ HasStepTriangle i q F`, then
`|X_i(F) - X_{i - 1}(F)| ≤ 7 n² q³`. -/
theorem abs_vertexExposureMartingale_sub_le_of_not_hasStepTriangle {n i : ℕ} (hi : 1 ≤ i ∧ i ≤ n)
    {q : unitInterval} {F : SimpleGraph (Fin n)}
    (hreg : IsBackwardsRegular i q F) (hnot : ¬ HasStepTriangle i q F) :
    |vertexExposureMartingale n q i F - vertexExposureMartingale n q (i - 1) F| ≤
      7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
  let μ := G(Fin n, q)
  let L₁ : Set (SimpleGraph (Fin n)) := {G | HasCrossingStepTriangle i G}
  let L₂ : Set (SimpleGraph (Fin n)) := {G | HasBackwardsIncidentTriangle i G}
  have hpt : ∀ H' H'' : SimpleGraph (Fin n),
      |(maxTriangleMatchingSize (splicePrefix i F H') : ℝ) -
        (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ)| ≤
      L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) (splicePrefix i F H') +
        L₂.indicator (1 : SimpleGraph (Fin n) → ℝ) (respliceStep i (splicePrefix i F H') H'') := by
    intro H' H''
    set F' := splicePrefix i F H'
    set F'' := respliceStep i F' H''
    have hind1_nn : 0 ≤ L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) F' :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hind2_nn : 0 ≤ L₂.indicator (1 : SimpleGraph (Fin n) → ℝ) F'' :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases hne : maxTriangleMatchingSize F' = maxTriangleMatchingSize F''
    · rw [hne, sub_self, abs_zero]
      exact add_nonneg hind1_nn hind2_nn
    · have hle1 : |(maxTriangleMatchingSize F' : ℝ) - (maxTriangleMatchingSize F'' : ℝ)| ≤ 1 := by
        refine abs_sub_maxTriangleMatchingSize_real_le_one ⟨i - 1, by omega⟩ fun u w hu hw ↦ ?_
        have hns : s(u, w) ∉ stepEdgeSet n i := by
          rw [mem_stepEdgeSet_mk]
          have hu' : (u : ℕ) ≠ i - 1 := fun h ↦ hu (Fin.ext h)
          have hw' : (w : ℕ) ≠ i - 1 := fun h ↦ hw (Fin.ext h)
          omega
        exact (inStepFiber_respliceStep i F' H'' hns).symm
      have hreg' : IsBackwardsRegular i q F' :=
        (isBackwardsRegular_splicePrefix_left le_rfl q F H').mpr hreg
      have hnot' : ¬ HasStepTriangle i q F' :=
        fun h ↦ hnot ((hasStepTriangle_congr (prefixGraph_splicePrefix_left le_rfl F H')).mp h)
      rcases exists_step_triangle_of_maxTriangleMatchingSize_ne hi hreg' hnot'
          (inStepFiber_respliceStep i F' H'') hne with hL1 | hL2
      · have hmem1 : F' ∈ L₁ := hL1
        rw [Set.indicator_of_mem hmem1, Pi.one_apply]
        linarith
      · have hmem2 : F'' ∈ L₂ := hL2
        rw [Set.indicator_of_mem hmem2, Pi.one_apply]
        linarith
  have hint_le : ∫ H', (∫ H'',
        |(maxTriangleMatchingSize (splicePrefix i F H') : ℝ) -
          (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ)| ∂μ) ∂μ ≤
      ∫ H', (∫ H'', (L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) (splicePrefix i F H') +
        L₂.indicator (1 : SimpleGraph (Fin n) → ℝ)
          (respliceStep i (splicePrefix i F H') H'')) ∂μ) ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite fun H' ↦
      integral_mono Integrable.of_finite Integrable.of_finite (hpt H')
  have hind_int : ∀ (S : Set (SimpleGraph (Fin n))) (g : SimpleGraph (Fin n) → SimpleGraph (Fin n)),
      ∫ H, S.indicator (1 : SimpleGraph (Fin n) → ℝ) (g H) ∂G(Fin n, q) =
        (G(Fin n, q)).real {H | g H ∈ S} := fun S g ↦ by
    have heq : (fun H ↦ S.indicator (1 : SimpleGraph (Fin n) → ℝ) (g H)) =
        {H | g H ∈ S}.indicator 1 := by ext H; by_cases h : g H ∈ S <;> simp [h]
    rw [heq, integral_indicator_one (Set.toFinite _).measurableSet]
  have hsplit : ∫ H', (∫ H'', (L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) (splicePrefix i F H') +
        L₂.indicator (1 : SimpleGraph (Fin n) → ℝ)
          (respliceStep i (splicePrefix i F H') H'')) ∂μ) ∂μ =
      μ.real {H' | HasCrossingStepTriangle i (splicePrefix i F H')} +
        μ.real {H'' | HasBackwardsIncidentTriangle i (splicePrefix (i - 1) F H'')} := by
    have hinner : ∀ H', ∫ H'', (L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) (splicePrefix i F H') +
          L₂.indicator (1 : SimpleGraph (Fin n) → ℝ)
            (respliceStep i (splicePrefix i F H') H'')) ∂μ =
        L₁.indicator (1 : SimpleGraph (Fin n) → ℝ) (splicePrefix i F H') +
          ∫ H'', L₂.indicator (1 : SimpleGraph (Fin n) → ℝ)
            (respliceStep i (splicePrefix i F H') H'') ∂μ := fun H' ↦ by
      rw [integral_add Integrable.of_finite Integrable.of_finite]; congr 1; simp [μ]
    simp_rw [hinner]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    dsimp only [μ]
    rw [integral_respliceStep_splicePrefix, hind_int L₁ (splicePrefix i F),
      hind_int L₂ (splicePrefix (i - 1) F)]
    rfl
  calc
    |vertexExposureMartingale n q i F - vertexExposureMartingale n q (i - 1) F|
      ≤ ∫ H', (∫ H'',
          |(maxTriangleMatchingSize (splicePrefix i F H') : ℝ) -
            (maxTriangleMatchingSize (respliceStep i (splicePrefix i F H') H'') : ℝ)| ∂μ) ∂μ :=
        abs_vertexExposureMartingale_sub_le_integral i q F
    _ ≤ μ.real {H' | HasCrossingStepTriangle i (splicePrefix i F H')} +
          μ.real {H'' | HasBackwardsIncidentTriangle i (splicePrefix (i - 1) F H'')} :=
        hint_le.trans_eq hsplit
    _ ≤ 3 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 + 4 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 :=
        add_le_add (measureReal_hasCrossingStepTriangle_splicePrefix_le hi hreg)
          (measureReal_hasBackwardsIncidentTriangle_splicePrefix_le hi (hreg.anti (Nat.sub_le i 1)))
    _ = 7 * (n : ℝ) ^ 2 * (q : ℝ) ^ 3 := by ring

end Papers.arxiv_2405_13914
