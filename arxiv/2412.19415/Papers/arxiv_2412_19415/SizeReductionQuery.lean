module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.SizeReduction
public import Papers.arxiv_2412_19415.BackgroundRebuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Size-Reduction Query and Lemma 3 (`wss_sr`)

This module completes the formalization of Lemma 3 (size reduction, `wss_sr`, Section 3.1,
`main.tex:363-366`) of Jinchao Huang and Sibo Wang, *DIPS: Optimal Dynamic Index for Poisson
$\pi$ps Sampling* (`arXiv:2412.19415`), implementing the exact repaired query algorithm on
`SizeReductionState` and composing it with `BackgroundRebuild.deamortize`.

## Repaired Query Strategy

As witnessed by `alg1_joint_independence_counterexample` (`SizeReductionMath.lean`), querying each
significant chunk $\widetilde{\mathcal{D}}(C_i)$ once and delegating to $D(B_j)$ normalized by
$w(B_j)$ fails pairwise independence within a bucket when $w(B_j) < w(C_i)$. We repair this cleanly
while preserving every asymptotic complexity bound of Lemma 3:

1. **Heavy buckets** ($j \in \{j_W, j_W - 1\}$): at most 2 buckets, each of size $< b^2$, scanned
   directly via `thinListCosted` in $O(b^2) = O(1)$ worst-case time.
2. **Normal buckets in significant chunks** ($C_r, C_{r-1}, C_{r-2}$): query
   $\widetilde{\mathcal{D}}(C_i)$ independently $2b$ times (`repeatUnionCosted (2 * b)`) so each
   bucket $B_j \subseteq C_i$ is selected independently with probability
   $q_j^* = 1 - (1 - q_j)^{2b} \ge 1 - (1 - \bar{p}_j)^{|B_j|}$ (`prob_envelope_ineq`), then run
   `normalBucketStep` (`condGeomJumpList`) on each selected non-heavy bucket in
   $O(b \cdot Q_{\mathcal{M}} + b) = O(1)$ expected time.
3. **Non-significant chunks** ($t \le r - 3$): sample directly from the global positive-weight array
   `allPos` using `subcriticalFilteredQuery` with $K = 16$ and $n = 4 b^L$ in $\le 49$ expected
   time.

## Main definitions

* `Papers.arxiv_2412_19415.SizeReductionState.query`: exact repaired PPS query.
* `Papers.arxiv_2412_19415.SizeReductionState.toChunkMethod`: lifts `SizeReductionState` on
  `Fin L_outer` into a `ChunkMethod` (used for Level 1 of Theorem 1).
* `Papers.arxiv_2412_19415.ChunkMethodFamily`: uniform family of chunk methods for Lemma 3.
* `Papers.arxiv_2412_19415.SizeReductionState.toWindowedCore`: lifts a `ChunkMethodFamily` into
  a `WindowedPPSCore`.

## Main results

* `Papers.arxiv_2412_19415.SizeReductionState.query_spec`: exact `ppsPMF` output and $O(1)$
  expected query time.
* `Papers.arxiv_2412_19415.lemma_size_reduction`: **Lemma 3 (`wss_sr`, `main.tex:363-366`)**.
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal
open CostedPMF

namespace SizeReductionState

section

variable {α : Type*} [DecidableEq α] {b L : ℕ} {maxWeight : ℝ} {M : ChunkMethod b L maxWeight}

/-! ### Section 1: Top-Chunk Localization and Region Queries -/

/-- Find the highest active chunk index $r$ in $O(1)$ time by checking `x, x - 1, x - 2, x - 3`
(`main.tex:428`). -/
def findTopChunk (st : SizeReductionState α M) (x : ℤ) : ℤ :=
  if (st.chunks x).isSome then x
  else if (st.chunks (x - 1)).isSome then x - 1
  else if (st.chunks (x - 2)).isSome then x - 2
  else x - 3

/-- Exactness of `findTopChunk`: when `st.allPos.elems` is nonempty, `findTopChunk` returns the
unique maximum active chunk index $r$, which is attained by some positive-weight element. -/
theorem findTopChunk_spec {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard)
    (hne : st.allPos.elems.Nonempty) :
    let W := st.allPos.totalWeight
    let r := st.findTopChunk (chunkIndex L (bucketIndex b W))
    0 < W ∧ r ∈ st.activeChunks ∧
      (∀ v ∈ st.allPos.elems, chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r) ∧
      (∃ v ∈ st.allPos.elems, chunkIndex L (bucketIndex b (st.allPos.weights v)) = r) := by
  have hW_eq : st.allPos.totalWeight = ∑ v ∈ st.allPos.elems, st.allPos.weights v := by
    rw [hst.pos_valid.totalWeight_eq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x; exact (DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm).symm
  obtain ⟨v₀, hv₀⟩ := hne
  have hWpos : 0 < st.allPos.totalWeight := by
    rw [hW_eq]
    exact lt_of_lt_of_le (hst.pos_weights v₀ hv₀)
      (Finset.single_le_sum (fun v hv => (hst.pos_weights v hv).le) hv₀)
  have hac_ne : st.activeChunks.Nonempty :=
    ⟨chunkIndex L (bucketIndex b (st.allPos.weights v₀)),
      hst.bucket_in_chunk _ (hst.pos_in_bucket v₀ hv₀)⟩
  set rStar := st.activeChunks.max' hac_ne
  have hrStar_mem : rStar ∈ st.activeChunks := Finset.max'_mem _ hac_ne
  have hrStar_max : ∀ v ∈ st.allPos.elems,
      chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ rStar :=
    fun v hv => Finset.le_max' _ _ (hst.bucket_in_chunk _ (hst.pos_in_bucket v hv))
  have hrStar_att : ∃ v ∈ st.allPos.elems,
      chunkIndex L (bucketIndex b (st.allPos.weights v)) = rStar := by
    obtain ⟨cst, hct⟩ := Option.isSome_iff_exists.mp ((hst.activeChunks_iff rStar).mp hrStar_mem)
    have hcv := hst.chunk_valid rStar cst hct
    obtain ⟨k, hk⟩ := hcv.2.1
    have hjmem : rStar * (L : ℤ) + (k.val : ℤ) ∈ st.activeBuckets := (hcv.2.2.1 k).mp hk
    obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff _).mp hjmem)
    have hbd := hst.bucket_valid _ d hbj
    obtain ⟨v, hvD⟩ := hbd.2.1
    have hv1 := (hbd.2.2.1 v).mp hvD
    refine ⟨v, hv1.1, ?_⟩
    rw [hv1.2]
    exact (chunkIndex_of_mul_add hst.hL rStar k).1
  have hcard_pos : st.allPos.elems.card ≤ 4 * b ^ L := by
    have h1 : st.allPos.elems.card ≤ st.elems.card :=
      Finset.card_le_card st.allPos_subset_elems
    exact h1.trans (hst.card_le.trans hst.hmax_le)
  have htop := topChunk_bounds hst.hb hst.hL hst.pos_weights hrStar_max hrStar_att
  rw [← hW_eq] at htop
  set x := chunkIndex L (bucketIndex b st.allPos.totalWeight)
  have hr_lo : x - 3 ≤ rStar := htop.2.1 hcard_pos
  have hr_hi : rStar ≤ x := htop.1
  have hsome_r : (st.chunks rStar).isSome = true := (hst.activeChunks_iff rStar).mp hrStar_mem
  have hnone_gt : ∀ t : ℤ, rStar < t → (st.chunks t).isSome = false := by
    intro t ht
    by_contra h
    have htrue : (st.chunks t).isSome = true := Bool.eq_true_of_not_eq_false h
    have htmem : t ∈ st.activeChunks := (hst.activeChunks_iff t).mpr htrue
    have hle : t ≤ rStar := Finset.le_max' _ _ htmem
    omega
  have hfind : st.findTopChunk x = rStar := by
    unfold findTopChunk
    by_cases h0 : rStar = x
    · rw [← h0, ite_eq_left hsome_r]
    · rw [ite_eq_right (by simp [hnone_gt x (by omega)])]
      by_cases h1 : rStar = x - 1
      · rw [← h1, ite_eq_left hsome_r]
      · rw [ite_eq_right (by simp [hnone_gt (x - 1) (by omega)])]
        by_cases h2 : rStar = x - 2
        · rw [← h2, ite_eq_left hsome_r]
        · rw [ite_eq_right (by simp [hnone_gt (x - 2) (by omega)])]
          omega
  exact ⟨hWpos, hfind ▸ hrStar_mem, fun v hv => hfind ▸ hrStar_max v hv,
    by obtain ⟨v, hv1, hv2⟩ := hrStar_att; exact ⟨v, hv1, hfind ▸ hv2⟩⟩

/-- Direct scan query on a single bucket `j` (used for the $\le 2$ heavy buckets $j_W, j_W - 1$). -/
noncomputable def bucketDirectQuery (st : SizeReductionState α M) (W : ℝ) (j : ℤ) :
    CostedPMF (Finset α) :=
  match st.buckets j with
  | none => pureCost ∅ 1
  | some d =>
    thinListCosted
      (fun v => min 1 (max 0 (st.paramC * d.weights v / W)))
      (fun _ => le_min zero_le_one (le_max_left 0 _))
      (fun _ => min_le_left 1 _)
      d.arr

/-- Combined direct query over the heavy bucket pair `{jW, jW - 1}`. -/
noncomputable def heavyQuery (st : SizeReductionState α M) (W : ℝ) (jW : ℤ) :
    CostedPMF (Finset α) :=
  seq (st.bucketDirectQuery W jW) fun A =>
    mapOut (fun B => A ∪ B) (st.bucketDirectQuery W (jW - 1))

private theorem bucketDirectQuery_spec {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) (hW : 0 < st.allPos.totalWeight) {j : ℤ}
    (hj : j = bucketIndex b st.allPos.totalWeight ∨ j = bucketIndex b st.allPos.totalWeight - 1) :
    let Φ : PPSInstance α :=
      ⟨st.elems, st.weight, st.paramC, hst.hc0, hst.hc1, fun _ _ => hst.weight_nonneg⟩
    let S_j := st.allPos.elems.filter fun v => bucketIndex b (st.allPos.weights v) = j
    (st.bucketDirectQuery st.allPos.totalWeight j).output =
      ssPMF S_j Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))) ∧
    (st.bucketDirectQuery st.allPos.totalWeight j).expectedTime ≤ 1 + 2 * (b ^ 2 : ℝ≥0∞) := by
  intro Φ S_j
  have hWΦ : Φ.totalWeight = st.allPos.totalWeight := by
    rw [Φ.totalWeight_eq]; exact hst.totalWeight_eq_allPos
  unfold bucketDirectQuery
  cases hbj : st.buckets j with
  | none =>
    have hSj_emp : S_j = ∅ := by
      ext v
      simp only [S_j, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hvP hEq
      have hjmem : j ∈ st.activeBuckets := hEq ▸ hst.pos_in_bucket v hvP
      have hsome := (hst.activeBuckets_iff j).mp hjmem
      rw [hbj] at hsome; simp at hsome
    rw [output_pureCost, expectedTime_pureCost]
    refine ⟨?_, by simp⟩
    ext X
    by_cases hX : X = ∅
    · subst hX
      rw [PMF.pure_apply_self, ssPMF_apply_of_subset _ _ (Finset.empty_subset _), hSj_emp]
      simp
    · rw [PMF.pure_apply_of_ne _ _ hX, ssPMF_apply_of_not_subset _ _
        (by rw [hSj_emp]; exact fun h => hX (Finset.subset_empty.mp h))]
  | some d =>
    have hbd := hst.bucket_valid j d hbj
    have hfin : d.arr.toFinset = S_j := by
      ext v
      rw [List.mem_toFinset, ← DynamicWeightArray.mem_elems_iff_mem_arr, hbd.2.2.1]
      simp [S_j]
    constructor
    · rw [output_thinListCosted _ _ _ hbd.1.nodup]
      have hcongr : ∀ v ∈ d.arr.toFinset,
          min 1 (max 0 (st.paramC * d.weights v / st.allPos.totalWeight)) = Φ.inclProb v := by
        intro v hv
        have hvD : v ∈ d.elems :=
          DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv)
        have hvP : v ∈ st.allPos.elems := ((hbd.2.2.1 v).mp hvD).1
        have hvS : v ∈ Φ.elems := st.allPos_subset_elems hvP
        rw [hbd.2.2.2 v hvD, ← hWΦ]
        have hw_eq : Φ.weight v = st.allPos.weights v := st.weight_of_mem_allPos hvP
        rw [← hw_eq, ← Φ.inclProb_eq, max_eq_right (Φ.inclProb_nonneg hvS),
          min_eq_right (Φ.inclProb_le_one hvS)]
      rw [ssPMF_congr
          (hq0 := fun _ hv => Φ.inclProb_nonneg
            (st.allPos_subset_elems (Finset.mem_of_mem_filter _ (hfin ▸ hv))))
          (hq1 := fun _ hv => Φ.inclProb_le_one
            (st.allPos_subset_elems (Finset.mem_of_mem_filter _ (hfin ▸ hv)))) hcongr]
      ext X
      by_cases hX : X ⊆ S_j
      · have hX' : X ⊆ d.arr.toFinset := hfin.symm ▸ hX
        rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfin]
      · have hX' : ¬ X ⊆ d.arr.toFinset := hfin.symm ▸ hX
        rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_thinListCosted, hbd.1.length_eq_card]
      have hsum_le : ∑ v ∈ d.elems, st.allPos.weights v ≤ st.allPos.totalWeight := by
        rw [hst.pos_valid.totalWeight_eq]
        have hsub : d.elems ⊆ st.allPos.arr.toFinset := fun v hv =>
          List.mem_toFinset.mpr
            (DynamicWeightArray.mem_elems_iff_mem_arr.mp ((hbd.2.2.1 v).mp hv).1)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ =>
          (hst.pos_weights v
            (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv))).le
      have hcard_lt : d.elems.card < b ^ 2 :=
        (heavyBucket_bounds hst.hb hW hst.hc1).2.1 hj d.elems st.allPos.weights hsum_le
          fun v hv => ⟨hst.pos_weights v ((hbd.2.2.1 v).mp hv).1, ((hbd.2.2.1 v).mp hv).2⟩
      have hle : (d.elems.card : ℝ≥0∞) ≤ (b ^ 2 : ℝ≥0∞) := by exact_mod_cast hcard_lt.le
      gcongr

private theorem heavyQuery_spec {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) (hW : 0 < st.allPos.totalWeight) :
    let Φ : PPSInstance α :=
      ⟨st.elems, st.weight, st.paramC, hst.hc0, hst.hc1, fun _ _ => hst.weight_nonneg⟩
    let jW := bucketIndex b st.allPos.totalWeight
    let S_heavy := st.allPos.elems.filter fun v =>
      bucketIndex b (st.allPos.weights v) = jW ∨ bucketIndex b (st.allPos.weights v) = jW - 1
    (st.heavyQuery st.allPos.totalWeight jW).output =
      ssPMF S_heavy Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))) ∧
    (st.heavyQuery st.allPos.totalWeight jW).expectedTime ≤ 2 + 4 * (b ^ 2 : ℝ≥0∞) := by
  intro Φ jW S_heavy
  have h1 := bucketDirectQuery_spec hst hW (Or.inl rfl)
  have h2 := bucketDirectQuery_spec hst hW (Or.inr rfl)
  set S1 := st.allPos.elems.filter fun v => bucketIndex b (st.allPos.weights v) = jW
  set S2 := st.allPos.elems.filter fun v => bucketIndex b (st.allPos.weights v) = jW - 1
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S1, S2, Finset.mem_filter] at hv1 hv2
    omega
  have hunion : S1 ∪ S2 = S_heavy := by
    ext v; simp [S1, S2, S_heavy, and_or_left]
  constructor
  · rw [heavyQuery, output_seq, h1.1]
    have hmap :
        (fun A =>
          (mapOut (fun B => A ∪ B) (st.bucketDirectQuery st.allPos.totalWeight (jW - 1))).output) =
        fun A =>
          (ssPMF S2 Φ.inclProb
            (fun _ hv =>
              Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
            (fun _ hv =>
              Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))).map
            fun B => A ∪ B := by
      funext A; rw [output_mapOut, h2.1]
    rw [hmap]
    rw [ssPMF_union_disjoint hdisj
      (fun _ hv => Φ.inclProb_nonneg
        (st.allPos_subset_elems (Finset.mem_of_mem_filter _ (hunion ▸ hv))))
      (fun _ hv => Φ.inclProb_le_one
        (st.allPos_subset_elems (Finset.mem_of_mem_filter _ (hunion ▸ hv))))]
    ext X
    by_cases hX : X ⊆ S_heavy
    · have hX' : X ⊆ S1 ∪ S2 := hunion.symm ▸ hX
      rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hunion]
    · have hX' : ¬ X ⊆ S1 ∪ S2 := hunion.symm ▸ hX
      rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
  · rw [heavyQuery, expectedTime_seq]
    simp_rw [expectedTime_mapOut]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc (st.bucketDirectQuery st.allPos.totalWeight jW).expectedTime +
          (st.bucketDirectQuery st.allPos.totalWeight (jW - 1)).expectedTime
        ≤ (1 + 2 * (b ^ 2 : ℝ≥0∞)) + (1 + 2 * (b ^ 2 : ℝ≥0∞)) := add_le_add h1.2 h2.2
      _ = 2 + 4 * (b ^ 2 : ℝ≥0∞) := by ring

/-- Repaired two-stage query on a single significant chunk `t`: runs `M.query` independently `2 * b`
times (`repeatUnionCosted (2 * b)`), then runs `normalBucketStep` on each selected non-heavy bucket
of chunk `t`. -/
noncomputable def sigChunkQuery (st : SizeReductionState α M) (W : ℝ) (jW t : ℤ) :
    CostedPMF (Finset α) :=
  match st.chunks t with
  | none => pureCost ∅ 1
  | some cst =>
    let wC := M.totalWeight cst
    let selectCosted := repeatUnionCosted (2 * b) (M.query cst)
    let bucketStep : Fin L → CostedPMF (Finset α) := fun k =>
      let j := t * (L : ℤ) + (k.val : ℤ)
      if j = jW ∨ j = jW - 1 then
        pureCost ∅ 1
      else
        match st.buckets j with
        | none => pureCost ∅ 1
        | some d =>
          let pBar := st.paramC * (b : ℝ) ^ (j + 1) / W
          if hp : 0 < pBar ∧ pBar < 1 then
            let qk := if 0 < wC then M.weight cst k / wC else 0
            let qStar := 1 - (1 - qk) ^ (2 * b)
            normalBucketStep pBar qStar hp.1 hp.2
              (fun v => min 1 (max 0 (d.weights v / (b : ℝ) ^ (j + 1))))
              (fun _ => le_min zero_le_one (le_max_left 0 _))
              (fun _ => min_le_left 1 _)
              d.arr
          else pureCost ∅ 1
    twoStageSelectCosted selectCosted bucketStep

private theorem sigChunkQuery_spec {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) (hW : 0 < st.allPos.totalWeight) (t : ℤ) :
    let Φ : PPSInstance α :=
      ⟨st.elems, st.weight, st.paramC, hst.hc0, hst.hc1, fun _ _ => hst.weight_nonneg⟩
    let jW := bucketIndex b st.allPos.totalWeight
    let S_t := st.allPos.elems.filter fun v =>
      chunkIndex L (bucketIndex b (st.allPos.weights v)) = t ∧
        bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
    (st.sigChunkQuery st.allPos.totalWeight jW t).output =
      ssPMF S_t Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))) ∧
    (st.sigChunkQuery st.allPos.totalWeight jW t).expectedTime ≤
      2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 9 * (b : ℝ≥0∞) + 2 := by
  intro Φ jW S_t
  have hWΦ : Φ.totalWeight = st.allPos.totalWeight := by
    rw [Φ.totalWeight_eq]; exact hst.totalWeight_eq_allPos
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by have := hst.hb; omega : 0 < b)
  unfold sigChunkQuery
  cases hct : st.chunks t with
  | none =>
    have hSt_emp : S_t = ∅ := by
      ext v
      simp only [S_t, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hvP htEq _ _
      have htmem : t ∈ st.activeChunks := htEq ▸ hst.bucket_in_chunk _ (hst.pos_in_bucket v hvP)
      have hsome := (hst.activeChunks_iff t).mp htmem
      rw [hct] at hsome; simp at hsome
    rw [output_pureCost, expectedTime_pureCost]
    refine ⟨?_, ?_⟩
    · ext X
      by_cases hX : X = ∅
      · subst hX
        rw [PMF.pure_apply_self, ssPMF_apply_of_subset _ _ (Finset.empty_subset _), hSt_emp]
        simp
      · rw [PMF.pure_apply_of_ne _ _ hX, ssPMF_apply_of_not_subset _ _
          (by rw [hSt_emp]; exact fun h => hX (Finset.subset_empty.mp h))]
    · rw [Nat.cast_one]
      have : (1 : ℝ≥0∞) ≤ 2 := by norm_num
      exact this.trans le_add_self
  | some cst =>
    dsimp only
    have hcv := hst.chunk_valid t cst hct
    set J := M.elems cst
    set ΦC : PPSInstance (Fin L) :=
      ⟨J, M.weight cst, 1, zero_lt_one, le_rfl,
        fun k hk => by linarith [(M.valid_base hcv.1 k hk).1]⟩
    have hqC := M.query_spec hcv.1
    set wC := M.totalWeight cst
    have hwC_eq : wC = ΦC.totalWeight := by
      dsimp only [wC, ΦC]; rw [PPSInstance.totalWeight_eq, ChunkMethod.totalWeight_eq_sum]
    have hwC_pos : 0 < wC := by
      obtain ⟨k₀, hk₀⟩ := hcv.2.1
      have h1 : (1 : ℝ) < M.weight cst k₀ := (M.valid_base hcv.1 k₀ hk₀).1
      rw [show wC = ∑ k ∈ J, M.weight cst k from M.totalWeight_eq_sum cst]
      exact lt_of_lt_of_le (by linarith)
        (Finset.single_le_sum (fun k hk => by linarith [(M.valid_base hcv.1 k hk).1]) hk₀)
    have hq_eq : ∀ k : Fin L, ΦC.inclProb k = M.weight cst k / wC := by
      intro k; rw [ΦC.inclProb_eq, ← hwC_eq]; simp [ΦC]
    set qStar : Fin L → ℝ := fun k => 1 - (1 - ΦC.inclProb k) ^ (2 * b)
    have hqStar0 : ∀ k ∈ J, 0 ≤ qStar k := fun k hk => by
      have : (1 - ΦC.inclProb k) ^ (2 * b) ≤ 1 :=
        pow_le_one₀ (by linarith [ΦC.inclProb_le_one hk]) (by linarith [ΦC.inclProb_nonneg hk])
      linarith
    have hqStar1 : ∀ k ∈ J, qStar k ≤ 1 := fun k hk => by
      have : 0 ≤ (1 - ΦC.inclProb k) ^ (2 * b) := pow_nonneg (by linarith [ΦC.inclProb_le_one hk]) _
      linarith
    have hsel_out : (repeatUnionCosted (2 * b) (M.query cst)).output =
        ssPMF J qStar hqStar0 hqStar1 :=
      output_repeatUnionCosted J ΦC.inclProb (fun _ hk => ΦC.inclProb_nonneg hk)
        (fun _ hk => ΦC.inclProb_le_one hk) (M.query cst) (hqC.1.trans (ppsPMF_eq_ssPMF ΦC)) (2 * b)
    -- Raw chunk weight ≤ global totalWeight `W`:
    have hwC_raw_le : wC * (b : ℝ) ^ (t * (L : ℤ)) ≤ st.allPos.totalWeight := by
      have hterm : ∀ k ∈ J,
          M.weight cst k * (b : ℝ) ^ (t * (L : ℤ)) =
            ∑ v ∈ (match st.buckets (t * (L : ℤ) + (k.val : ℤ)) with
              | none => ∅ | some d => d.elems), st.allPos.weights v := by
        intro k hk
        have hjmem : t * (L : ℤ) + (k.val : ℤ) ∈ st.activeBuckets := (hcv.2.2.1 k).mp hk
        obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff _).mp hjmem)
        have hbd := hst.bucket_valid _ d hbj
        rw [hbj, hcv.2.2.2 k hk d hbj, normWeight_eq_mul, mul_assoc, ← zpow_add₀ (ne_of_gt hb0),
          neg_add_cancel, zpow_zero, mul_one, hbd.1.totalWeight_eq]
        have hfin : d.arr.toFinset = d.elems := by
          ext x; exact (DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm).symm
        rw [hfin]
        exact Finset.sum_congr rfl fun v hv => hbd.2.2.2 v hv
      have hdisj_k : Set.PairwiseDisjoint (J : Set (Fin L)) (fun k =>
          match st.buckets (t * (L : ℤ) + (k.val : ℤ)) with | none => ∅ | some d => d.elems) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        cases h1 : st.buckets (t * (L : ℤ) + (k₁.val : ℤ)) with
        | none => rw [h1] at hv1; exact absurd hv1 (Finset.notMem_empty v)
        | some d1 =>
          cases h2 : st.buckets (t * (L : ℤ) + (k₂.val : ℤ)) with
          | none => rw [h2] at hv2; exact absurd hv2 (Finset.notMem_empty v)
          | some d2 =>
            rw [h1] at hv1; rw [h2] at hv2
            have e1 := ((hst.bucket_valid _ d1 h1).2.2.1 v).mp hv1 |>.2
            have e2 := ((hst.bucket_valid _ d2 h2).2.2.1 v).mp hv2 |>.2
            have : (k₁.val : ℤ) = (k₂.val : ℤ) := by linarith
            exact hne (Fin.ext (by exact_mod_cast this))
      dsimp only [wC]
      rw [ChunkMethod.totalWeight_eq_sum, Finset.sum_mul, Finset.sum_congr rfl hterm,
        ← Finset.sum_biUnion hdisj_k, hst.pos_valid.totalWeight_eq]
      have hsub : J.biUnion (fun k => match st.buckets (t * (L : ℤ) + (k.val : ℤ)) with
            | none => ∅ | some d => d.elems) ⊆ st.allPos.arr.toFinset := by
        intro v hv
        rw [Finset.mem_biUnion] at hv
        rcases hv with ⟨k, _, hvk⟩
        cases h1 : st.buckets (t * (L : ℤ) + (k.val : ℤ)) with
        | none => rw [h1] at hvk; exact absurd hvk (Finset.notMem_empty v)
        | some d1 =>
          rw [h1] at hvk
          exact List.mem_toFinset.mpr (DynamicWeightArray.mem_elems_iff_mem_arr.mp
            (((hst.bucket_valid _ d1 h1).2.2.1 v).mp hvk).1)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ => (hst.pos_weights v
        (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv))).le
    let B : Fin L → Finset α := fun k =>
      let j := t * (L : ℤ) + (k.val : ℤ)
      if j = jW ∨ j = jW - 1 then ∅
      else match st.buckets j with | none => ∅ | some d => d.elems
    have hbiUnion_eq : J.biUnion B = S_t := by
      ext v
      simp only [Finset.mem_biUnion, S_t, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, hvB⟩
        dsimp only [B] at hvB
        set j := t * (L : ℤ) + (k.val : ℤ)
        by_cases hhv : j = jW ∨ j = jW - 1
        · rw [ite_eq_left hhv] at hvB; exact absurd hvB (Finset.notMem_empty v)
        · rw [ite_eq_right hhv] at hvB
          cases hbj : st.buckets j with
          | none => rw [hbj] at hvB; exact absurd hvB (Finset.notMem_empty v)
          | some d =>
            rw [hbj] at hvB
            have hv1 := ((hst.bucket_valid j d hbj).2.2.1 v).mp hvB
            have hne1 : j ≠ jW := fun h => hhv (Or.inl h)
            have hne2 : j ≠ jW - 1 := fun h => hhv (Or.inr h)
            refine ⟨hv1.1, ?_, hv1.2 ▸ hne1, hv1.2 ▸ hne2⟩
            rw [hv1.2]
            exact (chunkIndex_of_mul_add hst.hL t k).1
      · rintro ⟨hvP, htEq, hne1, hne2⟩
        set j := bucketIndex b (st.allPos.weights v)
        set k := localBucketIndex L hst.hL j
        have htk : t * (L : ℤ) + (k.val : ℤ) = j := by
          rw [← htEq]; exact chunkIndex_mul_add_local hst.hL j
        have hjmem : j ∈ st.activeBuckets := hst.pos_in_bucket v hvP
        have hkJ : k ∈ J := (hcv.2.2.1 k).mpr (htk ▸ hjmem)
        obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hjmem)
        refine ⟨k, hkJ, ?_⟩
        dsimp only [B]
        rw [htk, ite_eq_right (by tauto), hbj]
        exact ((hst.bucket_valid j d hbj).2.2.1 v).mpr ⟨hvP, rfl⟩
    have hdisjB : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
      intro k₁ _ k₂ _ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      dsimp only [B] at hv1 hv2
      split_ifs at hv1 with h1
      · exact absurd hv1 (Finset.notMem_empty v)
      · split_ifs at hv2 with h2
        · exact absurd hv2 (Finset.notMem_empty v)
        · cases hb1 : st.buckets (t * (L : ℤ) + (k₁.val : ℤ)) with
          | none => rw [hb1] at hv1; exact absurd hv1 (Finset.notMem_empty v)
          | some d1 =>
            cases hb2 : st.buckets (t * (L : ℤ) + (k₂.val : ℤ)) with
            | none => rw [hb2] at hv2; exact absurd hv2 (Finset.notMem_empty v)
            | some d2 =>
              rw [hb1] at hv1; rw [hb2] at hv2
              have e1 := ((hst.bucket_valid _ d1 hb1).2.2.1 v).mp hv1 |>.2
              have e2 := ((hst.bucket_valid _ d2 hb2).2.2.1 v).mp hv2 |>.2
              have : (k₁.val : ℤ) = (k₂.val : ℤ) := by linarith
              exact hne (Fin.ext (by exact_mod_cast this))
    -- Key domination lemma for every non-heavy active bucket `k ∈ J`:
    have hdom_k : ∀ k ∈ J, ∀ (d : DynamicWeightArray α),
        st.buckets (t * (L : ℤ) + (k.val : ℤ)) = some d →
        ¬ (t * (L : ℤ) + (k.val : ℤ) = jW ∨ t * (L : ℤ) + (k.val : ℤ) = jW - 1) →
        let j := t * (L : ℤ) + (k.val : ℤ)
        let pBar := st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight
        0 < pBar ∧ pBar ≤ 1 / 2 ∧ (d.arr.length : ℝ) * pBar ≤ (b : ℝ) * ΦC.inclProb k ∧
          1 - (1 - pBar) ^ d.arr.length ≤ qStar k := by
      intro k hk d hbj hnotH
      set j := t * (L : ℤ) + (k.val : ℤ)
      set pBar := st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight
      have hbd := hst.bucket_valid j d hbj
      have hsum_le : ∑ v ∈ d.elems, st.allPos.weights v ≤ st.allPos.totalWeight := by
        rw [hst.pos_valid.totalWeight_eq]
        have hsub : d.elems ⊆ st.allPos.arr.toFinset := fun v hv => List.mem_toFinset.mpr
          (DynamicWeightArray.mem_elems_iff_mem_arr.mp ((hbd.2.2.1 v).mp hv).1)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ => (hst.pos_weights v
          (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv))).le
      have hj_le_jW : j ≤ jW :=
        (heavyBucket_bounds hst.hb hW hst.hc1).1 d.elems st.allPos.weights hbd.2.1 hsum_le
          fun v hv => ⟨hst.pos_weights v ((hbd.2.2.1 v).mp hv).1, ((hbd.2.2.1 v).mp hv).2⟩
      have hj_le2 : j ≤ jW - 2 := by omega
      have hp0 : 0 < pBar := div_pos (mul_pos hst.hc0 (zpow_pos hb0 _)) hW
      have hp_half : pBar ≤ 1 / 2 := (heavyBucket_bounds (α := α) hst.hb hW hst.hc1).2.2 hj_le2
      have hlen_card : d.arr.length = d.elems.card := hbd.1.length_eq_card
      have hd_tot : (d.elems.card : ℝ) * (b : ℝ) ^ j ≤ d.totalWeight := by
        rw [hbd.1.totalWeight_eq]
        have hfin : d.arr.toFinset = d.elems := by
          ext x; exact (DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm).symm
        rw [hfin]
        calc (d.elems.card : ℝ) * (b : ℝ) ^ j = ∑ _v ∈ d.elems, (b : ℝ) ^ j := by simp
          _ ≤ ∑ v ∈ d.elems, d.weights v := Finset.sum_le_sum fun v hv => by
              rw [hbd.2.2.2 v hv]
              have := (bucketIndex_bounds hst.hb (hst.pos_weights v ((hbd.2.2.1 v).mp hv).1)).1
              rw [((hbd.2.2.1 v).mp hv).2] at this
              exact this.le
      have hmul_b : (d.elems.card : ℝ) * (b : ℝ) ^ (j + 1) ≤ (b : ℝ) * d.totalWeight := by
        have hbpow : (b : ℝ) ^ (j + 1) = (b : ℝ) * (b : ℝ) ^ j := by
          rw [zpow_add_one₀ (ne_of_gt hb0), mul_comm]
        rw [hbpow]
        nlinarith [mul_le_mul_of_nonneg_left hd_tot hb0.le]
      have hq_ge : d.totalWeight / st.allPos.totalWeight ≤ ΦC.inclProb k := by
        rw [hq_eq k, hcv.2.2.2 k hk d hbj, normWeight_eq_mul]
        have hpos_b : 0 < (b : ℝ) ^ (t * (L : ℤ)) := zpow_pos hb0 _
        rw [div_le_div_iff₀ hW hwC_pos]
        have hmul_eq : d.totalWeight * (b : ℝ) ^ (-(t * (L : ℤ))) * st.allPos.totalWeight =
            d.totalWeight * (st.allPos.totalWeight * (b : ℝ) ^ (-(t * (L : ℤ)))) := by ring
        rw [hmul_eq]
        have hd_nn : 0 ≤ d.totalWeight := by
          calc (0 : ℝ) ≤ (d.elems.card : ℝ) * (b : ℝ) ^ j := by positivity
            _ ≤ d.totalWeight := hd_tot
        have hw_le' : wC ≤ st.allPos.totalWeight * (b : ℝ) ^ (-(t * (L : ℤ))) := by
          calc wC = wC * (b : ℝ) ^ (t * (L : ℤ)) * (b : ℝ) ^ (-(t * (L : ℤ))) := by
                rw [mul_assoc, ← zpow_add₀ (ne_of_gt hb0), add_neg_cancel, zpow_zero, mul_one]
            _ ≤ st.allPos.totalWeight * (b : ℝ) ^ (-(t * (L : ℤ))) :=
                mul_le_mul_of_nonneg_right hwC_raw_le (zpow_pos hb0 _).le
        exact mul_le_mul_of_nonneg_left hw_le' hd_nn
      have hdom_lin : (d.arr.length : ℝ) * pBar ≤ (b : ℝ) * ΦC.inclProb k := by
        rw [hlen_card]
        calc (d.elems.card : ℝ) * (st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight)
            = st.paramC *
                ((d.elems.card : ℝ) * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight) := by ring
          _ ≤ 1 * ((d.elems.card : ℝ) * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight) :=
              mul_le_mul_of_nonneg_right hst.hc1 (by positivity)
          _ = (d.elems.card : ℝ) * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight := one_mul _
          _ ≤ (b : ℝ) * d.totalWeight / st.allPos.totalWeight :=
              div_le_div_of_nonneg_right hmul_b hW.le
          _ = (b : ℝ) * (d.totalWeight / st.allPos.totalWeight) := by ring
          _ ≤ (b : ℝ) * ΦC.inclProb k := mul_le_mul_of_nonneg_left hq_ge hb0.le
      exact ⟨hp0, hp_half, hdom_lin,
        prob_envelope_ineq hp0.le hp_half (ΦC.inclProb_le_one hk) hdom_lin⟩
    set bucketStep : Fin L → CostedPMF (Finset α) := fun k =>
      let j := t * (L : ℤ) + (k.val : ℤ)
      if j = jW ∨ j = jW - 1 then
        pureCost ∅ 1
      else
        match st.buckets j with
        | none => pureCost ∅ 1
        | some d =>
          let pBar := st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight
          if hp : 0 < pBar ∧ pBar < 1 then
            let qk := if 0 < wC then M.weight cst k / wC else 0
            let qStar' := 1 - (1 - qk) ^ (2 * b)
            normalBucketStep pBar qStar' hp.1 hp.2
              (fun v => min 1 (max 0 (d.weights v / (b : ℝ) ^ (j + 1))))
              (fun _ => le_min zero_le_one (le_max_left 0 _))
              (fun _ => min_le_left 1 _)
              d.arr
          else pureCost ∅ 1
    constructor
    · have hgate : ∀ k (hk : k ∈ J),
          ((Cslib.Probability.PMF.coin (mkUnitProb (qStar k) (hqStar0 k hk) (hqStar1 k hk))).bind
            fun b' => if b' then (bucketStep k).output else PMF.pure ∅) =
          ssPMF (B k) Φ.inclProb
            (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems
              (Finset.mem_of_mem_filter _ (hbiUnion_eq ▸ Finset.mem_biUnion.mpr ⟨k, hk, hv⟩))))
            (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _
              (hbiUnion_eq ▸ Finset.mem_biUnion.mpr ⟨k, hk, hv⟩)))) := by
        intro k hk
        set j := t * (L : ℤ) + (k.val : ℤ)
        by_cases hhv : j = jW ∨ j = jW - 1
        · have hB0 : B k = ∅ := by dsimp only [B]; rw [ite_eq_left hhv]
          have hbs0 : (bucketStep k).output = PMF.pure ∅ := by
            dsimp only [bucketStep]; rw [ite_eq_left hhv, output_pureCost]
          simp only [hbs0, ite_self, PMF.bind_const, hB0]
          exact (ssPMF_empty _ _ _).symm
        · have hjmem : j ∈ st.activeBuckets := (hcv.2.2.1 k).mp hk
          obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hjmem)
          have hbd := hst.bucket_valid j d hbj
          have hdom := hdom_k k hk d hbj hhv
          have hp01 : 0 < st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight ∧
              st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight < 1 :=
            ⟨hdom.1, by linarith [hdom.2.1]⟩
          have hqStar_eq : (1 - (1 - (if 0 < wC then M.weight cst k / wC else 0)) ^ (2 * b)) =
              qStar k := by
            rw [ite_eq_left hwC_pos, ← hq_eq k]
          have hbs_eq : bucketStep k =
              normalBucketStep (st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight) (qStar k)
                hp01.1 hp01.2
                (fun v => min 1 (max 0 (d.weights v / (b : ℝ) ^ (j + 1))))
                (fun _ => le_min zero_le_one (le_max_left 0 _))
                (fun _ => min_le_left 1 _) d.arr := by
            dsimp only [bucketStep]
            rw [ite_eq_right hhv, hbj]
            dsimp only
            rw [dite_eq_left hp01]
            simp only [hqStar_eq]
            rfl
          rw [hbs_eq, normalBucketStep_gated_output hp01.1 hp01.2 (hqStar0 k hk) (hqStar1 k hk)
            _ _ hbd.1.nodup hdom.2.2.2]
          have hBk_eq : B k = d.elems := by dsimp only [B]; rw [ite_eq_right hhv, hbj]
          have hfin : d.arr.toFinset = B k := by
            rw [hBk_eq]; ext x
            exact (DynamicWeightArray.mem_elems_iff_mem_arr.trans List.mem_toFinset.symm).symm
          have hcongr : ∀ v ∈ d.arr.toFinset,
              st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight *
                min 1 (max 0 (d.weights v / (b : ℝ) ^ (j + 1))) = Φ.inclProb v := by
            intro v hv
            have hvD : v ∈ d.elems :=
              DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv)
            have hv1 := (hbd.2.2.1 v).mp hvD
            have hw_eq : d.weights v = st.allPos.weights v := hbd.2.2.2 v hvD
            have hw_pos : 0 < d.weights v := hw_eq ▸ hst.pos_weights v hv1.1
            have hw_le : d.weights v ≤ (b : ℝ) ^ (j + 1) := by
              rw [hw_eq, ← hv1.2]; exact (bucketIndex_bounds hst.hb (hst.pos_weights v hv1.1)).2
            have hbpow_pos : 0 < (b : ℝ) ^ (j + 1) := zpow_pos hb0 _
            rw [max_eq_right (div_nonneg hw_pos.le hbpow_pos.le),
              min_eq_right ((div_le_one hbpow_pos).mpr hw_le)]
            rw [Φ.inclProb_eq, hWΦ]
            have hΦw : Φ.weight v = d.weights v :=
              (st.weight_of_mem_allPos hv1.1).trans hw_eq.symm
            rw [hΦw]
            dsimp only [Φ]
            field_simp [hbpow_pos.ne']
          rw [ssPMF_congr
              (hq0 := fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems
                (Finset.mem_of_mem_filter _
                  (hbiUnion_eq ▸ Finset.mem_biUnion.mpr ⟨k, hk, hfin ▸ hv⟩))))
              (hq1 := fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems
                (Finset.mem_of_mem_filter _
                  (hbiUnion_eq ▸ Finset.mem_biUnion.mpr ⟨k, hk, hfin ▸ hv⟩))))
              hcongr]
          ext X
          by_cases hX : X ⊆ B k
          · have hX' : X ⊆ d.arr.toFinset := hfin.symm ▸ hX
            rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfin]
          · have hX' : ¬ X ⊆ d.arr.toFinset := hfin.symm ▸ hX
            rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
      rw [output_twoStageSelectCosted J qStar hqStar0 hqStar1 B hdisjB Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems
          (Finset.mem_of_mem_filter _ (hbiUnion_eq ▸ hv))))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems
          (Finset.mem_of_mem_filter _ (hbiUnion_eq ▸ hv))))
        _ hsel_out bucketStep hgate]
      ext X
      by_cases hX : X ⊆ S_t
      · have hX' : X ⊆ J.biUnion B := hbiUnion_eq.symm ▸ hX
        rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hbiUnion_eq]
      · have hX' : ¬ X ⊆ J.biUnion B := hbiUnion_eq.symm ▸ hX
        rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_twoStageSelectCosted J qStar hqStar0 hqStar1 _ hsel_out bucketStep,
        expectedTime_repeatUnionCosted]
      have hterm_le : ∀ k ∈ J,
          ENNReal.ofReal (qStar k) * (bucketStep k).expectedTime ≤
            ENNReal.ofReal (9 * (b : ℝ) * ΦC.inclProb k) := by
        intro k hk
        have hqStar_lin : qStar k ≤ 2 * (b : ℝ) * ΦC.inclProb k := by
          have := one_sub_pow_le_mul (ΦC.inclProb_nonneg hk) (ΦC.inclProb_le_one hk) (2 * b)
          push_cast at this
          linarith
        set j := t * (L : ℤ) + (k.val : ℤ)
        by_cases hhv : j = jW ∨ j = jW - 1
        · have hbs0 : (bucketStep k).expectedTime = 1 := by
            dsimp only [bucketStep]; rw [ite_eq_left hhv, expectedTime_pureCost, Nat.cast_one]
          rw [hbs0, mul_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [ΦC.inclProb_nonneg hk])
        · have hjmem : j ∈ st.activeBuckets := (hcv.2.2.1 k).mp hk
          obtain ⟨d, hbj⟩ := Option.isSome_iff_exists.mp ((hst.activeBuckets_iff j).mp hjmem)
          have hdom := hdom_k k hk d hbj hhv
          have hp01 : 0 < st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight ∧
              st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight < 1 :=
            ⟨hdom.1, by linarith [hdom.2.1]⟩
          have hqStar_eq : (1 - (1 - (if 0 < wC then M.weight cst k / wC else 0)) ^ (2 * b)) =
              qStar k := by rw [ite_eq_left hwC_pos, ← hq_eq k]
          have hbs_eq : bucketStep k =
              normalBucketStep (st.paramC * (b : ℝ) ^ (j + 1) / st.allPos.totalWeight) (qStar k)
                hp01.1 hp01.2
                (fun v => min 1 (max 0 (d.weights v / (b : ℝ) ^ (j + 1))))
                (fun _ => le_min zero_le_one (le_max_left 0 _))
                (fun _ => min_le_left 1 _) d.arr := by
            dsimp only [bucketStep]; rw [ite_eq_right hhv, hbj]; dsimp only
            rw [dite_eq_left hp01]; simp only [hqStar_eq]; rfl
          rw [hbs_eq]
          refine (normalBucketStep_expectedTime_mul hp01.1 hp01.2 (hqStar0 k hk) _ _
            hdom.2.2.2).trans ?_
          exact ENNReal.ofReal_le_ofReal (by linarith [hdom.2.2.1, hdom.2.2.2, hqStar_lin])
      have hsum_q : ∑ k ∈ J, ΦC.inclProb k = 1 := by
        calc ∑ k ∈ J, ΦC.inclProb k = ∑ k ∈ J, M.weight cst k / wC :=
              Finset.sum_congr rfl fun k _ => hq_eq k
          _ = (∑ k ∈ J, M.weight cst k) / wC := (Finset.sum_div J (M.weight cst) wC).symm
          _ = wC / wC := by rw [← M.totalWeight_eq_sum cst]
          _ = 1 := div_self hwC_pos.ne'
      have hsum_le : (∑ k ∈ J, ENNReal.ofReal (qStar k) * (bucketStep k).expectedTime) ≤
          9 * (b : ℝ≥0∞) := by
        calc (∑ k ∈ J, ENNReal.ofReal (qStar k) * (bucketStep k).expectedTime)
            ≤ ∑ k ∈ J, ENNReal.ofReal (9 * (b : ℝ) * ΦC.inclProb k) := Finset.sum_le_sum hterm_le
          _ = ENNReal.ofReal (∑ k ∈ J, 9 * (b : ℝ) * ΦC.inclProb k) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun k hk => by
                  have := ΦC.inclProb_nonneg hk; positivity]
          _ = ENNReal.ofReal (9 * (b : ℝ)) := by
                rw [← Finset.mul_sum, hsum_q, mul_one]
          _ = 9 * (b : ℝ≥0∞) := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      have h2b : ((2 * b : ℕ) : ℝ≥0∞) = 2 * (b : ℝ≥0∞) := by push_cast; rfl
      calc ((2 * b : ℕ) : ℝ≥0∞) * (M.query cst).expectedTime + 1 + 1 +
            ∑ k ∈ J, ENNReal.ofReal (qStar k) * (bucketStep k).expectedTime
          ≤ 2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 1 + 1 + 9 * (b : ℝ≥0∞) := by
            rw [h2b]
            have h1 := hqC.2
            gcongr
        _ = 2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 9 * (b : ℝ≥0∞) + 2 := by ring

/-- Combined query over the three significant chunks $C_r, C_{r-1}, C_{r-2}$. -/
noncomputable def allSigChunksQuery (st : SizeReductionState α M) (W : ℝ) (jW r : ℤ) :
    CostedPMF (Finset α) :=
  seq (st.sigChunkQuery W jW r) fun A0 =>
    seq (st.sigChunkQuery W jW (r - 1)) fun A1 =>
      mapOut (fun A2 => A0 ∪ A1 ∪ A2) (st.sigChunkQuery W jW (r - 2))

private theorem allSigChunksQuery_spec {maxCard : ℕ} {st : SizeReductionState α M}
    (hst : st.Valid maxCard) (hW : 0 < st.allPos.totalWeight) {r : ℤ}
    (hmax : ∀ v ∈ st.allPos.elems, chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r) :
    let Φ : PPSInstance α :=
      ⟨st.elems, st.weight, st.paramC, hst.hc0, hst.hc1, fun _ _ => hst.weight_nonneg⟩
    let jW := bucketIndex b st.allPos.totalWeight
    let S_sig := st.allPos.elems.filter fun v =>
      r - 2 ≤ chunkIndex L (bucketIndex b (st.allPos.weights v)) ∧
        bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
    (st.allSigChunksQuery st.allPos.totalWeight jW r).output =
      ssPMF S_sig Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))) ∧
    (st.allSigChunksQuery st.allPos.totalWeight jW r).expectedTime ≤
      6 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 27 * (b : ℝ≥0∞) + 6 := by
  intro Φ jW S_sig
  have h0 := sigChunkQuery_spec hst hW r
  have h1 := sigChunkQuery_spec hst hW (r - 1)
  have h2 := sigChunkQuery_spec hst hW (r - 2)
  set S0 := st.allPos.elems.filter fun v =>
    chunkIndex L (bucketIndex b (st.allPos.weights v)) = r ∧
      bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
  set S1 := st.allPos.elems.filter fun v =>
    chunkIndex L (bucketIndex b (st.allPos.weights v)) = r - 1 ∧
      bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
  set S2 := st.allPos.elems.filter fun v =>
    chunkIndex L (bucketIndex b (st.allPos.weights v)) = r - 2 ∧
      bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro v hv0 hv1
    simp only [S0, S1, Finset.mem_filter] at hv0 hv1; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro v hv01 hv2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at hv01 hv2
    rcases hv01 with h | h <;> omega
  have hunion : S0 ∪ S1 ∪ S2 = S_sig := by
    ext v
    simp only [S0, S1, S2, S_sig, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hv, ht, hne⟩ | ⟨hv, ht, hne⟩) | ⟨hv, ht, hne⟩) <;> exact ⟨hv, by omega, hne⟩
    · rintro ⟨hv, hge, hne⟩
      have hle := hmax v hv
      have hcases : chunkIndex L (bucketIndex b (st.allPos.weights v)) = r ∨
          chunkIndex L (bucketIndex b (st.allPos.weights v)) = r - 1 ∨
          chunkIndex L (bucketIndex b (st.allPos.weights v)) = r - 2 := by omega
      rcases hcases with hc | hc | hc
      · exact Or.inl (Or.inl ⟨hv, hc, hne⟩)
      · exact Or.inl (Or.inr ⟨hv, hc, hne⟩)
      · exact Or.inr ⟨hv, hc, hne⟩
  constructor
  · rw [allSigChunksQuery, output_seq, h0.1]
    have hstep1 :
        (fun A0 =>
          (seq (st.sigChunkQuery st.allPos.totalWeight jW (r - 1)) fun A1 =>
            mapOut (fun A2 => A0 ∪ A1 ∪ A2)
              (st.sigChunkQuery st.allPos.totalWeight jW (r - 2))).output) =
        fun A0 =>
          (ssPMF S1 Φ.inclProb
            (fun _ hv =>
              Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
            (fun _ hv =>
              Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))).bind
            fun A1 =>
              (ssPMF S2 Φ.inclProb
                (fun _ hv =>
                  Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
                (fun _ hv =>
                  Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))).map
                fun A2 => A0 ∪ A1 ∪ A2 := by
      funext A0
      rw [output_seq, h1.1]
      congr 1; funext A1; rw [output_mapOut, h2.1]
    rw [hstep1]
    have h0p0 : ∀ v ∈ S0, 0 ≤ Φ.inclProb v :=
      fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have h0p1 : ∀ v ∈ S0, Φ.inclProb v ≤ 1 :=
      fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have h1p0 : ∀ v ∈ S1, 0 ≤ Φ.inclProb v :=
      fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have h1p1 : ∀ v ∈ S1, Φ.inclProb v ≤ 1 :=
      fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have h2p0 : ∀ v ∈ S2, 0 ≤ Φ.inclProb v :=
      fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have h2p1 : ∀ v ∈ S2, Φ.inclProb v ≤ 1 :=
      fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
    have hreassoc :
        ((ssPMF S0 Φ.inclProb h0p0 h0p1).bind fun A0 =>
          (ssPMF S1 Φ.inclProb h1p0 h1p1).bind fun A1 =>
          (ssPMF S2 Φ.inclProb h2p0 h2p1).map fun A2 => A0 ∪ A1 ∪ A2) =
        (((ssPMF S0 Φ.inclProb h0p0 h0p1).bind fun A0 =>
            (ssPMF S1 Φ.inclProb h1p0 h1p1).map fun A1 => A0 ∪ A1).bind fun A01 =>
          (ssPMF S2 Φ.inclProb h2p0 h2p1).map fun A2 => A01 ∪ A2) := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hreassoc,
      ssPMF_union_disjoint hd01
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _
          (hunion ▸ Finset.mem_union_left S2 hv))))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _
          (hunion ▸ Finset.mem_union_left S2 hv)))),
      ssPMF_union_disjoint hd012
        (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _
          (hunion ▸ hv))))
        (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _
          (hunion ▸ hv))))]
    ext X
    by_cases hX : X ⊆ S_sig
    · have hX' : X ⊆ S0 ∪ S1 ∪ S2 := hunion.symm ▸ hX
      rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hunion]
    · have hX' : ¬ X ⊆ S0 ∪ S1 ∪ S2 := hunion.symm ▸ hX
      rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
  · rw [allSigChunksQuery, expectedTime_seq]
    simp_rw [expectedTime_seq, expectedTime_mapOut, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc (st.sigChunkQuery st.allPos.totalWeight jW r).expectedTime +
          ((st.sigChunkQuery st.allPos.totalWeight jW (r - 1)).expectedTime +
            (st.sigChunkQuery st.allPos.totalWeight jW (r - 2)).expectedTime)
        ≤ (2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 9 * (b : ℝ≥0∞) + 2) +
          ((2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 9 * (b : ℝ≥0∞) + 2) +
            (2 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 9 * (b : ℝ≥0∞) + 2)) :=
            add_le_add h0.2 (add_le_add h1.2 h2.2)
      _ = 6 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 27 * (b : ℝ≥0∞) + 6 := by ring

/-! ### Section 2: Full Repaired Query and Exact PPS Specification -/

/-- Full exact repaired PPS query for `SizeReductionState`: combines heavy buckets `{jW, jW - 1}`,
significant chunks `C_r, C_{r-1}, C_{r-2}`, and non-significant chunks `t ≤ r - 3` (via
`subcriticalFilteredQuery` with `K = 16`, `n = 4 * b ^ L`). -/
noncomputable def query (st : SizeReductionState α M) : CostedPMF (Finset α) :=
  if st.allPos.arr.length = 0 then
    pureCost ∅ 1
  else
    let W := st.allPos.totalWeight
    let jW := bucketIndex b W
    let r := st.findTopChunk (chunkIndex L jW)
    let keepSub : α → Bool :=
      fun v => decide (chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r - 3)
    seq (st.heavyQuery W jW) fun H =>
      seq (st.allSigChunksQuery W jW r) fun G =>
        mapOut (fun U => H ∪ G ∪ U)
          (subcriticalFilteredQuery st.allPos 16 (4 * b ^ L) W st.paramC keepSub)

/-- Constant upper bound on expected query time of `SizeReductionState.query`. -/
def queryTimeBound (b queryConst : ℕ) : ℕ :=
  6 * b * queryConst + 4 * b ^ 2 + 27 * b + 57

/-- **Exactness and $O(1)$ expected time of `SizeReductionState.query`**: outputs `ppsPMF Φ`
exactly and achieves expected time `≤ queryTimeBound b M.queryConst`. -/
theorem query_spec {maxCard : ℕ} {st : SizeReductionState α M} (hst : st.Valid maxCard) :
    let Φ : PPSInstance α :=
      ⟨st.elems, st.weight, st.paramC, hst.hc0, hst.hc1, fun _ _ => hst.weight_nonneg⟩
    st.query.output = ppsPMF Φ ∧
      st.query.expectedTime ≤ (queryTimeBound b M.queryConst : ℝ≥0∞) := by
  intro Φ
  have hWΦ : Φ.totalWeight = st.allPos.totalWeight := by
    rw [Φ.totalWeight_eq]; exact hst.totalWeight_eq_allPos
  have hfiltPos : Φ.elems.filter (fun v => 0 < Φ.weight v) = st.allPos.elems :=
    hst.allPos_eq_filter.symm
  unfold query
  by_cases hemp : st.allPos.arr.length = 0
  · rw [ite_eq_left hemp, output_pureCost, expectedTime_pureCost]
    have hpos0 : st.allPos.elems = ∅ := by
      have : st.allPos.elems.card = 0 := by rw [← hst.pos_valid.length_eq_card, hemp]
      exact Finset.card_eq_zero.mp this
    refine ⟨?_, ?_⟩
    · rw [ppsPMF_filter_pos_weight Φ]
      have hfilt0 : Φ.elems.filter (fun v => 0 < Φ.weight v) = ∅ := hfiltPos.trans hpos0
      ext X
      by_cases hX : X = ∅
      · subst hX
        rw [PMF.pure_apply_self, ssPMF_apply_of_subset _ _ (Finset.empty_subset _), hfilt0]
        simp
      · rw [PMF.pure_apply_of_ne _ _ hX]
        have hnot : ¬ X ⊆ Φ.elems.filter (fun v => 0 < Φ.weight v) := by
          rw [hfilt0]; exact fun h => hX (Finset.subset_empty.mp h)
        rw [ssPMF_apply_of_not_subset _ _ hnot]
    · have h1 : (1 : ℕ) ≤ queryTimeBound b M.queryConst := by unfold queryTimeBound; omega
      exact_mod_cast h1
  · rw [ite_eq_right hemp]
    have hne : st.allPos.elems.Nonempty :=
      Finset.card_pos.mp (by rw [← hst.pos_valid.length_eq_card]; exact Nat.pos_of_ne_zero hemp)
    have htop := findTopChunk_spec hst hne
    set W := st.allPos.totalWeight
    set jW := bucketIndex b W
    set r := st.findTopChunk (chunkIndex L jW)
    have hW : 0 < W := htop.1
    have hmax : ∀ v ∈ st.allPos.elems, chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r :=
      htop.2.2.1
    obtain ⟨vmax, hvmax_mem, hvmax_r⟩ := htop.2.2.2
    have hH := heavyQuery_spec hst hW
    have hG := allSigChunksQuery_spec hst hW hmax
    set keepSub : α → Bool :=
      fun v => decide (chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r - 3)
    have hn_pos : 0 < 4 * b ^ L := Nat.mul_pos (by decide) (Nat.pow_pos (by have := hst.hb; omega))
    have hcard_le : st.allPos.elems.card ≤ 4 * b ^ L :=
      (Finset.card_le_card st.allPos_subset_elems).trans (hst.card_le.trans hst.hmax_le)
    have hsub_cond : ∀ v ∈ st.allPos.elems, keepSub v = true →
        Φ.weight v ≤ (16 : ℝ) * Φ.totalWeight / ((4 * b ^ L : ℕ) : ℝ) ^ 2 := by
      intro v hv hkeep
      have htr : chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r - 3 :=
        of_decide_eq_true hkeep
      have hvmax_le_W : st.allPos.weights vmax ≤ W := by
        dsimp only [W]
        rw [hst.pos_valid.totalWeight_eq]
        exact Finset.single_le_sum
          (fun u hu => (hst.pos_weights u
            (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hu))).le)
          (List.mem_toFinset.mpr (DynamicWeightArray.mem_elems_iff_mem_arr.mp hvmax_mem))
      have hrat := subcritical_ratio_lt hst.hb hst.hL (hst.pos_weights v hv)
        (hst.pos_weights vmax hvmax_mem) hvmax_le_W htr hvmax_r
      have hΦw : Φ.weight v = st.allPos.weights v := st.weight_of_mem_allPos hv
      have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by have := hst.hb; omega : 0 < b)
      have hbl2_pos : (0 : ℝ) < ((b ^ L : ℝ) ^ 2) := by positivity
      rw [hΦw, hWΦ]
      have hrat' : st.allPos.weights v ≤ W / ((b ^ L : ℝ) ^ 2) := by
        have := (div_lt_div_iff₀ hW hbl2_pos).mp hrat
        rw [le_div_iff₀ hbl2_pos]
        linarith
      have heq_rhs : (16 : ℝ) * W / ((4 * b ^ L : ℕ) : ℝ) ^ 2 = W / ((b ^ L : ℝ) ^ 2) := by
        push_cast; ring
      rw [heq_rhs]
      exact hrat'
    have hU := subcriticalFilteredQuery_spec Φ hst.pos_valid st.allPos_subset_elems
      (fun _ hv => (st.weight_of_mem_allPos hv).symm)
      keepSub (by norm_num : (0 : ℝ) < 16) hn_pos hcard_le (hWΦ.symm ▸ hW) hsub_cond
    rw [hWΦ] at hU
    set SH := st.allPos.elems.filter fun v =>
      bucketIndex b (st.allPos.weights v) = jW ∨ bucketIndex b (st.allPos.weights v) = jW - 1
    set SG := st.allPos.elems.filter fun v =>
      r - 2 ≤ chunkIndex L (bucketIndex b (st.allPos.weights v)) ∧
        bucketIndex b (st.allPos.weights v) ≠ jW ∧ bucketIndex b (st.allPos.weights v) ≠ jW - 1
    set SU := st.allPos.elems.filter fun v => keepSub v = true
    -- Prove SH, SG, SU partition `st.allPos.elems`:
    have hdHG : Disjoint SH SG := by
      rw [Finset.disjoint_left]; intro v hvH hvG
      simp only [SH, SG, Finset.mem_filter] at hvH hvG
      tauto
    have hSU_nonHeavy : ∀ v ∈ SU,
        bucketIndex b (st.allPos.weights v) ≠ jW ∧
          bucketIndex b (st.allPos.weights v) ≠ jW - 1 := by
      intro v hvU
      simp only [SU, keepSub, Finset.mem_filter, decide_eq_true_eq] at hvU
      have hvmax_le_W : st.allPos.weights vmax ≤ W := by
        dsimp only [W]
        rw [hst.pos_valid.totalWeight_eq]
        exact Finset.single_le_sum
          (fun u hu => (hst.pos_weights u
            (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hu))).le)
          (List.mem_toFinset.mpr (DynamicWeightArray.mem_elems_iff_mem_arr.mp hvmax_mem))
      have hrat := subcritical_ratio_lt hst.hb hst.hL (hst.pos_weights v hvU.1)
        (hst.pos_weights vmax hvmax_mem) hvmax_le_W hvU.2 hvmax_r
      have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by have := hst.hb; omega : 0 < b)
      have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by have := hst.hb; omega : 1 < b)
      have hWbd := bucketIndex_bounds hst.hb hW
      have hvbd := bucketIndex_bounds hst.hb (hst.pos_weights v hvU.1)
      have hle_b2 : (b : ℝ) ^ (2 : ℕ) ≤ (b ^ L : ℝ) ^ 2 := by
        rw [← pow_mul]
        have : 2 ≤ L * 2 := by have := hst.hL; omega
        exact_mod_cast Nat.pow_le_pow_right (by have := hst.hb; omega) this
      have hlt_b2 : st.allPos.weights v * (b : ℝ) ^ (2 : ℕ) < W := by
        have h1 := (div_lt_div_iff₀ hW (by positivity : (0 : ℝ) < (b ^ L : ℝ) ^ 2)).mp hrat
        nlinarith [hst.pos_weights v hvU.1]
      have hpow_lt : (b : ℝ) ^ (bucketIndex b (st.allPos.weights v) + 2) < (b : ℝ) ^ (jW + 1) := by
        calc (b : ℝ) ^ (bucketIndex b (st.allPos.weights v) + 2)
            = (b : ℝ) ^ (bucketIndex b (st.allPos.weights v)) * (b : ℝ) ^ (2 : ℕ) := by
                rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hb0)]; congr 1
          _ < st.allPos.weights v * (b : ℝ) ^ (2 : ℕ) :=
                mul_lt_mul_of_pos_right hvbd.1 (by positivity)
          _ < W := hlt_b2
          _ ≤ (b : ℝ) ^ (jW + 1) := hWbd.2
      have hjlt : bucketIndex b (st.allPos.weights v) + 2 < jW + 1 :=
        (zpow_lt_zpow_iff_right₀ hb1).mp hpow_lt
      omega
    have hdHGU : Disjoint (SH ∪ SG) SU := by
      rw [Finset.disjoint_left]; intro v hvHG hvU
      have hnh := hSU_nonHeavy v hvU
      simp only [SH, SG, SU, keepSub, Finset.mem_union, Finset.mem_filter,
        decide_eq_true_eq] at hvHG hvU
      rcases hvHG with hH' | hG'
      · tauto
      · omega
    have hunion_all : SH ∪ SG ∪ SU = st.allPos.elems := by
      ext v
      simp only [SH, SG, SU, keepSub, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hv
        by_cases hH' : bucketIndex b (st.allPos.weights v) = jW ∨
            bucketIndex b (st.allPos.weights v) = jW - 1
        · exact Or.inl (Or.inl ⟨hv, hH'⟩)
        · by_cases hsub' : chunkIndex L (bucketIndex b (st.allPos.weights v)) ≤ r - 3
          · exact Or.inr ⟨hv, hsub'⟩
          · exact Or.inl (Or.inr ⟨hv, by omega, fun h => hH' (Or.inl h), fun h => hH' (Or.inr h)⟩)
    constructor
    · rw [output_seq, hH.1]
      have hstep1 :
          (fun H =>
            (seq (st.allSigChunksQuery W jW r) fun G =>
              mapOut (fun U => H ∪ G ∪ U)
                (subcriticalFilteredQuery st.allPos 16 (4 * b ^ L) W st.paramC keepSub)).output) =
          fun H =>
            (ssPMF SG Φ.inclProb
              (fun _ hv =>
                Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
              (fun _ hv =>
                Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))).bind
              fun G =>
                (ssPMF SU Φ.inclProb
                  (fun _ hv =>
                    Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))
                  (fun _ hv =>
                    Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv)))).map
                  fun U => H ∪ G ∪ U := by
        funext H
        rw [output_seq, hG.1]
        congr 1; funext G; rw [output_mapOut, hU.1]
      rw [hstep1]
      have hHp0 : ∀ v ∈ SH, 0 ≤ Φ.inclProb v :=
        fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hHp1 : ∀ v ∈ SH, Φ.inclProb v ≤ 1 :=
        fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hGp0 : ∀ v ∈ SG, 0 ≤ Φ.inclProb v :=
        fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hGp1 : ∀ v ∈ SG, Φ.inclProb v ≤ 1 :=
        fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hUp0 : ∀ v ∈ SU, 0 ≤ Φ.inclProb v :=
        fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hUp1 : ∀ v ∈ SU, Φ.inclProb v ≤ 1 :=
        fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (Finset.mem_of_mem_filter _ hv))
      have hreassoc :
          ((ssPMF SH Φ.inclProb hHp0 hHp1).bind fun H =>
            (ssPMF SG Φ.inclProb hGp0 hGp1).bind fun G =>
            (ssPMF SU Φ.inclProb hUp0 hUp1).map fun U => H ∪ G ∪ U) =
          (((ssPMF SH Φ.inclProb hHp0 hHp1).bind fun H =>
              (ssPMF SG Φ.inclProb hGp0 hGp1).map fun G => H ∪ G).bind fun HG =>
            (ssPMF SU Φ.inclProb hUp0 hUp1).map fun U => HG ∪ U) := by
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [hreassoc,
        ssPMF_union_disjoint hdHG
          (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems
            (hunion_all ▸ Finset.mem_union_left SU hv)))
          (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems
            (hunion_all ▸ Finset.mem_union_left SU hv))),
        ssPMF_union_disjoint hdHGU
          (fun _ hv => Φ.inclProb_nonneg (st.allPos_subset_elems (hunion_all ▸ hv)))
          (fun _ hv => Φ.inclProb_le_one (st.allPos_subset_elems (hunion_all ▸ hv))),
        ppsPMF_filter_pos_weight Φ]
      have hall_eq : SH ∪ SG ∪ SU = Φ.elems.filter (fun v => 0 < Φ.weight v) :=
        hunion_all.trans hfiltPos.symm
      ext X
      by_cases hX : X ⊆ Φ.elems.filter (fun v => 0 < Φ.weight v)
      · have hX' : X ⊆ SH ∪ SG ∪ SU := hall_eq.symm ▸ hX
        rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hall_eq]
      · have hX' : ¬ X ⊆ SH ∪ SG ∪ SU := hall_eq.symm ▸ hX
        rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_seq]
      simp_rw [expectedTime_seq, expectedTime_mapOut, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hU49 :
          (subcriticalFilteredQuery st.allPos 16 (4 * b ^ L) W st.paramC keepSub).expectedTime ≤
            49 := by
        have hsqrt : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hmax16 : max (16 : ℝ) (Real.sqrt 16) = 16 := by rw [hsqrt]; norm_num
        calc (subcriticalFilteredQuery st.allPos 16 (4 * b ^ L) W st.paramC keepSub).expectedTime
            ≤ 1 + 3 * ENNReal.ofReal (max 16 (Real.sqrt 16)) := hU.2
          _ = 1 + 3 * ENNReal.ofReal 16 := by rw [hmax16]
          _ = 49 := by norm_num
      have hcast_bd : (queryTimeBound b M.queryConst : ℝ≥0∞) =
          (2 + 4 * (b ^ 2 : ℝ≥0∞)) +
            ((6 * (b : ℝ≥0∞) * (M.queryConst : ℝ≥0∞) + 27 * (b : ℝ≥0∞) + 6) + 49) := by
        unfold queryTimeBound; push_cast; ring
      rw [hcast_bd]
      exact add_le_add hH.2 (add_le_add hG.2 hU49)

end

/-! ### Section 3: Recursive ChunkMethod Adapter and WindowedPPSCore Adapter -/

/-- Wrapper state for lifting `SizeReductionState (Fin L_outer) M_inner` into a
`ChunkMethod b L_outer maxW_outer` (used for Level 1 of DIPS in Theorem 1). -/
structure ChunkSRState {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ)
    (M_in : ChunkMethod b L_in maxW_in) where
  /-- Underlying size-reduction state over `Fin L_out`. -/
  inner : SizeReductionState (Fin L_out) M_in
  /-- Abstract weight cache preserving exact equality on `delete` (`ChunkMethod.valid_delete`). -/
  weights : Fin L_out → ℝ

/-- Lift a lower-level `ChunkMethod b L_in maxW_in` into an upper-level
`ChunkMethod b L_out maxW_out` via one level of size reduction (`main.tex:558-562`), sharing the
single global table `M_in.sharedSpace` across all chunks. -/
noncomputable def toChunkMethod {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    ChunkMethod b L_out maxW_out where
  State := ChunkSRState L_out M_in
  Valid := fun s =>
    s.inner.Valid L_out ∧ s.inner.paramC = 1 ∧
      ∀ k ∈ s.inner.elems,
        1 < s.weights k ∧ s.weights k ≤ maxW_out ∧ s.weights k = s.inner.weight k
  elems := fun s => s.inner.elems
  weight := fun s => s.weights
  localSpace := fun s => s.inner.localSpace
  sharedSpace := M_in.sharedSpace
  spaceConst := M_in.spaceConst + M_in.spaceConst0 + 8
  spaceConst0 := 12
  queryConst := queryTimeBound b M_in.queryConst
  updConst := 2 * M_in.updConst + 40
  empty := ⟨SizeReductionState.empty 1, fun _ => 0⟩
  query := fun s => s.inner.query
  changeWeight := fun s k wNew =>
    let r := s.inner.changeWeight hL_in k wNew
    (⟨r.1, Function.update s.weights k wNew⟩, r.2)
  insert := fun s k wNew =>
    let r := s.inner.insert hL_in k wNew
    (⟨r.1, Function.update s.weights k wNew⟩, r.2)
  delete := fun s k =>
    let r := s.inner.delete hL_in k
    (⟨r.1, s.weights⟩, r.2)
  valid_base := fun hs k hk => ⟨(hs.2.2 k hk).1, (hs.2.2 k hk).2.1⟩
  localSpace_le := fun hs => hs.1.localSpace_le
  valid_empty := by
    have he := SizeReductionState.valid_empty (α := Fin L_out) (M := M_in) (maxCard := L_out)
      hb hL_in hL_le hmaxW_in zero_lt_one le_rfl
    exact ⟨⟨he.1, he.2.2,
      fun k hk => by rw [he.2.1] at hk; exact absurd hk (Finset.notMem_empty k)⟩, he.2.1⟩
  query_spec := fun {s} hs => by
    have hq := SizeReductionState.query_spec hs.1
    refine ⟨?_, hq.2⟩
    rw [hq.1, ppsPMF_eq_ssPMF, ppsPMF_eq_ssPMF]
    refine ssPMF_congr fun k hk => ?_
    rw [PPSInstance.inclProb_eq, PPSInstance.inclProb_eq,
      PPSInstance.totalWeight_eq, PPSInstance.totalWeight_eq]
    dsimp only
    rw [hs.2.1, (hs.2.2 k hk).2.2]
    have hsum : ∑ u ∈ s.inner.elems, s.inner.weight u = ∑ u ∈ s.inner.elems, s.weights u :=
      Finset.sum_congr rfl fun u hu => (hs.2.2 u hu).2.2.symm
    rw [hsum]
  valid_changeWeight := fun {s k wNew} hs hk hw1 hw2 => by
    dsimp only
    have hc := SizeReductionState.valid_changeWeight (wNew := wNew) hs.1 hk (by linarith)
    refine ⟨⟨hc.1, hc.2.2.2.1.trans hs.2.1, fun u hu => ?_⟩, hc.2.1, rfl, hc.2.2.2.2⟩
    rw [hc.2.1] at hu
    by_cases huk : u = k
    · subst huk
      rw [Function.update_self, hc.2.2.1 u hu, Function.update_self]
      exact ⟨hw1, hw2, rfl⟩
    · rw [Function.update_of_ne huk, hc.2.2.1 u hu, Function.update_of_ne huk]
      exact hs.2.2 u hu
  valid_insert := fun {s k wNew} hs hk hw1 hw2 => by
    dsimp only
    have hcap : s.inner.elems.card + 1 ≤ L_out := by
      have hcard : (Insert.insert k s.inner.elems).card ≤ L_out :=
        (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      rwa [Finset.card_insert_of_notMem hk] at hcard
    have hi := SizeReductionState.valid_insert (wNew := wNew) hs.1 hk (by linarith) hcap
    refine ⟨⟨hi.1, hi.2.2.2.1.trans hs.2.1, fun u hu => ?_⟩, hi.2.1, rfl, by
      have := hi.2.2.2.2; omega⟩
    rw [hi.2.1, Finset.mem_insert] at hu
    by_cases huk : u = k
    · subst huk
      rw [Function.update_self, hi.2.2.1, Function.update_self]
      exact ⟨hw1, hw2, rfl⟩
    · rw [Function.update_of_ne huk, hi.2.2.1, Function.update_of_ne huk]
      exact hs.2.2 u (hu.resolve_left huk)
  valid_delete := fun {s k} hs hk => by
    dsimp only
    have hd := SizeReductionState.valid_delete hs.1 hk
    refine ⟨⟨hd.1, hd.2.2.2.1.trans hs.2.1, fun u hu => ?_⟩, hd.2.1, rfl, by
      have := hd.2.2.2.2; omega⟩
    rw [hd.2.1] at hu
    have hbase := hs.2.2 u (Finset.mem_of_mem_erase hu)
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.trans (hd.2.2.1 u hu).symm⟩

theorem toChunkMethod_sharedSpace {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    (toChunkMethod L_out maxW_out M_in hb hL_in hL_le hmaxW_in).sharedSpace =
      M_in.sharedSpace := by
  rfl

theorem toChunkMethod_spaceConst {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    (toChunkMethod L_out maxW_out M_in hb hL_in hL_le hmaxW_in).spaceConst =
      M_in.spaceConst + M_in.spaceConst0 + 8 := by
  rfl

theorem toChunkMethod_spaceConst0 {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    (toChunkMethod L_out maxW_out M_in hb hL_in hL_le hmaxW_in).spaceConst0 = 12 := by
  rfl

theorem toChunkMethod_queryConst {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    (toChunkMethod L_out maxW_out M_in hb hL_in hL_le hmaxW_in).queryConst =
      queryTimeBound b M_in.queryConst := by
  rfl

theorem toChunkMethod_updConst {b L_in : ℕ} {maxW_in : ℝ} (L_out : ℕ) (maxW_out : ℝ)
    (M_in : ChunkMethod b L_in maxW_in) (hb : 2 ≤ b) (hL_in : 0 < L_in)
    (hL_le : L_out ≤ 4 * b ^ L_in) (hmaxW_in : (L_out : ℝ) * (b : ℝ) ^ L_in ≤ maxW_in) :
    (toChunkMethod L_out maxW_out M_in hb hL_in hL_le hmaxW_in).updConst =
      2 * M_in.updConst + 40 := by
  rfl

/-- A uniform family of chunk-level PPS methods parameterized by base size `N0 ≥ 64` (with chunk
width `L(N0) = max 2 (Nat.clog b N0)` and normalized weight ceiling `4 * N0 * b ^ L(N0)`), having
uniform complexity constants independent of `N0` and shared table space `≤ preConst * N0`
(`main.tex:363-366`). -/
structure ChunkMethodFamily (b : ℕ) where
  /-- Constant bound on shared table space per unit of `N0`. -/
  preConst : ℕ
  /-- Uniform per-element space coefficient. -/
  spaceConst : ℕ
  /-- Uniform per-chunk space overhead. -/
  spaceConst0 : ℕ
  /-- Uniform expected query time bound. -/
  queryConst : ℕ
  /-- Uniform single-operation update step bound. -/
  updConst : ℕ
  /-- Concrete chunk method for base size `N0 ≥ 64`. -/
  method : ∀ (N0 : ℕ), 64 ≤ N0 →
    ChunkMethod b (max 2 (Nat.clog b N0)) ((4 * N0 : ℝ) * (b : ℝ) ^ (max 2 (Nat.clog b N0)))
  /-- Uniform bounds on the method's constants and shared table size. -/
  sharedSpace_le : ∀ N0 hN0, (method N0 hN0).sharedSpace ≤ preConst * N0
  spaceConst_le : ∀ N0 hN0, (method N0 hN0).spaceConst ≤ spaceConst
  spaceConst0_le : ∀ N0 hN0, (method N0 hN0).spaceConst0 ≤ spaceConst0
  queryConst_le : ∀ N0 hN0, (method N0 hN0).queryConst ≤ queryConst
  updConst_le : ∀ N0 hN0, (method N0 hN0).updConst ≤ updConst

/-- State of a `WindowedPPSCore` built from a `ChunkMethodFamily b`. -/
structure WindowedSRState (α : Type*) [DecidableEq α] {b : ℕ} (F : ChunkMethodFamily b) where
  /-- Base size parameter $N_0 \ge 64$. -/
  baseN : ℕ
  /-- Proof that $64 \le N_0$. -/
  hbase : 64 ≤ baseN
  /-- Underlying size-reduction state for `N0`. -/
  inner : SizeReductionState α (F.method baseN hbase)
  /-- Abstract weight map agreeing with `inner.weight` on `inner.elems`. -/
  weights : α → ℝ

/-- Lift any `ChunkMethodFamily b` ($b \ge 2$) into a `WindowedPPSCore α`. -/
noncomputable def toWindowedCore (α : Type*) [DecidableEq α] {b : ℕ} (hb : 2 ≤ b)
    (F : ChunkMethodFamily b) : WindowedPPSCore α where
  State := WindowedSRState α F
  CoreValid := fun s =>
    s.inner.Valid (4 * s.baseN) ∧ ∀ v ∈ s.inner.elems, s.weights v = s.inner.weight v
  baseN := fun s => s.baseN
  elems := fun s => s.inner.elems
  weight := fun s => s.weights
  paramC := fun s => s.inner.paramC
  space := fun s => s.inner.space
  preConst := F.preConst
  spaceConst := F.preConst + F.spaceConst + F.spaceConst0 + 20
  queryConst := queryTimeBound b F.queryConst
  updConst := 2 * F.updConst + 40
  emptyFor := fun N0 c =>
    let N0' := max 64 N0
    ⟨N0', le_max_left 64 N0, SizeReductionState.empty c, fun _ => 0⟩
  query := fun s => s.inner.query
  changeWeight := fun s v wNew =>
    let r := s.inner.changeWeight (by omega) v wNew
    (⟨s.baseN, s.hbase, r.1, Function.update s.weights v wNew⟩, r.2)
  insert := fun s v wNew =>
    let r := s.inner.insert (by omega) v wNew
    (⟨s.baseN, s.hbase, r.1, Function.update s.weights v wNew⟩, r.2)
  delete := fun s v =>
    let r := s.inner.delete (by omega) v
    (⟨s.baseN, s.hbase, r.1, s.weights⟩, r.2)
  valid_base := fun {s} hs =>
    ⟨s.hbase, hs.1.hc0, hs.1.hc1, fun v hv => hs.2 v hv ▸ hs.1.weight_nonneg, hs.1.card_le⟩
  space_le := fun {s} hs => by
    have hloc := hs.1.localSpace_le
    have hsh := F.sharedSpace_le s.baseN s.hbase
    have hsc := F.spaceConst_le s.baseN s.hbase
    have hsc0 := F.spaceConst0_le s.baseN s.hbase
    rw [SizeReductionState.space_eq_add]
    have h1 :
        ((F.method s.baseN s.hbase).spaceConst + (F.method s.baseN s.hbase).spaceConst0 + 8) *
          s.inner.elems.card ≤ (F.spaceConst + F.spaceConst0 + 8) * s.inner.elems.card :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  valid_emptyFor := fun {N0 c} hN0 hc0 hc1 => by
    have hmax_eq : max 64 N0 = N0 := max_eq_right hN0
    have hL_pos : 0 < max 2 (Nat.clog b (max 64 N0)) := by omega
    have hcap_le : 4 * max 64 N0 ≤ 4 * b ^ max 2 (Nat.clog b (max 64 N0)) := by
      refine Nat.mul_le_mul_left 4 ?_
      exact (Nat.le_pow_clog (by omega : 1 < b) (max 64 N0)).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right 2 _))
    have hmaxW : ((4 * max 64 N0 : ℕ) : ℝ) * (b : ℝ) ^ max 2 (Nat.clog b (max 64 N0)) ≤
        (4 * (max 64 N0 : ℕ) : ℝ) * (b : ℝ) ^ max 2 (Nat.clog b (max 64 N0)) := by
      push_cast; exact le_rfl
    have he := SizeReductionState.valid_empty (α := α)
      (M := F.method (max 64 N0) (le_max_left 64 N0)) (maxCard := 4 * max 64 N0)
      hb hL_pos hcap_le hmaxW hc0 hc1
    exact ⟨⟨he.1, fun v hv => by rw [he.2.1] at hv; exact absurd hv (Finset.notMem_empty v)⟩,
      hmax_eq, he.2.1, he.2.2⟩
  query_spec := fun {s} hs _ => by
    have hq := SizeReductionState.query_spec hs.1
    refine ⟨?_, ?_⟩
    · rw [hq.1, ppsPMF_eq_ssPMF, ppsPMF_eq_ssPMF]
      refine ssPMF_congr fun v hv => ?_
      rw [PPSInstance.inclProb_eq, PPSInstance.inclProb_eq,
        PPSInstance.totalWeight_eq, PPSInstance.totalWeight_eq]
      dsimp only
      rw [hs.2 v hv]
      have hsum : ∑ u ∈ s.inner.elems, s.inner.weight u = ∑ u ∈ s.inner.elems, s.weights u :=
        Finset.sum_congr rfl fun u hu => (hs.2 u hu).symm
      rw [hsum]
    · have hqle : queryTimeBound b (F.method s.baseN s.hbase).queryConst ≤
          queryTimeBound b F.queryConst := by
        unfold queryTimeBound
        have := F.queryConst_le s.baseN s.hbase
        nlinarith
      exact hq.2.trans (by exact_mod_cast hqle)
  valid_changeWeight := fun {s v wNew} hs hv hwNew => by
    dsimp only
    have hc := SizeReductionState.valid_changeWeight (wNew := wNew) hs.1 hv hwNew
    have hule := F.updConst_le s.baseN s.hbase
    refine ⟨⟨hc.1, fun u hu => ?_⟩, rfl, hc.2.1, rfl, hc.2.2.2.1, by
      have := hc.2.2.2.2; omega⟩
    rw [hc.2.1] at hu
    by_cases huv : u = v
    · subst huv; rw [Function.update_self, hc.2.2.1 u hu, Function.update_self]
    · rw [Function.update_of_ne huv, hc.2.2.1 u hu, Function.update_of_ne huv]; exact hs.2 u hu
  valid_insert := fun {s v wNew} hs hv hwNew hcap => by
    dsimp only
    have hi := SizeReductionState.valid_insert (wNew := wNew) hs.1 hv hwNew hcap
    have hule := F.updConst_le s.baseN s.hbase
    refine ⟨⟨hi.1, fun u hu => ?_⟩, rfl, hi.2.1, rfl, hi.2.2.2.1, by
      have := hi.2.2.2.2; omega⟩
    rw [hi.2.1, Finset.mem_insert] at hu
    by_cases huv : u = v
    · subst huv; rw [Function.update_self, hi.2.2.1, Function.update_self]
    · rw [Function.update_of_ne huv, hi.2.2.1, Function.update_of_ne huv]
      exact hs.2 u (hu.resolve_left huv)
  valid_delete := fun {s v} hs hv => by
    dsimp only
    have hd := SizeReductionState.valid_delete hs.1 hv
    have hule := F.updConst_le s.baseN s.hbase
    refine ⟨⟨hd.1, fun u hu => ?_⟩, rfl, hd.2.1, rfl, hd.2.2.2.1, by
      have := hd.2.2.2.2; omega⟩
    rw [hd.2.1] at hu
    exact (hs.2 u (Finset.mem_of_mem_erase hu)).trans (hd.2.2.1 u hu).symm

end SizeReductionState

/-! ### Section 4: Lemma 3 (`wss_sr`, `main.tex:363-366`) -/

/-- **Lemma 3 (size reduction, `wss_sr`, `main.tex:363-366`)**:
Given any base $b \ge 2$ and any uniform chunk-level dynamic PPS method family `F` achieving linear
per-chunk space, $O(N_0)$ shared-table space, $O(1)$ expected query time, and $O(1)$ update time on
every chunk problem $\Phi_C = \langle \mathcal{S}_C, w_C, 1 \rangle$, composing `SizeReductionState`
with global background rebuilding (`deamortize`) produces a full `DynamicPPSIndex α` (with
universal constants independent of the element type `α`, set size, weights, and scaling constant)
achieving:
1. Linear space $O(|\mathcal{S}|)$ at every state;
2. Linear initialization time $O(|\mathcal{S}|)$;
3. Exact `ppsPMF` sampling in $O(1)$ expected query time;
4. Strict $O(1)$ worst-case `changeWeight`, `insert`, and `delete` step count. -/
theorem lemma_size_reduction.{u} {b : ℕ} (hb : 2 ≤ b)
    (F : SizeReductionState.ChunkMethodFamily b) :
    ∃ (C_sp C_sp0 C_init C_init0 C_q C_upd : ℕ),
      ∀ (α : Type u) [DecidableEq α],
        let idx := deamortize (SizeReductionState.toWindowedCore α hb F)
        (∀ (S : Finset α) (w : α → ℝ) (c : ℝ), 0 < c → c ≤ 1 → (∀ v ∈ S, 0 ≤ w v) →
          let r := idx.init S w c
          idx.Valid r.1 ∧ idx.elems r.1 = S ∧ (∀ v ∈ S, idx.weight r.1 v = w v) ∧
            idx.paramC r.1 = c ∧ r.2 ≤ C_init * S.card + C_init0) ∧
        (∀ s, idx.Valid s → idx.space s ≤ C_sp * (idx.elems s).card + C_sp0) ∧
        (∀ s, idx.Valid s →
          ∃ (hc0 : 0 < idx.paramC s) (hc1 : idx.paramC s ≤ 1)
            (hw : ∀ v ∈ idx.elems s, 0 ≤ idx.weight s v),
            let Φ : PPSInstance α := ⟨idx.elems s, idx.weight s, idx.paramC s, hc0, hc1, hw⟩
            (idx.query s).output = ppsPMF Φ ∧ (idx.query s).expectedTime ≤ C_q) ∧
        (∀ s v wNew, idx.Valid s → v ∈ idx.elems s → 0 ≤ wNew →
          let r := idx.changeWeight s v wNew
          idx.Valid r.1 ∧ idx.elems r.1 = idx.elems s ∧
            (∀ u ∈ idx.elems s, idx.weight r.1 u = Function.update (idx.weight s) v wNew u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) ∧
        (∀ s v wNew, idx.Valid s → v ∉ idx.elems s → 0 ≤ wNew →
          let r := idx.insert s v wNew
          idx.Valid r.1 ∧ idx.elems r.1 = Insert.insert v (idx.elems s) ∧
            (∀ u ∈ Insert.insert v (idx.elems s),
              idx.weight r.1 u = Function.update (idx.weight s) v wNew u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) ∧
        (∀ s v, idx.Valid s → v ∈ idx.elems s →
          let r := idx.delete s v
          idx.Valid r.1 ∧ idx.elems r.1 = (idx.elems s).erase v ∧
            (∀ u ∈ (idx.elems s).erase v, idx.weight r.1 u = idx.weight s u) ∧
            idx.paramC r.1 = idx.paramC s ∧ r.2 ≤ C_upd) := by
  let spC := F.preConst + F.spaceConst + F.spaceConst0 + 20
  let qC := SizeReductionState.queryTimeBound b F.queryConst
  let uC := 2 * F.updConst + 40
  refine ⟨45 * spC + 107, 2818 * spC + 6668, F.preConst + uC + 6, 64 * F.preConst + 2,
    max qC 129, uC + 8 + (64 * (uC + F.preConst + 10) + 10), fun α _ => ?_⟩
  let C := SizeReductionState.toWindowedCore α hb F
  have hpre : C.preConst = F.preConst := rfl
  have hsp : C.spaceConst = spC := rfl
  have hq : C.queryConst = qC := rfl
  have hu : C.updConst = uC := rfl
  have hupd_eq : DeamortizedState.updateStepBound C =
      uC + 8 + (64 * (uC + F.preConst + 10) + 10) := by
    rw [DeamortizedState.updateStepBound_eq, hpre, hu]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S w c hc0 hc1 hw
    have h := DeamortizedState.valid_init (C := C) S w c hc0 hc1 hw
    rwa [hpre, hu] at h
  · intro s hs
    have h := DeamortizedState.space_le_linear (C := C) hs
    rwa [hsp] at h
  · intro s hs
    have hbase := C.valid_base hs.active_valid
    have h := DeamortizedState.query_spec (C := C) hs
    rw [hq] at h
    exact ⟨hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, h⟩
  · intro s v wNew hs hv hwNew
    have h := DeamortizedState.valid_changeWeight (C := C) hs hv hwNew
    rwa [hupd_eq] at h
  · intro s v wNew hs hv hwNew
    have h := DeamortizedState.valid_insert (C := C) hs hv hwNew
    rwa [hupd_eq] at h
  · intro s v hs hv
    have h := DeamortizedState.valid_delete (C := C) hs hv
    rwa [hupd_eq] at h

end Papers.arxiv_2412_19415
