module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17483.ExactSearch

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SOFA Index Instantiation and End-to-End Exactness (`arXiv:2411.17483`)

Formalizes Section 3.5 (`sec:messi_sfa`, `main.tex:390-419`) of Schäfer, Brand, Leser, Peng, and
Palpanas (`arXiv:2411.17483`), connecting the learned SFA model (Algorithm 1, `mcbQuantization`),
the SFA transform (Algorithm 2, `sfaTransform`), SIMD early abandoning (Algorithm 3,
`simdSfaLbdSq`), and the hierarchical MESSI/SOFA index tree (`ExactSearch`) into end-to-end exact
1-NN and `k`-NN search theorems under Euclidean and z-normalized Euclidean distance.

## Main definitions

- `SOFANodeSummary`, `sofaNodeLbdSq`, `sofaNodeLbd`: per-node SFA interval summaries and their
  Euclidean lower-bounding distance (`main.tex:201-204, 390-395`).
- `SOFATree.IsWellFormed`: structural tree invariant requiring child summary refinement and leaf
  interval enclosure.
- `sofaSplitLeaf`: binary leaf-splitting operation (`main.tex:204`).
- `sofaCanPrune`: SIMD early-abandoning candidate pruning rule (`alg:min_dist_fft_sfa`).

## Main results

- `sofaTree_isValidLBD`: every well-formed SOFA tree satisfies the hierarchical Euclidean LBD
  invariant `IndexTree.IsValidLBD`.
- `sofaSplitLeaf_wellFormed`, `sofaSplitLeaf_mem_allSeries_iff`: leaf splitting preserves tree
  well-formedness and stored series membership.
- `sofa_pipeline_exact_1nn`, `sofa_pipeline_exact_knn`, `sofa_pipeline_zEd_exact_1nn`: end-to-end
  exact 1-NN and `k`-NN theorems for the complete SOFA framework.
- `sofa_end_to_end_nonvacuity_witness`: unconditional concrete non-degenerate joint-hypothesis
  witness on three distinct non-constant z-normalized `DataSeries 4` series in a split 2-leaf
  SOFA tree.
-/

public section

namespace Papers.arxiv_2411_17483

/-! ### SOFA Node Summaries & Well-Formed Trees (`main.tex:201-204, 390-419`) -/

/-- A SOFA tree node summary (`main.tex:201-204, 390-395`): one `QuantBin` interval per selected
Fourier feature (coarser at inner nodes, refined at child/leaf nodes). -/
abbrev SOFANodeSummary (l : ℕ) := Fin l → QuantBin

/-- Squared SOFA node lower-bounding distance between a node's interval summary `sum` and query
series `B`. -/
noncomputable def sofaNodeLbdSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (B : DataSeries n) : ℝ :=
  ∑ j : Fin l,
    featureWeight n (model.features j) * mind (sum j) (featureVal B (model.features j)) ^ 2

/-- Unsquared SOFA node lower-bounding distance `√(sofaNodeLbdSq model sum B)`. -/
noncomputable def sofaNodeLbd {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (B : DataSeries n) : ℝ :=
  Real.sqrt (sofaNodeLbdSq model sum B)

/-- A SOFA node summary containing all Fourier feature values of `A` lower-bounds `edSq A B`. -/
theorem sofaNodeLbdSq_le_edSq {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    {sum : SOFANodeSummary l} {A : DataSeries n}
    (hcont : ∀ j : Fin l, (sum j).Contains (featureVal A (model.features j)))
    (B : DataSeries n) :
    sofaNodeLbdSq model sum B ≤ edSq A B := by
  have hle_dft : sofaNodeLbdSq model sum B ≤ selectedDftLbdSq model.featureFinset A B := by
    rw [sofaNodeLbdSq, selectedDftLbdSq_eq_sum, SFAModel.featureFinset_eq_image,
      Finset.sum_image (fun i _ j _ h ↦ model.features_injective h)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (featureWeight_nonneg n (model.features j))
    exact mind_sq_le_sq_sub (hcont j) _
  exact hle_dft.trans (selectedDftLbdSq_le_edSq _ A B)

/-- Coarsening monotonicity of `sofaNodeLbd`: if child summary `sum₁` refines parent summary
`sum₂` coordinatewise, then `sofaNodeLbd model sum₂ B ≤ sofaNodeLbd model sum₁ B`. -/
theorem sofaNodeLbd_anti_of_subBin {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    {sum₁ sum₂ : SOFANodeSummary l} (hsub : ∀ j : Fin l, (sum₁ j).SubBin (sum₂ j))
    (B : DataSeries n) :
    sofaNodeLbd model sum₂ B ≤ sofaNodeLbd model sum₁ B := by
  rw [sofaNodeLbd, sofaNodeLbd]
  refine Real.sqrt_le_sqrt ?_
  rw [sofaNodeLbdSq, sofaNodeLbdSq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (featureWeight_nonneg n (model.features j))
  have hle := mind_anti_of_subBin (hsub j) (featureVal B (model.features j))
  have h0 := mind_nonneg (sum₂ j) (featureVal B (model.features j))
  exact sq_le_sq' (by linarith) hle

/-- Structural well-formedness invariant of a SOFA index tree (`main.tex:201-204, 390-395`):
every leaf's interval summary encloses every stored series' Fourier features, and every child
node's summary refines its parent's summary. -/
def SOFATree.IsWellFormed {n l α : ℕ} [NeZero n] (model : SFAModel n l α) :
    IndexTree (DataSeries n) (SOFANodeSummary l) → Prop
  | .leaf sum entries =>
    ∀ A ∈ entries, ∀ j : Fin l, (sum j).Contains (featureVal A (model.features j))
  | .inner sum children => isWellFormedList sum children
where
  /-- Conjunction of well-formedness and summary refinement over child subtrees. -/
  isWellFormedList (parentSum : SOFANodeSummary l) :
      List (IndexTree (DataSeries n) (SOFANodeSummary l)) → Prop
    | [] => True
    | c :: cs =>
      ((∀ j : Fin l, (c.summary j).SubBin (parentSum j)) ∧
        SOFATree.IsWellFormed model c) ∧
        isWellFormedList parentSum cs

private theorem isWellFormedList_iff {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (parentSum : SOFANodeSummary l) (cs : List (IndexTree (DataSeries n) (SOFANodeSummary l))) :
    SOFATree.IsWellFormed.isWellFormedList model parentSum cs ↔
      ∀ c ∈ cs, (∀ j : Fin l, (c.summary j).SubBin (parentSum j)) ∧
        SOFATree.IsWellFormed model c := by
  induction cs with
  | nil => simp [SOFATree.IsWellFormed.isWellFormedList]
  | cons c cs ih =>
    simp only [SOFATree.IsWellFormed.isWellFormedList, List.mem_cons, forall_eq_or_imp, ih]

/-- Characterization of `SOFATree.IsWellFormed` on a leaf node. -/
theorem SOFATree.isWellFormed_leaf_iff {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (entries : List (DataSeries n)) :
    SOFATree.IsWellFormed model (.leaf sum entries) ↔
      ∀ A ∈ entries, ∀ j : Fin l, (sum j).Contains (featureVal A (model.features j)) := by
  simp [SOFATree.IsWellFormed]

/-- Characterization of `SOFATree.IsWellFormed` on an inner node. -/
theorem SOFATree.isWellFormed_inner_iff {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (children : List (IndexTree (DataSeries n) (SOFANodeSummary l))) :
    SOFATree.IsWellFormed model (.inner sum children) ↔
      ∀ c ∈ children, (∀ j : Fin l, (c.summary j).SubBin (sum j)) ∧
        SOFATree.IsWellFormed model c := by
  rw [SOFATree.IsWellFormed]
  exact isWellFormedList_iff model sum children

/-- Every well-formed SOFA tree satisfies the hierarchical Euclidean LBD invariant
`IndexTree.IsValidLBD ed (sofaNodeLbd model) id`. -/
theorem sofaTree_isValidLBD {n l α : ℕ} [NeZero n] (model : SFAModel n l α) :
    ∀ (t : IndexTree (DataSeries n) (SOFANodeSummary l)),
      SOFATree.IsWellFormed model t →
      t.IsValidLBD ed (sofaNodeLbd model) id
  | .leaf sum entries, hwf => by
    rw [IndexTree.isValidLBD_leaf_iff]
    have hwf' := (SOFATree.isWellFormed_leaf_iff model sum entries).mp hwf
    intro Q A hA
    rw [sofaNodeLbd, ed_eq_sqrt_edSq]
    exact Real.sqrt_le_sqrt (sofaNodeLbdSq_le_edSq model (hwf' A hA) Q)
  | .inner sum children, hwf => by
    rw [IndexTree.isValidLBD_inner_iff]
    intro c hc
    have ⟨hsub, hc_wf⟩ := (SOFATree.isWellFormed_inner_iff model sum children).mp hwf c hc
    exact ⟨fun Q ↦ sofaNodeLbd_anti_of_subBin model hsub Q, sofaTree_isValidLBD model c hc_wf⟩
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [IndexTree.inner.sizeOf_spec]
  omega

/-- Binary leaf-splitting operation (`main.tex:204`): splits a leaf along feature coordinate `j₀`
at split point `m` into an inner node with two child leaves (`bit = 0` for `≤ m` and `bit = 1`
for `> m`). -/
noncomputable def sofaSplitLeaf {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (entries : List (DataSeries n)) (j₀ : Fin l) (m : ℝ)
    (hlo : ∀ lo, (sum j₀).lower = some lo → lo ≤ m)
    (hhi : ∀ hi, (sum j₀).upper = some hi → m ≤ hi) :
    IndexTree (DataSeries n) (SOFANodeSummary l) := by
  classical
  let sp := (sum j₀).splitAt m hlo hhi
  let sumL : SOFANodeSummary l := Function.update sum j₀ sp.1
  let sumR : SOFANodeSummary l := Function.update sum j₀ sp.2
  let entriesL := entries.filter fun A ↦ decide (featureVal A (model.features j₀) ≤ m)
  let entriesR := entries.filter fun A ↦ decide (m < featureVal A (model.features j₀))
  exact .inner sum [.leaf sumL entriesL, .leaf sumR entriesR]

/-- Leaf splitting preserves `SOFATree.IsWellFormed` (`main.tex:204`). -/
theorem sofaSplitLeaf_wellFormed {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (entries : List (DataSeries n)) (j₀ : Fin l) (m : ℝ)
    (hlo : ∀ lo, (sum j₀).lower = some lo → lo ≤ m)
    (hhi : ∀ hi, (sum j₀).upper = some hi → m ≤ hi)
    (hwf : SOFATree.IsWellFormed model (.leaf sum entries)) :
    SOFATree.IsWellFormed model (sofaSplitLeaf model sum entries j₀ m hlo hhi) := by
  classical
  have hwf' := (SOFATree.isWellFormed_leaf_iff model sum entries).mp hwf
  unfold sofaSplitLeaf
  rw [SOFATree.isWellFormed_inner_iff]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [IndexTree.summary_leaf, Function.update_self]
        exact QuantBin.splitAt_fst_subBin (sum j) m hlo hhi
      · simp only [IndexTree.summary_leaf, Function.update_of_ne hj]
        exact QuantBin.SubBin.refl _
    · rw [SOFATree.isWellFormed_leaf_iff]
      intro A hA j
      have hmem := List.mem_filter.mp hA
      have hle : featureVal A (model.features j₀) ≤ m := of_decide_eq_true hmem.2
      by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self]
        exact (QuantBin.splitAt_contains (sum j) m hlo hhi (hwf' A hmem.1 j)).1 hle
      · simp only [Function.update_of_ne hj]
        exact hwf' A hmem.1 j
  · have hc_eq := List.mem_singleton.mp hc'
    subst hc_eq
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [IndexTree.summary_leaf, Function.update_self]
        exact QuantBin.splitAt_snd_subBin (sum j) m hlo hhi
      · simp only [IndexTree.summary_leaf, Function.update_of_ne hj]
        exact QuantBin.SubBin.refl _
    · rw [SOFATree.isWellFormed_leaf_iff]
      intro A hA j
      have hmem := List.mem_filter.mp hA
      have hlt : m < featureVal A (model.features j₀) := of_decide_eq_true hmem.2
      by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self]
        exact (QuantBin.splitAt_contains (sum j) m hlo hhi (hwf' A hmem.1 j)).2 hlt.le
      · simp only [Function.update_of_ne hj]
        exact hwf' A hmem.1 j

/-- Leaf splitting preserves the exact set of stored data series (`main.tex:204`). -/
theorem sofaSplitLeaf_mem_allSeries_iff {n l α : ℕ} [NeZero n] (model : SFAModel n l α)
    (sum : SOFANodeSummary l) (entries : List (DataSeries n)) (j₀ : Fin l) (m : ℝ)
    (hlo : ∀ lo, (sum j₀).lower = some lo → lo ≤ m)
    (hhi : ∀ hi, (sum j₀).upper = some hi → m ≤ hi) (A : DataSeries n) :
    A ∈ (sofaSplitLeaf model sum entries j₀ m hlo hhi).allSeries ↔ A ∈ entries := by
  classical
  unfold sofaSplitLeaf
  rw [IndexTree.mem_allSeries_inner]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    IndexTree.mem_allSeries_leaf, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hA
    by_cases hle : featureVal A (model.features j₀) ≤ m
    · exact Or.inl ⟨hA, hle⟩
    · exact Or.inr ⟨hA, not_le.mp hle⟩

/-! ### End-to-End SOFA Pipeline Theorems (`main.tex:176-489`) -/

/-- SIMD early-abandoning candidate pruning predicate (`alg:min_dist_fft_sfa`, `main.tex:450-481`):
prunes candidate `A` whenever `bsf ^ 2 < simdSfaLbdSq chunkWidth model (sfaTransform model A) Q
(bsf ^ 2)` (with `0 ≤ bsf`). -/
def sofaCanPrune {n l α : ℕ} [NeZero n] (chunkWidth : ℕ) (model : SFAModel n l α)
    (Q : DataSeries n) (A : DataSeries n) (bsf : ℝ) : Prop :=
  0 ≤ bsf ∧ bsf ^ 2 < simdSfaLbdSq chunkWidth model (sfaTransform model A) Q (bsf ^ 2)

/-- Soundness of `sofaCanPrune` via Algorithm 3 (`simdSfaLbdSq_pruning_sound`). -/
theorem sofaCanPrune_sound {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (Q A : DataSeries n) (bsf : ℝ)
    (hp : sofaCanPrune chunkWidth model Q A bsf) :
    bsf ≤ ed A Q := by
  have hsq : bsf ^ 2 < edSq A Q := simdSfaLbdSq_pruning_sound hw model A Q hp.2
  rw [← ed_sq_eq_edSq] at hsq
  nlinarith [hp.1, ed_nonneg A Q]

/-- End-to-end SOFA Exact 1-NN Search Theorem (`main.tex:176-489`):
for any learned `SFAModel` (e.g. from Algorithm 1 `mcbQuantization`), any well-formed SOFA index
tree `t`, any positive SIMD vector width `chunkWidth`, any query `Q`, any initial approximate
answer `init ∈ t.allSeries`, and any partition of unpruned leaves into sorted worker priority
queues, SOFA search using Algorithm 2 (`sfaTransform`) and Algorithm 3 (`simdSfaLbdSq`) returns
an exact 1-nearest neighbor of `Q` under Euclidean distance. -/
theorem sofa_pipeline_exact_1nn {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (t : IndexTree (DataSeries n) (SOFANodeSummary l))
    (hwf : SOFATree.IsWellFormed model t) (Q init : DataSeries n) (hinit : init ∈ t.allSeries)
    (queues : List (List (SOFANodeSummary l × List (DataSeries n))))
    (hsorted : ∀ pq ∈ queues,
      pq.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q))
    (hsub : ∀ pq ∈ queues, ∀ lf ∈ pq,
      lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q)))
    (hcov : ∀ lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q)),
      ∃ pq ∈ queues, lf ∈ pq) :
    IsNearestNeighbor ed t.allSeries.toFinset Q
      (processWorkerQueues ed (sofaNodeLbd model) (sofaCanPrune chunkWidth model Q) id Q
        queues init) :=
  exact_1nn_tree_search ed (sofaNodeLbd model) (sofaCanPrune chunkWidth model Q) id t
    (sofaTree_isValidLBD model t hwf) Q init hinit
    (fun A bsf hp ↦ sofaCanPrune_sound hw model Q A bsf hp) queues hsorted hsub hcov

/-- End-to-end SOFA Exact `k`-NN Search Theorem (`main.tex:215, 390-489`):
combining `SFAModel`, well-formed SOFA tree `t`, Algorithm 2 (`sfaTransform`), Algorithm 3
(`simdSfaLbdSq`), and multi-queue priority-queue processing returns an exact `k`-NN set of `Q`
under Euclidean distance. -/
theorem sofa_pipeline_exact_knn {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (t : IndexTree (DataSeries n) (SOFANodeSummary l))
    (hwf : SOFATree.IsWellFormed model t) (Q : DataSeries n) (k : ℕ)
    (queues : List (List (SOFANodeSummary l × List (DataSeries n))))
    (hsorted : ∀ pq ∈ queues,
      pq.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q))
    (hsub : ∀ pq ∈ queues, ∀ lf ∈ pq,
      lf ∈ t.pruneCollect (sofaNodeLbd model) id Q none)
    (hcov : ∀ lf ∈ t.pruneCollect (sofaNodeLbd model) id Q none,
      ∃ pq ∈ queues, lf ∈ pq) :
    IsKNearestNeighbors ed t.allSeries.toFinset Q k
      (processWorkerQueuesKnn ed (sofaNodeLbd model) (sofaCanPrune chunkWidth model Q) id Q k
        queues []).toFinset :=
  exact_knn_tree_search ed (sofaNodeLbd model) (sofaCanPrune chunkWidth model Q) id t
    (sofaTree_isValidLBD model t hwf) Q k
    (fun A bsf hp ↦ sofaCanPrune_sound hw model Q A bsf hp) queues hsorted hsub hcov

/-- Corollary for z-normalized Euclidean distance (`Definition 2`, `main.tex:116-122`):
when every series stored in `t` and the query `Q` are z-normalized, `sofa_pipeline_exact_1nn`
returns an exact 1-nearest neighbor under `zEd`. -/
theorem sofa_pipeline_zEd_exact_1nn {n l α : ℕ} [NeZero n] {chunkWidth : ℕ} (hw : 0 < chunkWidth)
    (model : SFAModel n l α) (t : IndexTree (DataSeries n) (SOFANodeSummary l))
    (hwf : SOFATree.IsWellFormed model t)
    (hzn_all : ∀ A ∈ t.allSeries, IsZNormalized A)
    (Q : DataSeries n) (hzn_Q : IsZNormalized Q)
    (init : DataSeries n) (hinit : init ∈ t.allSeries)
    (queues : List (List (SOFANodeSummary l × List (DataSeries n))))
    (hsorted : ∀ pq ∈ queues,
      pq.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q))
    (hsub : ∀ pq ∈ queues, ∀ lf ∈ pq,
      lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q)))
    (hcov : ∀ lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q)),
      ∃ pq ∈ queues, lf ∈ pq) :
    IsNearestNeighbor zEd t.allSeries.toFinset Q
      (processWorkerQueues ed (sofaNodeLbd model) (sofaCanPrune chunkWidth model Q) id Q
        queues init) := by
  have h1 := sofa_pipeline_exact_1nn hw model t hwf Q init hinit queues hsorted hsub hcov
  rw [isNearestNeighbor_iff] at h1 ⊢
  refine ⟨h1.1, fun o ho ↦ ?_⟩
  rw [zEd_eq_ed_of_isZNormalized (hzn_all _ (List.mem_toFinset.mp h1.1)) hzn_Q,
    zEd_eq_ed_of_isZNormalized (hzn_all o (List.mem_toFinset.mp ho)) hzn_Q]
  exact h1.2 o ho

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness for the entire SOFA pipeline:
constructs three distinct non-constant z-normalized series in `DataSeries 4`, learns an
`SFAModel 4 2 2` via Algorithm 1 (`mcbQuantization`), builds a 2-level split SOFA index tree via
`sofaSplitLeaf`, and verifies that all hypotheses of `sofa_pipeline_zEd_exact_1nn` hold
simultaneously on this concrete instance (returning the exact z-ED 1-nearest neighbor). -/
theorem sofa_end_to_end_nonvacuity_witness :
    ∃ (model : SFAModel 4 2 2)
      (t : IndexTree (DataSeries 4) (SOFANodeSummary 2))
      (Q init : DataSeries 4)
      (queues : List (List (SOFANodeSummary 2 × List (DataSeries 4)))),
      t.allSeries.toFinset.card = 3 ∧
      (∀ A ∈ t.allSeries, IsZNormalized A) ∧
      IsZNormalized Q ∧
      SOFATree.IsWellFormed model t ∧
      init ∈ t.allSeries ∧
      (∀ pq ∈ queues,
        pq.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q)) ∧
      (∀ pq ∈ queues, ∀ lf ∈ pq,
        lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q))) ∧
      (∀ lf ∈ t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q)),
        ∃ pq ∈ queues, lf ∈ pq) ∧
      IsNearestNeighbor zEd t.allSeries.toFinset Q
        (processWorkerQueues ed (sofaNodeLbd model) (sofaCanPrune 1 model Q) id Q queues init) := by
  classical
  let s₀ : DataSeries 4 := WithLp.toLp 2 ![1, -1, -1, 1]
  let s₁ : DataSeries 4 := WithLp.toLp 2 ![-1, 1, 1, -1]
  let s₂ : DataSeries 4 := WithLp.toLp 2 ![1, 1, -1, -1]
  have hmean₀ : seriesMean s₀ = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [s₀]
  have hmean₁ : seriesMean s₁ = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [s₁]
  have hmean₂ : seriesMean s₂ = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [s₂]
  have hz₀ : IsZNormalized s₀ := (isZNormalized_iff s₀).mpr ⟨hmean₀, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean₀, Fin.sum_univ_four]
    norm_num [s₀]⟩
  have hz₁ : IsZNormalized s₁ := (isZNormalized_iff s₁).mpr ⟨hmean₁, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean₁, Fin.sum_univ_four]
    norm_num [s₁]⟩
  have hz₂ : IsZNormalized s₂ := (isZNormalized_iff s₂).mpr ⟨hmean₂, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean₂, Fin.sum_univ_four]
    norm_num [s₂]⟩
  have h01 : s₀ ≠ s₁ := fun h ↦ by
    have h0 := congrArg (fun x : DataSeries 4 ↦ x 0) h; norm_num [s₀, s₁] at h0
  have h02 : s₀ ≠ s₂ := fun h ↦ by
    have h1 := congrArg (fun x : DataSeries 4 ↦ x 1) h; norm_num [s₀, s₂] at h1
  have h12 : s₁ ≠ s₂ := fun h ↦ by
    have h0 := congrArg (fun x : DataSeries 4 ↦ x 0) h; norm_num [s₁, s₂] at h0
  let f₀ : FourierFeature 4 := ⟨⟨1, by omega⟩, by decide, .re⟩
  let f₁ : FourierFeature 4 := ⟨⟨1, by omega⟩, by decide, .im⟩
  have hf_ne : f₀ ≠ f₁ := fun h ↦ by
    have hp := congrArg FourierFeature.part h; simp [f₀, f₁] at hp
  let cand : List (FourierFeature 4) := [f₀, f₁]
  have hnd_cand : cand.Nodup := by simp [cand, hf_ne]
  let sub : Fin 3 → DataSeries 4 := ![s₀, s₁, s₂]
  let model : SFAModel 4 2 2 :=
    mcbQuantization (by omega) sub cand hnd_cand (by simp [cand]) (by omega)
  let rootSum : SOFANodeSummary 2 := fun _ ↦ ⟨none, none, fun _ _ h _ ↦ by cases h⟩
  have hroot_wf : SOFATree.IsWellFormed model (.leaf rootSum [s₀, s₁, s₂]) := by
    rw [SOFATree.isWellFormed_leaf_iff]
    intro _ _ _
    exact (QuantBin.contains_iff _ _).mpr
      ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  let t : IndexTree (DataSeries 4) (SOFANodeSummary 2) :=
    sofaSplitLeaf model rootSum [s₀, s₁, s₂] (0 : Fin 2) 0
      (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  have hwf : SOFATree.IsWellFormed model t :=
    sofaSplitLeaf_wellFormed model rootSum [s₀, s₁, s₂] (0 : Fin 2) 0 _ _ hroot_wf
  have hall_iff :
      ∀ A : DataSeries 4, A ∈ t.allSeries ↔ A ∈ ([s₀, s₁, s₂] : List (DataSeries 4)) :=
    sofaSplitLeaf_mem_allSeries_iff model rootSum [s₀, s₁, s₂] (0 : Fin 2) 0 _ _
  have hcard : t.allSeries.toFinset.card = 3 := by
    have hset : t.allSeries.toFinset = {s₀, s₁, s₂} := by
      ext A
      simp only [List.mem_toFinset, hall_iff, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hzn_all : ∀ A ∈ t.allSeries, IsZNormalized A := by
    intro A hA
    rw [hall_iff] at hA
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact hz₀
    · rcases List.mem_cons.mp hA' with rfl | hA''
      · exact hz₁
      · rw [List.mem_singleton.mp hA'']; exact hz₂
  let Q : DataSeries 4 := s₀
  let init : DataSeries 4 := s₂
  have hinit : init ∈ t.allSeries := (hall_iff init).mpr (by simp [init])
  let unpruned := t.pruneCollect (sofaNodeLbd model) id Q (some (ed init Q))
  let pq := unpruned.mergeSort
    (fun l₁ l₂ ↦ decide (sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q))
  have hperm : pq.Perm unpruned := List.mergeSort_perm unpruned _
  have hsorted : pq.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q) := by
    have hp := List.pairwise_mergeSort
      (le := fun l₁ l₂ : SOFANodeSummary 2 × List (DataSeries 4) ↦
        decide (sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (sofaNodeLbd model a.1 Q) (sofaNodeLbd model b.1 Q))
      unpruned
    exact hp.imp (fun {a b} h ↦ by simpa only [decide_eq_true_eq] using h)
  let queues : List (List (SOFANodeSummary 2 × List (DataSeries 4))) := [pq]
  have hq_sorted : ∀ q ∈ queues,
      q.Pairwise (fun l₁ l₂ ↦ sofaNodeLbd model l₁.1 Q ≤ sofaNodeLbd model l₂.1 Q) := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hsorted
  have hq_sub : ∀ q ∈ queues, ∀ lf ∈ q, lf ∈ unpruned := by
    intro q hq lf hlf
    rw [List.mem_singleton.mp hq] at hlf
    exact hperm.mem_iff.mp hlf
  have hq_cov : ∀ lf ∈ unpruned, ∃ q ∈ queues, lf ∈ q := by
    intro lf hlf
    exact ⟨pq, List.mem_singleton_self pq, hperm.mem_iff.mpr hlf⟩
  refine ⟨model, t, Q, init, queues, hcard, hzn_all, hz₀, hwf, hinit, hq_sorted, hq_sub, hq_cov, ?_⟩
  exact sofa_pipeline_zEd_exact_1nn (by omega) model t hwf hzn_all Q hz₀ init hinit queues
    hq_sorted hq_sub hq_cov

end Papers.arxiv_2411_17483
