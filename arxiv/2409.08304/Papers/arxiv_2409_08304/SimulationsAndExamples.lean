module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, "Resilient
   Infrastructure Network: Sparse Edge Change Identification via L1-Regularized Least Squares",
   arXiv:2409.08304 (v1), https://arxiv.org/abs/2409.08304. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08304.SolutionStrategies

/-!
# Simulation Metrics, Synthetic 8-Node 12-Edge Network, and Sparsity Analysis (Section V)

This module formalizes Section V (`Simulations`, lines 753–820, including Subsection V-A
`\label{sec: synthetic network}`, Figure 3(a)–(b), Table II `\label{table-sparse}`, and
Subsection V-B) of Rajasekhar Anguluri, *Resilient Infrastructure Network: Sparse Edge Change
Identification via $\ell_1$-Regularized Least Squares* (`arXiv:2409.08304v1`) on canonical
`SimpleGraph`, `SimpleGraph.deleteEdges`, `SimpleGraph.weightedLapMatrix`, and `Matrix.HalfVecIdx`
carriers:

1. **Support-recovery confusion matrix and accuracy index (Section V, lines 757–766)**:
   support-recovery counts (`truePositiveCount`, `trueNegativeCount`, `falseNegativeCount`,
   `falsePositiveCount`) and summary accuracy measure
   $\mathrm{acc} = (\mathrm{TP} + \mathrm{TN}) /
   (\mathrm{TP} + \mathrm{TN} + \mathrm{FP} + \mathrm{FN}) \in [0, 1]$, with
   $\mathrm{acc} = 1$ iff the supports of $\hat{\beta}$ and $\beta$ match.
2. **Exact sparsity count formulas under edge removals (Section V-A, V-B, Table II)**:
   for any `SimpleGraph V` with positive weights $w > 0$ and removed edge set $R \subseteq E(G)$,
   let `incidentRemovedNodes R` be the set of vertices incident to at least one edge in $R$. Then
   $\Delta L = L_1 - L_0$ satisfies:
   - $\|\beta\|_0 = \|\mathrm{Vech}(\Delta L)\|_0 = \|\beta_s\|_0 =
     |R| + |\mathrm{incidentRemovedNodes}(R)|$, and
   - $\|\mathrm{Vec}(\Delta L)\|_0 = \|\Delta L\|_0 =
     2 |R| + |\mathrm{incidentRemovedNodes}(R)|$.
   In Subsection V-B (line 806), removing $10$ edges gives $\|\beta\|_0 \le 30$ (with a concrete
   20-node connected network counterexample achieving $\|\beta\|_0 = 30 > 20$).
3. **Exact Figure 3(a)–(b) 8-node, 12-edge synthetic network and Table II
   discrepancy repair**:
   we construct the exact 8-node, 12-edge graph `syntheticGraph : SimpleGraph (Fin 8)` from
   Figure 3(a)–(b) (`img/simulations_graffle.jpg`) with removed edges
   $\{\{2,3\}, \{4,1\}, \{7,5\}\}$ (0-indexed `{s(1,2), s(3,0), s(6,4)}`). We verify its exact
   Figure 3(b) sparsity pattern, all three Table II ambient dimensions ($64, 36, 20$), and the
   repaired nonzero counts ($\|\mathrm{Vec}(\Delta L)\|_0 = 12$, $\|\beta\|_0 = \|\beta_s\|_0 = 9$,
   refuting the Table II claim of $6$).
4. **Joint intended-domain pipeline verification**:
   end-to-end verification of Sections II–V on `syntheticGraph` over $T = 30$ samples, including
   minimizer existence for both sparse TLS (Theorem IV.1) and LASSO (Problem (P.2)).

## Main declarations

- `Papers.arxiv_2409_08304.truePositiveCount`, `Papers.arxiv_2409_08304.trueNegativeCount`,
  `Papers.arxiv_2409_08304.falseNegativeCount`, `Papers.arxiv_2409_08304.falsePositiveCount`,
  `Papers.arxiv_2409_08304.accuracyMeasure`,
  `Papers.arxiv_2409_08304.confusion_counts_sum_eq_card`,
  `Papers.arxiv_2409_08304.accuracyMeasure_nonneg`,
  `Papers.arxiv_2409_08304.accuracyMeasure_le_one`,
  `Papers.arxiv_2409_08304.accuracyMeasure_eq_one_iff_same_support`.
- `Papers.arxiv_2409_08304.vecL0Norm`, `Papers.arxiv_2409_08304.incidentRemovedNodes`,
  `Papers.arxiv_2409_08304.vecL0Norm_vech_laplacianDiff_deleteEdges`,
  `Papers.arxiv_2409_08304.vecL0Norm_reducedVec_laplacianDiff_deleteEdges`,
  `Papers.arxiv_2409_08304.vecL0Norm_vec_laplacianDiff_deleteEdges`,
  `Papers.arxiv_2409_08304.ten_edge_removal_nonzeros_le_thirty`,
  `Papers.arxiv_2409_08304.ten_edge_removal_exceeds_twenty_counterexample`.
- `Papers.arxiv_2409_08304.syntheticEdges`, `Papers.arxiv_2409_08304.syntheticGraph`,
  `Papers.arxiv_2409_08304.syntheticRemovedEdges`,
  `Papers.arxiv_2409_08304.syntheticGraph_fig3b_sparsity_pattern`,
  `Papers.arxiv_2409_08304.syntheticGraph_table2_dimensions`,
  `Papers.arxiv_2409_08304.syntheticGraph_table2_exact_nonzeros`,
  `Papers.arxiv_2409_08304.syntheticGraph_table2_discrepancy_counterexample`,
  `Papers.arxiv_2409_08304.syntheticGraph_end_to_end_pipeline`.

## Source correspondence

- Section V (lines 753–766): `truePositiveCount`, `trueNegativeCount`, `falseNegativeCount`,
  `falsePositiveCount`, `accuracyMeasure`, `accuracyMeasure_nonneg`, `accuracyMeasure_le_one`,
  `accuracyMeasure_eq_one_iff_same_support`.
- `\label{sec: synthetic network}` (Subsection V-A, lines 770–789, Fig. 3(a)–(b)) and
  `\label{table-sparse}` (Table II, lines 790–803): `syntheticEdges`, `syntheticGraph`,
  `syntheticRemovedEdges`, `syntheticGraph_fig3b_sparsity_pattern`,
  `syntheticGraph_table2_dimensions`, `syntheticGraph_table2_exact_nonzeros`,
  `syntheticGraph_table2_discrepancy_counterexample`.
- Subsection V-B (lines 805–820): `vecL0Norm_vech_laplacianDiff_deleteEdges`,
  `ten_edge_removal_nonzeros_le_thirty`, `ten_edge_removal_exceeds_twenty_counterexample`.

## Formalization Notes

1. In Subsection V-A (line 786) and Table II (`\label{table-sparse}`, lines 798–800) of
   `arXiv:2409.08304v1`, for the 8-node, 12-edge synthetic network with the 3 removed edges
   $\{(2,3), (4,1), (7,5)\}$, the ambient dimensions $\dim(\mathrm{Vec}(\Delta L)) = 64$,
   $\dim(\beta) = 36$, and $\dim(\beta_s) = 20$ hold as stated, whereas the number of nonzero
   entries of $\Delta L = L_1 - L_0$ under Equation (2) is $\|\beta\|_0 = \|\beta_s\|_0 = 9$
   (3 strict off-diagonal half-vector entries plus 6 diagonal entries at $\{1,2,3,4,5,7\}$) and
   $\|\mathrm{Vec}(\Delta L)\|_0 = 12$ (6 off-diagonal plus 6 diagonal entries), rather than $6$.
2. In Subsection V-B (line 806), removing 10 edges produces $\|\beta\|_0 = 10 + |V(R)| \le 30$
   rather than at most $20$ nonzero entries (`ten_edge_removal_exceeds_twenty_counterexample`).
   See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_08304

open Finset Matrix SimpleGraph

/-! ### 1. Support-Recovery Confusion Matrix and Accuracy Measure (Section V) -/

/-- Number of true positive coordinates where $\hat{\beta}(i) \neq 0 \wedge \beta(i) \neq 0$
(Section V, line 759). -/
noncomputable def truePositiveCount {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun i : κ ↦ betaHat i ≠ 0 ∧ beta i ≠ 0)).card

/-- Number of true negative coordinates where $\hat{\beta}(i) = 0 \wedge \beta(i) = 0$
(Section V, line 760). -/
noncomputable def trueNegativeCount {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun i : κ ↦ betaHat i = 0 ∧ beta i = 0)).card

/-- Number of coordinates where $\hat{\beta}(i) \neq 0 \wedge \beta(i) = 0$ (labeled $\mathrm{FN}$
in Section V, line 761). -/
noncomputable def falseNegativeCount {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun i : κ ↦ betaHat i ≠ 0 ∧ beta i = 0)).card

/-- Number of coordinates where $\hat{\beta}(i) = 0 \wedge \beta(i) \neq 0$ (labeled $\mathrm{FP}$
in Section V, line 762). -/
noncomputable def falsePositiveCount {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun i : κ ↦ betaHat i = 0 ∧ beta i ≠ 0)).card

/-- The four support-recovery confusion-matrix counts partition the parameter index set $\kappa$. -/
theorem confusion_counts_sum_eq_card {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) :
    truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
        falsePositiveCount betaHat beta + falseNegativeCount betaHat beta =
      Fintype.card κ := by
  classical
  change (univ.filter (fun i : κ ↦ betaHat i ≠ 0 ∧ beta i ≠ 0)).card +
      (univ.filter (fun i : κ ↦ betaHat i = 0 ∧ beta i = 0)).card +
      (univ.filter (fun i : κ ↦ betaHat i = 0 ∧ beta i ≠ 0)).card +
      (univ.filter (fun i : κ ↦ betaHat i ≠ 0 ∧ beta i = 0)).card =
    (univ : Finset κ).card
  have h1 : ∀ s : Finset κ, s.card = ∑ x : κ, if x ∈ s then 1 else 0 :=
    fun s ↦ by simp
  rw [h1 (univ.filter _), h1 (univ.filter _), h1 (univ.filter _), h1 (univ.filter _),
    card_eq_sum_ones]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  by_cases h1 : betaHat i = 0 <;> by_cases h2 : beta i = 0 <;> simp [h1, h2]

/-- Summary accuracy index $\mathrm{acc} = (\mathrm{TP} + \mathrm{TN}) /
(\mathrm{TP} + \mathrm{TN} + \mathrm{FP} + \mathrm{FN})$ (Section V, line 766). -/
noncomputable def accuracyMeasure {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) : ℝ :=
  ((truePositiveCount betaHat beta + trueNegativeCount betaHat beta : ℕ) : ℝ) /
    ((truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
      falsePositiveCount betaHat beta + falseNegativeCount betaHat beta : ℕ) : ℝ)

theorem accuracyMeasure_def {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) :
    accuracyMeasure betaHat beta =
      ((truePositiveCount betaHat beta + trueNegativeCount betaHat beta : ℕ) : ℝ) /
        ((truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
          falsePositiveCount betaHat beta + falseNegativeCount betaHat beta : ℕ) : ℝ) := by rfl

/-- The accuracy measure satisfies $0 \le \mathrm{acc}$ (Section V, line 766). -/
theorem accuracyMeasure_nonneg {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) :
    0 ≤ accuracyMeasure betaHat beta := by
  rw [accuracyMeasure_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The accuracy measure satisfies $\mathrm{acc} \le 1$ (Section V, line 766). -/
theorem accuracyMeasure_le_one {κ : Type*} [Fintype κ] (betaHat beta : κ → ℝ) :
    accuracyMeasure betaHat beta ≤ 1 := by
  rw [accuracyMeasure_def]
  by_cases h0 : (truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
      falsePositiveCount betaHat beta + falseNegativeCount betaHat beta : ℕ) = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (by omega)

/-- On a nonempty parameter index set, $\mathrm{acc}(\hat{\beta}, \beta) = 1$ if and only if the
sparsity patterns (supports) of $\hat{\beta}$ and $\beta$ match coordinatewise (Section V,
line 766). -/
theorem accuracyMeasure_eq_one_iff_same_support {κ : Type*} [Fintype κ] [Nonempty κ]
    (betaHat beta : κ → ℝ) :
    accuracyMeasure betaHat beta = 1 ↔ ∀ i : κ, (betaHat i = 0 ↔ beta i = 0) := by
  classical
  have htot_eq := confusion_counts_sum_eq_card betaHat beta
  have htot_pos : 0 < truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
      falsePositiveCount betaHat beta + falseNegativeCount betaHat beta := by
    rw [htot_eq]
    exact Fintype.card_pos
  rw [accuracyMeasure_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr htot_pos.ne'), Nat.cast_inj]
  have hle : falsePositiveCount betaHat beta = 0 ∧ falseNegativeCount betaHat beta = 0 ↔
      truePositiveCount betaHat beta + trueNegativeCount betaHat beta =
        truePositiveCount betaHat beta + trueNegativeCount betaHat beta +
          falsePositiveCount betaHat beta + falseNegativeCount betaHat beta := by
    omega
  rw [← hle]
  change (univ.filter (fun i : κ ↦ betaHat i = 0 ∧ beta i ≠ 0)).card = 0 ∧
      (univ.filter (fun i : κ ↦ betaHat i ≠ 0 ∧ beta i = 0)).card = 0 ↔
    ∀ i : κ, (betaHat i = 0 ↔ beta i = 0)
  simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_and, not_not]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨@h1 i, fun hb0 ↦ by_contra fun hbh ↦ absurd hb0 (@h2 i hbh)⟩,
    fun h ↦ ⟨fun {i} hbh ↦ (h i).mp hbh, fun {i} hbh hb0 ↦ hbh ((h i).mpr hb0)⟩⟩

/-! ### 2. Exact Sparsity Count Formulas Under Edge Removals -/

/-- Vector counting ($\ell_0$) norm $\|v\|_0 = |\{i \mid v_i \neq 0\}|$. -/
noncomputable def vecL0Norm {κ : Type*} [Fintype κ] (v : κ → ℝ) : ℕ :=
  by
    classical
    exact (univ.filter (fun i : κ ↦ v i ≠ 0)).card

theorem vecL0Norm_def {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    vecL0Norm v =
      by
        classical
        exact (univ.filter (fun i : κ ↦ v i ≠ 0)).card := by rfl

/-- Set of vertices incident to at least one removed undirected edge in `R : Finset (Sym2 V)`. -/
def incidentRemovedNodes {V : Type*} [Fintype V] [DecidableEq V] (R : Finset (Sym2 V)) :
    Finset V :=
  univ.filter fun i : V ↦ ∃ j : V, s(i, j) ∈ R

theorem mem_incidentRemovedNodes_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (Sym2 V)) (i : V) :
    i ∈ incidentRemovedNodes R ↔ ∃ j : V, s(i, j) ∈ R := by
  simp [incidentRemovedNodes]

/-- For strictly positive edge weights $w > 0$ and $i \neq j$, the off-diagonal entry
$(\Delta L)_{i,j}$ of the edge-removal Laplacian perturbation is nonzero if and only if
$s(i, j) \in R$. -/
theorem laplacianDiff_deleteEdges_offDiag_ne_zero_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset)
    {i j : V} (hij : i ≠ j) :
    laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w) i j ≠ 0 ↔
      s(i, j) ∈ R := by
  classical
  rw [laplacianDiff_deleteEdges_apply_of_ne G w hR hij]
  by_cases hm : s(i, j) ∈ R
  · simp only [hm, ↓reduceIte, iff_true]
    exact (hw s(i, j) (G.mem_edgeFinset.mp (hR hm))).ne'
  · simp [hm]

/-- For strictly positive edge weights $w > 0$, the diagonal entry $(\Delta L)_{i,i}$ of the
edge-removal Laplacian perturbation is nonzero if and only if node $i$ is incident to at least one
removed edge $e \in R$. -/
theorem laplacianDiff_deleteEdges_diag_ne_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) (i : V) :
    laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w) i i ≠ 0 ↔
      i ∈ incidentRemovedNodes R := by
  rw [laplacianDiff_deleteEdges_apply_self G w hR i, neg_ne_zero, mem_incidentRemovedNodes_iff]
  have hnonneg : ∀ k ∈ univ.erase i, 0 ≤ if s(i, k) ∈ R then w s(i, k) else 0 := by
    intro k _
    split_ifs with hm
    · exact (hw s(i, k) (G.mem_edgeFinset.mp (hR hm))).le
    · exact le_rfl
  rw [ne_eq, sum_eq_zero_iff_of_nonneg hnonneg]
  push Not
  constructor
  · rintro ⟨k, _, hne⟩
    by_cases hm : s(i, k) ∈ R
    · exact ⟨k, hm⟩
    · simp [hm] at hne
  · rintro ⟨j, hj⟩
    have hadj : G.Adj i j := G.mem_edgeFinset.mp (hR hj)
    refine ⟨j, mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ j⟩, ?_⟩
    simp [hj, (hw s(i, j) hadj).ne']

/-- Exact sparsity count for $\beta = \mathrm{Vech}(\Delta L)$ under removal of edges
$R \subseteq E(G)$ from a simple graph $G$ with positive weights $w > 0$:
$$\|\beta\|_0 = \|\mathrm{Vech}(\Delta L)\|_0 = |R| + |\mathrm{incidentRemovedNodes}(R)|.$$ -/
theorem vecL0Norm_vech_laplacianDiff_deleteEdges {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) :
    vecL0Norm (betaVec (laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w))) =
      R.card + (incidentRemovedNodes R).card := by
  classical
  set dL := laplacianDiff (G.weightedLapMatrix w)
    ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)
  rw [vecL0Norm_def, betaVec_def]
  change (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0)).card =
    R.card + (incidentRemovedNodes R).card
  have hpart : (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0)).card =
      (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0 ∧ u.1.1 ≠ u.1.2)).card +
        (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0 ∧ u.1.1 = u.1.2)).card := by
    simp_rw [← filter_filter]
    have h := (card_filter_add_card_filter_not
      (s := univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0))
      (p := fun u : HalfVecIdx V ↦ u.1.1 ≠ u.1.2)).symm
    simpa only [not_ne_iff] using h
  have hoff : (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0 ∧ u.1.1 ≠ u.1.2)).card =
      R.card := by
    refine card_bij (fun u _ ↦ s(u.1.1, u.1.2)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [mem_filter] at hu
      exact (laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hu.2.2).mp hu.2.1
    · rw [mem_filter] at hu₁ hu₂
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · have hle : u₁.1.2 ≤ u₁.1.1 := by
          rw [h1, h2]
          exact u₂.2
        exact absurd (le_antisymm u₁.2 hle) hu₁.2.2
    · induction e using Sym2.ind with
      | _ a b =>
        have hab_adj : G.Adj a b := G.mem_edgeFinset.mp (hR he)
        have hab_ne : a ≠ b := G.ne_of_adj hab_adj
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨⟨(a, b), hlt.le⟩, ?_, rfl⟩
          rw [mem_filter]
          exact ⟨mem_univ _,
            ⟨(laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hlt.ne).mpr he, hlt.ne⟩⟩
        · refine ⟨⟨(b, a), hgt.le⟩, ?_, Sym2.eq_swap⟩
          rw [mem_filter]
          have hba : s(b, a) ∈ R := by simpa [Sym2.eq_swap] using he
          exact ⟨mem_univ _,
            ⟨(laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hgt.ne).mpr hba, hgt.ne⟩⟩
  have hdiag : (univ.filter (fun u : HalfVecIdx V ↦ dL.vech u ≠ 0 ∧ u.1.1 = u.1.2)).card =
      (incidentRemovedNodes R).card := by
    symm
    refine card_bij (fun i _ ↦ (⟨(i, i), le_rfl⟩ : HalfVecIdx V)) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ by injection h with h'; injection h') (fun u hu ↦ ?_)
    · rw [mem_filter]
      exact ⟨mem_univ _,
        ⟨(laplacianDiff_deleteEdges_diag_ne_zero_iff G hw hR i).mpr hi, rfl⟩⟩
    · rw [mem_filter] at hu
      rcases u with ⟨⟨i, j⟩, hij⟩
      dsimp at hu
      rcases hu with ⟨_, hne, rfl⟩
      exact ⟨i, (laplacianDiff_deleteEdges_diag_ne_zero_iff G hw hR i).mp hne, rfl⟩
  rw [hpart, hoff, hdiag]

/-- Because every nonzero entry of $\beta = \mathrm{Vech}(\Delta L)$ under edge removals lies inside
the support of $\beta_0 = \mathrm{Vech}(L_0)$, the reduced vector $\beta_s$ has the exact same
number of nonzero entries as $\beta$. -/
theorem vecL0Norm_reducedVec_laplacianDiff_deleteEdges {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) :
    vecL0Norm (reducedVec (vechSupport (G.weightedLapMatrix w))
        (betaVec (laplacianDiff (G.weightedLapMatrix w)
          ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)))) =
      R.card + (incidentRemovedNodes R).card := by
  classical
  set L₀ := G.weightedLapMatrix w
  set dL := laplacianDiff L₀ ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)
  rw [← vecL0Norm_vech_laplacianDiff_deleteEdges G hw hR, vecL0Norm_def, vecL0Norm_def]
  simp only [reducedVec_apply, betaVec_def]
  refine card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ?_)
  have hne : dL.vech u ≠ 0 := (mem_filter.mp hu).2
  have hu_supp : u ∈ vechSupport L₀ := by
    rw [mem_vechSupport_iff]
    intro h0
    exact hne (vech_laplacianDiff_deleteEdges_eq_zero_of_vech_eq_zero G
      (fun e he ↦ (hw e he).le) hR u h0)
  exact ⟨⟨u, hu_supp⟩, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩

/-- Exact sparsity count for the full vectorization $\mathrm{Vec}(\Delta L)$ under removal of
edges $R \subseteq E(G)$ from a simple graph $G$ with positive weights $w > 0$:
$$\|\mathrm{Vec}(\Delta L)\|_0 = \|\Delta L\|_0 =
  2 |R| + |\mathrm{incidentRemovedNodes}(R)|.$$ -/
theorem vecL0Norm_vec_laplacianDiff_deleteEdges {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) :
    vecL0Norm ((laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)).vec) =
      2 * R.card + (incidentRemovedNodes R).card := by
  classical
  set dL := laplacianDiff (G.weightedLapMatrix w)
    ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w)
  have hsym : dL.IsSymm :=
    isSymm_laplacianDiff (isSymm_weightedLapMatrix G w) (isSymm_weightedLapMatrix _ w)
  rw [vecL0Norm_def]
  change (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0)).card =
    2 * R.card + (incidentRemovedNodes R).card
  have hpart1 : (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0)).card =
      (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0 ∧ pq.2 ≤ pq.1)).card +
        (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0 ∧ ¬pq.2 ≤ pq.1)).card := by
    simp_rw [← filter_filter]
    exact (card_filter_add_card_filter_not
      (s := univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0))
      (p := fun pq : V × V ↦ pq.2 ≤ pq.1)).symm
  have hupper : (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0 ∧ pq.2 ≤ pq.1)).card =
      R.card + (incidentRemovedNodes R).card := by
    rw [← vecL0Norm_vech_laplacianDiff_deleteEdges G hw hR, vecL0Norm_def, betaVec_def]
    simp only [vech_apply]
    refine card_bij (fun pq hpq ↦ (⟨(pq.2, pq.1), (mem_filter.mp hpq).2.2⟩ : HalfVecIdx V))
      (fun pq hpq ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpq).2.1⟩)
      (fun pq₁ _ pq₂ _ h ↦ by
        injection h with h'
        injection h' with h1 h2
        exact Prod.ext h2 h1)
      (fun u hu ↦ ⟨(u.1.2, u.1.1),
        mem_filter.mpr ⟨mem_univ _, ⟨(mem_filter.mp hu).2, u.2⟩⟩, rfl⟩)
  have hstrict : (univ.filter (fun pq : V × V ↦ dL pq.2 pq.1 ≠ 0 ∧ ¬pq.2 ≤ pq.1)).card =
      R.card := by
    refine card_bij (fun pq _ ↦ s(pq.1, pq.2)) (fun pq hpq ↦ ?_) (fun pq₁ hpq₁ pq₂ hpq₂ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [mem_filter] at hpq
      have hlt : pq.1 < pq.2 := not_le.mp hpq.2.2
      have hne : dL pq.1 pq.2 ≠ 0 := by
        rw [hsym.apply]
        exact hpq.2.1
      exact (laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hlt.ne).mp hne
    · rw [mem_filter] at hpq₁ hpq₂
      have hlt₁ : pq₁.1 < pq₁.2 := not_le.mp hpq₁.2.2
      have hlt₂ : pq₂.1 < pq₂.2 := not_le.mp hpq₂.2.2
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hlt₁
        exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · induction e using Sym2.ind with
      | _ a b =>
        have hab_adj : G.Adj a b := G.mem_edgeFinset.mp (hR he)
        have hab_ne : a ≠ b := G.ne_of_adj hab_adj
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · refine ⟨(a, b), ?_, rfl⟩
          rw [mem_filter]
          have hba : s(b, a) ∈ R := by simpa [Sym2.eq_swap] using he
          exact ⟨mem_univ _,
            ⟨(laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hlt.ne').mpr hba,
              not_le.mpr hlt⟩⟩
        · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
          rw [mem_filter]
          exact ⟨mem_univ _,
            ⟨(laplacianDiff_deleteEdges_offDiag_ne_zero_iff G hw hR hgt.ne').mpr he,
              not_le.mpr hgt⟩⟩
  rw [hpart1, hupper, hstrict]
  ring

/-- Upper bound on the number of incident nodes of `R : Finset (Sym2 V)`: at most $2 |R|$ vertices
can be incident to $R$, so $\|\beta\|_0 \le 3 |R|$. -/
theorem card_incidentRemovedNodes_le_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (Sym2 V)) :
    (incidentRemovedNodes R).card ≤ 2 * R.card := by
  have hsub : incidentRemovedNodes R ⊆ R.biUnion fun e ↦ univ.filter (fun v : V ↦ v ∈ e) := by
    intro i hi
    rw [mem_incidentRemovedNodes_iff] at hi
    rcases hi with ⟨j, hj⟩
    exact mem_biUnion.mpr ⟨s(i, j), hj, mem_filter.mpr ⟨mem_univ i, Sym2.mem_mk_left i j⟩⟩
  have hcard_e : ∀ e : Sym2 V, (univ.filter (fun v : V ↦ v ∈ e)).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      calc
        (univ.filter (fun v : V ↦ v ∈ s(a, b))).card
          ≤ ({a, b} : Finset V).card := by
            refine card_le_card fun v hv ↦ ?_
            have hmem : v = a ∨ v = b := Sym2.mem_iff.mp (mem_filter.mp hv).2
            simpa using hmem
        _ ≤ 2 := card_le_two
  calc
    (incidentRemovedNodes R).card
      ≤ (R.biUnion fun e ↦ univ.filter (fun v : V ↦ v ∈ e)).card := card_le_card hsub
    _ ≤ ∑ e ∈ R, (univ.filter (fun v : V ↦ v ∈ e)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ R, 2 := sum_le_sum fun e _ ↦ hcard_e e
    _ = 2 * R.card := by simp [mul_comm]

/-- Repaired upper bound for Subsection V-B (line 806): removing $10$ edges yields
$\|\beta\|_0 = 10 + |\mathrm{incidentRemovedNodes}(R)| \le 30$. -/
theorem ten_edge_removal_nonzeros_le_thirty {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset)
    (hcard : R.card = 10) :
    vecL0Norm (betaVec (laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w))) ≤ 30 := by
  rw [vecL0Norm_vech_laplacianDiff_deleteEdges G hw hR]
  have hle := card_incidentRemovedNodes_le_two_mul R
  omega

/-- Concrete counterexample to the Subsection V-B (line 806) remark that removing $10$ edges
produces at most $20$ nonzero entries in $\beta$: on a 20-node connected cycle $C_{20}$ with
positive edge weights $w = 1$, removing $10$ pairwise vertex-disjoint edges produces
$\|\beta\|_0 = 30 > 20$ ($10$ off-diagonal nonzeros plus $20$ diagonal nonzeros). -/
theorem ten_edge_removal_exceeds_twenty_counterexample :
    let E₂₀ : Finset (Sym2 (Fin 20)) := univ.image fun i : Fin 20 ↦ s(i, i + 1)
    let G : SimpleGraph (Fin 20) :=
      { Adj := fun i j ↦ s(i, j) ∈ E₂₀
        symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
        loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩ }
    let R : Finset (Sym2 (Fin 20)) :=
      (univ : Finset (Fin 10)).image fun k : Fin 10 ↦
        s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)
    ∃ (_ : DecidableRel G.Adj),
      R ⊆ G.edgeFinset ∧ R.card = 10 ∧
        vecL0Norm (betaVec (laplacianDiff (G.weightedLapMatrix (fun _ ↦ 1))
          ((G.deleteEdges (R : Set (Sym2 (Fin 20)))).weightedLapMatrix (fun _ ↦ 1)))) = 30 := by
  classical
  intro E₂₀ G R
  have hR_sub : R ⊆ G.edgeFinset := by
    intro e he
    rw [G.mem_edgeFinset]
    rcases mem_image.mp he with ⟨k, _, rfl⟩
    change s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩) ∈ E₂₀
    refine mem_image.mpr ⟨⟨2 * k.1, by omega⟩, mem_univ _, ?_⟩
    congr 1
    ext
    simp [Fin.val_add]
    omega
  have hR_card : R.card = 10 := by decide
  have hinc : (incidentRemovedNodes R).card = 20 := by decide
  refine ⟨inferInstance, hR_sub, hR_card, ?_⟩
  rw [vecL0Norm_vech_laplacianDiff_deleteEdges G (fun _ _ ↦ zero_lt_one) hR_sub, hR_card, hinc]

/-! ### 3. Synthetic 8-Node, 12-Edge Network (Figure 3) and Table II -/

/-- Exact 12 undirected edges of the 8-node synthetic infrastructure network in Subsection V-A
(`\label{sec: synthetic network}`, line 786) and Figure 3(a)–(b) (`img/simulations_graffle.jpg`),
in 0-indexed `Fin 8` (node $k \in \{1,\dots,8\}$ corresponds to $k - 1 \in \mathrm{Fin}\,8$):
- 3 removed edges (dashed in Fig. 3(a), red crosses in Fig. 3(b)):
  $\{2,3\}, \{4,1\}, \{7,5\} \leftrightarrow \{(1,2), (3,0), (6,4)\}$;
- 9 surviving edges (solid in Fig. 3(a), black squares in Fig. 3(b)):
  $\{1,2\}, \{1,3\}, \{2,4\}, \{3,5\}, \{4,5\}, \{4,6\}, \{5,8\}, \{6,7\}, \{7,8\} \leftrightarrow
  \{(0,1), (0,2), (1,3), (2,4), (3,4), (3,5), (4,7), (5,6), (6,7)\}$. -/
def syntheticEdges : Finset (Sym2 (Fin 8)) :=
  {s(1, 2), s(3, 0), s(6, 4),
   s(0, 1), s(0, 2), s(1, 3), s(2, 4), s(3, 4), s(3, 5), s(4, 7), s(5, 6), s(6, 7)}

theorem syntheticEdges_def :
    syntheticEdges =
      {s(1, 2), s(3, 0), s(6, 4),
       s(0, 1), s(0, 2), s(1, 3), s(2, 4), s(3, 4), s(3, 5), s(4, 7), s(5, 6), s(6, 7)} := by rfl

theorem card_syntheticEdges : syntheticEdges.card = 12 := by
  rw [syntheticEdges_def]
  decide

/-- The concrete 8-node, 12-edge synthetic infrastructure graph of Subsection V-A
(`\label{sec: synthetic network}`, Figure 3(a)–(b)). -/
def syntheticGraph : SimpleGraph (Fin 8) where
  Adj i j := s(i, j) ∈ syntheticEdges
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun i ↦ by
    rw [syntheticEdges_def]
    fin_cases i <;> decide⟩

theorem syntheticGraph_adj_iff (i j : Fin 8) :
    syntheticGraph.Adj i j ↔ s(i, j) ∈ syntheticEdges := by rfl

/-- The set of three removed edges $\{(2,3), (4,1), (7,5)\}$ (0-indexed
`{s(1, 2), s(3, 0), s(6, 4)}`) in Subsection V-A (line 786) and Figure 3(a)–(b). -/
def syntheticRemovedEdges : Finset (Sym2 (Fin 8)) := {s(1, 2), s(3, 0), s(6, 4)}

theorem syntheticRemovedEdges_def :
    syntheticRemovedEdges = {s(1, 2), s(3, 0), s(6, 4)} := by rfl

@[simp]
theorem card_syntheticRemovedEdges : syntheticRemovedEdges.card = 3 := by
  rw [syntheticRemovedEdges_def]
  decide

theorem syntheticRemovedEdges_subset_syntheticEdges :
    syntheticRemovedEdges ⊆ syntheticEdges := by
  rw [syntheticRemovedEdges_def, syntheticEdges_def]
  decide

/-- The three removed edges $\{(2,3), (4,1), (7,5)\}$ touch 6 distinct nodes
($\{0, 1, 2, 3, 4, 6\}$ in 0-indexed `Fin 8`, i.e. $\{1, 2, 3, 4, 5, 7\}$ in 1-indexed notation). -/
@[simp]
theorem card_incidentRemovedNodes_synthetic :
    (incidentRemovedNodes syntheticRemovedEdges).card = 6 := by
  rw [syntheticRemovedEdges_def]
  decide

/-- Exact Figure 3(b) (`img/simulations_graffle.jpg`) sparsity pattern verification for
`syntheticGraph` with arbitrary positive weights $w > 0$:
1. $L_0$ has nonzero entry $(i, j)$ if and only if $i = j$ or $s(i, j) \in \mathrm{syntheticEdges}$
   (giving 12 undirected edges and 8 nonzero diagonals, zero isolated vertices);
2. For $i \neq j$, $(\Delta L)_{i,j} \neq 0$ if and only if
   $s(i, j) \in \{s(1, 2), s(3, 0), s(6, 4)\}$ (the 3 red-cross pairs in Figure 3(b)). -/
theorem syntheticGraph_fig3b_sparsity_pattern {w : Sym2 (Fin 8) → ℝ}
    (hw : ∀ e ∈ syntheticGraph.edgeSet, 0 < w e) :
    (∀ i : Fin 8, ∃ j : Fin 8, syntheticGraph.Adj i j) ∧
      (∀ i j : Fin 8, syntheticGraph.weightedLapMatrix w i j ≠ 0 ↔
        i = j ∨ s(i, j) ∈ syntheticEdges) ∧
      (∀ i j : Fin 8, i ≠ j →
        (laplacianDiff (syntheticGraph.weightedLapMatrix w)
          ((syntheticGraph.deleteEdges
            (syntheticRemovedEdges : Set (Sym2 (Fin 8)))).weightedLapMatrix w) i j ≠ 0 ↔
          s(i, j) ∈ syntheticRemovedEdges)) := by
  classical
  have hiso : ∀ i : Fin 8, ∃ j : Fin 8, syntheticGraph.Adj i j := by
    intro i
    simp only [syntheticGraph_adj_iff, syntheticEdges_def]
    fin_cases i <;> decide
  have hR_sub : syntheticRemovedEdges ⊆ syntheticGraph.edgeFinset := by
    intro e he
    rw [syntheticGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b => exact syntheticRemovedEdges_subset_syntheticEdges he
  refine ⟨hiso, fun i j ↦ ?_, fun i j hij ↦
    laplacianDiff_deleteEdges_offDiag_ne_zero_iff syntheticGraph hw hR_sub hij⟩
  by_cases hij : i = j
  · subst hij
    simp only [true_or, iff_true]
    rw [syntheticGraph.weightedLapMatrix_apply_self]
    rcases hiso i with ⟨k, hk⟩
    have hmem : k ∈ syntheticGraph.neighborFinset i :=
      (mem_neighborFinset syntheticGraph i k).mpr hk
    exact (sum_pos' (fun l hl ↦ (hw s(i, l) ((mem_neighborFinset syntheticGraph i l).mp hl)).le)
      ⟨k, hmem, hw s(i, k) hk⟩).ne'
  · simp only [hij, false_or]
    rw [weightedLapMatrix_ne_zero_iff_adj syntheticGraph hw hij, syntheticGraph_adj_iff]

/-- For any strictly positive edge weights $w > 0$, the pre-change Laplacian $L_0$ of
`syntheticGraph` has 20 nonzero half-vectorized entries (12 edges plus 8 positive diagonals),
matching Subsection V-A (line 786) and Table II. -/
theorem card_vechSupport_syntheticGraph {w : Sym2 (Fin 8) → ℝ}
    (hw : ∀ e ∈ syntheticGraph.edgeSet, 0 < w e) :
    (vechSupport (syntheticGraph.weightedLapMatrix w)).card = 20 := by
  classical
  have hedge : syntheticGraph.edgeFinset = syntheticEdges := by
    ext e
    rw [syntheticGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b => exact syntheticGraph_adj_iff a b
  have hiso : ∀ i : Fin 8, ∃ j : Fin 8, syntheticGraph.Adj i j :=
    (syntheticGraph_fig3b_sparsity_pattern hw).1
  rw [card_vechSupport_weightedLapMatrix_of_no_isolated syntheticGraph hw hiso, hedge,
    card_syntheticEdges, Fintype.card_fin]

/-- Verification of the three ambient vector dimensions in Table II (`\label{table-sparse}`,
lines 798–800) on the 8-node, 12-edge synthetic network:
- $\dim(\mathrm{Vec}(\Delta L)) = 64$,
- $\dim(\beta) = 36$,
- $\dim(\beta_s) = 20$. -/
theorem syntheticGraph_table2_dimensions {w : Sym2 (Fin 8) → ℝ}
    (hw : ∀ e ∈ syntheticGraph.edgeSet, 0 < w e) :
    Fintype.card (Fin 8 × Fin 8) = 64 ∧
      Fintype.card (HalfVecIdx (Fin 8)) = 36 ∧
      (vechSupport (syntheticGraph.weightedLapMatrix w)).card = 20 :=
  ⟨by decide, by rw [card_halfVecIdx_fin], card_vechSupport_syntheticGraph hw⟩

/-- Exact nonzero entry counts for Table II (`\label{table-sparse}`, lines 786, 798–800) when the
three edges $\{(2,3), (4,1), (7,5)\}$ are removed from `syntheticGraph` with arbitrary positive
edge weights $w > 0$:
- $\|\mathrm{Vec}(\Delta L)\|_0 = 12$ ($6$ off-diagonal nonzeros + $6$ diagonal nonzeros),
- $\|\beta\|_0 = 9$ ($3$ strict off-diagonal half-vector nonzeros + $6$ diagonal nonzeros),
- $\|\beta_s\|_0 = 9$ ($3$ strict off-diagonal half-vector nonzeros + $6$ diagonal nonzeros). -/
theorem syntheticGraph_table2_exact_nonzeros {w : Sym2 (Fin 8) → ℝ}
    (hw : ∀ e ∈ syntheticGraph.edgeSet, 0 < w e) :
    let L₀ := syntheticGraph.weightedLapMatrix w
    let L₁ := (syntheticGraph.deleteEdges
      (syntheticRemovedEdges : Set (Sym2 (Fin 8)))).weightedLapMatrix w
    vecL0Norm ((laplacianDiff L₀ L₁).vec) = 12 ∧
      vecL0Norm (betaVec (laplacianDiff L₀ L₁)) = 9 ∧
      vecL0Norm (reducedVec (vechSupport L₀) (betaVec (laplacianDiff L₀ L₁))) = 9 := by
  classical
  intro L₀ L₁
  have hR_sub : syntheticRemovedEdges ⊆ syntheticGraph.edgeFinset := by
    intro e he
    rw [syntheticGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b => exact syntheticRemovedEdges_subset_syntheticEdges he
  refine ⟨?_, ?_, ?_⟩
  · rw [vecL0Norm_vec_laplacianDiff_deleteEdges syntheticGraph hw hR_sub,
      card_syntheticRemovedEdges, card_incidentRemovedNodes_synthetic]
  · rw [vecL0Norm_vech_laplacianDiff_deleteEdges syntheticGraph hw hR_sub,
      card_syntheticRemovedEdges, card_incidentRemovedNodes_synthetic]
  · rw [vecL0Norm_reducedVec_laplacianDiff_deleteEdges syntheticGraph hw hR_sub,
      card_syntheticRemovedEdges, card_incidentRemovedNodes_synthetic]

/-- Counterexample to the claim in Subsection V-A (line 786) and Table II (`\label{table-sparse}`,
lines 798–800) that $\|\mathrm{Vec}(\Delta L)\|_0 = 6$, $\|\beta\|_0 = 6$, and $\|\beta_s\|_0 = 6$
for the 8-node, 12-edge network with the three removed edges $\{(2,3), (4,1), (7,5)\}$: for every
positive edge-weight function $w > 0$, all three nonzero counts are strictly greater than $6$
($12 \neq 6$, $9 \neq 6$, and $9 \neq 6$). -/
theorem syntheticGraph_table2_discrepancy_counterexample {w : Sym2 (Fin 8) → ℝ}
    (hw : ∀ e ∈ syntheticGraph.edgeSet, 0 < w e) :
    let L₀ := syntheticGraph.weightedLapMatrix w
    let L₁ := (syntheticGraph.deleteEdges
      (syntheticRemovedEdges : Set (Sym2 (Fin 8)))).weightedLapMatrix w
    vecL0Norm ((laplacianDiff L₀ L₁).vec) ≠ 6 ∧
      vecL0Norm (betaVec (laplacianDiff L₀ L₁)) ≠ 6 ∧
      vecL0Norm (reducedVec (vechSupport L₀) (betaVec (laplacianDiff L₀ L₁))) ≠ 6 := by
  rcases syntheticGraph_table2_exact_nonzeros hw with ⟨h1, h2, h3⟩
  omega

/-! ### 4. End-to-End Intended-Domain Pipeline Verification (Sections II–V) -/

/-- End-to-end joint verification on the exact Figure 3 8-node, 12-edge synthetic network over
$T = 30$ samples (Section V, line 755) with unit conductances and $\lambda > 0$:
1. Pre-change $L_0$ and post-change $L_1$ are symmetric positive semidefinite and satisfy the
   matrix EIV Equation (5), compact 36-dimensional EIV Equation (8), and reduced 20-dimensional
   EIV Equation (9).
2. The constrained sparse TLS Problem (P.1) is equivalent to the unconstrained Problem (10)
   (Theorem IV.1), and global minimizers exist for both Problem (P.1)/Equation (10) and the convex
   LASSO Problem (P.2).
3. The true sparse edge-change vector $\beta = \mathrm{Vech}(\Delta L)$ has exact support size
   $\|\beta\|_0 = 9 \ll 8^2 = 64$ and achieves $\mathrm{acc}(\beta, \beta) = 1$. -/
theorem syntheticGraph_end_to_end_pipeline (u deltaU deltaF : Fin 30 → Fin 8 → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let L₀ := syntheticGraph.weightedLapMatrix (fun _ ↦ 1)
    let L₁ := (syntheticGraph.deleteEdges
      (syntheticRemovedEdges : Set (Sym2 (Fin 8)))).weightedLapMatrix (fun _ ↦ 1)
    let dL := laplacianDiff L₀ L₁
    let f : Fin 30 → Fin 8 → ℝ := fun t ↦ L₁ *ᵥ u t
    let noisyU := trajectoryMatrix (fun t ↦ u t - deltaU t)
    let noisyF := trajectoryMatrix (fun t ↦ f t - deltaF t)
    let errU := trajectoryMatrix deltaU
    let errF := trajectoryMatrix deltaF
    let X := designMatrix noisyU
    let dX := designErrorMatrix errU
    let y := responseVec noisyF
    let dy := responseErrorVec errF
    let b₀ := beta0 L₀
    let b := betaVec dL
    let supp := vechSupport L₀
    L₀.PosSemidef ∧
      L₁.PosSemidef ∧
      IsTLSFeasible X y b₀ dy dX b ∧
      y + dy = (reducedDesignMatrix supp X + reducedDesignMatrix supp dX) *ᵥ
        (reducedVec supp b₀ + reducedVec supp b) ∧
      (∀ dyHat dXHat bHat,
        IsSparseTLSMinimizer X y b₀ lam dyHat dXHat bHat ↔
          IsReducedTLSMinimizer X y b₀ lam bHat ∧
            dyHat = optimalDeltaY X y b₀ bHat ∧
            dXHat = optimalDeltaX X y b₀ bHat) ∧
      (∃ bHat, IsReducedTLSMinimizer X y b₀ lam bHat) ∧
      ConvexOn ℝ Set.univ (lassoCost X y b₀ lam) ∧
      (∃ bHat, IsLASSOMinimizer X y b₀ lam bHat) ∧
      vecL0Norm b = 9 ∧
      accuracyMeasure b b = 1 := by
  classical
  intro L₀ L₁ dL f noisyU noisyF errU errF X dX y dy b₀ b supp
  have hw_pos : ∀ e ∈ syntheticGraph.edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ zero_lt_one
  have hw_nonneg : ∀ e ∈ syntheticGraph.edgeSet, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hw₁_nonneg : ∀ e ∈ (syntheticGraph.deleteEdges
      (syntheticRemovedEdges : Set (Sym2 (Fin 8)))).edgeSet, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have hR_sub : syntheticRemovedEdges ⊆ syntheticGraph.edgeFinset := by
    intro e he
    rw [syntheticGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b => exact syntheticRemovedEdges_subset_syntheticEdges he
  have hsym₀ : L₀.IsSymm := isSymm_weightedLapMatrix syntheticGraph _
  have hsym₁ : L₁.IsSymm := isSymm_weightedLapMatrix _ _
  have hsym_dL : dL.IsSymm := isSymm_laplacianDiff hsym₀ hsym₁
  have hmat_eiv : IsMatrixEIV L₀ noisyU noisyF dL errU errF :=
    matrix_eiv_of_equilibrium (fun _ ↦ rfl)
  have hcomp : y + dy = (X + dX) *ᵥ (b₀ + b) :=
    compact_eiv_eq hsym₀ hsym_dL hmat_eiv
  have hb0_supp : ∀ u ∉ supp, b₀ u = 0 := by
    intro u hu
    rw [mem_vechSupport_iff] at hu
    simpa [b₀, beta0_def] using not_not.mp hu
  have hb_supp : ∀ u ∉ supp, b u = 0 := by
    intro u hu
    have h0 : L₀.vech u = 0 := by simpa [b₀, beta0_def] using hb0_supp u hu
    simpa [b, betaVec_def] using
      vech_laplacianDiff_deleteEdges_eq_zero_of_vech_eq_zero syntheticGraph hw_nonneg hR_sub u h0
  have : Nonempty (HalfVecIdx (Fin 8)) := ⟨⟨(0, 0), le_rfl⟩⟩
  refine ⟨posSemidef_weightedLapMatrix syntheticGraph hw_nonneg,
    posSemidef_weightedLapMatrix _ hw₁_nonneg,
    (isTLSFeasible_iff X y b₀ dy dX b).mpr hcomp,
    (reduced_eiv_iff_compact_eiv supp y dy X dX hb0_supp hb_supp).mpr hcomp,
    fun dyHat dXHat bHat ↦ sparseTLS_isMin_iff_reducedTLS_isMin X y b₀ lam dyHat dXHat bHat,
    exists_isReducedTLSMinimizer X y b₀ hlam,
    convexOn_lassoCost X y b₀ hlam.le,
    exists_isLASSOMinimizer X y b₀ hlam,
    (syntheticGraph_table2_exact_nonzeros hw_pos).2.1,
    (accuracyMeasure_eq_one_iff_same_support b b).mpr (fun _ ↦ Iff.rfl)⟩

end Papers.arxiv_2409_08304
