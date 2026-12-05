module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Daniele Bertaccini,
   Alessandro Filippo, "Updating Katz Centrality by Counting Walks", arXiv:2411.19560,
   https://arxiv.org/abs/2411.19560, DOI: https://doi.org/10.1137/24m1713995. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2411_19560.KatzUpdate

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Walk-Induced Katz Update Algorithms and Accuracy Metrics

Formalization of Sections 6 and 7 of *Updating Katz Centrality by Counting Walks* by Francesca
Arrigo, Daniele Bertaccini, and Alessandro Filippo (`arXiv:2411.19560`), in Lean with standard
axioms.

## Main declarations

- **Node-removal approximation and algorithm**: `katzApproxNodeRaw`, `katzApproxNode`,
  `algNodeLoop`, `algNodeRun`, `algNodeRun_eq_katzApproxNode`,
  `katzApproxNode_sub_katzVec_deleteNodes`, `katzVec_deleteNodes_singleton_le_katzApproxNode`,
  `katzApproxNode_antitone`, `tendsto_katzApproxNode`,
  `norm_katzApproxNode_sub_prev_div_norm`.
- **Edge-removal approximation and algorithm**: `katzApproxEdge`,
  `deleteEdges_singleton_adjMatrix_mulVec`, `algEdgeLoop`, `algEdgeRun`,
  `algEdgeRun_eq_katzApproxEdge`, `norm_algEdgeStep_le_split`,
  `katzApproxEdge_sub_katzVec_deleteEdges`, `katzVec_deleteEdges_singleton_le_katzApproxEdge`,
  `katzApproxEdge_antitone`, `tendsto_katzApproxEdge`.
- **Sparse matrix-vector cost bounds**: `adjMatrix_nnz_eq_two_mul_card_edges`,
  `csrSpmvFlops`, `csrSpmvFlops_eq_two_mul_nnz`, `algNodeFlops`, `algEdgeFlops`,
  `algNodeFlops_le_mul_card_edges`, `algEdgeFlops_le_mul_card_edges`,
  `card_mul_algNodeFlops_le`, `card_mul_algEdgeFlops_le`.
- **Graph metrics, conditioning bound, and intersection similarity**: `avgEccentricity`,
  `connected_diam_eq_sup_dist`, `connected_eccent_toNat_eq_sup_dist`,
  `connected_avgEccentricity_le_diam`, `monotone_norm_sub_of_entrywise_monotone`,
  `monotone_norm_sub_of_entrywise_antitone`, `stopping_criterion_l2CondNumber_bound`,
  `rankingPrefix`, `intersectionSimilarity`, `intersectionSimilarity_nonneg`,
  `intersectionSimilarity_le_one`, `intersectionSimilarity_self`, `intersectionSimilarity_symm`,
  `intersectionSimilarity_triangle`, `intersectionSimilarity_eq_zero_iff`,
  `intersectionSimilarity_eq_one_iff`, and benchmark witnesses on `toyGraph`.

## Source correspondence

Corresponds to `main_arXiv.tex` (Sections 6–7):
- Section 6.1 and `\label{alg:update_katz_node}`: `katzApproxNode`, `algNodeLoop`, `algNodeRun`,
  `algNodeRun_eq_katzApproxNode`, `katzApproxNode_sub_katzVec_deleteNodes`,
  `tendsto_katzApproxNode`, `norm_katzApproxNode_sub_prev_div_norm`.
- Section 6.2 and `\label{alg:update_katz_edge}`: `katzApproxEdge`, `algEdgeLoop`, `algEdgeRun`,
  `algEdgeRun_eq_katzApproxEdge`, `norm_algEdgeStep_le_split`,
  `katzApproxEdge_sub_katzVec_deleteEdges`, `tendsto_katzApproxEdge`.
- Section 6.3 and `\label{prop:computational_costs}`: `adjMatrix_nnz_eq_two_mul_card_edges`,
  `csrSpmvFlops`, `algNodeFlops`, `algEdgeFlops`, `algNodeFlops_le_mul_card_edges`,
  `algEdgeFlops_le_mul_card_edges`, `card_mul_algNodeFlops_le`, `card_mul_algEdgeFlops_le`.
- Section 7 (diameter/average eccentricity, `\label{prop:stopping-criterion}`, and
  intersection similarity `isim_p`): `avgEccentricity`, `connected_avgEccentricity_le_diam`,
  `stopping_criterion_l2CondNumber_bound`, `intersectionSimilarity` and metric properties.
-/

@[expose] public section

namespace Papers.arxiv_2411_19560

open Matrix SimpleGraph Filter
open scoped Topology

/-! ### 1. Truncated Series and Node-Removal Update Algorithm -/

section NodeUpdateAlgorithm

private lemma toLp_smul {V : Type*} (c : ℝ) (v : V → ℝ) :
    (WithLp.toLp 2 (c • v) : EuclideanSpace ℝ V) = c • WithLp.toLp 2 v := rfl

private lemma toLp_add {V : Type*} (u v : V → ℝ) :
    (WithLp.toLp 2 (u + v) : EuclideanSpace ℝ V) = WithLp.toLp 2 u + WithLp.toLp 2 v := rfl

private lemma toLp_sub {V : Type*} (u v : V → ℝ) :
    (WithLp.toLp 2 (u - v) : EuclideanSpace ℝ V) = WithLp.toLp 2 u - WithLp.toLp 2 v := rfl

private lemma toLp_neg {V : Type*} (v : V → ℝ) :
    (WithLp.toLp 2 (-v) : EuclideanSpace ℝ V) = -WithLp.toLp 2 v := rfl

private lemma update_smul_zero {V : Type*} [DecidableEq V] (c : ℝ) (v : V → ℝ) (w : V) :
    Function.update (c • v) w 0 = c • Function.update v w 0 := by
  ext i
  by_cases hi : i = w <;> simp [hi]

private lemma update_zero_eq_sub_stdBasisVec {V : Type*} [DecidableEq V] (v : V → ℝ) (w : V) :
    Function.update v w 0 = v - v w • stdBasisVec w := by
  ext i
  by_cases hi : i = w <;> simp [stdBasisVec_apply, hi]

private lemma norm_toLp_katzVec_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) : 0 < ‖WithLp.toLp 2 (katzVec G α)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  let v₀ : V := Classical.arbitrary V
  exact (katzVec_pos G hα hρα v₀).ne' (congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) v₀)

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∑ r ∈ Finset.Icc 1 (L + 1), f r = (∑ r ∈ Finset.Icc 1 L, f r) + f (L + 1) := by
  have hsplit : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_zero_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∑ r ∈ Finset.Icc 0 (L + 1), f r = (∑ r ∈ Finset.Icc 0 L, f r) + f (L + 1) := by
  have hsplit : Finset.Icc 0 (L + 1) = insert (L + 1) (Finset.Icc 0 L) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma Icc_zero_eq_range (L : ℕ) : Finset.Icc 0 L = Finset.range (L + 1) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega

/-- Pre-entry-update truncated Katz centrality approximant after deleting node `w`, retaining the
initial entry at `w`. -/
noncomputable def katzApproxNodeRaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) : V → ℝ :=
  fun i ↦ katzVec G α i - katzVec G α w * ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i

/-- Definitional unfolding of `katzApproxNodeRaw`. -/
theorem katzApproxNodeRaw_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) :
    katzApproxNodeRaw G w α L =
      fun i ↦ katzVec G α i - katzVec G α w * ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i :=
  rfl

/-- At `L = 0`, `katzApproxNodeRaw` coincides with `katzVec G α`. -/
@[simp] theorem katzApproxNodeRaw_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) :
    katzApproxNodeRaw G w α 0 = katzVec G α := by
  ext i; simp [katzApproxNodeRaw_def]

/-- Truncated walk-series approximant to `katzVec (deleteNodes G {w}) α` up to walk length `L`,
with the isolated vertex `w` set to `1`. -/
noncomputable def katzApproxNode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) : V → ℝ :=
  fun i ↦ if i = w then 1 else
    katzVec G α i - katzVec G α w * ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i

/-- Definitional unfolding of `katzApproxNode`. -/
theorem katzApproxNode_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) :
    katzApproxNode G w α L = fun i ↦ if i = w then 1 else
      katzVec G α i - katzVec G α w * ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i := rfl

/-- Entrywise evaluation of `katzApproxNode`. -/
@[simp, grind =] theorem katzApproxNode_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) (i : V) :
    katzApproxNode G w α L i = if i = w then 1 else
      katzVec G α i - katzVec G α w * ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i := rfl

/-- At the removed vertex `w`, `katzApproxNode` evaluates to `1`. -/
theorem katzApproxNode_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) :
    katzApproxNode G w α L w = 1 := by simp

/-- Updating entry `w` of `katzApproxNodeRaw G w α L` to `1` yields `katzApproxNode G w α L`. -/
theorem update_katzApproxNodeRaw_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) :
    Function.update (katzApproxNodeRaw G w α L) w 1 = katzApproxNode G w α L := by
  ext i; by_cases hi : i = w <;> simp [Function.update_apply, katzApproxNodeRaw_def, hi]

/-- Recursive loop simulating the node-removal Katz update algorithm. -/
noncomputable def algNodeLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α tol : ℝ) (Lmax : ℕ)
    (L : ℕ) (q xhat : V → ℝ) : (V → ℝ) × ℕ :=
  if h : katzVec G α w * ‖WithLp.toLp 2 q‖ / ‖WithLp.toLp 2 (katzVec G α)‖ > tol ∧
      L < Lmax then
    let q' := Function.update (α • (G.adjMatrix ℝ *ᵥ q)) w 0
    let xhat' := xhat - katzVec G α w • q'
    algNodeLoop G w α tol Lmax (L + 1) q' xhat'
  else
    (xhat, L)
termination_by Lmax - L
decreasing_by exact Nat.sub_lt_sub_left h.2 (Nat.lt_succ_self L)

/-- Full execution of the node-removal Katz update procedure starting at `L = 1` and setting
entry `w` to `1` on exit. -/
noncomputable def algNodeRun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α tol : ℝ) (Lmax : ℕ) :
    (V → ℝ) × ℕ :=
  let q₁ := α • (G.adjMatrix ℝ *ᵥ stdBasisVec w)
  let xhat₁ := katzVec G α - katzVec G α w • q₁
  let res := algNodeLoop G w α tol Lmax 1 q₁ xhat₁
  (Function.update res.1 w 1, res.2)

private lemma fpwVec_one_eq_adjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    fpwVec G w 1 = G.adjMatrix ℝ *ᵥ stdBasisVec w := by
  rw [fpwVec_succ G w 0, fpwVec_zero, mulVec_stdBasisVec,
    show G.adjMatrix ℝ w w = 0 by simp [SimpleGraph.adjMatrix_apply], zero_smul, sub_zero]

private lemma fpwVec_succ_eq_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (L : ℕ) :
    fpwVec G w (L + 1) = Function.update (G.adjMatrix ℝ *ᵥ fpwVec G w L) w 0 := by
  rw [fpwVec_succ G w L, update_zero_eq_sub_stdBasisVec]

private lemma katzApproxNodeRaw_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) (L : ℕ) :
    katzApproxNodeRaw G w α (L + 1) =
      katzApproxNodeRaw G w α L - katzVec G α w • (α ^ (L + 1) • fpwVec G w (L + 1)) := by
  ext i
  simp only [katzApproxNodeRaw_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_Icc_one_succ]
  ring

private lemma algNodeLoop_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α tol : ℝ) (Lmax n L : ℕ)
    (hn : Lmax - L ≤ n) (hL : 1 ≤ L) (hLmax : L ≤ max 1 Lmax) :
    let res := algNodeLoop G w α tol Lmax L (α ^ L • fpwVec G w L) (katzApproxNodeRaw G w α L)
    1 ≤ res.2 ∧ res.2 ≤ max 1 Lmax ∧ res.1 = katzApproxNodeRaw G w α res.2 ∧
      (res.2 < Lmax →
        katzVec G α w * ‖WithLp.toLp 2 (α ^ res.2 • fpwVec G w res.2)‖ /
          ‖WithLp.toLp 2 (katzVec G α)‖ ≤ tol) := by
  induction n generalizing L with
  | zero =>
    rw [algNodeLoop]
    split_ifs with h
    · omega
    · refine ⟨hL, hLmax, rfl, fun hlt ↦ ?_⟩; by_contra! hgt; exact h ⟨hgt, hlt⟩
  | succ n ih =>
    rw [algNodeLoop]
    split_ifs with h
    · have hq' :
          Function.update (α • (G.adjMatrix ℝ *ᵥ (α ^ L • fpwVec G w L))) w 0 =
            α ^ (L + 1) • fpwVec G w (L + 1) := by
        rw [Matrix.mulVec_smul, smul_smul, ← pow_succ', update_smul_zero, fpwVec_succ_eq_update]
      have hx' :
          katzApproxNodeRaw G w α L - katzVec G α w • (α ^ (L + 1) • fpwVec G w (L + 1)) =
            katzApproxNodeRaw G w α (L + 1) := (katzApproxNodeRaw_succ G w α L).symm
      dsimp only
      rw [hq', hx']
      exact ih (L + 1) (by omega) (by omega) (by omega)
    · refine ⟨hL, hLmax, rfl, fun hlt ↦ ?_⟩; by_contra! hgt; exact h ⟨hgt, hlt⟩

/-- Loop-invariant correctness of `algNodeRun`: the returned pair `(xhat, L)` satisfies
`1 ≤ L ≤ max 1 Lmax`, `xhat = katzApproxNode G w α L`, and if `L < Lmax` then the relative
step norm meets `tol`. -/
theorem algNodeRun_eq_katzApproxNode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α tol : ℝ) (Lmax : ℕ) :
    let res := algNodeRun G w α tol Lmax
    1 ≤ res.2 ∧ res.2 ≤ max 1 Lmax ∧ res.1 = katzApproxNode G w α res.2 ∧
      (res.2 < Lmax →
        katzVec G α w * ‖WithLp.toLp 2 (α ^ res.2 • fpwVec G w res.2)‖ /
          ‖WithLp.toLp 2 (katzVec G α)‖ ≤ tol) := by
  have hq1 : α • (G.adjMatrix ℝ *ᵥ stdBasisVec w) = α ^ 1 • fpwVec G w 1 := by
    rw [pow_one, fpwVec_one_eq_adjMatrix_mulVec]
  have hx1 : katzVec G α - katzVec G α w • (α ^ 1 • fpwVec G w 1) =
      katzApproxNodeRaw G w α 1 := by
    ext i; simp [katzApproxNodeRaw_def]
  have hloop :
      algNodeLoop G w α tol Lmax 1 (α • (G.adjMatrix ℝ *ᵥ stdBasisVec w))
        (katzVec G α - katzVec G α w • (α • (G.adjMatrix ℝ *ᵥ stdBasisVec w))) =
      algNodeLoop G w α tol Lmax 1 (α ^ 1 • fpwVec G w 1) (katzApproxNodeRaw G w α 1) := by
    rw [hq1, hx1]
  have hinv := algNodeLoop_invariant G w α tol Lmax (Lmax - 1) 1 le_rfl (le_refl 1)
    (le_max_left 1 Lmax)
  dsimp only [algNodeRun]
  rw [hloop]
  rcases hinv with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_, h4⟩
  rw [h3, update_katzApproxNodeRaw_eq]

/-- Exact remainder series for `katzApproxNode G w α L i - katzVec (deleteNodes G {w}) α i`. -/
theorem katzApproxNode_sub_katzVec_deleteNodes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (L : ℕ) (i : V) :
    katzApproxNode G w α L i - katzVec (deleteNodes G {w}) α i =
      katzVec G α w * ∑' k : ℕ, α ^ (k + (L + 1)) * fpwVec G w (k + (L + 1)) i := by
  by_cases hiw : i = w
  · rw [hiw, katzApproxNode_apply_self,
      katzVec_deleteNodes_apply_of_mem G {w} hα hρα (Finset.mem_singleton_self w), sub_self]
    have hzero : ∀ k : ℕ, α ^ (k + (L + 1)) * fpwVec G w (k + (L + 1)) w = 0 := fun k ↦ by
      rw [fpwVec_apply_self, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    simp [hzero]
  · have hdiff := katzVec_sub_deleteNodes_singleton_apply G w hα hρα i
    simp only [hiw, ne_eq, not_false_eq_true, ↓reduceIte] at hdiff
    have hsumm := summable_pow_mul_fpwVec G w i hα hρα
    have hsplit := hsumm.sum_add_tsum_nat_add (L + 1)
    have hpref : ∑ r ∈ Finset.range (L + 1), α ^ r * fpwVec G w r i =
        ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i := by
      have h0 : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), fpwVec_zero, stdBasisVec_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hiw h).elim), mul_zero, zero_add]
    rw [hpref] at hsplit
    have hdiff' : katzVec G α i - katzVec (deleteNodes G {w}) α i =
        katzVec G α w * (∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i) +
          katzVec G α w * ∑' k : ℕ, α ^ (k + (L + 1)) * fpwVec G w (k + (L + 1)) i := by
      rw [hdiff, ← hsplit, mul_add]
    rw [katzApproxNode_apply, ite_eq_right_iff.mpr (fun h ↦ (hiw h).elim)]
    linarith

/-- Entrywise upper bound property: `katzVec (deleteNodes G {w}) α i ≤ katzApproxNode G w α L i`. -/
theorem katzVec_deleteNodes_singleton_le_katzApproxNode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (L : ℕ) (i : V) :
    katzVec (deleteNodes G {w}) α i ≤ katzApproxNode G w α L i := by
  have hrem := katzApproxNode_sub_katzVec_deleteNodes G w hα hρα L i
  have hnn : 0 ≤ katzVec G α w * ∑' k : ℕ, α ^ (k + (L + 1)) * fpwVec G w (k + (L + 1)) i :=
    mul_nonneg (katzVec_pos G hα hρα w).le
      (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα.le _) (fpwVec_nonneg G w _ i))
  linarith

/-- Antitonicity of `katzApproxNode` in the truncation order `L`. -/
theorem katzApproxNode_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (i : V) :
    katzApproxNode G w α L₂ i ≤ katzApproxNode G w α L₁ i := by
  by_cases hiw : i = w
  · simp [hiw]
  · simp only [katzApproxNode_apply, hiw, ↓reduceIte]
    have hsum : ∑ r ∈ Finset.Icc 1 L₁, α ^ r * fpwVec G w r i ≤
        ∑ r ∈ Finset.Icc 1 L₂, α ^ r * fpwVec G w r i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hL)
        fun r _ _ ↦ mul_nonneg (pow_nonneg hα.le r) (fpwVec_nonneg G w r i)
    have hmul := mul_le_mul_of_nonneg_left hsum (katzVec_pos G hα hρα w).le
    linarith

/-- Entrywise convergence of `katzApproxNode G w α L` to `katzVec (deleteNodes G {w}) α` as
`L → ∞`. -/
theorem tendsto_katzApproxNode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    Tendsto (fun L ↦ katzApproxNode G w α L i) atTop
      (𝓝 (katzVec (deleteNodes G {w}) α i)) := by
  by_cases hiw : i = w
  · rw [hiw, katzVec_deleteNodes_apply_of_mem G {w} hα hρα (Finset.mem_singleton_self w)]
    simpa only [katzApproxNode_apply_self] using (tendsto_const_nhds (x := (1 : ℝ)))
  · have hdiff := katzVec_sub_deleteNodes_singleton_apply G w hα hρα i
    simp only [hiw, ne_eq, not_false_eq_true, ↓reduceIte] at hdiff
    have hsumm := summable_pow_mul_fpwVec G w i hα hρα
    have htend1 : Tendsto (fun L ↦ ∑ r ∈ Finset.range (L + 1), α ^ r * fpwVec G w r i) atTop
        (𝓝 (∑' r : ℕ, α ^ r * fpwVec G w r i)) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun L ↦ ∑ r ∈ Finset.range (L + 1), α ^ r * fpwVec G w r i) =
        fun L ↦ ∑ r ∈ Finset.Icc 1 L, α ^ r * fpwVec G w r i := by
      ext L
      have h0 : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), fpwVec_zero, stdBasisVec_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hiw h).elim), mul_zero, zero_add]
    rw [heq] at htend1
    have hlim : katzVec G α i - katzVec G α w * ∑' r : ℕ, α ^ r * fpwVec G w r i =
        katzVec (deleteNodes G {w}) α i := by linarith
    rw [← hlim]
    simpa only [katzApproxNode_apply, hiw, ↓reduceIte] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul htend1))

/-- Stopping-criterion norm equivalence for the pre-entry-update iterates (for `1 ≤ L`):
the relative step difference norm equals `|x_w| * ‖α^L q_L‖₂ / ‖x‖₂`. -/
theorem norm_katzApproxNodeRaw_sub_prev_div_norm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ‖WithLp.toLp 2 (katzApproxNodeRaw G w α L - katzApproxNodeRaw G w α (L - 1))‖ /
        ‖WithLp.toLp 2 (katzVec G α)‖ =
      |katzVec G α w| * ‖WithLp.toLp 2 (α ^ L • fpwVec G w L)‖ /
        ‖WithLp.toLp 2 (katzVec G α)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Nat.add_sub_cancel, katzApproxNodeRaw_succ, sub_sub_cancel_left, toLp_neg, norm_neg,
    toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Stopping-criterion norm equivalence for `katzApproxNode` (for `1 ≤ L`):
the relative step difference norm equals `|x_w| * |α|^L * ‖q_L‖₂ / ‖x‖₂`. -/
theorem norm_katzApproxNode_sub_prev_div_norm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ‖WithLp.toLp 2 (katzApproxNode G w α L - katzApproxNode G w α (L - 1))‖ /
        ‖WithLp.toLp 2 (katzVec G α)‖ =
      |katzVec G α w| * |α ^ L| * ‖WithLp.toLp 2 (fpwVec G w L)‖ /
        ‖WithLp.toLp 2 (katzVec G α)‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hdiff : katzApproxNode G w α (m + 1) - katzApproxNode G w α m =
      -((katzVec G α w * α ^ (m + 1)) • fpwVec G w (m + 1)) := by
    ext i
    by_cases hiw : i = w
    · subst hiw; simp [fpwVec_apply_self]
    · simp only [katzApproxNode_apply, hiw, ↓reduceIte, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, sum_Icc_one_succ]
      ring
  rw [Nat.add_sub_cancel, hdiff, toLp_neg, norm_neg, toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_mul, mul_assoc]

end NodeUpdateAlgorithm

/-! ### 2. Truncated Series and Edge-Removal Update Algorithm -/

section EdgeUpdateAlgorithm

/-- Truncated walk-series approximant to `katzVec (G.deleteEdges {s(u, v)}) α` up to step `L`. -/
noncomputable def katzApproxEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (α : ℝ) (L : ℕ) : V → ℝ :=
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  katzVec G α -
    katzVec G α u • ∑ r ∈ Finset.Icc 0 L, α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec v) -
    katzVec G α v • ∑ r ∈ Finset.Icc 0 L, α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec u)

/-- Definitional unfolding of `katzApproxEdge`. -/
theorem katzApproxEdge_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (α : ℝ) (L : ℕ) :
    katzApproxEdge G u v α L =
      let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
      katzVec G α -
        katzVec G α u • ∑ r ∈ Finset.Icc 0 L, α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec v) -
        katzVec G α v • ∑ r ∈ Finset.Icc 0 L, α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec u) :=
  rfl

/-- Sparse rank-2 update formula for matrix-vector multiplication by the edge-deleted adjacency
matrix `(G.deleteEdges {s(u, v)}).adjMatrix ℝ` when `G.Adj u v`. -/
theorem deleteEdges_singleton_adjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (z : V → ℝ) :
    (G.deleteEdges {s(u, v)}).adjMatrix ℝ *ᵥ z =
      G.adjMatrix ℝ *ᵥ z - z u • stdBasisVec v - z v • stdBasisVec u := by
  rw [adjMatrix_deleteEdges_singleton G huv, Matrix.sub_mulVec, edgeMatrix_mk_mulVec,
    sub_add_eq_sub_sub]

/-- Action of the edge-deleted adjacency matrix on `stdBasisVec u` when `G.Adj u v`. -/
theorem deleteEdges_singleton_adjMatrix_mulVec_stdBasisVec_left {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).adjMatrix ℝ *ᵥ stdBasisVec u =
      G.adjMatrix ℝ *ᵥ stdBasisVec u - stdBasisVec v := by
  rw [deleteEdges_singleton_adjMatrix_mulVec G huv]
  simp [stdBasisVec_apply, huv.ne.symm]

/-- Action of the edge-deleted adjacency matrix on `stdBasisVec v` when `G.Adj u v`. -/
theorem deleteEdges_singleton_adjMatrix_mulVec_stdBasisVec_right {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).adjMatrix ℝ *ᵥ stdBasisVec v =
      G.adjMatrix ℝ *ᵥ stdBasisVec v - stdBasisVec u := by
  rw [deleteEdges_singleton_adjMatrix_mulVec G huv]
  simp [stdBasisVec_apply, huv.ne]

/-- Recursive loop simulating the edge-removal Katz update algorithm. -/
noncomputable def algEdgeLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (α tol : ℝ) (Lmax : ℕ)
    (L : ℕ) (s t xhat : V → ℝ) : (V → ℝ) × ℕ :=
  if h : ‖WithLp.toLp 2 (katzVec G α v • s + katzVec G α u • t)‖ /
      ‖WithLp.toLp 2 (katzVec G α)‖ > tol ∧ L < Lmax then
    let s' := α • (G.adjMatrix ℝ *ᵥ s - s u • stdBasisVec v - s v • stdBasisVec u)
    let t' := α • (G.adjMatrix ℝ *ᵥ t - t u • stdBasisVec v - t v • stdBasisVec u)
    let xhat' := xhat - katzVec G α v • s' - katzVec G α u • t'
    algEdgeLoop G u v α tol Lmax (L + 1) s' t' xhat'
  else
    (xhat, L)
termination_by Lmax - L
decreasing_by exact Nat.sub_lt_sub_left h.2 (Nat.lt_succ_self L)

/-- Full execution of the edge-removal Katz update procedure starting from `x̂₀` and `L = 1`. -/
noncomputable def algEdgeRun {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (α tol : ℝ) (Lmax : ℕ) :
    (V → ℝ) × ℕ :=
  let xhat₀ := katzVec G α - (α * katzVec G α v) • stdBasisVec u -
    (α * katzVec G α u) • stdBasisVec v
  let s₁ := α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec u - stdBasisVec v)
  let t₁ := α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec v - stdBasisVec u)
  let xhat₁ := xhat₀ - katzVec G α v • s₁ - katzVec G α u • t₁
  algEdgeLoop G u v α tol Lmax 1 s₁ t₁ xhat₁

private lemma katzApproxEdge_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (α : ℝ) (L : ℕ) :
    let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    katzApproxEdge G u v α (L + 1) =
      katzApproxEdge G u v α L -
        katzVec G α v • (α ^ (L + 2) • (Ae ^ (L + 1) *ᵥ stdBasisVec u)) -
        katzVec G α u • (α ^ (L + 2) • (Ae ^ (L + 1) *ᵥ stdBasisVec v)) := by
  dsimp only; simp only [katzApproxEdge_def, sum_Icc_zero_succ, smul_add]; abel

private lemma algEdgeLoop_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (α tol : ℝ) (Lmax n L : ℕ)
    (hn : Lmax - L ≤ n) (hL : 1 ≤ L) (hLmax : L ≤ max 1 Lmax) :
    let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    let s := α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec u)
    let t := α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec v)
    let res := algEdgeLoop G u v α tol Lmax L s t (katzApproxEdge G u v α L)
    1 ≤ res.2 ∧ res.2 ≤ max 1 Lmax ∧ res.1 = katzApproxEdge G u v α res.2 ∧
      (res.2 < Lmax →
        ‖WithLp.toLp 2 (katzVec G α v • (α ^ (res.2 + 1) • (Ae ^ res.2 *ᵥ stdBasisVec u)) +
          katzVec G α u • (α ^ (res.2 + 1) • (Ae ^ res.2 *ᵥ stdBasisVec v)))‖ /
          ‖WithLp.toLp 2 (katzVec G α)‖ ≤ tol) := by
  induction n generalizing L with
  | zero =>
    dsimp only; rw [algEdgeLoop]
    split_ifs with h
    · omega
    · refine ⟨hL, hLmax, rfl, fun hlt ↦ ?_⟩; by_contra! hgt; exact h ⟨hgt, hlt⟩
  | succ n ih =>
    dsimp only; rw [algEdgeLoop]
    split_ifs with h
    · have hstep : ∀ w : V,
          α • (G.adjMatrix ℝ *ᵥ (α ^ (L + 1) • ((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ L *ᵥ
              stdBasisVec w)) -
            (α ^ (L + 1) • ((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ L *ᵥ
              stdBasisVec w)) u • stdBasisVec v -
            (α ^ (L + 1) • ((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ L *ᵥ
              stdBasisVec w)) v • stdBasisVec u) =
            α ^ (L + 2) • ((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ (L + 1) *ᵥ
              stdBasisVec w) := fun w ↦ by
        rw [← deleteEdges_singleton_adjMatrix_mulVec G huv, Matrix.mulVec_smul, smul_smul,
          ← pow_succ', Matrix.mulVec_mulVec, ← pow_succ']
      dsimp only
      rw [hstep u, hstep v, ← katzApproxEdge_succ]
      exact ih (L + 1) (by omega) (by omega) (by omega)
    · refine ⟨hL, hLmax, rfl, fun hlt ↦ ?_⟩; by_contra! hgt; exact h ⟨hgt, hlt⟩

/-- Loop-invariant correctness of `algEdgeRun`: for `G.Adj u v`, the returned pair `(xhat, L)`
satisfies `1 ≤ L ≤ max 1 Lmax`, `xhat = katzApproxEdge G u v α L`, and if `L < Lmax` then the
relative step norm meets `tol`. -/
theorem algEdgeRun_eq_katzApproxEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] (α tol : ℝ) (Lmax : ℕ) :
    let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    let res := algEdgeRun G u v α tol Lmax
    1 ≤ res.2 ∧ res.2 ≤ max 1 Lmax ∧ res.1 = katzApproxEdge G u v α res.2 ∧
      (res.2 < Lmax →
        ‖WithLp.toLp 2 (katzVec G α v • (α ^ (res.2 + 1) • (Ae ^ res.2 *ᵥ stdBasisVec u)) +
          katzVec G α u • (α ^ (res.2 + 1) • (Ae ^ res.2 *ᵥ stdBasisVec v)))‖ /
          ‖WithLp.toLp 2 (katzVec G α)‖ ≤ tol) := by
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  have hs1 : α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec u - stdBasisVec v) =
      α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec u) := by
    rw [pow_one, ← deleteEdges_singleton_adjMatrix_mulVec_stdBasisVec_left G huv]
  have ht1 : α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec v - stdBasisVec u) =
      α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec v) := by
    rw [pow_one, ← deleteEdges_singleton_adjMatrix_mulVec_stdBasisVec_right G huv]
  have hx1 :
      katzVec G α - (α * katzVec G α v) • stdBasisVec u - (α * katzVec G α u) • stdBasisVec v -
        katzVec G α v • (α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec u)) -
        katzVec G α u • (α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec v)) =
        katzApproxEdge G u v α 1 := by
    ext i
    rw [katzApproxEdge_def]; dsimp only
    have h0 : Finset.Icc 0 1 = {0, 1} := by ext r; simp; omega
    have h01 : ∀ f : ℕ → V → ℝ, ∑ r ∈ ({0, 1} : Finset ℕ), f r = f 0 + f 1 := fun f ↦ by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [h0, h01]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_zero,
      Matrix.one_mulVec, pow_one]
    ring
  have hloop :
      algEdgeLoop G u v α tol Lmax 1
        (α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec u - stdBasisVec v))
        (α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec v - stdBasisVec u))
        (katzVec G α - (α * katzVec G α v) • stdBasisVec u - (α * katzVec G α u) • stdBasisVec v -
          katzVec G α v • (α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec u - stdBasisVec v)) -
          katzVec G α u • (α ^ 2 • (G.adjMatrix ℝ *ᵥ stdBasisVec v - stdBasisVec u))) =
      algEdgeLoop G u v α tol Lmax 1
        (α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec u))
        (α ^ (1 + 1) • (Ae ^ 1 *ᵥ stdBasisVec v))
        (katzApproxEdge G u v α 1) := by
    rw [hs1, ht1, hx1]
  have hinv := algEdgeLoop_invariant G huv α tol Lmax (Lmax - 1) 1 le_rfl (le_refl 1)
    (le_max_left 1 Lmax)
  dsimp only [algEdgeRun]
  rw [hloop]
  exact hinv

/-- Triangle-inequality bound comparing the edge-removal loop stopping norm against the sum of
individual scaled column norms. -/
theorem norm_algEdgeStep_le_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (L : ℕ) :
    let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    ‖WithLp.toLp 2 (katzVec G α v • (α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec u)) +
        katzVec G α u • (α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec v)))‖ /
        ‖WithLp.toLp 2 (katzVec G α)‖ ≤
      α ^ (L + 1) *
        (katzVec G α u * ‖WithLp.toLp 2 (Ae ^ L *ᵥ stdBasisVec v)‖ /
            ‖WithLp.toLp 2 (katzVec G α)‖ +
          katzVec G α v * ‖WithLp.toLp 2 (Ae ^ L *ᵥ stdBasisVec u)‖ /
            ‖WithLp.toLp 2 (katzVec G α)‖) := by
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  have hα_nn : 0 ≤ α ^ (L + 1) := pow_nonneg hα.le _
  have hxu_nn : 0 ≤ katzVec G α u := (katzVec_pos G hα hρα u).le
  have hxv_nn : 0 ≤ katzVec G α v := (katzVec_pos G hα hρα v).le
  have htri :
      ‖WithLp.toLp 2 (katzVec G α v • (α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec u)) +
          katzVec G α u • (α ^ (L + 1) • (Ae ^ L *ᵥ stdBasisVec v)))‖ ≤
        α ^ (L + 1) * (katzVec G α u * ‖WithLp.toLp 2 (Ae ^ L *ᵥ stdBasisVec v)‖ +
          katzVec G α v * ‖WithLp.toLp 2 (Ae ^ L *ᵥ stdBasisVec u)‖) := by
    rw [toLp_add, toLp_smul, toLp_smul, toLp_smul, toLp_smul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nn, abs_of_nonneg hxu_nn,
      abs_of_nonneg hxv_nn]
    linarith
  have hdiv := div_le_div_of_nonneg_right htri (norm_nonneg (WithLp.toLp 2 (katzVec G α)))
  refine hdiv.trans_eq ?_; ring

private lemma summable_pow_succ_deleteEdges_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i w : V) :
    Summable fun r : ℕ ↦ α ^ (r + 1) * ((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ r) i w := by
  have hpow := hasSum_pow_smul_adjMatrix_of_le (G.deleteEdges_le {s(u, v)}) hα hρα
  have h1 := (Pi.hasSum.mp (Pi.hasSum.mp hpow i) w).mul_left α
  exact (h1.congr_fun fun r ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ']).summable

/-- Exact remainder series for
`katzApproxEdge G u v α L i - katzVec (G.deleteEdges {s(u, v)}) α i` when `G.Adj u v`. -/
theorem katzApproxEdge_sub_katzVec_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (L : ℕ) (i : V) :
    let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    katzApproxEdge G u v α L i - katzVec (G.deleteEdges {s(u, v)}) α i =
      katzVec G α u * ∑' k : ℕ, α ^ (k + L + 2) * (Ae ^ (k + (L + 1))) i v +
      katzVec G α v * ∑' k : ℕ, α ^ (k + L + 2) * (Ae ^ (k + (L + 1))) i u := by
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  have hdiff := katzVec_sub_deleteEdges_singleton_apply_unshifted G huv hα hρα i
  have hsplit : ∀ w : V,
      (∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i w) =
        (∑ r ∈ Finset.Icc 0 L, (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i) +
          ∑' k : ℕ, α ^ (k + L + 2) * (Ae ^ (k + (L + 1))) i w := fun w ↦ by
    have hsum := (summable_pow_succ_deleteEdges_apply G u v hα hρα i w).sum_add_tsum_nat_add
      (L + 1)
    rw [← Icc_zero_eq_range] at hsum
    change (∑ r ∈ Finset.Icc 0 L, α ^ (r + 1) * (Ae ^ r) i w) +
        ∑' k : ℕ, α ^ (k + L + 2) * (Ae ^ (k + (L + 1))) i w =
      ∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i w at hsum
    rw [← hsum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mulVec_stdBasisVec]
  have hsv := hsplit v
  have hsu := hsplit u
  dsimp only [Ae] at hdiff hsv hsu
  rw [hsv, hsu] at hdiff
  rw [katzApproxEdge_def]; dsimp only
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hdiff ⊢
  linarith

/-- Entrywise upper bound property:
`katzVec (G.deleteEdges {s(u, v)}) α i ≤ katzApproxEdge G u v α L i`. -/
theorem katzVec_deleteEdges_singleton_le_katzApproxEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (L : ℕ) (i : V) :
    katzVec (G.deleteEdges {s(u, v)}) α i ≤ katzApproxEdge G u v α L i := by
  have hrem := katzApproxEdge_sub_katzVec_deleteEdges G huv hα hρα L i
  have hAe_nn : ∀ r w, 0 ≤ (((G.deleteEdges {s(u, v)}).adjMatrix ℝ) ^ r) i w := fun r w ↦ by
    rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
  have hnn1 : 0 ≤ katzVec G α u * ∑' k : ℕ, α ^ (k + L + 2) *
      (((G.deleteEdges {s(u, v)}).adjMatrix ℝ) ^ (k + (L + 1))) i v :=
    mul_nonneg (katzVec_pos G hα hρα u).le
      (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα.le _) (hAe_nn _ v))
  have hnn2 : 0 ≤ katzVec G α v * ∑' k : ℕ, α ^ (k + L + 2) *
      (((G.deleteEdges {s(u, v)}).adjMatrix ℝ) ^ (k + (L + 1))) i u :=
    mul_nonneg (katzVec_pos G hα hρα v).le
      (tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα.le _) (hAe_nn _ u))
  linarith

/-- Antitonicity of `katzApproxEdge` in the truncation order `L`. -/
theorem katzApproxEdge_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (i : V) :
    katzApproxEdge G u v α L₂ i ≤ katzApproxEdge G u v α L₁ i := by
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  have hterm_nn : ∀ w r, 0 ≤ (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i := fun w r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_stdBasisVec]
    refine mul_nonneg (pow_nonneg hα.le _) ?_
    rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
  have hsub : ∀ w : V,
      (∑ r ∈ Finset.Icc 0 L₁, (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i) ≤
        ∑ r ∈ Finset.Icc 0 L₂, (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i := fun w ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hL) fun r _ _ ↦
      hterm_nn w r
  rw [katzApproxEdge_def, katzApproxEdge_def]; dsimp only
  have hmul_u := mul_le_mul_of_nonneg_left (hsub v) (katzVec_pos G hα hρα u).le
  have hmul_v := mul_le_mul_of_nonneg_left (hsub u) (katzVec_pos G hα hρα v).le
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hmul_u hmul_v ⊢
  linarith

/-- Entrywise convergence of `katzApproxEdge G u v α L` to `katzVec (G.deleteEdges {s(u, v)}) α`
as `L → ∞`. -/
theorem tendsto_katzApproxEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    Tendsto (fun L ↦ katzApproxEdge G u v α L i) atTop
      (𝓝 (katzVec (G.deleteEdges {s(u, v)}) α i)) := by
  let Ae := (G.deleteEdges {s(u, v)}).adjMatrix ℝ
  have hdiff := katzVec_sub_deleteEdges_singleton_apply_unshifted G huv hα hρα i
  have htend_w : ∀ w : V,
      Tendsto (fun L ↦ ∑ r ∈ Finset.Icc 0 L, (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i) atTop
        (𝓝 (∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i w)) := fun w ↦ by
    have hsumm := summable_pow_succ_deleteEdges_apply G u v hα hρα i w
    have h1 : Tendsto (fun L ↦ ∑ r ∈ Finset.range (L + 1), α ^ (r + 1) * (Ae ^ r) i w) atTop
        (𝓝 (∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i w)) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun L ↦ ∑ r ∈ Finset.range (L + 1), α ^ (r + 1) * (Ae ^ r) i w) =
        fun L ↦ ∑ r ∈ Finset.Icc 0 L, (α ^ (r + 1) • (Ae ^ r *ᵥ stdBasisVec w)) i := by
      ext L; rw [← Icc_zero_eq_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, mulVec_stdBasisVec]
    rwa [heq] at h1
  have hlim :
      katzVec G α i -
        katzVec G α u * ∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i v -
        katzVec G α v * ∑' r : ℕ, α ^ (r + 1) * (Ae ^ r) i u =
      katzVec (G.deleteEdges {s(u, v)}) α i := by
    dsimp only [Ae] at hdiff ⊢; linarith
  rw [← hlim]
  simpa only [katzApproxEdge_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (htend_w v))).sub
      (tendsto_const_nhds.mul (htend_w u))

end EdgeUpdateAlgorithm

/-! ### 3. Computational Complexity via CSR Storage -/

section ComputationalCost

/-- The number of nonzero entries in the real adjacency matrix `G.adjMatrix ℝ` equals
`2 * G.edgeFinset.card`. -/
theorem adjMatrix_nnz_eq_two_mul_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).nnz = 2 * G.edgeFinset.card := by
  classical
  rw [Matrix.nnz_def]
  have hsupp : (G.adjMatrix ℝ).supportPattern =
      ((Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) : Set (V × V)) := by
    ext ⟨i, j⟩; simp [Matrix.mem_supportPattern_iff, SimpleGraph.adjMatrix_apply]
  rw [hsupp, Set.ncard_coe_finset, SimpleGraph.two_mul_card_edgeFinset]

/-- Arithmetic operation count (multiply + accumulate) for one CSR matrix-vector product. -/
def csrSpmvFlops {m n nnz : ℕ} (C : Matrix.CSR m n nnz ℝ) : ℕ :=
  ∑ r : Fin m, 2 * (C.rowSlice r).card

/-- Definitional unfolding of `csrSpmvFlops`. -/
theorem csrSpmvFlops_def {m n nnz : ℕ} (C : Matrix.CSR m n nnz ℝ) :
    csrSpmvFlops C = ∑ r : Fin m, 2 * (C.rowSlice r).card := rfl

/-- One CSR SpMV performs `2 * nnz` arithmetic operations. -/
theorem csrSpmvFlops_eq_two_mul_nnz {m n nnz : ℕ} (C : Matrix.CSR m n nnz ℝ) :
    csrSpmvFlops C = 2 * nnz := by
  rw [csrSpmvFlops_def, ← Finset.mul_sum, C.sum_card_rowSlice]

/-- For a simple graph `G` on `Fin n`, `csrSpmvFlops` of `(G.adjMatrix ℝ).toStrictCSR.csr` equals
`4 * G.edgeFinset.card`. -/
theorem adjMatrix_toStrictCSR_spmvFlops {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    csrSpmvFlops (G.adjMatrix ℝ).toStrictCSR.csr = 4 * G.edgeFinset.card := by
  rw [csrSpmvFlops_eq_two_mul_nnz, Matrix.toStrictCSR_nnz, adjMatrix_nnz_eq_two_mul_card_edges]
  ring

/-- `L`-iteration arithmetic operation count for the node-removal update algorithm using CSR SpMV
(`L * (csrSpmvFlops C + 2 * n)`). -/
def algNodeFlops {n nnz : ℕ} (C : Matrix.CSR n n nnz ℝ) (L : ℕ) : ℕ :=
  L * (csrSpmvFlops C + 2 * n)

/-- Definitional unfolding of `algNodeFlops`. -/
theorem algNodeFlops_def {n nnz : ℕ} (C : Matrix.CSR n n nnz ℝ) (L : ℕ) :
    algNodeFlops C L = L * (csrSpmvFlops C + 2 * n) := rfl

/-- `L`-iteration arithmetic operation count for the edge-removal update algorithm using CSR SpMV
(`L * (2 * csrSpmvFlops C + 4 * n) + 6 * L`). -/
def algEdgeFlops {n nnz : ℕ} (C : Matrix.CSR n n nnz ℝ) (L : ℕ) : ℕ :=
  L * (2 * csrSpmvFlops C + 4 * n) + 6 * L

/-- Definitional unfolding of `algEdgeFlops`. -/
theorem algEdgeFlops_def {n nnz : ℕ} (C : Matrix.CSR n n nnz ℝ) (L : ℕ) :
    algEdgeFlops C L = L * (2 * csrSpmvFlops C + 4 * n) + 6 * L := rfl

private lemma card_vert_le_two_mul_card_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ n) :
    1 ≤ G.edgeFinset.card ∧ n ≤ 2 * G.edgeFinset.card := by
  have hcard := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at hcard; omega

/-- `O(L m)` operation bound for the node-removal algorithm on a connected graph with `2 ≤ n`:
`algNodeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤ 8 * L * G.edgeFinset.card`. -/
theorem algNodeFlops_le_mul_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (L : ℕ) :
    algNodeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤ 8 * L * G.edgeFinset.card := by
  obtain ⟨_, hn2⟩ := card_vert_le_two_mul_card_edges hG hn
  rw [algNodeFlops_def, adjMatrix_toStrictCSR_spmvFlops]; nlinarith

/-- `O(L m)` operation bound for the edge-removal algorithm on a connected graph with `2 ≤ n`:
`algEdgeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤ 22 * L * G.edgeFinset.card`. -/
theorem algEdgeFlops_le_mul_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (L : ℕ) :
    algEdgeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤ 22 * L * G.edgeFinset.card := by
  obtain ⟨hm1, hn2⟩ := card_vert_le_two_mul_card_edges hG hn
  rw [algEdgeFlops_def, adjMatrix_toStrictCSR_spmvFlops]; nlinarith

/-- Simultaneous `|S|`-node removal complexity bound `O(|S| L m)`. -/
theorem card_mul_algNodeFlops_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (S : Finset (Fin n)) (L : ℕ) :
    S.card * algNodeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤
      8 * S.card * L * G.edgeFinset.card := by
  have := algNodeFlops_le_mul_card_edges G hG hn L
  calc S.card * algNodeFlops (G.adjMatrix ℝ).toStrictCSR.csr L
      ≤ S.card * (8 * L * G.edgeFinset.card) := Nat.mul_le_mul_left _ this
    _ = 8 * S.card * L * G.edgeFinset.card := by ring

/-- Simultaneous `|E|`-edge removal complexity bound `O(|E| L m)`. -/
theorem card_mul_algEdgeFlops_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (E : Finset (Sym2 (Fin n))) (L : ℕ) :
    E.card * algEdgeFlops (G.adjMatrix ℝ).toStrictCSR.csr L ≤
      22 * E.card * L * G.edgeFinset.card := by
  have := algEdgeFlops_le_mul_card_edges G hG hn L
  calc E.card * algEdgeFlops (G.adjMatrix ℝ).toStrictCSR.csr L
      ≤ E.card * (22 * L * G.edgeFinset.card) := Nat.mul_le_mul_left _ this
    _ = 22 * E.card * L * G.edgeFinset.card := by ring

end ComputationalCost

/-! ### 4. Diameter, Average Eccentricity, Conditioning, and Intersection Similarity -/

section NetworkMetricsAndConditioning

/-- Average vertex eccentricity `(1 / |V|) ∑ i, eccent i` on a finite simple graph. -/
noncomputable def avgEccentricity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ i : V, ((G.eccent i).toNat : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `avgEccentricity`. -/
theorem avgEccentricity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    avgEccentricity G = (∑ i : V, ((G.eccent i).toNat : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- `avgEccentricity G` is always nonnegative. -/
theorem avgEccentricity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ avgEccentricity G :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- In a finite connected graph, every vertex has finite eccentricity (`G.eccent i ≠ ⊤`). -/
theorem connected_eccent_ne_top {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (i : V) : G.eccent i ≠ ⊤ := by
  obtain ⟨j, hj⟩ := G.exists_edist_eq_eccent_of_finite i
  rw [← hj]
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hG i j)

/-- In a finite connected graph, `(G.eccent i).toNat` equals the supremum of `G.dist i j`. -/
theorem connected_eccent_toNat_eq_sup_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) :
    (G.eccent i).toNat = Finset.univ.sup (fun j : V ↦ G.dist i j) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := G.exists_edist_eq_eccent_of_finite i
    rw [← hj]
    exact Finset.le_sup (f := fun k : V ↦ G.dist i k) (Finset.mem_univ j)
  · exact Finset.sup_le fun j _ ↦
      ENat.toNat_le_toNat SimpleGraph.edist_le_eccent (connected_eccent_ne_top hG i)

/-- In a finite connected graph, `G.diam` equals the supremum of `G.dist p.1 p.2` over all
vertex pairs. -/
theorem connected_diam_eq_sup_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.diam = Finset.univ.sup (fun p : V × V ↦ G.dist p.1 p.2) := by
  have hne : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    rw [← huv]
    exact Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))
  · exact Finset.sup_le fun p _ ↦ SimpleGraph.dist_le_diam hed

/-- On a finite nonempty connected graph, the average eccentricity is at most the diameter. -/
theorem connected_avgEccentricity_le_diam {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.Connected) :
    avgEccentricity G ≤ (G.diam : ℝ) := by
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  have hle : ∀ i : V, (G.eccent i).toNat ≤ G.diam := fun i ↦
    ENat.toNat_le_toNat SimpleGraph.eccent_le_ediam hed
  rw [avgEccentricity_def, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ i : V, ((G.eccent i).toNat : ℝ)
      ≤ ∑ _i : V, (G.diam : ℝ) := Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hle i)
    _ = (G.diam : ℝ) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma monotone_le_limit_of_tail {x : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (hmono : ∀ m, N ≤ m → x m ≤ x (m + 1)) (htend : Tendsto x atTop (𝓝 a))
    {m : ℕ} (hm : N ≤ m) : x m ≤ a := by
  have hge : ∀ k, m ≤ k → x m ≤ x k := fun k hk ↦ by
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega)).trans (hmono k (by omega))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨m, hge⟩)

private lemma limit_le_antitone_of_tail {x : ℕ → ℝ} {a : ℝ} {N : ℕ}
    (hanti : ∀ m, N ≤ m → x (m + 1) ≤ x m) (htend : Tendsto x atTop (𝓝 a))
    {m : ℕ} (hm : N ≤ m) : a ≤ x m := by
  have hle : ∀ k, m ≤ k → x k ≤ x m := fun k hk ↦ by
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      · exact (hanti k (by omega)).trans (ih (by omega))
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨m, hle⟩)

/-- An entrywise nondecreasing sequence converging to `x_star` is norm-monotone toward `x_star`
in `EuclideanSpace ℝ V`. -/
theorem monotone_norm_sub_of_entrywise_monotone {V : Type*} [Fintype V]
    (x : ℕ → V → ℝ) (x_star : V → ℝ) (N : ℕ)
    (hmono : ∀ m, N ≤ m → ∀ i : V, x m i ≤ x (m + 1) i)
    (htend : ∀ i : V, Tendsto (fun m ↦ x m i) atTop (𝓝 (x_star i)))
    {m : ℕ} (hm : N ≤ m) :
    ‖WithLp.toLp 2 (x (m + 1) - x_star)‖ ≤ ‖WithLp.toLp 2 (x m - x_star)‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, Pi.sub_apply]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : x (m + 1) i ≤ x_star i :=
    monotone_le_limit_of_tail (fun k hk ↦ hmono k hk i) (htend i) (by omega)
  have h2 : x m i ≤ x (m + 1) i := hmono m hm i
  have hle : |x (m + 1) i - x_star i| ≤ |x m i - x_star i| := by
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]; linarith
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hle

/-- An entrywise nonincreasing sequence converging to `x_star` is norm-monotone toward `x_star`
in `EuclideanSpace ℝ V`. -/
theorem monotone_norm_sub_of_entrywise_antitone {V : Type*} [Fintype V]
    (x : ℕ → V → ℝ) (x_star : V → ℝ) (N : ℕ)
    (hanti : ∀ m, N ≤ m → ∀ i : V, x (m + 1) i ≤ x m i)
    (htend : ∀ i : V, Tendsto (fun m ↦ x m i) atTop (𝓝 (x_star i)))
    {m : ℕ} (hm : N ≤ m) :
    ‖WithLp.toLp 2 (x (m + 1) - x_star)‖ ≤ ‖WithLp.toLp 2 (x m - x_star)‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, Pi.sub_apply]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : x_star i ≤ x (m + 1) i :=
    limit_le_antitone_of_tail (fun k hk ↦ hanti k hk i) (htend i) (by omega)
  have h2 : x (m + 1) i ≤ x m i := hanti m hm i
  have hle : |x (m + 1) i - x_star i| ≤ |x m i - x_star i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hle

/-- Condition-number stopping-criterion bound: if `M` is nonsingular with `M x_star = b ≠ 0`
and `‖x (m + 1) - x_star‖ ≤ ‖x m - x_star‖` for `N ≤ m`, then for all `k > N`,
`‖x (k - 1) - x k‖ / ‖x_star‖ ≤ 2 * M.l2CondNumber * (‖M (x (k - 1)) - b‖ / ‖b‖)`. -/
theorem stopping_criterion_l2CondNumber_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : IsUnit M) {x_star b : EuclideanSpace ℝ V}
    (hMx : M.toEuclideanLin x_star = b) (hb : b ≠ 0)
    (x : ℕ → EuclideanSpace ℝ V) (N : ℕ)
    (hmono : ∀ m, N ≤ m → ‖x (m + 1) - x_star‖ ≤ ‖x m - x_star‖)
    {k : ℕ} (hk : N < k) :
    ‖x (k - 1) - x k‖ / ‖x_star‖ ≤
      2 * M.l2CondNumber * (‖M.toEuclideanLin (x (k - 1)) - b‖ / ‖b‖) := by
  have hk1 : 1 ≤ k := by omega
  have hstep : ‖x k - x_star‖ ≤ ‖x (k - 1) - x_star‖ := by
    simpa only [Nat.sub_add_cancel hk1] using hmono (k - 1) (by omega)
  have htri : ‖x (k - 1) - x k‖ ≤ 2 * ‖x_star - x (k - 1)‖ := by
    rw [show x (k - 1) - x k = (x (k - 1) - x_star) - (x k - x_star) by abel]
    calc ‖(x (k - 1) - x_star) - (x k - x_star)‖
        ≤ ‖x (k - 1) - x_star‖ + ‖x k - x_star‖ := norm_sub_le _ _
      _ ≤ ‖x (k - 1) - x_star‖ + ‖x (k - 1) - x_star‖ := add_le_add le_rfl hstep
      _ = 2 * ‖x_star - x (k - 1)‖ := by rw [norm_sub_rev x_star (x (k - 1))]; ring
  have hdiv : ‖x (k - 1) - x k‖ / ‖x_star‖ ≤ 2 * (‖x_star - x (k - 1)‖ / ‖x_star‖) := by
    simpa only [mul_div_assoc'] using div_le_div_of_nonneg_right htri (norm_nonneg x_star)
  have hcond := (Matrix.div_norm_sub_sandwich_l2CondNumber hM hMx hb (x (k - 1))).2
  rw [norm_sub_rev b _] at hcond
  nlinarith

/-- Entrywise-monotone specialization of `stopping_criterion_l2CondNumber_bound`. -/
theorem stopping_criterion_l2CondNumber_of_monotone {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : IsUnit M) {x_star b : V → ℝ}
    (hMx : M *ᵥ x_star = b) (hb : b ≠ 0) (x : ℕ → V → ℝ) (N : ℕ)
    (hmono : ∀ m, N ≤ m → ∀ i : V, x m i ≤ x (m + 1) i)
    (htend : ∀ i : V, Tendsto (fun m ↦ x m i) atTop (𝓝 (x_star i)))
    {k : ℕ} (hk : N < k) :
    ‖WithLp.toLp 2 (x (k - 1) - x k)‖ / ‖WithLp.toLp 2 x_star‖ ≤
      2 * M.l2CondNumber * (‖WithLp.toLp 2 (M *ᵥ x (k - 1) - b)‖ / ‖WithLp.toLp 2 b‖) := by
  have hlin : M.toEuclideanLin (WithLp.toLp 2 x_star) = WithLp.toLp 2 b :=
    WithLp.ofLp_injective 2 hMx
  have hb' : (WithLp.toLp 2 b : EuclideanSpace ℝ V) ≠ 0 :=
    fun h ↦ hb (congrArg (WithLp.ofLp (p := 2)) h)
  have hnorm_mono : ∀ m, N ≤ m →
      ‖(WithLp.toLp 2 (x (m + 1)) : EuclideanSpace ℝ V) - WithLp.toLp 2 x_star‖ ≤
        ‖(WithLp.toLp 2 (x m) : EuclideanSpace ℝ V) - WithLp.toLp 2 x_star‖ := fun m hm ↦ by
    simpa only [← toLp_sub] using
      monotone_norm_sub_of_entrywise_monotone x x_star N hmono htend hm
  have hres : M.toEuclideanLin (WithLp.toLp 2 (x (k - 1))) - WithLp.toLp 2 b =
      WithLp.toLp 2 (M *ᵥ x (k - 1) - b) := rfl
  rw [← hres, toLp_sub]
  exact stopping_criterion_l2CondNumber_bound hM hlin hb' (fun m ↦ WithLp.toLp 2 (x m))
    N hnorm_mono hk

/-- Entrywise-antitone specialization of `stopping_criterion_l2CondNumber_bound`. -/
theorem stopping_criterion_l2CondNumber_of_antitone {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hM : IsUnit M) {x_star b : V → ℝ}
    (hMx : M *ᵥ x_star = b) (hb : b ≠ 0) (x : ℕ → V → ℝ) (N : ℕ)
    (hanti : ∀ m, N ≤ m → ∀ i : V, x (m + 1) i ≤ x m i)
    (htend : ∀ i : V, Tendsto (fun m ↦ x m i) atTop (𝓝 (x_star i)))
    {k : ℕ} (hk : N < k) :
    ‖WithLp.toLp 2 (x (k - 1) - x k)‖ / ‖WithLp.toLp 2 x_star‖ ≤
      2 * M.l2CondNumber * (‖WithLp.toLp 2 (M *ᵥ x (k - 1) - b)‖ / ‖WithLp.toLp 2 b‖) := by
  have hlin : M.toEuclideanLin (WithLp.toLp 2 x_star) = WithLp.toLp 2 b :=
    WithLp.ofLp_injective 2 hMx
  have hb' : (WithLp.toLp 2 b : EuclideanSpace ℝ V) ≠ 0 :=
    fun h ↦ hb (congrArg (WithLp.ofLp (p := 2)) h)
  have hnorm_mono : ∀ m, N ≤ m →
      ‖(WithLp.toLp 2 (x (m + 1)) : EuclideanSpace ℝ V) - WithLp.toLp 2 x_star‖ ≤
        ‖(WithLp.toLp 2 (x m) : EuclideanSpace ℝ V) - WithLp.toLp 2 x_star‖ := fun m hm ↦ by
    simpa only [← toLp_sub] using
      monotone_norm_sub_of_entrywise_antitone x x_star N hanti htend hm
  have hres : M.toEuclideanLin (WithLp.toLp 2 (x (k - 1))) - WithLp.toLp 2 b =
      WithLp.toLp 2 (M *ᵥ x (k - 1) - b) := rfl
  rw [← hres, toLp_sub]
  exact stopping_criterion_l2CondNumber_bound hM hlin hb' (fun m ↦ WithLp.toLp 2 (x m))
    N hnorm_mono hk

private lemma onesVec_ne_zero {V : Type*} [Nonempty V] : onesVec V ≠ 0 := fun h ↦ by
  have h1 := congrFun h (Classical.arbitrary V); simp at h1

/-- Application of the conditioning stopping-criterion bound to `katzApproxNode` on
`deleteNodes G {w}`. -/
theorem katzApproxNode_stopping_criterion_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {k : ℕ} (hk : 0 < k) :
    let Mw : Matrix V V ℝ := (1 : Matrix V V ℝ) - α • (deleteNodes G {w}).adjMatrix ℝ
    ‖WithLp.toLp 2 (katzApproxNode G w α (k - 1) - katzApproxNode G w α k)‖ /
        ‖WithLp.toLp 2 (katzVec (deleteNodes G {w}) α)‖ ≤
      2 * Mw.l2CondNumber *
        (‖WithLp.toLp 2 (Mw *ᵥ katzApproxNode G w α (k - 1) - onesVec V)‖ /
          ‖WithLp.toLp 2 (onesVec V)‖) :=
  stopping_criterion_l2CondNumber_of_antitone
    (isUnit_one_sub_smul_adjMatrix_of_le (deleteNodes_le G {w}) hα hρα)
    (one_sub_smul_adjMatrix_mulVec_katzVec_of_le (deleteNodes_le G {w}) hα hρα)
    onesVec_ne_zero (fun L ↦ katzApproxNode G w α L) 0
    (fun m _ i ↦ katzApproxNode_antitone G w hα hρα (Nat.le_succ m) i)
    (fun i ↦ tendsto_katzApproxNode G w hα hρα i) hk

/-- Application of the conditioning stopping-criterion bound to `katzApproxEdge` on
`G.deleteEdges {s(u, v)}`. -/
theorem katzApproxEdge_stopping_criterion_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {k : ℕ} (hk : 0 < k) :
    let Me : Matrix V V ℝ := (1 : Matrix V V ℝ) - α • (G.deleteEdges {s(u, v)}).adjMatrix ℝ
    ‖WithLp.toLp 2 (katzApproxEdge G u v α (k - 1) - katzApproxEdge G u v α k)‖ /
        ‖WithLp.toLp 2 (katzVec (G.deleteEdges {s(u, v)}) α)‖ ≤
      2 * Me.l2CondNumber *
        (‖WithLp.toLp 2 (Me *ᵥ katzApproxEdge G u v α (k - 1) - onesVec V)‖ /
          ‖WithLp.toLp 2 (onesVec V)‖) :=
  stopping_criterion_l2CondNumber_of_antitone
    (isUnit_one_sub_smul_adjMatrix_of_le (G.deleteEdges_le _) hα hρα)
    (one_sub_smul_adjMatrix_mulVec_katzVec_of_le (G.deleteEdges_le _) hα hρα)
    onesVec_ne_zero (fun L ↦ katzApproxEdge G u v α L) 0
    (fun m _ i ↦ katzApproxEdge_antitone G u v hα hρα (Nat.le_succ m) i)
    (fun i ↦ tendsto_katzApproxEdge G huv hα hρα i) hk

/-- Truncated Katz series on `G` satisfies the conditioning stopping-criterion bound for
`M = I - α A`. -/
theorem katzSeries_stopping_criterion_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {k : ℕ} (hk : 0 < k) :
    let M : Matrix V V ℝ := (1 : Matrix V V ℝ) - α • G.adjMatrix ℝ
    let x : ℕ → V → ℝ := fun L ↦ ∑ r ∈ Finset.range L, α ^ r • ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V)
    ‖WithLp.toLp 2 (x (k - 1) - x k)‖ / ‖WithLp.toLp 2 (katzVec G α)‖ ≤
      2 * M.l2CondNumber *
        (‖WithLp.toLp 2 (M *ᵥ x (k - 1) - onesVec V)‖ / ‖WithLp.toLp 2 (onesVec V)‖) := by
  let x : ℕ → V → ℝ := fun L ↦ ∑ r ∈ Finset.range L, α ^ r • ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V)
  have hmono : ∀ m, 0 ≤ m → ∀ i : V, x m i ≤ x (m + 1) i := fun m _ i ↦ by
    simp only [x, Finset.sum_apply, Finset.sum_range_succ, Pi.smul_apply, smul_eq_mul,
      le_add_iff_nonneg_right]
    refine mul_nonneg (pow_nonneg hα.le m) ?_
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [adjMatrix_pow_apply_eq_card_walks]; exact Nat.cast_nonneg _
  have htend : ∀ i : V, Tendsto (fun m ↦ x m i) atTop (𝓝 (katzVec G α i)) := fun i ↦ by
    have hsum := Pi.hasSum.mp (hasSum_katzVec G hα hρα) i
    simpa only [x, Finset.sum_apply] using hsum.tendsto_sum_nat
  exact stopping_criterion_l2CondNumber_of_monotone
    (isUnit_one_sub_smul_adjMatrix G hα hρα)
    (one_sub_smul_adjMatrix_mulVec_katzVec G hα hρα) onesVec_ne_zero x 0 hmono htend hk

end NetworkMetricsAndConditioning

/-! ### 5. Intersection Similarity (`isim_p`) -/

section IntersectionSimilarity

/-- Prefix set `{β 0, ..., β (i - 1)}` of length at most `i` from a ranking function `β`. -/
def rankingPrefix {α : Type*} [DecidableEq α] (β : ℕ → α) (i : ℕ) : Finset α :=
  (Finset.range i).image β

/-- Definitional unfolding of `rankingPrefix`. -/
theorem rankingPrefix_def {α : Type*} [DecidableEq α] (β : ℕ → α) (i : ℕ) :
    rankingPrefix β i = (Finset.range i).image β := rfl

/-- Empty prefix at `i = 0`. -/
@[simp] theorem rankingPrefix_zero {α : Type*} [DecidableEq α] (β : ℕ → α) :
    rankingPrefix β 0 = ∅ := by simp [rankingPrefix_def]

/-- Inductive step `rankingPrefix β (i + 1) = insert (β i) (rankingPrefix β i)`. -/
@[simp] theorem rankingPrefix_succ {α : Type*} [DecidableEq α] (β : ℕ → α) (i : ℕ) :
    rankingPrefix β (i + 1) = insert (β i) (rankingPrefix β i) := by
  simp [rankingPrefix_def, Finset.range_add_one]

/-- Monotonicity of `rankingPrefix` in the prefix length. -/
theorem rankingPrefix_mono {α : Type*} [DecidableEq α] (β : ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    rankingPrefix β i ⊆ rankingPrefix β j :=
  Finset.image_subset_image (Finset.range_mono hij)

/-- Cardinality of `rankingPrefix β i` is at most `i`. -/
theorem card_rankingPrefix_le {α : Type*} [DecidableEq α] (β : ℕ → α) (i : ℕ) :
    (rankingPrefix β i).card ≤ i :=
  Finset.card_image_le.trans_eq (Finset.card_range i)

/-- Cardinality of `rankingPrefix β i` equals `i` when `β` is injective on `Finset.range i`. -/
theorem card_rankingPrefix_eq_of_injOn {α : Type*} [DecidableEq α] {β : ℕ → α} {i : ℕ}
    (hβ : Set.InjOn β (Finset.range i)) : (rankingPrefix β i).card = i := by
  rw [rankingPrefix_def, Finset.card_image_of_injOn hβ, Finset.card_range]

/-- Intersection similarity `isim_p(β, γ)` comparing top-`p` ranking prefixes via normalized
symmetric differences. -/
noncomputable def intersectionSimilarity {α : Type*} [DecidableEq α] (p : ℕ)
    (β γ : ℕ → α) : ℝ :=
  (∑ i ∈ Finset.Icc 1 p,
    ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ))) / (p : ℝ)

/-- Definitional unfolding of `intersectionSimilarity`. -/
theorem intersectionSimilarity_def {α : Type*} [DecidableEq α] (p : ℕ) (β γ : ℕ → α) :
    intersectionSimilarity p β γ = (∑ i ∈ Finset.Icc 1 p,
      ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ))) /
        (p : ℝ) :=
  rfl

/-- `intersectionSimilarity` is always nonnegative. -/
theorem intersectionSimilarity_nonneg {α : Type*} [DecidableEq α] (p : ℕ) (β γ : ℕ → α) :
    0 ≤ intersectionSimilarity p β γ := by
  rw [intersectionSimilarity_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
    (Nat.cast_nonneg _)

private lemma isim_term_le_one {α : Type*} [DecidableEq α] (β γ : ℕ → α) {i : ℕ} (hi : 1 ≤ i) :
    ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ)) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hsub : symmDiff (rankingPrefix β i) (rankingPrefix γ i) ⊆
      rankingPrefix β i ∪ rankingPrefix γ i := fun x hx ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto
  exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (card_rankingPrefix_le β i) (card_rankingPrefix_le γ i)) |>.trans_eq (by ring)

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdisj : Disjoint (symmDiff A B) (A ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_inter] at h1 h2; tauto
  have hunion : symmDiff A B ∪ (A ∩ B) = A ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
  have h1 : (symmDiff A B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2 := Finset.card_union_add_card_inter A B; omega

/-- `intersectionSimilarity` is always at most `1`. -/
theorem intersectionSimilarity_le_one {α : Type*} [DecidableEq α] (p : ℕ) (β γ : ℕ → α) :
    intersectionSimilarity p β γ ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [intersectionSimilarity_def]
  · rw [intersectionSimilarity_def, div_le_one (Nat.cast_pos.mpr hp)]
    calc ∑ i ∈ Finset.Icc 1 p,
          ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ))
        ≤ ∑ _i ∈ Finset.Icc 1 p, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ isim_term_le_one β γ (Finset.mem_Icc.mp hi).1
      _ = (p : ℝ) := by simp [Nat.card_Icc]

/-- Self-similarity vanishes: `intersectionSimilarity p β β = 0`. -/
@[simp] theorem intersectionSimilarity_self {α : Type*} [DecidableEq α] (p : ℕ) (β : ℕ → α) :
    intersectionSimilarity p β β = 0 := by simp [intersectionSimilarity_def]

/-- Symmetry of `intersectionSimilarity`. -/
theorem intersectionSimilarity_symm {α : Type*} [DecidableEq α] (p : ℕ) (β γ : ℕ → α) :
    intersectionSimilarity p β γ = intersectionSimilarity p γ β := by
  simp only [intersectionSimilarity_def, symmDiff_comm]

/-- Triangle inequality for `intersectionSimilarity`. -/
theorem intersectionSimilarity_triangle {α : Type*} [DecidableEq α] (p : ℕ) (β γ δ : ℕ → α) :
    intersectionSimilarity p β δ ≤
      intersectionSimilarity p β γ + intersectionSimilarity p γ δ := by
  rw [intersectionSimilarity_def, intersectionSimilarity_def, intersectionSimilarity_def,
    ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) (Nat.cast_nonneg p)
  have hi_pos : (0 : ℝ) < 2 * (i : ℝ) := by have : 1 ≤ i := (Finset.mem_Icc.mp hi).1; positivity
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hi_pos.le
  have hsub : symmDiff (rankingPrefix β i) (rankingPrefix δ i) ⊆
      symmDiff (rankingPrefix β i) (rankingPrefix γ i) ∪
        symmDiff (rankingPrefix γ i) (rankingPrefix δ i) := fun x hx ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma sdiff_rankingPrefix_succ_eq_singleton {α : Type*} [DecidableEq α] {f : ℕ → α}
    {p k : ℕ} (hk : k < p) (hf : Set.InjOn f (Finset.range p)) :
    rankingPrefix f (k + 1) \ rankingPrefix f k = {f k} := by
  have hnot : f k ∉ rankingPrefix f k := fun hmem ↦ by
    rw [rankingPrefix_def, Finset.mem_image] at hmem
    obtain ⟨j, hj, hj_eq⟩ := hmem
    have hjk : j = k := hf (Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((Finset.mem_range.mp hj).trans hk))) (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hj_eq
    have := Finset.mem_range.mp hj; omega
  ext x; simp only [Finset.mem_sdiff, rankingPrefix_succ, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right hnx, fun h ↦ ⟨Or.inl h, h ▸ hnot⟩⟩

/-- Characterization of `intersectionSimilarity p β γ = 0` on injective ranking prefixes. -/
theorem intersectionSimilarity_eq_zero_iff {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p)
    {β γ : ℕ → α} (hβ : Set.InjOn β (Finset.range p)) (hγ : Set.InjOn γ (Finset.range p)) :
    intersectionSimilarity p β γ = 0 ↔ ∀ k < p, β k = γ k := by
  constructor
  · intro h0
    rw [intersectionSimilarity_def, div_eq_zero_iff] at h0
    have hsum0 : ∑ i ∈ Finset.Icc 1 p,
        ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ)) = 0 :=
      h0.resolve_right (Nat.cast_ne_zero.mpr hp.ne')
    have hpref : ∀ i ∈ Finset.Icc 1 p, rankingPrefix β i = rankingPrefix γ i := fun i hi ↦ by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        div_nonneg (Nat.cast_nonneg _) (by positivity)).mp hsum0 i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [div_eq_zero_iff] at hterm0
      exact symmDiff_eq_bot.mp (Finset.card_eq_zero.mp
        (Nat.cast_eq_zero.mp (hterm0.resolve_right (by positivity))))
    intro k hk
    have hsucc := hpref (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
    have hkpref : rankingPrefix β k = rankingPrefix γ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · exact hpref k (Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩)
    exact Finset.singleton_injective (by
      rw [← sdiff_rankingPrefix_succ_eq_singleton hk hβ,
        ← sdiff_rankingPrefix_succ_eq_singleton hk hγ, hsucc, hkpref])
  · intro hall
    rw [intersectionSimilarity_def, div_eq_zero_iff]
    refine Or.inl (Finset.sum_eq_zero fun i hi ↦ ?_)
    have heq : rankingPrefix β i = rankingPrefix γ i := by
      rw [rankingPrefix_def, rankingPrefix_def]
      exact Finset.image_congr fun k hk ↦ hall k ((Finset.mem_range.mp hk).trans_le
        (Finset.mem_Icc.mp hi).2)
    simp [heq]

/-- Characterization of `intersectionSimilarity p β γ = 1` on injective ranking prefixes. -/
theorem intersectionSimilarity_eq_one_iff {α : Type*} [DecidableEq α] {p : ℕ} (hp : 0 < p)
    {β γ : ℕ → α} (hβ : Set.InjOn β (Finset.range p)) (hγ : Set.InjOn γ (Finset.range p)) :
    intersectionSimilarity p β γ = 1 ↔ Disjoint (rankingPrefix β p) (rankingPrefix γ p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  constructor
  · intro h1
    rw [intersectionSimilarity_def, div_eq_one_iff_eq hp_pos.ne'] at h1
    have hsum0 : ∑ i ∈ Finset.Icc 1 p,
        (1 - ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) /
          (2 * (i : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        Nat.add_sub_cancel, h1, sub_self]
    have hp_term := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      sub_nonneg.mpr (isim_term_le_one β γ (Finset.mem_Icc.mp hi).1)).mp hsum0 p
      (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)
    have hcard : (symmDiff (rankingPrefix β p) (rankingPrefix γ p)).card = 2 * p := by
      have hdiv : ((symmDiff (rankingPrefix β p) (rankingPrefix γ p)).card : ℝ) /
          (2 * (p : ℝ)) = 1 := by linarith
      rw [div_eq_one_iff_eq (by positivity)] at hdiv; exact_mod_cast hdiv
    have hinter := card_symmDiff_add_two_mul_inter (rankingPrefix β p) (rankingPrefix γ p)
    have hb_le := card_rankingPrefix_le β p; have hg_le := card_rankingPrefix_le γ p
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  · intro hdisj
    rw [intersectionSimilarity_def, div_eq_one_iff_eq hp_pos.ne']
    have hterm1 : ∀ i ∈ Finset.Icc 1 p,
        ((symmDiff (rankingPrefix β i) (rankingPrefix γ i)).card : ℝ) / (2 * (i : ℝ)) = 1 := by
      intro i hi
      obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
      have hinter_i := Finset.disjoint_iff_inter_eq_empty.mp
        (hdisj.mono (rankingPrefix_mono β hip) (rankingPrefix_mono γ hip))
      have hcard_i := card_symmDiff_add_two_mul_inter (rankingPrefix β i) (rankingPrefix γ i)
      rw [hinter_i, Finset.card_empty, mul_zero, add_zero,
        card_rankingPrefix_eq_of_injOn (hβ.mono (Finset.range_mono hip)),
        card_rankingPrefix_eq_of_injOn (hγ.mono (Finset.range_mono hip))] at hcard_i
      rw [div_eq_one_iff_eq (by positivity)]; exact_mod_cast hcard_i.trans (by ring)
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel]

end IntersectionSimilarity

/-! ### 6. Five-Vertex Benchmark Network Witnesses -/

section ToyGraphWitnesses

/-- The real adjacency matrix of `toyGraph` has `16` nonzero entries. -/
theorem toyGraph_adjMatrix_nnz_eq : (toyGraph.adjMatrix ℝ).nnz = 16 := by
  rw [adjMatrix_nnz_eq_two_mul_card_edges, show toyGraph.edgeFinset.card = 8 by decide]

private lemma toyGraph_dist_hub_le (u : Fin 5) : toyGraph.dist u 4 ≤ 1 := by
  fin_cases u <;> first
    | exact le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr (by decide))
    | simp

private lemma toyGraph_dist_le_two (u v : Fin 5) : toyGraph.dist u v ≤ 2 := by
  calc toyGraph.dist u v ≤ toyGraph.dist u 4 + toyGraph.dist 4 v := toyGraph_connected.dist_triangle
    _ = toyGraph.dist u 4 + toyGraph.dist v 4 := by rw [SimpleGraph.dist_comm (u := 4)]
    _ ≤ 1 + 1 := Nat.add_le_add (toyGraph_dist_hub_le u) (toyGraph_dist_hub_le v)

private lemma toyGraph_dist_eq_two_of_opp {u v : Fin 5} (hne : u ≠ v) (hnadj : ¬ toyGraph.Adj u v) :
    toyGraph.dist u v = 2 :=
  le_antisymm (toyGraph_dist_le_two u v)
    (toyGraph_connected.one_lt_dist_of_ne_of_not_adj hne hnadj)

/-- The diameter of `toyGraph` equals `2`. -/
theorem toyGraph_diam_eq : toyGraph.diam = 2 := by
  rw [connected_diam_eq_sup_dist toyGraph_connected]
  refine le_antisymm (Finset.sup_le fun p _ ↦ toyGraph_dist_le_two p.1 p.2) ?_
  have h02 : toyGraph.dist 0 2 = 2 := toyGraph_dist_eq_two_of_opp (by decide) (by decide)
  rw [← h02]
  exact Finset.le_sup (f := fun p : Fin 5 × Fin 5 ↦ toyGraph.dist p.1 p.2) (Finset.mem_univ (0, 2))

private lemma toyGraph_eccent_hub : (toyGraph.eccent 4).toNat = 1 := by
  rw [connected_eccent_toNat_eq_sup_dist toyGraph_connected]
  refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
  · rw [SimpleGraph.dist_comm]; exact toyGraph_dist_hub_le j
  · have h40 : toyGraph.dist 4 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
    rw [← h40]; exact Finset.le_sup (f := fun j : Fin 5 ↦ toyGraph.dist 4 j) (Finset.mem_univ 0)

private lemma toyGraph_eccent_rim_eq_two {i : Fin 5} (hi : i ≠ 4) :
    (toyGraph.eccent i).toNat = 2 := by
  rw [connected_eccent_toNat_eq_sup_dist toyGraph_connected]
  refine le_antisymm (Finset.sup_le fun j _ ↦ toyGraph_dist_le_two i j) ?_
  fin_cases i
  · rw [← toyGraph_dist_eq_two_of_opp (u := 0) (v := 2) (by decide) (by decide)]
    exact Finset.le_sup (f := fun j : Fin 5 ↦ toyGraph.dist 0 j) (Finset.mem_univ 2)
  · rw [← toyGraph_dist_eq_two_of_opp (u := 1) (v := 3) (by decide) (by decide)]
    exact Finset.le_sup (f := fun j : Fin 5 ↦ toyGraph.dist 1 j) (Finset.mem_univ 3)
  · rw [← toyGraph_dist_eq_two_of_opp (u := 2) (v := 0) (by decide) (by decide)]
    exact Finset.le_sup (f := fun j : Fin 5 ↦ toyGraph.dist 2 j) (Finset.mem_univ 0)
  · rw [← toyGraph_dist_eq_two_of_opp (u := 3) (v := 1) (by decide) (by decide)]
    exact Finset.le_sup (f := fun j : Fin 5 ↦ toyGraph.dist 3 j) (Finset.mem_univ 1)
  · exact (hi rfl).elim

/-- The average eccentricity of `toyGraph` equals `9 / 5` (four rim vertices of eccentricity `2`
and one hub vertex of eccentricity `1`). -/
theorem toyGraph_avgEccentricity : avgEccentricity toyGraph = 9 / 5 := by
  rw [avgEccentricity_def, Fintype.card_fin, Fin.sum_univ_five,
    toyGraph_eccent_rim_eq_two (by decide), toyGraph_eccent_rim_eq_two (by decide),
    toyGraph_eccent_rim_eq_two (by decide), toyGraph_eccent_rim_eq_two (by decide),
    toyGraph_eccent_hub]
  norm_num

/-- Joint benchmark witness on `toyGraph` combining `algNodeRun`, CSR operation bounds,
and `intersectionSimilarity`. -/
theorem algNodeRun_toyGraph_witness :
    let α : ℝ := 0.1
    let res1 := algNodeRun toyGraph 4 α 1 5
    let res3 := algNodeRun toyGraph 4 α 0 3
    let C := (toyGraph.adjMatrix ℝ).toStrictCSR.csr
    let β : ℕ → Fin 5 := fun k ↦ ![4, 0, 1, 2, 3] ⟨min k 4, by omega⟩
    let γ : ℕ → Fin 5 := fun k ↦ ![4, 1, 0, 2, 3] ⟨min k 4, by omega⟩
    res1.2 = 1 ∧ res1.1 = katzApproxNode toyGraph 4 α 1 ∧
      res3.2 = 3 ∧ res3.1 = katzApproxNode toyGraph 4 α 3 ∧
      (∀ i, katzVec (deleteNodes toyGraph {4}) α i ≤ res3.1 i) ∧
      algNodeFlops C 3 ≤ 8 * 3 * toyGraph.edgeFinset.card ∧
      algEdgeFlops C 3 ≤ 22 * 3 * toyGraph.edgeFinset.card ∧
      intersectionSimilarity 3 β γ = 1 / 6 := by
  dsimp only
  obtain ⟨hα, hρα⟩ := toyGraph_damping_valid
  have hfpw1 : fpwVec toyGraph 4 1 = fun i : Fin 5 ↦ if i = 4 then 0 else 1 := by
    have hadj4 : ∀ i : Fin 5, toyGraph.Adj i 4 ↔ i ≠ 4 := fun i ↦ by fin_cases i <;> decide
    rw [fpwVec_one_eq_adjMatrix_mulVec]; ext i
    rw [mulVec_stdBasisVec, SimpleGraph.adjMatrix_apply, if_congr (hadj4 i) rfl rfl]
    by_cases hi : i = 4 <;> simp [hi]
  have hfpw2 : fpwVec toyGraph 4 2 = fun i : Fin 5 ↦ if i = 4 then 0 else 2 := by
    rw [fpwVec_succ_eq_update, hfpw1]; ext i
    by_cases hi : i = 4
    · subst hi; simp [Function.update_self]
    · have hsum : (toyGraph.adjMatrix ℝ *ᵥ fun x ↦ if x = 4 then 0 else 1) i =
          ((Finset.univ.filter fun x : Fin 5 ↦ toyGraph.Adj i x ∧ x ≠ 4).card : ℝ) := by
        rw [Matrix.mulVec, dotProduct, Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [SimpleGraph.adjMatrix_apply]
        by_cases h1 : toyGraph.Adj i x <;> by_cases h2 : x = 4 <;> simp [h1, h2]
      have hcard : (Finset.univ.filter fun x : Fin 5 ↦ toyGraph.Adj i x ∧ x ≠ 4).card = 2 := by
        fin_cases i <;> first | exact (hi rfl).elim | decide
      rw [Function.update_of_ne hi, hsum, hcard, ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      norm_num
  have hnorm1 : ‖WithLp.toLp 2 ((0.1 : ℝ) ^ 1 • fpwVec toyGraph 4 1)‖ = 0.2 := by
    rw [pow_one, toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα, EuclideanSpace.norm_eq,
      Fin.sum_univ_five, hfpw1]
    norm_num [Real.norm_eq_abs]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hnorm2 : ‖WithLp.toLp 2 ((0.1 : ℝ) ^ 2 • fpwVec toyGraph 4 2)‖ = 0.04 := by
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hα 2), EuclideanSpace.norm_eq,
      Fin.sum_univ_five, hfpw2]
    norm_num [Real.norm_eq_abs]
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hx_pos : 0 < ‖WithLp.toLp 2 (katzVec toyGraph (0.1 : ℝ))‖ :=
    norm_toLp_katzVec_pos toyGraph hα hρα
  have hx4_le : katzVec toyGraph (0.1 : ℝ) 4 ≤ ‖WithLp.toLp 2 (katzVec toyGraph (0.1 : ℝ))‖ := by
    have h4 : katzVec toyGraph (0.1 : ℝ) 4 ^ 2 ≤
        ∑ i : Fin 5, ‖katzVec toyGraph (0.1 : ℝ) i‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
        (f := fun i : Fin 5 ↦ ‖katzVec toyGraph (0.1 : ℝ) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (4 : Fin 5))
    rw [EuclideanSpace.norm_eq]
    simpa [Real.sqrt_sq (katzVec_pos toyGraph hα hρα 4).le] using Real.sqrt_le_sqrt h4
  have hres1_le : katzVec toyGraph (0.1 : ℝ) 4 *
      ‖WithLp.toLp 2 ((0.1 : ℝ) ^ 1 • fpwVec toyGraph 4 1)‖ /
      ‖WithLp.toLp 2 (katzVec toyGraph (0.1 : ℝ))‖ ≤ 1 := by
    rw [hnorm1, div_le_one hx_pos]; nlinarith
  have hres1_eq : algNodeRun toyGraph 4 (0.1 : ℝ) 1 5 = (katzApproxNode toyGraph 4 0.1 1, 1) := by
    have hq1 : (0.1 : ℝ) • (toyGraph.adjMatrix ℝ *ᵥ stdBasisVec 4) =
        (0.1 : ℝ) ^ 1 • fpwVec toyGraph 4 1 := by
      rw [pow_one, fpwVec_one_eq_adjMatrix_mulVec]
    have hx1 : katzVec toyGraph 0.1 - katzVec toyGraph 0.1 4 •
        ((0.1 : ℝ) ^ 1 • fpwVec toyGraph 4 1) = katzApproxNodeRaw toyGraph 4 0.1 1 := by
      ext i; simp [katzApproxNodeRaw_def]
    have hloop :
        algNodeLoop toyGraph 4 0.1 1 5 1 ((0.1 : ℝ) • (toyGraph.adjMatrix ℝ *ᵥ stdBasisVec 4))
          (katzVec toyGraph 0.1 - katzVec toyGraph 0.1 4 •
            ((0.1 : ℝ) • (toyGraph.adjMatrix ℝ *ᵥ stdBasisVec 4))) =
        algNodeLoop toyGraph 4 0.1 1 5 1 ((0.1 : ℝ) ^ 1 • fpwVec toyGraph 4 1)
          (katzApproxNodeRaw toyGraph 4 0.1 1) := by rw [hq1, hx1]
    dsimp only [algNodeRun]
    rw [hloop, algNodeLoop, dite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
      update_katzApproxNodeRaw_eq]
  have hinv3 := algNodeRun_eq_katzApproxNode toyGraph 4 (0.1 : ℝ) 0 3
  have hres3_L : (algNodeRun toyGraph 4 (0.1 : ℝ) 0 3).2 = 3 := by
    rcases hinv3 with ⟨hge1, hle3, -, hlt⟩
    by_contra hne
    have hlt3 : (algNodeRun toyGraph 4 (0.1 : ℝ) 0 3).2 < 3 := by omega
    have hle0 := hlt hlt3
    have hx4_pos := katzVec_pos toyGraph hα hρα 4
    interval_cases hL : (algNodeRun toyGraph 4 (0.1 : ℝ) 0 3).2
    · rw [hnorm1] at hle0
      have : 0 < katzVec toyGraph 0.1 4 * 0.2 / ‖WithLp.toLp 2 (katzVec toyGraph 0.1)‖ :=
        div_pos (mul_pos hx4_pos (by norm_num)) hx_pos
      linarith
    · rw [hnorm2] at hle0
      have : 0 < katzVec toyGraph 0.1 4 * 0.04 / ‖WithLp.toLp 2 (katzVec toyGraph 0.1)‖ :=
        div_pos (mul_pos hx4_pos (by norm_num)) hx_pos
      linarith
  have hisim :
      intersectionSimilarity 3 (fun k ↦ ![4, 0, 1, 2, 3] ⟨min k 4, by omega⟩)
        (fun k ↦ ![4, 1, 0, 2, 3] ⟨min k 4, by omega⟩) = 1 / 6 := by
    rw [intersectionSimilarity_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : symmDiff (rankingPrefix (fun k ↦ ![4, 0, 1, 2, 3] ⟨min k 4, by omega⟩) 1)
        (rankingPrefix (fun k ↦ ![4, 1, 0, 2, 3] ⟨min k 4, by omega⟩) 1) = ∅ := by decide
    have h2 : symmDiff (rankingPrefix (fun k ↦ ![4, 0, 1, 2, 3] ⟨min k 4, by omega⟩) 2)
        (rankingPrefix (fun k ↦ ![4, 1, 0, 2, 3] ⟨min k 4, by omega⟩) 2) = {0, 1} := by decide
    have h3 : symmDiff (rankingPrefix (fun k ↦ ![4, 0, 1, 2, 3] ⟨min k 4, by omega⟩) 3)
        (rankingPrefix (fun k ↦ ![4, 1, 0, 2, 3] ⟨min k 4, by omega⟩) 3) = ∅ := by decide
    rw [h1, h2, h3]; norm_num
  refine ⟨by simp [hres1_eq], by simp [hres1_eq], hres3_L,
    by rw [hinv3.2.2.1, hres3_L], fun i ↦ ?_,
    algNodeFlops_le_mul_card_edges toyGraph toyGraph_connected (by decide) 3,
    algEdgeFlops_le_mul_card_edges toyGraph toyGraph_connected (by decide) 3, hisim⟩
  rw [hinv3.2.2.1, hres3_L]
  exact katzVec_deleteNodes_singleton_le_katzApproxNode toyGraph 4 hα hρα 3 i

end ToyGraphWitnesses

end Papers.arxiv_2411_19560
