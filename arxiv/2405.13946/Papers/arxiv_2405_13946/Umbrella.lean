module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Papers.arxiv_2405_13946.TensorNetwork
public import Papers.arxiv_2405_13946.CodedScheme
public import Papers.arxiv_2405_13946.NetworkSlicing
public import Papers.arxiv_2405_13946.DiagramExamples
public import Papers.arxiv_2405_13946.TwoNodeCode
public import Papers.arxiv_2405_13946.MatrixCodes
public import Papers.arxiv_2405_13946.HyperedgeCode
public import Papers.arxiv_2405_13946.HyperedgeComparison
import Mathlib.Tactic.FinCases

/-!
# Coded Computing Meets Quantum Circuit Simulation: Coded Parallel Tensor Network Contraction

Lean 4 formalization of Jin Lee, Sofía González-García, Zheng Zhang, and Haewon Jeong,
*"Coded Computing Meets Quantum Circuit Simulation: Coded Parallel Tensor Network Contraction
Algorithm"* (`arXiv:2405.13946v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2405_13946`.

## Module overview

* `Papers.arxiv_2405_13946.TensorNetwork`: Mixed-radix slice indexing (`SliceIndex`, `numSlices`,
  `prefixProd`), hypergraph tensor networks (`TensorNetworkTopology`) with open/closed edges,
  2-node edges and hyperedges, edge adjacency, contraction (`contract`), topological contraction
  cost (`contractionCost`), sliced residual topologies (`sliceTopology`), `FactoredSlicedNetwork`,
  and `EncodedWorkerNetwork`.
* `Papers.arxiv_2405_13946.CodedScheme`: Master-worker `DistributedCodingScheme`, $f$-resilience
  (`IsResilient`), naive replication sharpness (`N * (f + 1)`), Lagrange polynomial coding
  (`polyCodeResilientNumber`, `singleCoeffPolyCodingScheme`, `sumCoeffPolyCodingScheme`), and
  coding gain (`codingGain`).
* `Papers.arxiv_2405_13946.NetworkSlicing`: Exact factorization of `G.contract` along $n$
  pairwise non-adjacent closed edges (`toFactoredSlicedNetwork`), realization of uncoded and
  linearly encoded workers on `G.sliceTopology`, contraction-cost monotonicity and strict
  reduction, and regular/PEPS master-node encoding complexity bounds ($L^k < L^{m(k-1)+1}$,
  $L^4 < L^7$).
* `Papers.arxiv_2405_13946.DiagramExamples`: Concrete network contractions, sequential
  contraction-order invariance on the triangle network, 3-node hyperedge contraction, and the
  7-node sample network slicing and remainder factorization.
* `Papers.arxiv_2405_13946.TwoNodeCode`: The 2-node polynomial coding scheme, degree bound
  $2(\prod_{i=1}^n L_i - 1)$, single-coefficient extraction at degree $\prod_{i=1}^n L_i - 1$,
  $f$-resilient threshold $f + 2\prod_{i=1}^n L_i - 1$, coding gain
  $(\prod_{i=1}^n L_i - 1)(f - 1)$, and per-worker realization on `G.sliceTopology`.
* `Papers.arxiv_2405_13946.MatrixCodes`: Uniform-dimension 2-node specialization ($L_i = L > 2$),
  the `(4, 3)` two-edge illustration, MatDot single-edge specialization, open-edge Polynomial code
  ($pq + f$ workers, gain $(pq - 1)f$), and $(n + 1)$-matrix chain selective non-adjacent slicing.
* `Papers.arxiv_2405_13946.HyperedgeCode`: Exact geometric sums (`geomSum`), divisibility
  $(m_i - 1) \mid (m_i^{L_i} - 1)$, the general hyperedge polynomial code, distinct-exponent slice
  isolation, $f$-resilient threshold $f + \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1}$, and
  per-worker realization on `G.sliceTopology`.
* `Papers.arxiv_2405_13946.HyperedgeComparison`: Hyperedge coding gain, the worked
  $m = (3, 4), L = (2, 2)$ example on the 7-node topology `ex2Topology`, genuine-carrier `ℝ`
  counterexamples for the compiled exponent typos, and analytical comparisons between the 2-node
  and hyperedge codes.

## Main declarations

* `Papers.arxiv_2405_13946.pepsTwoNodeBenchmark_joint_real`: joint intended-domain inhabitation
  over `ℝ` for the 2-node code and its uniform-dimension specialization on a 5-node, 4-closed-edge
  network with $n = 2$ non-adjacent sliced edges, $L = 3 > 2$, $f = 3$, strict per-worker
  contraction-cost reduction, full open-tensor recovery, and positive coding gain $\Delta = 16 > 0$.
* `Papers.arxiv_2405_13946.hyperedgeBenchmark_joint_real`: joint intended-domain inhabitation
  over `ℝ` for the general hyperedge code on a connected 8-node multi-hyperedge network with
  $n = 2$ non-adjacent hyperedges of multiplicities $(3, 4)$ and dimensions $(2, 2)$, 2 unsliced
  closed edges through a remainder node, non-trivial open edges of dimension `2`, $f = 6$, strict
  per-worker contraction-cost reduction, full open-tensor recovery, and coding gain $\Delta = 2 >
  0$.

## Source correspondence

* Section IV-A (`results.tex` lines 23–62):
  `pepsTwoNodeBenchmark_joint_real`.
* Section IV-B (`results.tex` lines 94–141):
  `hyperedgeBenchmark_joint_real`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2405_13946.HyperedgeComparison` for the
two display-exponent typographical notes in `results.tex` (line 134) and `appendix.tex` (line 165).
-/

namespace Papers.arxiv_2405_13946

public section

/-- Joint intended-domain benchmark over `ℝ` for the 2-node code and uniform-dimension
specialization on a 5-node, 4-closed-edge network (`chainMatrixTopology 4 3 3 (fun _ ↦ 3)`) sliced
along two non-adjacent closed edges (`0` and `2`, leaving closed edges `1` and `3` unsliced) with
uniform dimension `l = 3 > 2` and failure tolerance `f = 3`: all hypotheses hold simultaneously,
slicing strictly reduces per-worker topological contraction cost, and the coded scheme recovers the
full $3 \times 3$ open-edge output tensor using `20` workers versus `36` under naive replication
(coding gain `16 > 0`). -/
theorem pepsTwoNodeBenchmark_joint_real :
    let G := chainMatrixTopology 4 3 3 (fun _ ↦ 3)
    let sliceEdge : Fin 2 → Fin 4 := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2
    Function.Injective sliceEdge ∧
      Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)) ∧
      (∀ i, G.IsTwoNodeEdge (sliceEdge i)) ∧
      (∀ i, G.closedDim (sliceEdge i) = 3) ∧
      2 < 3 ∧
      (G.sliceTopology (Finset.univ.image sliceEdge)).contractionCost < G.contractionCost ∧
      ∃ C : DistributedCodingScheme (G.NodeTensors ℝ) (G.OpenAssignment → ℝ),
        C.numWorkers = 20 ∧
        C.target = (fun A ω ↦ G.contract A ω) ∧
        (∀ w (A : G.NodeTensors ℝ),
          ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors ℝ,
            C.workerEval A w = fun ω ↦
              (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
                (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
        C.IsResilient 3 ∧
        (naiveReplicationWorkers (3 ^ 2) 3 : ℤ) - (C.numWorkers : ℤ) = 16 ∧
        (0 : ℤ) < (naiveReplicationWorkers (3 ^ 2) 3 : ℤ) - (C.numWorkers : ℤ) := by
  intro G sliceEdge
  have hinj : Function.Injective sliceEdge := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [sliceEdge] at h ⊢
  have hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)) := by
    intro i j hij
    refine chainMatrixTopology_areNonAdjacent_of_step 4 3 3 (fun _ ↦ 3) ?_
    fin_cases i <;> fin_cases j <;> simp [sliceEdge] at hij ⊢
  have h2 : ∀ i, G.IsTwoNodeEdge (sliceEdge i) :=
    fun i ↦ chainMatrixTopology_isTwoNodeEdge 4 3 3 (fun _ ↦ 3) (sliceEdge i)
  have hdim : ∀ i, G.closedDim (sliceEdge i) = 3 :=
    fun i ↦ chainMatrixTopology_closedDim 4 3 3 (fun _ ↦ 3) (sliceEdge i)
  have hcost :
      (G.sliceTopology (Finset.univ.image sliceEdge)).contractionCost < G.contractionCost :=
    G.sliceTopology_contractionCost_lt (Finset.univ.image sliceEdge)
      (fun e ↦ by rw [chainMatrixTopology_closedDim]; decide)
      ⟨sliceEdge 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, by rw [hdim 0]; decide⟩
  obtain ⟨C, hW, hT, hE, hR, hgain⟩ :=
    topologyTwoNodeUniform_isResilient (F := ℝ) G (l := 3) (by decide) sliceEdge hinj hnonadj h2
      hdim 3
  have hW20 : C.numWorkers = 20 := by omega
  have hgain16 : (naiveReplicationWorkers (3 ^ 2) 3 : ℤ) - (C.numWorkers : ℤ) = 16 := by
    rw [hgain]; norm_num
  exact ⟨hinj, hnonadj, h2, hdim, by decide, hcost, C, hW20, hT, hE, hR, hgain16,
    by rw [hgain16]; norm_num⟩

/-- Joint intended-domain benchmark over `ℝ` for the general hyperedge code on a connected 8-node
multi-hyperedge network with 2 open edges of dimension `2`, 2 non-adjacent sliced hyperedges of
multiplicities `(3, 4)` and dimensions `(2, 2)`, 2 unsliced closed edges of dimension `2` linking
both hyperedges through a remainder node (`7 : Fin 8`), and failure tolerance `f = 6`: all
hypotheses hold simultaneously, slicing strictly reduces per-worker topological contraction cost,
and the coded scheme recovers the full $2 \times 2$ open-edge output tensor using `26` workers
versus `28` under naive replication (coding gain `2 > 0`). -/
theorem hyperedgeBenchmark_joint_real :
    let G : TensorNetworkTopology (Fin 8) (Fin 2) (Fin 4) :=
      { openDim := fun _ ↦ 2
        closedDim := fun _ ↦ 2
        incOpen := fun | ⟨0, _⟩ => {0} | ⟨7, _⟩ => {1} | _ => ∅
        incClosed := fun
          | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {0} | ⟨2, _⟩ => {0, 2}
          | ⟨3, _⟩ => {1} | ⟨4, _⟩ => {1} | ⟨5, _⟩ => {1} | ⟨6, _⟩ => {1, 3}
          | ⟨7, _⟩ => {2, 3} }
    let sliceEdge : Fin 2 → Fin 4 := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
    Function.Injective sliceEdge ∧
      Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)) ∧
      (∀ i, G.IsHyperedge (sliceEdge i)) ∧
      (∀ i, 1 < G.closedDim (sliceEdge i)) ∧
      (G.sliceTopology (Finset.univ.image sliceEdge)).contractionCost < G.contractionCost ∧
      ∃ C : DistributedCodingScheme (G.NodeTensors ℝ) (G.OpenAssignment → ℝ),
        C.numWorkers = 26 ∧
        C.target = (fun A ω ↦ G.contract A ω) ∧
        (∀ w (A : G.NodeTensors ℝ),
          ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors ℝ,
            C.workerEval A w = fun ω ↦
              (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
                (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
        C.IsResilient 6 ∧
        (naiveReplicationWorkers 4 6 : ℤ) - (C.numWorkers : ℤ) = 2 ∧
        (0 : ℤ) < (naiveReplicationWorkers 4 6 : ℤ) - (C.numWorkers : ℤ) := by
  intro G sliceEdge
  have hinj : Function.Injective sliceEdge := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [sliceEdge] at h ⊢
  have hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)) := by
    intro i j hij
    rw [TensorNetworkTopology.areNonAdjacent_def]
    intro v ⟨hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp [sliceEdge] at hij hi hj
    · fin_cases v <;> simp [G] at hi hj
    · fin_cases v <;> simp [G] at hi hj
  have hm0 : G.edgeMultiplicity (sliceEdge 0) = 3 := by
    have hset : G.incidentNodes (sliceEdge 0) = {0, 1, 2} := by
      ext v; rw [TensorNetworkTopology.mem_incidentNodes]; fin_cases v <;> decide
    rw [TensorNetworkTopology.edgeMultiplicity_def, hset]; decide
  have hm1 : G.edgeMultiplicity (sliceEdge 1) = 4 := by
    have hset : G.incidentNodes (sliceEdge 1) = {3, 4, 5, 6} := by
      ext v; rw [TensorNetworkTopology.mem_incidentNodes]; fin_cases v <;> decide
    rw [TensorNetworkTopology.edgeMultiplicity_def, hset]; decide
  have hhyp : ∀ i : Fin 2, G.IsHyperedge (sliceEdge i) := fun i ↦ by
    rw [TensorNetworkTopology.isHyperedge_iff]
    fin_cases i
    · rw [hm0]; decide
    · rw [hm1]; decide
  have hm2 : ∀ i : Fin 2, 2 ≤ G.edgeMultiplicity (sliceEdge i) := fun i ↦
    le_of_lt ((G.isHyperedge_iff _).mp (hhyp i))
  have hdim : ∀ i : Fin 2, 1 < G.closedDim (sliceEdge i) := fun _ ↦ by dsimp [G]; decide
  have hcost :
      (G.sliceTopology (Finset.univ.image sliceEdge)).contractionCost < G.contractionCost :=
    G.sliceTopology_contractionCost_lt (Finset.univ.image sliceEdge) (fun _ ↦ by dsimp [G]; decide)
      ⟨sliceEdge 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, by dsimp [G]; decide⟩
  obtain ⟨C, hW, hT, hE, hR, _⟩ :=
    exists_topologyHyperedgeCodingScheme_isResilient_div (F := ℝ) G sliceEdge hinj hnonadj hm2
      (fun i ↦ lt_trans Nat.zero_lt_one (hdim i)) 6
  have hW26 : C.numWorkers = 26 := by
    rw [hW, Fin.prod_univ_two, hm0, hm1]
    decide
  have hgain2 : (naiveReplicationWorkers 4 6 : ℤ) - (C.numWorkers : ℤ) = 2 := by
    rw [naiveReplicationWorkers_def, hW26]; norm_num
  exact ⟨hinj, hnonadj, hhyp, hdim, hcost, C, hW26, hT, hE, hR, hgain2,
    by rw [hgain2]; norm_num⟩

end

end Papers.arxiv_2405_13946
