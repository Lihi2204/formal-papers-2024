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

public import Papers.arxiv_2405_13946.TwoNodeCode
public import Papers.arxiv_2405_13946.DiagramExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Specializations, Concrete Illustrations, and Matrix Multiplication Codes

This module formalizes the uniform-dimension specialization ($m_i = 2, L_i = L > 2$), the `(4, 3)`
two-edge 2-node illustration, and the distributed matrix multiplication codes in the tensor network
slicing framework from Lee, González-García, Zhang, and Jeong (`arXiv:2405.13946v1`): MatDot codes
via single closed-edge 2-node slicing, open-edge Polynomial codes, and $(n + 1)$-matrix chain
topologies contrasting adjacent consecutive closed edges with selective non-adjacent edge slicing.

## Main declarations

* `Papers.arxiv_2405_13946.twoNodeUniformCodingScheme_isResilient` and
  `Papers.arxiv_2405_13946.topologyTwoNodeUniform_isResilient`: uniform-dimension specialization
  ($m_i = 2, L_i = L > 2$) with resilient number $f + 2L^n - 1$ and gain $(L^n - 1)(f - 1)$.
* `Papers.arxiv_2405_13946.example1Dims`, `Papers.arxiv_2405_13946.example1_encodedPolys`,
  and `Papers.arxiv_2405_13946.example1_correct_and_resilient`: concrete two-edge 2-node code
  with $(L_1, L_2) = (4, 3)$, degree $22$, target exponent $11$, and gain $11(f - 1)$.
* `Papers.arxiv_2405_13946.matDotFactoredSlicedNetwork`,
  `Papers.arxiv_2405_13946.matDotTopology_isResilient`,
  `Papers.arxiv_2405_13946.matDotTopology_target_eq_mul`, and
  `Papers.arxiv_2405_13946.matDotResilientNumber_eq`: MatDot distributed matrix multiplication
  realized as the $n = 1, m_1 = 2, N = L_1$ specialization of the 2-node code with $f$-resilient
  worker count $f + 2 L_1 - 1$.
* `Papers.arxiv_2405_13946.matrixMulOpenPolyOutput`,
  `Papers.arxiv_2405_13946.matrixMulOpenPoly_resilientNumber`,
  `Papers.arxiv_2405_13946.matrixMulOpenPoly_codingGain`, and
  `Papers.arxiv_2405_13946.matrixMulOpenPoly_isResilient`: open-edge Polynomial code slicing
  open dimensions $(p, q)$ with degree $pq - 1$, $f$-resilient number $pq + f$, and coding gain
  $(pq - 1)f$.
* `Papers.arxiv_2405_13946.chainMatrixTopology`,
  `Papers.arxiv_2405_13946.chainMatrixTopology_consecutive_areAdjacent`,
  `Papers.arxiv_2405_13946.chainMatrixTopology_areNonAdjacent_of_step`, and
  `Papers.arxiv_2405_13946.chainMatrixAlternating_evenSlice_isResilient`: $(n + 1)$-matrix
  chain topology, adjacency of consecutive closed edges, and $f$-resilient selective slicing of
  even-indexed non-adjacent edges with alternating dimensions $(s, t)$.

## Source correspondence

* Section IV-A Corollary 1 (`results.tex` lines 53–62): `twoNodeResilientNumber_const`,
  `twoNodeCodingGain_const`, `twoNodeUniformCodingScheme_isResilient`,
  `exists_twoNodeUniformCodingScheme_isResilient`, `topologyTwoNodeUniform_isResilient`.
* Section IV-A Example 1 (`results.tex` lines 64–87): `example1Dims`, `example1_numSlices`,
  `example1_resilientNumber`, `example1_codingGain`, `example1_encodedPolys`,
  `example1_correct_and_resilient`.
* Section IV-D (`novelty.tex` lines 1–12):
  `matDotFactoredSlicedNetwork`, `matDotTopology_isResilient`, `matDotTopology_target_eq_mul`,
  `matDotResilientNumber_eq`, `matrixMulOpenPolyOutput`, `matrixMulOpenPoly_resilientNumber`,
  `matrixMulOpenPoly_codingGain`, `matrixMulOpenPoly_isResilient`, `chainMatrixTopology`,
  `chainMatrixTopology_isTwoNodeEdge`, `chainMatrixTopology_consecutive_areAdjacent`,
  `chainMatrixTopology_areNonAdjacent_of_step`, `chainMatrixAlternatingDims`,
  `chainMatrixAlternating_evenSlice_isResilient`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

open Polynomial

public section

/-! ### 1. Uniform Dimension Specialization and Concrete `(4, 3)` Illustration -/

/-- Specialization of `twoNodeResilientNumber` to uniform dimension `l`: $f + 2 l^n - 1$. -/
theorem twoNodeResilientNumber_const (n l f : ℕ) :
    twoNodeResilientNumber (numSlices (fun _ : Fin n ↦ l)) f = f + 2 * l ^ n - 1 := by
  rw [twoNodeResilientNumber_def, numSlices_const]

/-- Specialization of `twoNodeCodingGain` to uniform edge dimension `l`: $(l^n - 1)(f - 1)$. -/
theorem twoNodeCodingGain_const (n l : ℕ) (f : ℤ) :
    twoNodeCodingGain (numSlices (fun _ : Fin n ↦ l) : ℕ) f = ((l : ℤ) ^ n - 1) * (f - 1) := by
  rw [twoNodeCodingGain_eq, numSlices_const, Nat.cast_pow]

/-- Uniform-dimension specialization: for `l > 2`, `twoNodeCodingScheme` with `f + 2 * l ^ n - 1`
distinct evaluation points is $f$-resilient. -/
theorem twoNodeUniformCodingScheme_isResilient {n l : ℕ} (hl : 2 < l)
    (IdxRem : Type*) [Fintype IdxRem] (F : Type*) [Field F] (f : ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices (fun _ : Fin n ↦ l)) f) → F)
    (hv : Function.Injective v) :
    (twoNodeCodingScheme IdxRem F f (fun _ : Fin n ↦ l) v).IsResilient f :=
  twoNodeCodingScheme_isResilient IdxRem F f (fun _ ↦ Nat.lt_trans (by decide) hl) v hv

/-- Existence of a uniform 2-node coding scheme over any infinite field when `2 < l`. -/
theorem exists_twoNodeUniformCodingScheme_isResilient {n l : ℕ} (hl : 2 < l)
    (IdxRem : Type*) [Fintype IdxRem] (F : Type*) [Field F] [Infinite F] (f : ℕ) :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n (fun _ ↦ 2) (fun _ ↦ l) IdxRem F) F,
      C.numWorkers = f + 2 * l ^ n - 1 ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (twoNodeEncodedWorker N x).workerContraction) ∧
      C.IsResilient f := by
  rcases exists_twoNodeCodingScheme_isResilient IdxRem F f
    (L := fun _ : Fin n ↦ l) (fun _ ↦ Nat.lt_trans (by decide) hl) with ⟨C, hW, hT, hE, hR⟩
  rw [twoNodeResilientNumber_const] at hW; exact ⟨C, hW, hT, hE, hR⟩

/-- End-to-end uniform-dimension 2-node coding scheme on `TensorNetworkTopology` when all $n$
non-adjacent 2-node sliced edges have uniform dimension $l > 2$, recovering the full output tensor
`fun ω ↦ G.contract A ω` with $f$-resilient worker count $f + 2 l^n - 1$ and coding gain
$(l^n - 1)(f - 1)$. -/
theorem topologyTwoNodeUniform_isResilient {V EOpen EClosed F : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [Field F] [Infinite F]
    (G : TensorNetworkTopology V EOpen EClosed) {n l : ℕ} (hl : 2 < l)
    (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (h2 : ∀ i, G.IsTwoNodeEdge (sliceEdge i))
    (hdim : ∀ i, G.closedDim (sliceEdge i) = l) (f : ℕ) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = f + 2 * l ^ n - 1 ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers (l ^ n) f : ℤ) - (C.numWorkers : ℤ) =
        ((l : ℤ) ^ n - 1) * ((f : ℤ) - 1) := by
  have hpos : ∀ i, 0 < G.closedDim (sliceEdge i) := fun i ↦ by rw [hdim i]; omega
  obtain ⟨C, hW, hT, hE, hR, hgain⟩ := exists_topologyTwoNodeCodingScheme_isResilient (F := F)
    G sliceEdge hinj hnonadj h2 hpos f
  have hdims : (fun i ↦ G.closedDim (sliceEdge i)) = fun _ : Fin n ↦ l := funext hdim
  rw [hdims, twoNodeResilientNumber_const] at hW
  rw [hdims, numSlices_const, Nat.cast_pow] at hgain
  exact ⟨C, hW, hT, hE, hR, hgain⟩

/-- Dimension profile `(4, 3)` for the two-edge illustration ($m_1 = 2, L_1 = 4, L_2 = 3$). -/
@[expose] def example1Dims : Fin 2 → ℕ | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3

@[simp, grind =] theorem example1Dims_zero : example1Dims 0 = 4 := rfl
@[simp, grind =] theorem example1Dims_one : example1Dims 1 = 3 := rfl

@[simp] theorem example1_numSlices : numSlices example1Dims = 12 := by
  rw [numSlices_def, Fin.prod_univ_two, example1Dims_zero, example1Dims_one]; norm_num

/-- At index `0`, the prefix product for `example1Dims` equals `1`. -/
theorem example1_prefixProd_zero : prefixProd example1Dims 0 = 1 :=
  prefixProd_zero example1Dims

@[simp] theorem example1_prefixProd_one : prefixProd example1Dims 1 = 4 := by
  rw [show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl,
    prefixProd_succ example1Dims 0 (by decide) (by decide)]; simp

/-- In the `(4, 3)` two-edge 2-node code, the $f$-resilient worker count equals `f + 23`. -/
theorem example1_resilientNumber (f : ℕ) :
    twoNodeResilientNumber (numSlices example1Dims) f = f + 23 := by
  rw [example1_numSlices, twoNodeResilientNumber_def]; omega

/-- In the `(4, 3)` two-edge 2-node code, the coding gain over naive replication is `11 * (f - 1)`.
-/
theorem example1_codingGain (f : ℤ) :
    twoNodeCodingGain (numSlices example1Dims) f = 11 * (f - 1) := by
  rw [example1_numSlices, twoNodeCodingGain_eq]; norm_num

/-- Explicit encoding polynomials for `(L₁, L₂) = (4, 3)` with powers $1, x, x^2, x^3$ and
$1, x^4, x^8$. -/
theorem example1_encodedPolys {IdxRem R : Type*} [CommSemiring R]
    (N : FactoredSlicedNetwork 2 (fun _ ↦ 2) example1Dims IdxRem R) (γ : IdxRem) :
    twoNodeEncodedPoly N 0 0 γ =
        Polynomial.C (N.slicedTensor 0 0 ⟨0, by simp⟩ γ) +
          Polynomial.C (N.slicedTensor 0 0 ⟨1, by simp⟩ γ) * Polynomial.X +
          Polynomial.C (N.slicedTensor 0 0 ⟨2, by simp⟩ γ) * Polynomial.X ^ 2 +
          Polynomial.C (N.slicedTensor 0 0 ⟨3, by simp⟩ γ) * Polynomial.X ^ 3 ∧
      twoNodeEncodedPoly N 0 1 γ =
        Polynomial.C (N.slicedTensor 0 1 ⟨0, by simp⟩ γ) * Polynomial.X ^ 3 +
          Polynomial.C (N.slicedTensor 0 1 ⟨1, by simp⟩ γ) * Polynomial.X ^ 2 +
          Polynomial.C (N.slicedTensor 0 1 ⟨2, by simp⟩ γ) * Polynomial.X +
          Polynomial.C (N.slicedTensor 0 1 ⟨3, by simp⟩ γ) ∧
      twoNodeEncodedPoly N 1 0 γ =
        Polynomial.C (N.slicedTensor 1 0 ⟨0, by simp⟩ γ) +
          Polynomial.C (N.slicedTensor 1 0 ⟨1, by simp⟩ γ) * Polynomial.X ^ 4 +
          Polynomial.C (N.slicedTensor 1 0 ⟨2, by simp⟩ γ) * Polynomial.X ^ 8 ∧
      twoNodeEncodedPoly N 1 1 γ =
        Polynomial.C (N.slicedTensor 1 1 ⟨0, by simp⟩ γ) * Polynomial.X ^ 8 +
          Polynomial.C (N.slicedTensor 1 1 ⟨1, by simp⟩ γ) * Polynomial.X ^ 4 +
          Polynomial.C (N.slicedTensor 1 1 ⟨2, by simp⟩ γ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoNodeEncodedPoly_zero, example1_prefixProd_zero]
    exact (Fintype.sum_equiv (finCongr example1Dims_zero) _ (fun k : Fin 4 ↦
      Polynomial.C (N.slicedTensor 0 0 ⟨k.1, by simp [k.2]⟩ γ) * Polynomial.X ^ k.1)
      fun k ↦ by rw [mul_one]; rfl).trans (by simp [Fin.sum_univ_four])
  · rw [twoNodeEncodedPoly_one, example1_prefixProd_zero]
    exact (Fintype.sum_equiv (finCongr example1Dims_zero) _ (fun k : Fin 4 ↦
      Polynomial.C (N.slicedTensor 0 1 ⟨k.1, by simp [k.2]⟩ γ) * Polynomial.X ^ (3 - k.1))
      fun k ↦ by
        rw [show (example1Dims 0 - 1 - k.1) * 1 =
          3 - ((finCongr example1Dims_zero) k).1 by simp [example1Dims_zero]; rfl]; rfl).trans
      (by simp [Fin.sum_univ_four])
  · rw [twoNodeEncodedPoly_zero, example1_prefixProd_one]
    exact (Fintype.sum_equiv (finCongr example1Dims_one) _ (fun k : Fin 3 ↦
      Polynomial.C (N.slicedTensor 1 0 ⟨k.1, by simp [k.2]⟩ γ) * Polynomial.X ^ (k.1 * 4))
      fun k ↦ rfl).trans (by simp [Fin.sum_univ_three])
  · rw [twoNodeEncodedPoly_one, example1_prefixProd_one]
    exact (Fintype.sum_equiv (finCongr example1Dims_one) _ (fun k : Fin 3 ↦
      Polynomial.C (N.slicedTensor 1 1 ⟨k.1, by simp [k.2]⟩ γ) * Polynomial.X ^ ((2 - k.1) * 4))
      fun k ↦ by
        rw [show (example1Dims 1 - 1 - k.1) * 4 =
          (2 - ((finCongr example1Dims_one) k).1) * 4 by simp [example1Dims_one]; rfl]; rfl).trans
      (by simp [Fin.sum_univ_three])

/-- In the `(4, 3)` illustration, `twoNodeOutputPoly N` has degree at most `22`, extracts
`N.finalContraction` at degree `11`, and is $f$-resilient with `f + 23` workers. -/
theorem example1_correct_and_resilient (IdxRem : Type*) [Fintype IdxRem]
    (F : Type*) [Field F] (f : ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices example1Dims) f) → F)
    (hv : Function.Injective v)
    (N : FactoredSlicedNetwork 2 (fun _ ↦ 2) example1Dims IdxRem F) :
    (twoNodeOutputPoly N).natDegree ≤ 22 ∧
      (twoNodeOutputPoly N).coeff 11 = N.finalContraction ∧
      (twoNodeCodingScheme IdxRem F f example1Dims v).IsResilient f := by
  have hpos : ∀ i : Fin 2, 0 < example1Dims i := fun i ↦ by fin_cases i <;> decide
  exact ⟨by simpa [example1_numSlices] using twoNodeOutputPoly_natDegree_le N,
    by simpa [example1_numSlices] using twoNodeOutputPoly_coeff_target hpos N,
    twoNodeCodingScheme_isResilient IdxRem F f hpos v hv⟩

/-! ### 2. MatDot Code as Single Closed-Edge 2-Node Slicing -/

/-- Factored 2-node sliced network representing $(i, k)$-entry MatDot matrix multiplication
$\sum_{j=0}^{d_J - 1} A_{i,j} B_{j,k}$ along a single sliced 2-node edge (`n = 1`). -/
def matDotFactoredSlicedNetwork {dI dJ dK : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin dI → Fin dJ → R) (B : Fin dJ → Fin dK → R) (i : Fin dI) (k : Fin dK) :
    FactoredSlicedNetwork 1 (fun _ ↦ 2) (fun _ ↦ dJ) Unit R where
  slicedTensor _ u j _ := match u with | ⟨0, _⟩ => A i j | ⟨1, _⟩ => B j k
  remainderTensor _ := 1

/-- `finalContraction` of `matDotFactoredSlicedNetwork` equals `(Matrix.of A * Matrix.of B) i k`.
-/
theorem matDotFactoredSlicedNetwork_finalContraction {dI dJ dK : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin dI → Fin dJ → R) (B : Fin dJ → Fin dK → R) (i : Fin dI) (k : Fin dK) :
    (matDotFactoredSlicedNetwork A B i k).finalContraction = (Matrix.of A * Matrix.of B) i k := by
  rw [FactoredSlicedNetwork.finalContraction_eq_unsliced]
  simp only [Fintype.sum_unique, Fin.prod_univ_one, Fin.prod_univ_two,
    matDotFactoredSlicedNetwork, mul_one]; rfl

/-- MatDot encoding polynomials recovered from `twoNodeEncodedPoly` at `n = 1`. -/
theorem matDotFactoredSlicedNetwork_encodedPoly {dI dJ dK : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin dI → Fin dJ → R) (B : Fin dJ → Fin dK → R) (i : Fin dI) (k : Fin dK) :
    twoNodeEncodedPoly (matDotFactoredSlicedNetwork A B i k) 0 0 () =
        (∑ j : Fin dJ, Polynomial.C (A i j) * Polynomial.X ^ j.1) ∧
      twoNodeEncodedPoly (matDotFactoredSlicedNetwork A B i k) 0 1 () =
        ∑ j : Fin dJ, Polynomial.C (B j k) * Polynomial.X ^ (dJ - 1 - j.1) := by
  constructor <;> simp [prefixProd_zero, matDotFactoredSlicedNetwork]

/-- MatDot correspondence on `matrixMulTopology dI dJ dK`: $f$-resilience with `f + 2 * dJ - 1`
workers recovering the full matrix product `A * B`. -/
theorem matDotTopology_isResilient {dI dJ dK : ℕ} (hdJ : 0 < dJ) {F : Type*} [Field F]
    (f : ℕ) (v : Fin (twoNodeResilientNumber (numSlices (fun _ : Fin 1 ↦ dJ)) f) → F)
    (hv : Function.Injective v) :
    (topologyTwoNodeCodingScheme (matrixMulTopology dI dJ dK) (fun _ : Fin 1 ↦ ())
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      f v).IsResilient f :=
  topologyTwoNodeCodingScheme_isResilient (matrixMulTopology dI dJ dK) _ _ _
    (fun _ ↦ matrixMulTopology_isTwoNodeEdge dI dJ dK) f v (fun _ ↦ hdJ) hv

/-- MatDot target evaluation on `matrixMulTopology` equals `(Matrix.of A * Matrix.of B) i k` for
every entry `(i, k)`. -/
theorem matDotTopology_target_eq_mul {dI dJ dK : ℕ} {F : Type*} [Field F] (f : ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices (fun _ : Fin 1 ↦ dJ)) f) → F)
    (A : Fin dI → Fin dJ → F) (B : Fin dJ → Fin dK → F) (i : Fin dI) (k : Fin dK) :
    (topologyTwoNodeCodingScheme (matrixMulTopology dI dJ dK) (fun _ : Fin 1 ↦ ())
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      f v).target (matrixMulNodeTensors A B) (matrixMulOpenAssignment i k) =
      (Matrix.of A * Matrix.of B) i k := by
  change (matrixMulTopology dI dJ dK).contract
    (matrixMulNodeTensors A B) (matrixMulOpenAssignment i k) = _
  rw [matrixMulTopology_contract, matrixMulContraction_eq_mul]

/-- MatDot resilient number specialization (`n = 1`, `L₁ = dJ`): `f + 2 * dJ - 1`. -/
theorem matDotResilientNumber_eq (dJ f : ℕ) :
    twoNodeResilientNumber (numSlices (fun _ : Fin 1 ↦ dJ)) f = f + 2 * dJ - 1 := by
  rw [twoNodeResilientNumber_const, pow_one]

/-! ### 3. Open-Edge Polynomial Code for Matrix Multiplication -/

private theorem natDegree_C_mul_X_pow_le {S : Type*} [Semiring S] (c : S) (d : ℕ) :
    (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ d :=
  Polynomial.natDegree_mul_le.trans (by
    simpa using Nat.add_le_add (by simp : (Polynomial.C c).natDegree ≤ 0)
      (Polynomial.natDegree_X_pow_le d))

/-- Output polynomial of the open-edge Polynomial code for multiplying $A \in R^{p \times r}$ and
$B \in R^{r \times q}$ by slicing open edges $i \in \mathrm{Fin}(p)$ and $k \in \mathrm{Fin}(q)$.
-/
noncomputable def matrixMulOpenPolyOutput {p r q : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin p → Fin r → R) (B : Fin r → Fin q → R) : R[X] :=
  ∑ j : Fin r, (∑ i : Fin p, Polynomial.C (A i j) * Polynomial.X ^ i.1) *
    (∑ k : Fin q, Polynomial.C (B j k) * Polynomial.X ^ (p * k.1))

/-- Definitional expansion of `matrixMulOpenPolyOutput`. -/
theorem matrixMulOpenPolyOutput_def {p r q : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin p → Fin r → R) (B : Fin r → Fin q → R) :
    matrixMulOpenPolyOutput A B = ∑ j : Fin r,
      (∑ i : Fin p, Polynomial.C (A i j) * Polynomial.X ^ i.1) *
        (∑ k : Fin q, Polynomial.C (B j k) * Polynomial.X ^ (p * k.1)) := by
  rw [matrixMulOpenPolyOutput]

/-- Evaluation of `matrixMulOpenPolyOutput A B` at `x` equals the worker dot product of
encoded columns and rows. -/
theorem matrixMulOpenPolyOutput_eval {p r q : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin p → Fin r → R) (B : Fin r → Fin q → R) (x : R) :
    (matrixMulOpenPolyOutput A B).eval x = ∑ j : Fin r,
      (∑ i : Fin p, A i j * x ^ i.1) * (∑ k : Fin q, B j k * x ^ (p * k.1)) := by
  rw [matrixMulOpenPolyOutput_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Degree bound for the open-edge Polynomial code: `natDegree ≤ p * q - 1`. -/
theorem matrixMulOpenPolyOutput_natDegree_le {p r q : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin p → Fin r → R) (B : Fin r → Fin q → R) :
    (matrixMulOpenPolyOutput A B).natDegree ≤ p * q - 1 := by
  by_cases hp : 0 < p
  · by_cases hq : 0 < q
    · rw [matrixMulOpenPolyOutput_def]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
        Polynomial.natDegree_mul_le.trans ?_
      have hA : (∑ i : Fin p, Polynomial.C (A i j) * Polynomial.X ^ i.1).natDegree ≤ p - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt i.2)
      have hB : (∑ k : Fin q,
          Polynomial.C (B j k) * Polynomial.X ^ (p * k.1)).natDegree ≤ p * (q - 1) :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.mul_le_mul_left p (Nat.le_pred_of_lt k.2))
      have := Nat.le_mul_of_pos_right p hq; rw [Nat.mul_sub_left_distrib, mul_one] at hB
      exact (Nat.add_le_add hA hB).trans (by omega)
    · have hq0 := Nat.eq_zero_of_not_pos hq; subst hq0; simp [matrixMulOpenPolyOutput]
  · have hp0 := Nat.eq_zero_of_not_pos hp; subst hp0; simp [matrixMulOpenPolyOutput]

/-- Coefficient alignment for the open-edge Polynomial code: degree $i + p k$ recovers
`(Matrix.of A * Matrix.of B) i k`. -/
theorem matrixMulOpenPolyOutput_coeff {p r q : ℕ} {R : Type*} [CommSemiring R]
    (A : Fin p → Fin r → R) (B : Fin r → Fin q → R) (i : Fin p) (k : Fin q) :
    (matrixMulOpenPolyOutput A B).coeff (i.1 + p * k.1) = (Matrix.of A * Matrix.of B) i k := by
  rw [matrixMulOpenPolyOutput_def, Polynomial.finsetSum_coeff]
  change (∑ j : Fin r, _) = ∑ j : Fin r, A i j * B j k
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, show (∑ i₁ : Fin p, (Polynomial.C (A i₁ j) * Polynomial.X ^ i₁.1) *
      ∑ k₁ : Fin q, Polynomial.C (B j k₁) * Polynomial.X ^ (p * k₁.1)) =
      ∑ i₁ : Fin p, ∑ k₁ : Fin q,
        Polynomial.C (A i₁ j * B j k₁) * Polynomial.X ^ (i₁.1 + p * k₁.1) from
    Finset.sum_congr rfl fun i₁ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [mul_mul_mul_comm, ← map_mul, ← pow_add]]
  rw [Polynomial.finsetSum_coeff]
  trans ∑ i₁ : Fin p, if i₁ = i then A i₁ j * B j k else 0
  · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Polynomial.finsetSum_coeff]
    by_cases hi : i₁ = i
    · rw [hi]; trans ∑ k₁ : Fin q, if k₁ = k then A i j * B j k₁ else 0
      · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Polynomial.coeff_C_mul_X_pow]
        have hkiff : i.1 + p * k.1 = i.1 + p * k₁.1 ↔ k₁ = k :=
          ⟨fun h ↦ Fin.ext (Nat.mul_left_cancel i.pos (Nat.add_left_cancel h.symm)),
            fun h ↦ by rw [h]⟩
        split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (hkiff.mp h1)) |
          exact False.elim (h1 (hkiff.mpr h2))
      · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_; rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · have hmod := congrArg (· % p) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i.2] at hmod
        exact False.elim (hi (Fin.ext hmod.symm))
      · rfl
  · simp

/-- $f$-resilient number of the open-edge Polynomial code: $pq + f$ when $0 < p$ and $0 < q$. -/
theorem matrixMulOpenPoly_resilientNumber {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : ℕ) :
    polyCodeResilientNumber (p * q - 1) f = p * q + f := by
  rw [polyCodeResilientNumber_def]
  have h1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' hq.ne'); omega

/-- Coding gain of the open-edge Polynomial code over naive replication: $\Delta = (pq - 1)f$. -/
theorem matrixMulOpenPoly_codingGain {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : ℤ) :
    codingGain ((p * q : ℕ) : ℤ) f ((p * q - 1 : ℕ) : ℤ) = ((p * q : ℤ) - 1) * f := by
  have h1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne' hq.ne')
  rw [codingGain_eq, Nat.cast_sub h1]; push_cast; ring

/-- Open-edge Polynomial coding scheme for entry `(i, k)` of $A \cdot B$ with $pq + f$ workers
is $f$-resilient, and Lagrange interpolation recovers every entry simultaneously. -/
theorem matrixMulOpenPoly_isResilient {p r q : ℕ} {F : Type*} [Field F]
    (f : ℕ) (v : Fin (polyCodeResilientNumber (p * q - 1) f) → F) (hv : Function.Injective v)
    (i : Fin p) (k : Fin q) :
    (singleCoeffPolyCodingScheme (p * q - 1) f (i.1 + p * k.1)
      (fun M : (Fin p → Fin r → F) × (Fin r → Fin q → F) ↦ (Matrix.of M.1 * Matrix.of M.2) i k)
      (fun M ↦ matrixMulOpenPolyOutput M.1 M.2)
      (v ∘ Fin.cast (polyCodeResilientNumber_def (p * q - 1) f).symm)).IsResilient f ∧
      ∀ (A : Fin p → Fin r → F) (B : Fin r → Fin q → F)
        (S : Finset (Fin (polyCodeResilientNumber (p * q - 1) f))),
        (p * q + f) - f ≤ S.card → ∀ i' : Fin p, ∀ k' : Fin q,
          (Lagrange.interpolate S v
            (fun w ↦ (matrixMulOpenPolyOutput A B).eval (v w))).coeff (i'.1 + p * k'.1) =
            (Matrix.of A * Matrix.of B) i' k' := by
  let targetEntry : (Fin p → Fin r → F) × (Fin r → Fin q → F) → F :=
    fun M ↦ (Matrix.of M.1 * Matrix.of M.2) i k
  let encodeEntry : (Fin p → Fin r → F) × (Fin r → Fin q → F) → F[X] :=
    fun M ↦ matrixMulOpenPolyOutput M.1 M.2
  refine ⟨singleCoeffPolyCodingScheme_isResilient (p * q - 1) f (i.1 + p * k.1)
    targetEntry encodeEntry
    (v ∘ Fin.cast (polyCodeResilientNumber_def (p * q - 1) f).symm)
    (hv.comp (Fin.cast_injective _))
    (fun M ↦ matrixMulOpenPolyOutput_natDegree_le M.1 M.2)
    (fun M ↦ matrixMulOpenPolyOutput_coeff M.1 M.2 i k), fun A B S hS i' k' ↦ ?_⟩
  have hpq := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero i.pos.ne' k.pos.ne')
  rw [coeff_lagrange_interpolate_eq_of_natDegree_le hv.injOn
    (matrixMulOpenPolyOutput_natDegree_le A B) (by omega)]
  exact matrixMulOpenPolyOutput_coeff A B i' k'

/-! ### 4. Matrix Chains and Selective Non-Adjacent Slicing -/

/-- Concrete tensor network topology of an $(n + 1)$-matrix chain with outer open edges of
dimensions `openLeft`, `openRight` and $n$ internal closed edges `closedDims : Fin n → ℕ`. -/
def chainMatrixTopology (n openLeft openRight : ℕ) (closedDims : Fin n → ℕ) :
    TensorNetworkTopology (Fin (n + 1)) (Fin 2) (Fin n) where
  openDim | ⟨0, _⟩ => openLeft | ⟨1, _⟩ => openRight
  closedDim := closedDims
  incOpen v := (if v.1 = 0 then {0} else ∅) ∪ (if v.1 = n then {1} else ∅)
  incClosed v := Finset.univ.filter (fun e : Fin n ↦ e.1 = v.1 ∨ e.1 + 1 = v.1)

section ChainMatrix
variable (n openLeft openRight : ℕ) (closedDims : Fin n → ℕ)

/-- Definitional expansion of `chainMatrixTopology`. -/
theorem chainMatrixTopology_def :
    chainMatrixTopology n openLeft openRight closedDims =
      { openDim := fun | ⟨0, _⟩ => openLeft | ⟨1, _⟩ => openRight
        closedDim := closedDims
        incOpen := fun v ↦ (if v.1 = 0 then {0} else ∅) ∪ (if v.1 = n then {1} else ∅)
        incClosed := fun v ↦
          Finset.univ.filter (fun e : Fin n ↦ e.1 = v.1 ∨ e.1 + 1 = v.1) } := by
  rw [chainMatrixTopology]

@[simp, grind =] theorem chainMatrixTopology_closedDim (e : Fin n) :
    (chainMatrixTopology n openLeft openRight closedDims).closedDim e = closedDims e := by
  rw [chainMatrixTopology_def]

@[simp, grind =] theorem chainMatrixTopology_incClosed (v : Fin (n + 1)) :
    (chainMatrixTopology n openLeft openRight closedDims).incClosed v =
      Finset.univ.filter (fun e : Fin n ↦ e.1 = v.1 ∨ e.1 + 1 = v.1) := by
  rw [chainMatrixTopology_def]

/-- Every closed edge `e : Fin n` in `chainMatrixTopology` is a 2-node edge. -/
theorem chainMatrixTopology_isTwoNodeEdge (e : Fin n) :
    (chainMatrixTopology n openLeft openRight closedDims).IsTwoNodeEdge e := by
  rw [TensorNetworkTopology.isTwoNodeEdge_iff, TensorNetworkTopology.edgeMultiplicity_def]
  let v₀ : Fin (n + 1) := ⟨e.1, Nat.lt_succ_of_lt e.2⟩
  let v₁ : Fin (n + 1) := ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  have hne : v₀ ≠ v₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [v₀, v₁] at hv; omega
  have hset :
      (chainMatrixTopology n openLeft openRight closedDims).incidentNodes e = {v₀, v₁} := by
    ext v; rw [TensorNetworkTopology.mem_incidentNodes, chainMatrixTopology_incClosed,
      Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    dsimp only [v₀, v₁]; omega
  rw [hset, Finset.card_pair hne]

/-- Consecutive closed edges in `chainMatrixTopology` are adjacent at node `⟨k + 1, _⟩`. -/
theorem chainMatrixTopology_consecutive_areAdjacent (k : ℕ) (hk : k < n) (hkp1 : k + 1 < n) :
    (chainMatrixTopology n openLeft openRight closedDims).AreAdjacent ⟨k, hk⟩ ⟨k + 1, hkp1⟩ := by
  rw [TensorNetworkTopology.areAdjacent_def]
  refine ⟨⟨k + 1, Nat.lt_succ_of_lt hkp1⟩, ?_, ?_⟩ <;>
    rw [chainMatrixTopology_incClosed, Finset.mem_filter]
  · exact ⟨Finset.mem_univ _, Or.inr rfl⟩
  · exact ⟨Finset.mem_univ _, Or.inl rfl⟩

/-- Closed edges separated by at least one intervening edge are non-adjacent. -/
theorem chainMatrixTopology_areNonAdjacent_of_step {e₁ e₂ : Fin n}
    (hsep : e₁.1 + 1 < e₂.1 ∨ e₂.1 + 1 < e₁.1) :
    (chainMatrixTopology n openLeft openRight closedDims).AreNonAdjacent e₁ e₂ := by
  rw [TensorNetworkTopology.areNonAdjacent_def]; intro v ⟨h1, h2⟩
  rw [chainMatrixTopology_incClosed, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩; omega
end ChainMatrix

/-- Alternating closed-edge dimensions $(s, t, s, t, \dots)$ in a matrix chain. -/
def chainMatrixAlternatingDims (n s t : ℕ) : Fin n → ℕ := fun e ↦ if e.1 % 2 = 0 then s else t

/-- Definitional expansion of `chainMatrixAlternatingDims`. -/
theorem chainMatrixAlternatingDims_def (n s t : ℕ) (e : Fin n) :
    chainMatrixAlternatingDims n s t e = if e.1 % 2 = 0 then s else t := by
  rw [chainMatrixAlternatingDims]

/-- Selective slicing of all even-indexed closed edges `2 * i` in a `2 * k`-edge alternating chain
yields `k` pairwise non-adjacent 2-node edges achieving $f$-resilient number `f + 2 * s ^ k - 1`.
-/
theorem chainMatrixAlternating_evenSlice_isResilient
    (k openLeft openRight s t : ℕ) (hs : 0 < s) {F : Type*} [Field F] (f : ℕ)
    (v : Fin (f + 2 * s ^ k - 1) → F) (hv : Function.Injective v) :
    let G := chainMatrixTopology (2 * k) openLeft openRight
      (chainMatrixAlternatingDims (2 * k) s t)
    let sliceEdge : Fin k → Fin (2 * k) := fun i ↦ ⟨2 * i.1, by omega⟩
    let hlen : twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f =
        f + 2 * s ^ k - 1 := by
      have hdims : (fun i ↦ G.closedDim (sliceEdge i)) = fun _ : Fin k ↦ s := by
        ext i; dsimp only [G, sliceEdge]
        rw [chainMatrixTopology_closedDim, chainMatrixAlternatingDims_def]; simp
      rw [hdims, twoNodeResilientNumber_const]
    (topologyTwoNodeCodingScheme G sliceEdge
      (fun i j hij ↦ Fin.ext (by
        have h := congrArg Fin.val hij; dsimp only [sliceEdge] at h; omega))
      (fun i j hij ↦ chainMatrixTopology_areNonAdjacent_of_step _ _ _ _ (by
        have hne := Fin.val_ne_of_ne hij; dsimp only [sliceEdge]; omega)) f
      (v ∘ Fin.cast hlen)).IsResilient f := by
  intro G sliceEdge hlen
  have hdim : ∀ i : Fin k, 0 < G.closedDim (sliceEdge i) := fun i ↦ by
    dsimp only [G, sliceEdge]
    rw [chainMatrixTopology_closedDim, chainMatrixAlternatingDims_def]; simp [hs]
  exact topologyTwoNodeCodingScheme_isResilient G sliceEdge _ _
    (fun i ↦ chainMatrixTopology_isTwoNodeEdge _ _ _ _ _) f
    (v ∘ Fin.cast hlen) hdim (hv.comp (Fin.cast_injective _))

end

end Papers.arxiv_2405_13946
