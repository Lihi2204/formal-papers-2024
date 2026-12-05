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

public import Papers.arxiv_2405_13946.HyperedgeCode
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hyperedge Coding Gain, Worked Example, and 2-Node Comparison

This module formalizes the coding gain of the general hyperedge code over naive replication, the
worked two-hyperedge example ($n = 2, m_1 = 3, L_1 = 2, m_2 = 4, L_2 = 2$), genuine-carrier
counterexamples over `ℝ` on the 7-node topology `ex2Topology` for the compiled exponent
discrepancies in `arXiv:2405.13946v1`, and the analytical comparison between the 2-node code and
the hyperedge code at $m_i = 2$ and general $m_i \ge 2$.

## Main declarations

* `Papers.arxiv_2405_13946.hyperedgeCodingGain`,
  `Papers.arxiv_2405_13946.hyperedgeCodingGain_eq`, and
  `Papers.arxiv_2405_13946.hyperedgeCodingGain_eq_div`: coding gain $\Delta =
  (\prod_{i=1}^n L_i - 1)(f + 1) - \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1} + 1$.
* `Papers.arxiv_2405_13946.ex2M`, `Papers.arxiv_2405_13946.ex2L`,
  `Papers.arxiv_2405_13946.ex2Topology`, `Papers.arxiv_2405_13946.ex2_outputPoly_coeffs`,
  and `Papers.arxiv_2405_13946.ex2Topology_exists_isResilient`: worked two-hyperedge example
  ($m = (3, 4), L = (2, 2)$) with degree $19$, slice exponents `0, 3, 16, 19`, resilient threshold
  $f + 20$, and coding gain $3f - 16$.
* `Papers.arxiv_2405_13946.ex2Topology_coeff_4_ne_slice_01_real` and
  `Papers.arxiv_2405_13946.ex2Topology_constantExp_ne_slice_00_real`: genuine-carrier
  counterexamples over `ℝ` on the 7-node multi-hyperedge network `ex2Topology` documenting the
  compiled exponent discrepancies recorded in `README.md#formalization-notes`.
* `Papers.arxiv_2405_13946.twoNode_resilient_le_hyperedgeResilient`,
  `Papers.arxiv_2405_13946.twoNode_resilient_lt_hyperedgeResilient_two`,
  `Papers.arxiv_2405_13946.hyperedgeCodingGain_le_twoNodeGain`, and
  `Papers.arxiv_2405_13946.hyperedgeCodingGain_lt_twoNodeGain_of_hyperedge`: non-strict and
  strict resilient-threshold and coding-gain comparisons between the 2-node and hyperedge codes.

## Source correspondence

* Section IV-B Theorem 2 (`results.tex` lines 101–105):
  `hyperedgeCodingGain`, `hyperedgeCodingGain_eq`, `hyperedgeCodingGain_eq_div`,
  `hyperedgeCodingGain_eq_sub`, `hyperedgeCodingGain_pos_iff`.
* Section IV-B Example (`results.tex` lines 122–141): `ex2M`, `ex2L`, `ex2Topology`,
  `ex2_targetDeg_00`, `ex2_targetDeg_10`, `ex2_targetDeg_01`, `ex2_targetDeg_11`,
  `ex2_outputPoly_coeffs`, `ex2_codingGain`, `ex2_codingGain_pos_iff`,
  `ex2Topology_exists_isResilient`.
* Section IV-B Remark (`results.tex` lines 143–147): `twoNode_resilient_le_hyperedgeResilient`,
  `twoNode_resilient_le_hyperedgeResilientDiv`, `twoNode_resilient_lt_hyperedgeResilient_two`,
  `hyperedgeCodingGain_le_twoNodeGain`, `hyperedgeCodingGain_lt_twoNodeGain_of_large_dim`,
  `hyperedgeCodingGain_lt_twoNodeGain_of_two_sliced_edges`,
  `hyperedgeCodingGain_lt_twoNodeGain_of_hyperedge`.
* Appendix B (`appendix.tex` line 165): `ex2Topology_constantExp_ne_slice_00_real`.

## Formalization Notes

* Section IV-B Example (`results.tex` line 134, `arXiv:2405.13946v1`): displays the term for
  $\boldsymbol{\sigma}_{1,2}$ as $\boldsymbol{\sigma}_{1,2} x^4$ rather than
  $\boldsymbol{\sigma}_{1,2} x^{16}$; disproved on `ex2Topology` over `ℝ` in
  `ex2Topology_coeff_4_ne_slice_01_real` and repaired in `ex2_outputPoly_coeffs`.
* Appendix B (`appendix.tex` line 165, `arXiv:2405.13946v1`): omits the factor
  $\frac{m_n^{j-1}-1}{m_n-1}$ in the illustrative exponent for index $n$; disproved on
  `ex2Topology` over `ℝ` in `ex2Topology_constantExp_ne_slice_00_real`.
-/

namespace Papers.arxiv_2405_13946

open Polynomial

public section

/-! ### 1. Hyperedge Coding Gain -/

section Gain
variable {n : ℕ} {m L : Fin n → ℕ}

/-- Worker count gain $\Delta = (N - 1)(f + 1) - d$ of the hyperedge code over naive
replication. -/
def hyperedgeCodingGain (m L : Fin n → ℕ) (f : ℕ) : ℤ :=
  codingGain (numSlices L) f (hyperedgePolyDegree m L)

/-- Definitional expansion of `hyperedgeCodingGain`. -/
theorem hyperedgeCodingGain_def (m L : Fin n → ℕ) (f : ℕ) :
    hyperedgeCodingGain m L f = codingGain (numSlices L) f (hyperedgePolyDegree m L) := by
  rw [hyperedgeCodingGain]

/-- Closed-form expression for `hyperedgeCodingGain m L f` via `hyperedgeTotalProd`. -/
theorem hyperedgeCodingGain_eq (hL : ∀ i, 0 < L i) (f : ℕ) :
    hyperedgeCodingGain m L f =
      ((∏ i : Fin n, (L i : ℤ)) - 1) * ((f : ℤ) + 1) - (hyperedgeTotalProd m L : ℤ) + 1 := by
  rw [hyperedgeCodingGain_def, codingGain_eq, hyperedgePolyDegree_def, numSlices_def,
    Nat.cast_sub (hyperedgeTotalProd_pos hL), Nat.cast_prod]; ring

/-- Quotient-product formula for `hyperedgeCodingGain m L f` when `∀ i, 2 ≤ m i`. -/
theorem hyperedgeCodingGain_eq_div (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ) :
    hyperedgeCodingGain m L f = ((∏ i : Fin n, (L i : ℤ)) - 1) * ((f : ℤ) + 1) -
      (∏ i : Fin n, (((m i ^ L i - 1) / (m i - 1) : ℕ) : ℤ)) + 1 := by
  rw [hyperedgeCodingGain_eq hL f, hyperedgeTotalProd_eq_prod_div hm, Nat.cast_prod]

/-- Difference form `naiveReplicationWorkers - hyperedgeResilientNumber` for `hyperedgeCodingGain`.
-/
theorem hyperedgeCodingGain_eq_sub (hL : ∀ i, 0 < L i) (f : ℕ) :
    hyperedgeCodingGain m L f =
      (naiveReplicationWorkers (numSlices L) f : ℤ) - (hyperedgeResilientNumber m L f : ℤ) := by
  rw [hyperedgeCodingGain_def, codingGain_natCast,
    polyCodeResilientNumber_hyperedgePolyDegree hL f]

/-- Positivity criterion for `hyperedgeCodingGain m L f`. -/
theorem hyperedgeCodingGain_pos_iff (hL : ∀ i, 0 < L i) (f : ℕ) :
    0 < hyperedgeCodingGain m L f ↔
      (hyperedgeTotalProd m L : ℤ) - 1 < ((numSlices L : ℤ) - 1) * ((f : ℤ) + 1) := by
  rw [hyperedgeCodingGain_def, codingGain_pos_iff, hyperedgePolyDegree_def,
    Nat.cast_sub (hyperedgeTotalProd_pos hL), Nat.cast_one]
end Gain

/-! ### 2. Worked Hyperedge Code Example ($n = 2, m_1 = 3, L_1 = 2, m_2 = 4, L_2 = 2$) -/

/-- Edge multiplicities `(3, 4)` in the two-hyperedge worked example. -/
abbrev ex2M : Fin 2 → ℕ | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 4
/-- Edge dimensions `(2, 2)` in the two-hyperedge worked example. -/
abbrev ex2L : Fin 2 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2
/-- Slice tuple constructor `(a, b)` in `SliceIndex ex2L`. -/
abbrev ex2Slice (a b : Fin 2) : SliceIndex ex2L | ⟨0, _⟩ => a | ⟨1, _⟩ => b

/-- Number of slices in `(2, 2)` equals `4`. -/
theorem ex2_numSlices : numSlices ex2L = 4 := by rw [numSlices_def, Fin.prod_univ_two]; decide
/-- Block size of the first sliced hyperedge (`m₁ = 3, L₁ = 2`) equals `4`. -/
theorem ex2_blockSize_zero : hyperedgeBlockSize ex2M ex2L 0 = 4 := by
  rw [hyperedgeBlockSize_def, geomSum_def, Fin.sum_univ_two]; decide
/-- Block size of the second sliced hyperedge (`m₂ = 4, L₂ = 2`) equals `5`. -/
theorem ex2_blockSize_one : hyperedgeBlockSize ex2M ex2L 1 = 5 := by
  rw [hyperedgeBlockSize_def, geomSum_def, Fin.sum_univ_two]; decide
/-- Prefix product at index `0` equals `1`. -/
theorem ex2_prefixProd_zero : hyperedgePrefixProd ex2M ex2L 0 = 1 :=
  hyperedgePrefixProd_zero ex2M ex2L
/-- Prefix product at index `1` equals `4`. -/
theorem ex2_prefixProd_one : hyperedgePrefixProd ex2M ex2L 1 = 4 := by
  rw [hyperedgePrefixProd_eq_prod]; dsimp; rw [Fin.prod_univ_one]; exact ex2_blockSize_zero
/-- Total hyperedge product for `m = (3, 4), L = (2, 2)` equals `20`. -/
theorem ex2_totalProd : hyperedgeTotalProd ex2M ex2L = 20 := by
  rw [hyperedgeTotalProd_def, Fin.prod_univ_two, ex2_blockSize_zero, ex2_blockSize_one]; decide
/-- Output polynomial degree bound for `m = (3, 4), L = (2, 2)` equals `19`. -/
theorem ex2_polyDegree : hyperedgePolyDegree ex2M ex2L = 19 := by
  rw [hyperedgePolyDegree_def, ex2_totalProd]
/-- Resilient worker count for `m = (3, 4), L = (2, 2)` equals `f + 20`. -/
theorem ex2_resilientNumber (f : ℕ) : hyperedgeResilientNumber ex2M ex2L f = f + 20 := by
  rw [hyperedgeResilientNumber_def, ex2_totalProd]
/-- Quotient-form resilient worker count for `m = (3, 4), L = (2, 2)` equals `f + 20`. -/
theorem ex2_resilientNumberDiv (f : ℕ) : hyperedgeResilientNumberDiv ex2M ex2L f = f + 20 := by
  rw [← hyperedgeResilientNumber_eq_div (fun i ↦ by fin_cases i <;> decide) f,
    ex2_resilientNumber]

/-- Encoding polynomial $\boldsymbol{A}^{(u)}_{0,-} + \boldsymbol{A}^{(u)}_{1,-} X$ on edge `0`. -/
theorem ex2_encodedPoly_zero {IdxRem R : Type*} [Semiring R]
    (N : FactoredSlicedNetwork 2 ex2M ex2L IdxRem R) (u : Fin 3) (γ : IdxRem) :
    hyperedgeEncodedPoly N 0 u γ =
      C (N.slicedTensor 0 u 0 γ) + C (N.slicedTensor 0 u 1 γ) * X := by
  rw [hyperedgeEncodedPoly_def, ex2_prefixProd_zero, Fin.sum_univ_two]; simp

/-- Encoding polynomial $\boldsymbol{B}^{(u)}_{0,-} + \boldsymbol{B}^{(u)}_{1,-} X^4$ on edge `1`.
-/
theorem ex2_encodedPoly_one {IdxRem R : Type*} [Semiring R]
    (N : FactoredSlicedNetwork 2 ex2M ex2L IdxRem R) (u : Fin 4) (γ : IdxRem) :
    hyperedgeEncodedPoly N 1 u γ =
      C (N.slicedTensor 1 u 0 γ) + C (N.slicedTensor 1 u 1 γ) * X ^ 4 := by
  rw [hyperedgeEncodedPoly_def, ex2_prefixProd_one, Fin.sum_univ_two]; simp

private theorem ex2_targetDeg_formula (a b : Fin 2) :
    hyperedgeTargetDeg ex2M ex2L (ex2Slice a b) = 3 * a.1 + 16 * b.1 := by
  rw [hyperedgeTargetDeg_def, Fin.sum_univ_two, ex2_prefixProd_zero, ex2_prefixProd_one]
  fin_cases a <;> fin_cases b <;> simp [ex2M, geomSum_def]
/-- Target exponent `0` for slice `(0, 0)`. -/
theorem ex2_targetDeg_00 : hyperedgeTargetDeg ex2M ex2L (ex2Slice 0 0) = 0 :=
  ex2_targetDeg_formula 0 0
/-- Target exponent `3` for slice `(1, 0)`. -/
theorem ex2_targetDeg_10 : hyperedgeTargetDeg ex2M ex2L (ex2Slice 1 0) = 3 :=
  ex2_targetDeg_formula 1 0
/-- Target exponent `16` for slice `(0, 1)`. -/
theorem ex2_targetDeg_01 : hyperedgeTargetDeg ex2M ex2L (ex2Slice 0 1) = 16 := by
  simpa using ex2_targetDeg_formula 0 1
/-- Target exponent `19` for slice `(1, 1)`. -/
theorem ex2_targetDeg_11 : hyperedgeTargetDeg ex2M ex2L (ex2Slice 1 1) = 19 := by
  simpa using ex2_targetDeg_formula 1 1

/-- Exact recovery of all four slice contractions at exponents `0, 3, 16, 19`. -/
theorem ex2_outputPoly_coeffs {IdxRem R : Type*} [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork 2 ex2M ex2L IdxRem R) :
    (hyperedgeOutputPoly N).coeff 0 = N.sliceContraction (ex2Slice 0 0) ∧
    (hyperedgeOutputPoly N).coeff 3 = N.sliceContraction (ex2Slice 1 0) ∧
    (hyperedgeOutputPoly N).coeff 16 = N.sliceContraction (ex2Slice 0 1) ∧
    (hyperedgeOutputPoly N).coeff 19 = N.sliceContraction (ex2Slice 1 1) := by
  have hm : ∀ i, 1 ≤ ex2M i := fun i ↦ by fin_cases i <;> decide
  have hL : ∀ i, 0 < ex2L i := fun i ↦ by fin_cases i <;> decide
  exact ⟨by rw [← ex2_targetDeg_00]; exact hyperedgeOutputPoly_coeff_targetDeg hm hL N _,
    by rw [← ex2_targetDeg_10]; exact hyperedgeOutputPoly_coeff_targetDeg hm hL N _,
    by rw [← ex2_targetDeg_01]; exact hyperedgeOutputPoly_coeff_targetDeg hm hL N _,
    by rw [← ex2_targetDeg_11]; exact hyperedgeOutputPoly_coeff_targetDeg hm hL N _⟩

/-- Coding gain $\Delta = 3f - 16$ in the `(3, 4), (2, 2)` hyperedge example. -/
theorem ex2_codingGain (f : ℕ) : hyperedgeCodingGain ex2M ex2L f = 3 * (f : ℤ) - 16 := by
  rw [hyperedgeCodingGain_eq (fun i ↦ by fin_cases i <;> decide) f, Fin.prod_univ_two,
    ex2_totalProd]; simp; ring

/-- Positivity threshold $0 < \Delta \iff 6 \le f$ in the `(3, 4), (2, 2)` hyperedge example. -/
theorem ex2_codingGain_pos_iff (f : ℕ) : 0 < hyperedgeCodingGain ex2M ex2L f ↔ 6 ≤ f := by
  rw [ex2_codingGain]; omega

/-- Concrete 7-node tensor network topology realizing the worked example with two non-adjacent
hyperedges of multiplicities `3` and `4` and closed dimensions `2` and `2`. -/
def ex2Topology : TensorNetworkTopology (Fin 7) (Fin 7) (Fin 2) where
  openDim _ := 1
  closedDim _ := 2
  incOpen v := {v}
  incClosed v := if v.1 < 3 then {0} else {1}

@[simp] theorem ex2Topology_openDim (e : Fin 7) : ex2Topology.openDim e = 1 := by rw [ex2Topology]
@[simp] theorem ex2Topology_closedDim (e : Fin 2) : ex2Topology.closedDim e = 2 := by
  rw [ex2Topology]
@[simp] theorem ex2Topology_edgeMultiplicity_zero : ex2Topology.edgeMultiplicity 0 = 3 := by
  have hset : ex2Topology.incidentNodes 0 = {0, 1, 2} := by
    ext v; rw [TensorNetworkTopology.mem_incidentNodes, ex2Topology]; fin_cases v <;> decide
  rw [TensorNetworkTopology.edgeMultiplicity_def, hset]; decide
@[simp] theorem ex2Topology_edgeMultiplicity_one : ex2Topology.edgeMultiplicity 1 = 4 := by
  have hset : ex2Topology.incidentNodes 1 = {3, 4, 5, 6} := by
    ext v; rw [TensorNetworkTopology.mem_incidentNodes, ex2Topology]; fin_cases v <;> decide
  rw [TensorNetworkTopology.edgeMultiplicity_def, hset]; decide

/-- Both closed hyperedges of `ex2Topology` are pairwise non-adjacent. -/
theorem ex2Topology_nonadj : Pairwise (fun i j : Fin 2 ↦ ex2Topology.AreNonAdjacent i j) := by
  intro i j hij; rw [TensorNetworkTopology.areNonAdjacent_def]; intro v ⟨hi, hj⟩
  dsimp only [ex2Topology] at hi hj; split_ifs at hi hj <;> exact hij (by simp_all)

/-- End-to-end $f$-resilient hyperedge scheme on `ex2Topology` recovering the full output tensor
`fun ω ↦ ex2Topology.contract A ω` with `f + 20` workers, per-worker contraction on
`ex2Topology.sliceTopology`, and coding gain `3 * f - 16`. -/
theorem ex2Topology_exists_isResilient {F : Type*} [Field F] [Infinite F] (f : ℕ) :
    ∃ C : DistributedCodingScheme (ex2Topology.NodeTensors F) (ex2Topology.OpenAssignment → F),
      C.numWorkers = f + 20 ∧ C.target = (fun A ω ↦ ex2Topology.contract A ω) ∧
      (∀ w (A : ex2Topology.NodeTensors F),
        ∃ encA : (ex2Topology.sliceTopology (Finset.univ.image id)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (ex2Topology.sliceTopology (Finset.univ.image id)).contract encA
              (ex2Topology.sliceOpenAssignment (Finset.univ.image id) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers 4 f : ℤ) - (C.numWorkers : ℤ) = 3 * (f : ℤ) - 16 := by
  have hm : ∀ i : Fin 2, 2 ≤ ex2Topology.edgeMultiplicity i := fun i ↦ by fin_cases i <;> simp
  have hL : ∀ i : Fin 2, 0 < ex2Topology.closedDim i := fun _ ↦ by simp
  obtain ⟨C, hW, ht, hw, hres, _⟩ := exists_topologyHyperedgeCodingScheme_isResilient_div (F := F)
    ex2Topology id Function.injective_id ex2Topology_nonadj hm hL f
  have hW' : C.numWorkers = f + 20 := by
    have h20 : (3 ^ 2 - 1) / (3 - 1) * ((4 ^ 2 - 1) / (4 - 1)) = 20 := by decide
    rw [hW, Fin.prod_univ_two]; simp only [id_eq, ex2Topology_closedDim,
      ex2Topology_edgeMultiplicity_zero, ex2Topology_edgeMultiplicity_one, h20]
  refine ⟨C, hW', ht, hw, hres, ?_⟩
  rw [hW', naiveReplicationWorkers_def]
  push_cast
  ring

/-- Real-valued node tensors on the genuine 7-node multi-hyperedge network `ex2Topology` setting
the slice-`1` entry on hyperedge `0` to `0` and all other entries to `1`. -/
def ex2RealNodeTensors : ex2Topology.NodeTensors ℝ :=
  fun v _ γ ↦
    if hv : v.1 < 3 then
      if (γ ⟨0, by dsimp [ex2Topology]; simp [hv]⟩).1 = 1 then 0 else 1
    else 1

/-- Canonical open-edge assignment on `ex2Topology`. -/
def ex2OpenAssignment : ex2Topology.OpenAssignment := fun _ ↦ ⟨0, by simp⟩

private local instance instUniqueEx2Rem : Unique (ex2Topology.RemClosedAssignment id) where
  default e := False.elim (e.2 (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩))
  uniq _ := funext fun e ↦ False.elim (e.2 (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩))

private theorem ex2Real_factored_entries
    (γRem : ex2Topology.RemClosedAssignment id) :
    let N := ex2Topology.toFactoredSlicedNetwork ex2RealNodeTensors ex2OpenAssignment
      id Function.injective_id ex2Topology_nonadj
    N.remainderTensor γRem = 1 ∧
      (∀ (u : Fin (ex2Topology.edgeMultiplicity 0)) (k : Fin (ex2Topology.closedDim 0)),
        N.slicedTensor 0 u k γRem = if k.1 = 1 then 0 else 1) ∧
      (∀ (u : Fin (ex2Topology.edgeMultiplicity 1)) (k : Fin (ex2Topology.closedDim 1)),
        N.slicedTensor 1 u k γRem = 1) := by
  intro N
  refine ⟨ex2Topology.toFactoredSlicedNetwork_remainderTensor_eq_one ex2RealNodeTensors
    ex2OpenAssignment id Function.injective_id ex2Topology_nonadj
    (fun v ↦ if hv : v.1 < 3 then ⟨0, by dsimp [ex2Topology]; simp [hv]⟩
      else ⟨1, by dsimp [ex2Topology]; simp [hv]⟩) γRem, fun u k ↦ ?_, fun u k ↦ ?_⟩
  · rcases ex2Topology.toFactoredSlicedNetwork_slicedTensor_spec ex2RealNodeTensors
      ex2OpenAssignment id Function.injective_id ex2Topology_nonadj 0 u k γRem with
      ⟨v, hv_inc, γLoc, hval, hγ⟩
    have hv3 : v.1 < 3 := by
      by_contra hge
      dsimp [ex2Topology] at hv_inc
      simp [hge] at hv_inc
    rw [hval]; dsimp only [ex2RealNodeTensors]; simp only [hv3, ↓reduceDIte]
    have hγ' : (γLoc ⟨0, by dsimp [ex2Topology]; simp [hv3]⟩).1 = k.1 := hγ
    rw [hγ']
  · rcases ex2Topology.toFactoredSlicedNetwork_slicedTensor_spec ex2RealNodeTensors
      ex2OpenAssignment id Function.injective_id ex2Topology_nonadj 1 u k γRem with
      ⟨v, hv_inc, γLoc, hval, _⟩
    have hv3 : ¬ v.1 < 3 := fun hlt ↦ by
      dsimp [ex2Topology] at hv_inc
      simp [hlt] at hv_inc
    rw [hval]; dsimp only [ex2RealNodeTensors]; simp only [hv3, ↓reduceDIte]

/-- Genuine-carrier counterexample over `ℝ` on `ex2Topology`: under all standing assumptions
($n = 2$ non-adjacent hyperedges with $m = (3, 4)$ and $L = (2, 2)$), the degree-`4` coefficient of
`hyperedgeOutputPoly` equals `4`, whereas the `(0, 1)` slice contraction equals `1` (while degree
`16` equals `1`). -/
theorem ex2Topology_coeff_4_ne_slice_01_real :
    let N := ex2Topology.toFactoredSlicedNetwork ex2RealNodeTensors ex2OpenAssignment
      id Function.injective_id ex2Topology_nonadj
    let s01 : SliceIndex (fun i ↦ ex2Topology.closedDim (id i)) :=
      fun | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨1, by simp⟩
    (hyperedgeOutputPoly N).coeff 4 = 4 ∧
      N.sliceContraction s01 = 1 ∧
      (hyperedgeOutputPoly N).coeff 4 ≠ N.sliceContraction s01 ∧
      (hyperedgeOutputPoly N).coeff 16 = N.sliceContraction s01 := by
  intro N s01
  obtain ⟨hrem1, hs0, hs1⟩ := ex2Real_factored_entries default
  have hP0 : hyperedgePrefixProd (fun i ↦ ex2Topology.edgeMultiplicity (id i))
      (fun i ↦ ex2Topology.closedDim (id i)) 0 = 1 :=
    hyperedgePrefixProd_zero _ _
  have hP1 : hyperedgePrefixProd (fun i ↦ ex2Topology.edgeMultiplicity (id i))
      (fun i ↦ ex2Topology.closedDim (id i)) 1 = 4 := by
    rw [show (fun i ↦ ex2Topology.edgeMultiplicity (id i)) = ex2M by ext i; fin_cases i <;> simp,
      show (fun i ↦ ex2Topology.closedDim (id i)) = ex2L by ext i; fin_cases i <;> simp]
    exact ex2_prefixProd_one
  have henc0 : ∀ u, hyperedgeEncodedPoly N 0 u default = 1 := fun u ↦ by
    rw [hyperedgeEncodedPoly_def, hP0]
    refine (Fintype.sum_equiv (finCongr (ex2Topology_closedDim 0)) _
      (fun j : Fin 2 ↦ C (if j.1 = 1 then (0 : ℝ) else 1) * X ^ (geomSum 3 j.1 * 1))
      fun j ↦ ?_).trans (by simp [Fin.sum_univ_two])
    rw [hs0]; simp
  have henc1 : ∀ u, hyperedgeEncodedPoly N 1 u default = 1 + X ^ 4 := fun u ↦ by
    rw [hyperedgeEncodedPoly_def, hP1]
    refine (Fintype.sum_equiv (finCongr (ex2Topology_closedDim 1)) _
      (fun j : Fin 2 ↦ (1 : ℝ[X]) * X ^ (geomSum 4 j.1 * 4))
      fun j ↦ ?_).trans (by simp [Fin.sum_univ_two, geomSum_def])
    rw [hs1]; simp
  have hpoly : hyperedgeOutputPoly N = (1 + X ^ 4 : ℝ[X]) ^ 4 := by
    rw [hyperedgeOutputPoly_def, Fintype.sum_unique, hrem1, map_one, mul_one, Fin.prod_univ_two,
      hyperedgeEdgePoly_def, hyperedgeEdgePoly_def]
    simp only [henc0, henc1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      id_eq, ex2Topology_edgeMultiplicity_zero, ex2Topology_edgeMultiplicity_one, one_pow, one_mul]
  have hexpand : (1 + X ^ 4 : ℝ[X]) ^ 4 =
      1 + C 4 * X ^ 4 + C 6 * X ^ 8 + C 4 * X ^ 12 + X ^ 16 := by
    simp only [map_ofNat]; ring
  have hc4 : (hyperedgeOutputPoly N).coeff 4 = 4 := by
    rw [hpoly, hexpand]; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hc16 : (hyperedgeOutputPoly N).coeff 16 = 1 := by
    rw [hpoly, hexpand]; simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hslice : N.sliceContraction s01 = 1 := by
    rw [FactoredSlicedNetwork.sliceContraction_def, Fintype.sum_unique, hrem1, mul_one,
      Fin.prod_univ_two]
    have hp0 : (∏ u, N.slicedTensor 0 u (s01 0) default) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by rw [hs0]; rfl
    have hp1 : (∏ u, N.slicedTensor 1 u (s01 1) default) = 1 :=
      Finset.prod_eq_one fun u _ ↦ hs1 u (s01 1)
    rw [hp0, hp1, mul_one]
  exact ⟨hc4, hslice, by rw [hc4, hslice]; norm_num, by rw [hc16, hslice]⟩

/-- Genuine-carrier counterexample over `ℝ` on `ex2Topology`: replacing the last-edge encoding
polynomial with the constant-exponent display $\sum_{j=0}^{L_n - 1} \boldsymbol{Z}^{(u)}_{j,-}
X^{P_{n-1}}$ collapses all slices on the last edge into a single power $X^{16}$, giving degree-`0`
coefficient `0` instead of the `(0, 0)` slice contraction `1`. -/
theorem ex2Topology_constantExp_ne_slice_00_real :
    let N := ex2Topology.toFactoredSlicedNetwork ex2RealNodeTensors ex2OpenAssignment
      id Function.injective_id ex2Topology_nonadj
    let s00 : SliceIndex (fun i ↦ ex2Topology.closedDim (id i)) :=
      fun | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨0, by simp⟩
    let P1 := hyperedgePrefixProd (fun i ↦ ex2Topology.edgeMultiplicity (id i))
      (fun i ↦ ex2Topology.closedDim (id i)) 1
    let unscaledOut : ℝ[X] := ∑ γ,
      (hyperedgeEdgePoly N 0 γ *
        ∏ u : Fin (ex2Topology.edgeMultiplicity 1),
          ∑ j : Fin (ex2Topology.closedDim 1), C (N.slicedTensor 1 u j γ) * X ^ P1) *
        C (N.remainderTensor γ)
    unscaledOut.coeff 0 = 0 ∧ N.sliceContraction s00 = 1 ∧
      unscaledOut.coeff 0 ≠ N.sliceContraction s00 := by
  intro N s00 P1 unscaledOut
  obtain ⟨hrem1, hs0, hs1⟩ := ex2Real_factored_entries default
  have hP1 : P1 = 4 := by
    dsimp only [P1]
    rw [show (fun i ↦ ex2Topology.edgeMultiplicity (id i)) = ex2M by ext i; fin_cases i <;> simp,
      show (fun i ↦ ex2Topology.closedDim (id i)) = ex2L by ext i; fin_cases i <;> simp]
    exact ex2_prefixProd_one
  have h0 : unscaledOut.coeff 0 = 0 := by
    dsimp only [unscaledOut]
    rw [Fintype.sum_unique, hrem1, map_one, mul_one]
    have hfac : ∀ u, (∑ j : Fin (ex2Topology.closedDim 1),
        C (N.slicedTensor 1 u j default) * X ^ P1) = C 2 * X ^ 4 := fun u ↦ by
      rw [hP1]
      refine (Fintype.sum_equiv (finCongr (ex2Topology_closedDim 1)) _
        (fun _ : Fin 2 ↦ (1 : ℝ[X]) * X ^ 4) fun j ↦ ?_).trans
        (by simp only [Fin.sum_univ_two, map_ofNat]; ring)
      rw [hs1]; simp
    have hprod1 : (∏ u : Fin (ex2Topology.edgeMultiplicity 1),
        ∑ j : Fin (ex2Topology.closedDim 1), C (N.slicedTensor 1 u j default) * X ^ P1) =
        C 16 * X ^ 16 := by
      simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ex2Topology_edgeMultiplicity_one, map_ofNat]; ring
    rw [hprod1, mul_comm, mul_assoc, Polynomial.coeff_C_mul,
      show X ^ 16 * hyperedgeEdgePoly N 0 default = hyperedgeEdgePoly N 0 default * X ^ 16 from
        mul_comm _ _,
      Polynomial.coeff_mul_X_pow' _ 16 0]
    simp
  have hslice : N.sliceContraction s00 = 1 := by
    rw [FactoredSlicedNetwork.sliceContraction_def, Fintype.sum_unique, hrem1, mul_one,
      Fin.prod_univ_two]
    have hp0 : (∏ u, N.slicedTensor 0 u (s00 0) default) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by rw [hs0]; rfl
    have hp1 : (∏ u, N.slicedTensor 1 u (s00 1) default) = 1 :=
      Finset.prod_eq_one fun u _ ↦ hs1 u (s00 1)
    rw [hp0, hp1, mul_one]
  exact ⟨h0, hslice, by rw [h0, hslice]; norm_num⟩

/-! ### 3. Comparison with the 2-Node Code ($m_i = 2$ and General $m_i \ge 2$) -/

private theorem two_mul_sub_one_le_two_pow_sub_one : ∀ {l : ℕ}, 1 ≤ l → 2 * l - 1 ≤ 2 ^ l - 1
  | 0, hl => by omega
  | 1, _ => by decide
  | l + 2, _ => by
    have ih := two_mul_sub_one_le_two_pow_sub_one (l := l + 1) (by omega)
    have hpow : 2 ≤ 2 ^ (l + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ l + 1)
    rw [pow_succ']; omega

private theorem two_mul_sub_one_lt_two_pow_sub_one : ∀ {l : ℕ}, 3 ≤ l → 2 * l - 1 < 2 ^ l - 1
  | 0, hl | 1, hl | 2, hl => by omega
  | 3, _ => by decide
  | l + 4, _ => by
    have ih := two_mul_sub_one_lt_two_pow_sub_one (l := l + 3) (by omega)
    have hpow : 4 ≤ 2 ^ (l + 3) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ l + 3)
    rw [pow_succ']; omega

private theorem two_mul_mul_sub_one_le {A l : ℕ} (hA : 1 ≤ A) (hl : 1 ≤ l) :
    2 * (A * l) - 1 ≤ (2 * A - 1) * (2 * l - 1) := by
  have h1 : 1 ≤ 2 * A := by omega
  have h2 : 1 ≤ 2 * l := by omega
  have h3 : 1 ≤ 2 * (A * l) := by nlinarith
  zify [h1, h2, h3]; nlinarith

private theorem two_mul_mul_sub_one_lt {A l : ℕ} (hA : 2 ≤ A) (hl : 2 ≤ l) :
    2 * (A * l) - 1 < (2 * A - 1) * (2 * l - 1) := by
  have h1 : 1 ≤ 2 * A := by omega
  have h2 : 1 ≤ 2 * l := by omega
  have h3 : 1 ≤ 2 * (A * l) := by nlinarith
  zify [h1, h2, h3]; nlinarith

private theorem two_mul_prod_sub_one_le_aux :
    ∀ {n : ℕ} (L : Fin n → ℕ), (∀ i, 0 < L i) →
      2 * (∏ i : Fin n, L i) - 1 ≤ ∏ i : Fin n, (2 ^ L i - 1)
  | 0, _, _ => by simp
  | n + 1, L, hL => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set A : ℕ := ∏ i : Fin n, L (Fin.castSucc i); set l : ℕ := L (Fin.last n)
    have hA : 1 ≤ A := Finset.prod_pos fun (i : Fin n) _ ↦ hL (Fin.castSucc i)
    have hl : 1 ≤ l := hL (Fin.last n)
    exact le_trans (two_mul_mul_sub_one_le hA hl) (Nat.mul_le_mul
      (two_mul_prod_sub_one_le_aux (fun i : Fin n ↦ L (Fin.castSucc i)) fun i ↦ hL _)
      (two_mul_sub_one_le_two_pow_sub_one hl))

private theorem two_mul_prod_sub_one_lt_aux :
    ∀ {n : ℕ} (L : Fin n → ℕ), (∀ i, 0 < L i) → 3 ≤ ∏ i : Fin n, L i →
      2 * (∏ i : Fin n, L i) - 1 < ∏ i : Fin n, (2 ^ L i - 1)
  | 0, _, _, h3 => by simp at h3
  | n + 1, L, hL, h3 => by
    rw [Fin.prod_univ_castSucc] at h3
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set A : ℕ := ∏ i : Fin n, L (Fin.castSucc i); set l : ℕ := L (Fin.last n)
    have hA : 1 ≤ A := Finset.prod_pos fun (i : Fin n) _ ↦ hL (Fin.castSucc i)
    have hl : 1 ≤ l := hL (Fin.last n)
    have hAB := two_mul_prod_sub_one_le_aux (fun i : Fin n ↦ L (Fin.castSucc i)) fun i ↦ hL _
    have hlB := two_mul_sub_one_le_two_pow_sub_one hl
    by_cases hA1 : A = 1
    · have hl3 : 3 ≤ l := by rw [hA1, one_mul] at h3; exact h3
      have hB : 1 ≤ ∏ i : Fin n, (2 ^ L (Fin.castSucc i) - 1) := by
        have : 1 ≤ 2 * A - 1 := by omega
        exact le_trans this hAB
      have hlt : 2 * (A * l) - 1 < 2 ^ l - 1 := by
        rw [hA1, one_mul]; exact two_mul_sub_one_lt_two_pow_sub_one hl3
      calc 2 * (A * l) - 1 < 2 ^ l - 1 := hlt
        _ ≤ (∏ i : Fin n, (2 ^ L (Fin.castSucc i) - 1)) * (2 ^ l - 1) :=
          Nat.le_mul_of_pos_left _ hB
    · by_cases hl1 : l = 1
      · have hA3 : 3 ≤ A := by rw [hl1, mul_one] at h3; exact h3
        have ih := two_mul_prod_sub_one_lt_aux (fun i : Fin n ↦ L (Fin.castSucc i))
          (fun i ↦ hL _) hA3
        rw [hl1, mul_one, show 2 ^ 1 - 1 = 1 from rfl, mul_one]; exact ih
      · exact lt_of_lt_of_le (two_mul_mul_sub_one_lt (by omega) (by omega))
          (Nat.mul_le_mul hAB hlB)

section RemarkComparison
variable {n : ℕ} {m L : Fin n → ℕ}

/-- Upper bound `2 * numSlices L - 1 ≤ hyperedgeTotalProd (fun _ ↦ 2) L`. -/
theorem two_mul_numSlices_sub_one_le_hyperedgeTotalProd_two (hL : ∀ i, 0 < L i) :
    2 * numSlices L - 1 ≤ hyperedgeTotalProd (fun _ ↦ 2) L := by
  rw [numSlices_def, hyperedgeTotalProd_def]; simp_rw [hyperedgeBlockSize_two_left]
  exact two_mul_prod_sub_one_le_aux L hL

/-- Monotonicity of `hyperedgeTotalProd m L` in the multiplicity profile `m`. -/
theorem hyperedgeTotalProd_mono_m {m₁ m₂ : Fin n → ℕ} (hm : ∀ i, m₁ i ≤ m₂ i) :
    hyperedgeTotalProd m₁ L ≤ hyperedgeTotalProd m₂ L := by
  rw [hyperedgeTotalProd_def, hyperedgeTotalProd_def]
  exact Finset.prod_le_prod fun i _ ↦ by
    rw [hyperedgeBlockSize_def, hyperedgeBlockSize_def]; exact geomSum_mono_left (hm i) (L i)

/-- Strict monotonicity of `hyperedgeTotalProd` when some edge with `L i ≥ 2` has strictly larger
multiplicity. -/
theorem hyperedgeTotalProd_lt_of_lt_m {m₁ m₂ : Fin n → ℕ} (hm : ∀ i, m₁ i ≤ m₂ i)
    (hL : ∀ i, 0 < L i) (hlt : ∃ i : Fin n, m₁ i < m₂ i ∧ 2 ≤ L i) :
    hyperedgeTotalProd m₁ L < hyperedgeTotalProd m₂ L := by
  obtain ⟨i₀, hi₀, hLi₀⟩ := hlt
  rw [hyperedgeTotalProd_def, hyperedgeTotalProd_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h1 : hyperedgeBlockSize m₁ L i₀ < hyperedgeBlockSize m₂ L i₀ := by
    rw [hyperedgeBlockSize_def, hyperedgeBlockSize_def]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hLi₀
    have hsum : ∀ t : ℕ, geomSum (m₁ i₀) (t + 2) < geomSum (m₂ i₀) (t + 2) := fun t ↦ by
      induction t with
      | zero => rw [geomSum_def, geomSum_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp; omega
      | succ t ih =>
        rw [geomSum_succ (m₁ i₀), geomSum_succ (m₂ i₀)]
        exact Nat.add_lt_add_of_lt_of_le ih (Nat.pow_le_pow_left (hm i₀) (t + 2))
    simpa [hk, Nat.add_comm] using hsum k
  have hrest_pos := Finset.prod_pos (fun i (_ : i ∈ Finset.univ.erase i₀) ↦
    hyperedgeBlockSize_pos (m := m₁) hL i)
  have hrest_le : (∏ i ∈ Finset.univ.erase i₀, hyperedgeBlockSize m₁ L i) ≤
      ∏ i ∈ Finset.univ.erase i₀, hyperedgeBlockSize m₂ L i :=
    Finset.prod_le_prod fun i _ ↦ by
      rw [hyperedgeBlockSize_def, hyperedgeBlockSize_def]; exact geomSum_mono_left (hm i) (L i)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hrest_pos) (Nat.mul_le_mul_left _ hrest_le)

private theorem numSlices_pos (hL : ∀ i, 0 < L i) : 0 < numSlices L := by
  rw [numSlices_def]; exact Finset.prod_pos fun i _ ↦ hL i

/-- Resilient threshold comparison: `f + 2 * numSlices L - 1 ≤ hyperedgeResilientNumber m L f`
whenever `∀ i, 2 ≤ m i` and `∀ i, 0 < L i`. -/
theorem twoNode_resilient_le_hyperedgeResilient (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ) :
    f + 2 * numSlices L - 1 ≤ hyperedgeResilientNumber m L f := by
  have h1 := two_mul_numSlices_sub_one_le_hyperedgeTotalProd_two hL
  have h2 := hyperedgeTotalProd_mono_m (L := L) hm
  have hN := numSlices_pos hL; rw [hyperedgeResilientNumber_def]; omega

/-- Quotient-form resilient threshold comparison for `∀ i, 2 ≤ m i` and `∀ i, 0 < L i`. -/
theorem twoNode_resilient_le_hyperedgeResilientDiv (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i)
    (f : ℕ) : f + 2 * numSlices L - 1 ≤ f + ∏ i : Fin n, (m i ^ L i - 1) / (m i - 1) := by
  rw [← hyperedgeResilientNumberDiv_def, ← hyperedgeResilientNumber_eq_div hm f]
  exact twoNode_resilient_le_hyperedgeResilient hm hL f

private theorem three_le_numSlices_of_strict (hL : ∀ i, 0 < L i)
    (hstrict : (∃ i : Fin n, 3 ≤ L i) ∨ (∃ i j : Fin n, i ≠ j ∧ 2 ≤ L i ∧ 2 ≤ L j)) :
    3 ≤ numSlices L := by
  rw [numSlices_def]
  rcases hstrict with ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩
  · exact le_trans hi (Nat.le_of_dvd (Finset.prod_pos fun k _ ↦ hL k)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  · have hdvd : L i * L j ∣ ∏ k : Fin n, L k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm,
          Finset.mem_univ j⟩), ← mul_assoc]
      exact dvd_mul_right _ _
    have h4 : 4 ≤ L i * L j := by nlinarith
    exact le_trans (by omega) (Nat.le_of_dvd (Finset.prod_pos fun k _ ↦ hL k) hdvd)

/-- Strict resilient-threshold gap at $m_i = 2$ whenever `3 ≤ numSlices L`. -/
theorem twoNode_resilient_lt_hyperedgeResilient_two_of_le (hL : ∀ i, 0 < L i)
    (h3 : 3 ≤ numSlices L) (f : ℕ) :
    f + 2 * numSlices L - 1 < hyperedgeResilientNumber (fun _ ↦ 2) L f := by
  have hlt : 2 * numSlices L - 1 < hyperedgeTotalProd (fun _ ↦ 2) L := by
    rw [numSlices_def] at h3
    rw [numSlices_def, hyperedgeTotalProd_def]; simp_rw [hyperedgeBlockSize_two_left]
    exact two_mul_prod_sub_one_lt_aux L hL h3
  have hN := numSlices_pos hL; rw [hyperedgeResilientNumber_def]; omega

/-- Strict resilient-threshold gap at $m_i = 2$ when some $L_i > 2$ or two edges have
$L_i \ge 2$. -/
theorem twoNode_resilient_lt_hyperedgeResilient_two (hL : ∀ i, 0 < L i)
    (hstrict : (∃ i : Fin n, 3 ≤ L i) ∨ (∃ i j : Fin n, i ≠ j ∧ 2 ≤ L i ∧ 2 ≤ L j)) (f : ℕ) :
    f + 2 * numSlices L - 1 < hyperedgeResilientNumber (fun _ ↦ 2) L f :=
  twoNode_resilient_lt_hyperedgeResilient_two_of_le hL (three_le_numSlices_of_strict hL hstrict) f

private theorem hyperedgeCodingGain_lt_twoNode_of_resilient_lt (hL : ∀ i, 0 < L i) {f : ℕ}
    (hres : f + 2 * numSlices L - 1 < hyperedgeResilientNumber m L f) :
    hyperedgeCodingGain m L f < ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) := by
  have hN := numSlices_pos hL; rw [hyperedgeCodingGain_eq_sub hL f, naiveReplicationWorkers_def]
  have hresZ : (f : ℤ) + 2 * (numSlices L : ℤ) - 1 < (hyperedgeResilientNumber m L f : ℤ) := by
    zify [hN] at hres; omega
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith

/-- Coding gain comparison: hyperedge code gain at `m_i ≥ 2` never exceeds the 2-node code gain
`(numSlices L - 1) * (f - 1)`. -/
theorem hyperedgeCodingGain_le_twoNodeGain (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ) :
    hyperedgeCodingGain m L f ≤ ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) := by
  have hres := twoNode_resilient_le_hyperedgeResilient hm hL f
  have hN := numSlices_pos hL; rw [hyperedgeCodingGain_eq_sub hL f, naiveReplicationWorkers_def]
  have hresZ : (f : ℤ) + 2 * (numSlices L : ℤ) - 1 ≤ (hyperedgeResilientNumber m L f : ℤ) := by
    zify [hN] at hres; omega
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith

/-- Strict coding-gain advantage of the 2-node code when `∃ i, 3 ≤ L i` or two sliced edges have
`2 ≤ L i`. -/
theorem hyperedgeCodingGain_lt_twoNodeGain_of_strict (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i)
    (hstrict : (∃ i : Fin n, 3 ≤ L i) ∨ (∃ i j : Fin n, i ≠ j ∧ 2 ≤ L i ∧ 2 ≤ L j)) (f : ℕ) :
    hyperedgeCodingGain m L f < ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) := by
  have hres2 := twoNode_resilient_lt_hyperedgeResilient_two hL hstrict f
  have hmono : hyperedgeResilientNumber (fun _ ↦ 2) L f ≤ hyperedgeResilientNumber m L f := by
    rw [hyperedgeResilientNumber_def, hyperedgeResilientNumber_def]
    exact Nat.add_le_add_left (hyperedgeTotalProd_mono_m hm) f
  exact hyperedgeCodingGain_lt_twoNode_of_resilient_lt hL (lt_of_lt_of_le hres2 hmono)

/-- Strict coding-gain advantage of the 2-node code when some sliced edge has `3 ≤ L i`. -/
theorem hyperedgeCodingGain_lt_twoNodeGain_of_large_dim (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i)
    (hlt : ∃ i : Fin n, 3 ≤ L i) (f : ℕ) :
    hyperedgeCodingGain m L f < ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) :=
  hyperedgeCodingGain_lt_twoNodeGain_of_strict hm hL (Or.inl hlt) f

/-- Strict coding-gain advantage of the 2-node code when `2 ≤ n` and `∀ i, 2 ≤ L i`. -/
theorem hyperedgeCodingGain_lt_twoNodeGain_of_two_sliced_edges (hn : 2 ≤ n)
    (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 2 ≤ L i) (f : ℕ) :
    hyperedgeCodingGain m L f < ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) :=
  hyperedgeCodingGain_lt_twoNodeGain_of_strict hm (fun i ↦ lt_of_lt_of_le (by decide) (hL i))
    (Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simpa using congrArg Fin.val h, hL _, hL _⟩)
    f

/-- Strict coding-gain degradation when any sliced hyperedge has `2 < m i` and `2 ≤ L i`. -/
theorem hyperedgeCodingGain_lt_twoNodeGain_of_hyperedge (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i)
    (hhyp : ∃ i : Fin n, 2 < m i ∧ 2 ≤ L i) (f : ℕ) :
    hyperedgeCodingGain m L f < ((numSlices L : ℤ) - 1) * ((f : ℤ) - 1) := by
  have hres2 := twoNode_resilient_le_hyperedgeResilient (fun _ ↦ le_rfl) hL f
  have hlt := hyperedgeTotalProd_lt_of_lt_m hm hL hhyp
  refine hyperedgeCodingGain_lt_twoNode_of_resilient_lt hL ?_
  rw [hyperedgeResilientNumber_def] at hres2 ⊢; omega
end RemarkComparison

end

end Papers.arxiv_2405_13946
