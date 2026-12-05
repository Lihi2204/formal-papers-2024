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
public import Papers.arxiv_2405_13946.NetworkSlicing
public import Papers.arxiv_2405_13946.CodedScheme
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 2-Node Coded Tensor Network Contraction Scheme

This module formalizes the 2-node polynomial coding scheme for parallel tensor network contraction
sliced along $n$ pairwise non-adjacent 2-node indices, its polynomial degree and single-coefficient
alignment proofs, the $f$-resilient worker threshold $f + 2\prod_{i=1}^n L_i - 1$, the coding gain
$\Delta = (\prod_{i=1}^n L_i - 1)(f - 1)$, and per-worker realization on `G.sliceTopology` from
Lee, González-García, Zhang, and Jeong (`arXiv:2405.13946v1`).

## Main declarations

* `Papers.arxiv_2405_13946.twoNodeTemplatePolyOne`,
  `Papers.arxiv_2405_13946.twoNodeTemplatePolyTwo`,
  `Papers.arxiv_2405_13946.twoNodeEncodedPoly`, `Papers.arxiv_2405_13946.twoNodePairPoly`,
  and `Papers.arxiv_2405_13946.twoNodeOutputPoly`: forward and reverse template polynomials,
  mixed-radix encoded node polynomials, edge pair products, and worker output polynomial.
* `Papers.arxiv_2405_13946.twoNodeOutputPoly_natDegree_le` and
  `Papers.arxiv_2405_13946.twoNodeOutputPoly_coeff_target`: degree bound $2(N - 1)$ and exact
  alignment of `finalContraction` in the degree-$(N - 1)$ coefficient.
* `Papers.arxiv_2405_13946.twoNodeResilientNumber`,
  `Papers.arxiv_2405_13946.twoNodeCodingGain`,
  `Papers.arxiv_2405_13946.twoNodeCodingScheme`, and
  `Papers.arxiv_2405_13946.topologyTwoNodeCodingScheme`: 2-node resilient worker threshold
  $f + 2N - 1$, coding gain $(N - 1)(f - 1)$, and end-to-end distributed coding schemes on
  `FactoredSlicedNetwork` and `TensorNetworkTopology`.
* `Papers.arxiv_2405_13946.twoNodeCodingScheme_isResilient`,
  `Papers.arxiv_2405_13946.topologyTwoNodeCodingScheme_isResilient`,
  `Papers.arxiv_2405_13946.topologyTwoNodeCodingScheme_workerEval_eq_sliceTopology_contract`,
  `Papers.arxiv_2405_13946.exists_topologyTwoNodeCodingScheme_isResilient`, and
  `Papers.arxiv_2405_13946.exists_topologyTwoNodeCodingScheme_isResilient_of_card_le`:
  end-to-end $f$-resilience and per-worker realization as a contraction on `G.sliceTopology`.

## Source correspondence

* Section IV-A Theorem 1 (`results.tex` lines 23–49): `twoNodeResilientNumber`, `twoNodeCodingGain`,
  `twoNodeCodingGain_eq`, `twoNodeCodingScheme_isResilient`,
  `topologyTwoNodeCodingScheme_isResilient`,
  `topologyTwoNodeCodingScheme_workerEval_eq_sliceTopology_contract`,
  `exists_topologyTwoNodeCodingScheme_isResilient`,
  `exists_topologyTwoNodeCodingScheme_isResilient_of_card_le`.
* Appendix A (`appendix.tex` lines 2–92): `twoNodeTemplatePolyOne`,
  `twoNodeTemplatePolyTwo`, `twoNodeEncodedPoly`, `twoNodePairPoly_natDegree_le`,
  `twoNodePairPoly_coeff_target`, `twoNodeOutputPoly_natDegree_le`,
  `twoNodeOutputPoly_coeff_target`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_13946

open Polynomial

public section

/-! ### 1. Template, Encoding, and Output Polynomials for the 2-Node Code -/

/-- Forward template polynomial $p^{(1)}(x) = \sum_{k=0}^{l-1} x^k$ for the 2-node code. -/
noncomputable def twoNodeTemplatePolyOne (R : Type*) [Semiring R] (l : ℕ) : R[X] :=
  ∑ k : Fin l, Polynomial.X ^ k.1

/-- Definitional expansion of `twoNodeTemplatePolyOne`. -/
theorem twoNodeTemplatePolyOne_def (R : Type*) [Semiring R] (l : ℕ) :
    twoNodeTemplatePolyOne R l = ∑ k : Fin l, Polynomial.X ^ k.1 := by rw [twoNodeTemplatePolyOne]

@[simp, grind =] theorem twoNodeTemplatePolyOne_eval (R : Type*) [Semiring R] (l : ℕ) (x : R) :
    (twoNodeTemplatePolyOne R l).eval x = ∑ k : Fin l, x ^ k.1 := by
  rw [twoNodeTemplatePolyOne_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_X_pow]

/-- Reverse template polynomial $p^{(2)}(x) = \sum_{k=0}^{l-1} x^{l - 1 - k}$. -/
noncomputable def twoNodeTemplatePolyTwo (R : Type*) [Semiring R] (l : ℕ) : R[X] :=
  ∑ k : Fin l, Polynomial.X ^ (l - 1 - k.1)

/-- Definitional expansion of `twoNodeTemplatePolyTwo`. -/
theorem twoNodeTemplatePolyTwo_def (R : Type*) [Semiring R] (l : ℕ) :
    twoNodeTemplatePolyTwo R l = ∑ k : Fin l, Polynomial.X ^ (l - 1 - k.1) := by
  rw [twoNodeTemplatePolyTwo]

@[simp, grind =] theorem twoNodeTemplatePolyTwo_eval (R : Type*) [Semiring R] (l : ℕ) (x : R) :
    (twoNodeTemplatePolyTwo R l).eval x = ∑ k : Fin l, x ^ (l - 1 - k.1) := by
  rw [twoNodeTemplatePolyTwo_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_X_pow]

/-- Reindexing via `Fin.revPerm` shows `twoNodeTemplatePolyTwo R l = twoNodeTemplatePolyOne R l`. -/
theorem twoNodeTemplatePolyTwo_eq_one (R : Type*) [Semiring R] (l : ℕ) :
    twoNodeTemplatePolyTwo R l = twoNodeTemplatePolyOne R l := by
  rw [twoNodeTemplatePolyTwo_def, twoNodeTemplatePolyOne_def]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
    rw [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega

section TwoNodeEncoding
variable {n : ℕ} {L : Fin n → ℕ} {IdxRem R : Type*} [CommSemiring R]

/-- Encoded polynomial for node `u : Fin 2` along edge `i` at `γ`: node `0` uses exponents
$k \cdot \prod_{j < i} L_j$ and node `1` uses $(L_i - 1 - k) \cdot \prod_{j < i} L_j$. -/
noncomputable def twoNodeEncodedPoly (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (u : Fin 2) (γ : IdxRem) : R[X] :=
  if u.1 = 0 then
    ∑ k : Fin (L i), Polynomial.C (N.slicedTensor i 0 k γ) * Polynomial.X ^ (k.1 * prefixProd L i)
  else
    ∑ k : Fin (L i),
      Polynomial.C (N.slicedTensor i 1 k γ) * Polynomial.X ^ ((L i - 1 - k.1) * prefixProd L i)

@[simp] theorem twoNodeEncodedPoly_zero (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    twoNodeEncodedPoly N i 0 γ = ∑ k : Fin (L i),
      Polynomial.C (N.slicedTensor i 0 k γ) * Polynomial.X ^ (k.1 * prefixProd L i) := by
  rw [twoNodeEncodedPoly]; simp

@[simp] theorem twoNodeEncodedPoly_one (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    twoNodeEncodedPoly N i 1 γ = ∑ k : Fin (L i), Polynomial.C (N.slicedTensor i 1 k γ) *
      Polynomial.X ^ ((L i - 1 - k.1) * prefixProd L i) := by
  rw [twoNodeEncodedPoly]; simp

/-- Unit-subtensor evaluation of `twoNodeEncodedPoly N i 0 γ` gives `twoNodeTemplatePolyOne`. -/
theorem twoNodeEncodedPoly_zero_eval_ones (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) (h1 : ∀ k, N.slicedTensor i 0 k γ = 1) (x : R) :
    (twoNodeEncodedPoly N i 0 γ).eval x =
      (twoNodeTemplatePolyOne R (L i)).eval (x ^ prefixProd L i) := by
  rw [twoNodeEncodedPoly_zero, twoNodeTemplatePolyOne_eval, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [h1 k, map_one, one_mul, eval_pow, eval_X, ← pow_mul, mul_comm]

/-- Unit-subtensor evaluation of `twoNodeEncodedPoly N i 1 γ` gives `twoNodeTemplatePolyTwo`. -/
theorem twoNodeEncodedPoly_one_eval_ones (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) (h1 : ∀ k, N.slicedTensor i 1 k γ = 1) (x : R) :
    (twoNodeEncodedPoly N i 1 γ).eval x =
      (twoNodeTemplatePolyTwo R (L i)).eval (x ^ prefixProd L i) := by
  rw [twoNodeEncodedPoly_one, twoNodeTemplatePolyTwo_eval, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [h1 k, map_one, one_mul, eval_pow, eval_X, ← pow_mul, mul_comm]

/-- Product of the two encoded polynomials along sliced 2-node edge `i` at `γ`. -/
noncomputable def twoNodePairPoly (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) : R[X] :=
  twoNodeEncodedPoly N i 0 γ * twoNodeEncodedPoly N i 1 γ

/-- Definitional expansion of `twoNodePairPoly`. -/
theorem twoNodePairPoly_def (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    twoNodePairPoly N i γ = twoNodeEncodedPoly N i 0 γ * twoNodeEncodedPoly N i 1 γ := by
  rw [twoNodePairPoly]

/-- Encoded worker network obtained by evaluating the 2-node encoding polynomials at `x`. -/
noncomputable def twoNodeEncodedWorker (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (x : R) : EncodedWorkerNetwork n (fun _ ↦ 2) IdxRem R where
  encodedTensor i u γ := (twoNodeEncodedPoly N i u γ).eval x
  remainderTensor := N.remainderTensor

@[simp, grind =] theorem twoNodeEncodedWorker_encodedTensor
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) (x : R)
    (i : Fin n) (u : Fin 2) (γ : IdxRem) :
    (twoNodeEncodedWorker N x).encodedTensor i u γ = (twoNodeEncodedPoly N i u γ).eval x := by
  rw [twoNodeEncodedWorker]

@[simp, grind =] theorem twoNodeEncodedWorker_remainderTensor
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) (x : R) :
    (twoNodeEncodedWorker N x).remainderTensor = N.remainderTensor := by rw [twoNodeEncodedWorker]

/-- Output polynomial $\tilde{\boldsymbol{\sigma}}(X)$ of the encoded 2-node worker network. -/
noncomputable def twoNodeOutputPoly [Fintype IdxRem]
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) : R[X] :=
  ∑ γ : IdxRem, (∏ i : Fin n, twoNodePairPoly N i γ) * Polynomial.C (N.remainderTensor γ)

/-- Definitional expansion of `twoNodeOutputPoly`. -/
theorem twoNodeOutputPoly_def [Fintype IdxRem]
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) :
    twoNodeOutputPoly N = ∑ γ : IdxRem,
      (∏ i : Fin n, twoNodePairPoly N i γ) * Polynomial.C (N.remainderTensor γ) := by
  rw [twoNodeOutputPoly]

/-- Evaluating `twoNodeOutputPoly N` at `x` gives `(twoNodeEncodedWorker N x).workerContraction`.
-/
theorem twoNodeOutputPoly_eval [Fintype IdxRem]
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) (x : R) :
    (twoNodeOutputPoly N).eval x = (twoNodeEncodedWorker N x).workerContraction := by
  rw [twoNodeOutputPoly_def, EncodedWorkerNetwork.workerContraction_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [eval_mul, eval_C, eval_prod]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [twoNodePairPoly_def, eval_mul, Fin.prod_univ_two,
    twoNodeEncodedWorker_encodedTensor, twoNodeEncodedWorker_encodedTensor]

/-! ### 2. Degree Bounds and Coefficient Alignment -/

private theorem natDegree_C_mul_X_pow_le {S : Type*} [Semiring S] (c : S) (d : ℕ) :
    (Polynomial.C c * Polynomial.X ^ d).natDegree ≤ d :=
  Polynomial.natDegree_mul_le.trans (by
    simpa using Nat.add_le_add (by simp : (Polynomial.C c).natDegree ≤ 0)
      (Polynomial.natDegree_X_pow_le d))

/-- Degree bound for each encoded tensor polynomial: `natDegree ≤ (L i - 1) * prefixProd L i`. -/
theorem twoNodeEncodedPoly_natDegree_le (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (u : Fin 2) (γ : IdxRem) :
    (twoNodeEncodedPoly N i u γ).natDegree ≤ (L i - 1) * prefixProd L i := by
  rcases u with ⟨_ | u', hu⟩
  · rw [show (⟨0, hu⟩ : Fin 2) = 0 from rfl, twoNodeEncodedPoly_zero]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt k.2))
  · rw [show (⟨u' + 1, hu⟩ : Fin 2) = 1 from Fin.ext (by simp; omega), twoNodeEncodedPoly_one]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Degree bound for `twoNodePairPoly N i γ`: `natDegree ≤ 2 * ((L i - 1) * prefixProd L i)`. -/
theorem twoNodePairPoly_natDegree_le (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    (twoNodePairPoly N i γ).natDegree ≤ 2 * ((L i - 1) * prefixProd L i) := by
  rw [twoNodePairPoly_def]
  have h0 := twoNodeEncodedPoly_natDegree_le N i 0 γ
  have h1 := twoNodeEncodedPoly_natDegree_le N i 1 γ
  exact Polynomial.natDegree_mul_le.trans (by omega)

private theorem twoNodePairPoly_expand (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    twoNodePairPoly N i γ = ∑ k₁ : Fin (L i), ∑ k₂ : Fin (L i),
      Polynomial.C (N.slicedTensor i 0 k₁ γ * N.slicedTensor i 1 k₂ γ) *
        Polynomial.X ^ ((k₁.1 + (L i - 1 - k₂.1)) * prefixProd L i) := by
  rw [twoNodePairPoly_def, twoNodeEncodedPoly_zero, twoNodeEncodedPoly_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [mul_mul_mul_comm, ← map_mul, ← pow_add, add_mul]

/-- Every nonzero term of `twoNodePairPoly N i γ` has degree divisible by `prefixProd L i`. -/
theorem twoNodePairPoly_coeff_eq_zero_of_not_dvd
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) {d : ℕ} (hd : ¬(prefixProd L i ∣ d)) :
    (twoNodePairPoly N i γ).coeff d = 0 := by
  rw [twoNodePairPoly_expand, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k₁ _ ↦ ?_; rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k₂ _ ↦ ?_; rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact False.elim (hd ⟨k₁.1 + (L i - 1 - k₂.1), by rw [h, mul_comm]⟩)
  · rfl

/-- Single-edge alignment: when `0 < prefixProd L i`, the coefficient of degree
`(L i - 1) * prefixProd L i` in `twoNodePairPoly N i γ` equals
$\sum_{s_i} \boldsymbol{B}^{(i,0)}_{s_i,\gamma} \boldsymbol{B}^{(i,1)}_{s_i,\gamma}$. -/
theorem twoNodePairPoly_coeff_target (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (i : Fin n) (γ : IdxRem) (hP : 0 < prefixProd L i) :
    (twoNodePairPoly N i γ).coeff ((L i - 1) * prefixProd L i) =
      ∑ s_i : Fin (L i), N.slicedTensor i 0 s_i γ * N.slicedTensor i 1 s_i γ := by
  rw [twoNodePairPoly_expand, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Polynomial.finsetSum_coeff]
  trans ∑ k₂ : Fin (L i), if k₂ = k₁ then N.slicedTensor i 0 k₁ γ * N.slicedTensor i 1 k₂ γ else 0
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; rw [Polynomial.coeff_C_mul_X_pow]
    have hiff : (L i - 1) * prefixProd L i = (k₁.1 + (L i - 1 - k₂.1)) * prefixProd L i ↔
        k₂ = k₁ :=
      ⟨fun heq ↦ by
        have h1 := Nat.mul_right_cancel hP heq.symm; have hk2 := Nat.le_pred_of_lt k₂.2
        exact Fin.ext (by omega),
       fun heq ↦ by
        rw [heq]; have hk1 := Nat.le_pred_of_lt k₁.2
        rw [show k₁.1 + (L i - 1 - k₁.1) = L i - 1 by omega]⟩
    split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (hiff.mp h1)) |
      exact False.elim (h1 (hiff.mpr h2))
  · simp

private def prefixBlock {m₀ : ℕ} (L₀ : Fin m₀ → ℕ) (m : ℕ) (hm : m ≤ m₀) : ℕ :=
  ∏ k : Fin m, L₀ ⟨k.1, lt_of_lt_of_le k.2 hm⟩

private noncomputable def prefixPairPoly (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R)
    (γ : IdxRem) (m : ℕ) (hm : m ≤ n) : R[X] :=
  ∏ k : Fin m, twoNodePairPoly N ⟨k.1, lt_of_lt_of_le k.2 hm⟩ γ

private theorem prefixPairPoly_natDegree_le_and_coeff (hL : ∀ i, 0 < L i)
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) (γ : IdxRem) (m : ℕ) (hm : m ≤ n) :
    (prefixPairPoly N γ m hm).natDegree ≤ 2 * (prefixBlock L m hm - 1) ∧
      (prefixPairPoly N γ m hm).coeff (prefixBlock L m hm - 1) =
        ∏ k : Fin m, ∑ s_k : Fin (L ⟨k.1, lt_of_lt_of_le k.2 hm⟩),
          N.slicedTensor ⟨k.1, lt_of_lt_of_le k.2 hm⟩ 0 s_k γ *
            N.slicedTensor ⟨k.1, lt_of_lt_of_le k.2 hm⟩ 1 s_k γ := by
  induction m with
  | zero => simp [prefixBlock, prefixPairPoly]
  | succ m ih =>
    have hmle := Nat.le_of_succ_le hm; rcases ih hmle with ⟨ihDeg, ihCoeff⟩
    let Q₁ := prefixPairPoly N γ m hmle; let Q₂ := twoNodePairPoly N ⟨m, hm⟩ γ
    let P := prefixBlock L m hmle; let Lm := L ⟨m, hm⟩
    have hPpos : 0 < P := Finset.prod_pos fun k _ ↦ hL _
    have hPLm : P ≤ P * Lm := Nat.le_mul_of_pos_right P (hL ⟨m, hm⟩)
    have hpp : prefixProd L ⟨m, hm⟩ = P := by rw [prefixProd_def]; rfl
    have hblock : prefixBlock L (m + 1) hm = P * Lm := by
      dsimp only [prefixBlock]; rw [Fin.prod_univ_castSucc]; rfl
    have hpoly : prefixPairPoly N γ (m + 1) hm = Q₁ * Q₂ := by
      dsimp only [prefixPairPoly]; rw [Fin.prod_univ_castSucc]; rfl
    have hQ₂deg : Q₂.natDegree ≤ 2 * ((Lm - 1) * P) := by
      simpa [Q₂, Lm, hpp] using twoNodePairPoly_natDegree_le N ⟨m, hm⟩ γ
    have hdegSum : 2 * (P - 1) + 2 * ((Lm - 1) * P) = 2 * (P * Lm - 1) := by
      have hsub : (Lm - 1) * P = P * Lm - P := by rw [Nat.sub_mul, one_mul, mul_comm]
      rw [hsub]; omega
    refine ⟨?_, ?_⟩
    · rw [hpoly, hblock]
      exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add ihDeg hQ₂deg).trans hdegSum.le)
    · rw [hpoly, hblock, Polynomial.coeff_mul]
      have hmem : (P - 1, (Lm - 1) * P) ∈ Finset.antidiagonal (P * Lm - 1) := by
        rw [Finset.mem_antidiagonal, Nat.sub_mul, one_mul, mul_comm Lm P]; omega
      have hzero : ∀ x ∈ Finset.antidiagonal (P * Lm - 1),
          x ≠ (P - 1, (Lm - 1) * P) → Q₁.coeff x.1 * Q₂.coeff x.2 = 0 := by
        intro ⟨d₁, d₂⟩ hd hne; rw [Finset.mem_antidiagonal] at hd
        by_cases hgt : 2 * (P - 1) < d₁
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ihDeg hgt), zero_mul]
        · classical
          by_cases hdvd : P ∣ d₂
          · rcases hdvd with ⟨q, rfl⟩
            have hq : q = Lm - 1 := by
              rcases lt_trichotomy q (Lm - 1) with hlt | heq | hgt'
              · have := Nat.mul_le_mul_left P (show q + 2 ≤ Lm by omega)
                rw [mul_add, mul_two] at this; omega
              · exact heq
              · have := Nat.mul_le_mul_left P (show Lm ≤ q by omega); omega
            subst hq; have : P * (Lm - 1) = P * Lm - P := by
              rw [mul_comm, Nat.sub_mul, one_mul, mul_comm]
            exact False.elim (hne (Prod.ext (by omega) (mul_comm P (Lm - 1))))
          · rw [twoNodePairPoly_coeff_eq_zero_of_not_dvd N ⟨m, hm⟩ γ (by rwa [hpp]), mul_zero]
      rw [Finset.sum_eq_single (P - 1, (Lm - 1) * P) hzero (fun habs ↦ False.elim (habs hmem)),
        ihCoeff, ← hpp, twoNodePairPoly_coeff_target N ⟨m, hm⟩ γ (prefixProd_pos hL ⟨m, hm⟩),
        Fin.prod_univ_castSucc]; rfl

/-- Degree bound for the 2-node output polynomial: `(twoNodeOutputPoly N).natDegree ≤ 2*(N-1)`. -/
theorem twoNodeOutputPoly_natDegree_le [Fintype IdxRem]
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) :
    (twoNodeOutputPoly N).natDegree ≤ 2 * (numSlices L - 1) := by
  by_cases hL : ∀ i, 0 < L i
  · rw [twoNodeOutputPoly_def]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun γ _ ↦
      Polynomial.natDegree_mul_le.trans ?_
    have hC := Polynomial.natDegree_C (N.remainderTensor γ)
    have hprod := (prefixPairPoly_natDegree_le_and_coeff hL N γ n (le_refl n)).1
    have hpp : prefixPairPoly N γ n (le_refl n) = ∏ i : Fin n, twoNodePairPoly N i γ := rfl
    have hblk : prefixBlock L n (le_refl n) = numSlices L := by rw [numSlices_def]; rfl
    rw [hpp, hblk] at hprod; omega
  · push Not at hL; rcases hL with ⟨i₀, hi₀⟩
    have : IsEmpty (Fin (L i₀)) := ⟨fun k ↦ by have := k.2; omega⟩
    have hout0 : twoNodeOutputPoly N = 0 := by
      rw [twoNodeOutputPoly_def]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [twoNodePairPoly_def, twoNodeEncodedPoly_zero, Fintype.sum_empty, zero_mul]), zero_mul]
    rw [hout0, Polynomial.natDegree_zero]; exact Nat.zero_le _

/-- Target coefficient alignment: when all $L_i > 0$, `(twoNodeOutputPoly N).coeff (N - 1)`
equals `N.finalContraction`. -/
theorem twoNodeOutputPoly_coeff_target (hL : ∀ i, 0 < L i) [Fintype IdxRem]
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem R) :
    (twoNodeOutputPoly N).coeff (numSlices L - 1) = N.finalContraction := by
  rw [twoNodeOutputPoly_def, FactoredSlicedNetwork.finalContraction_eq_unsliced,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Polynomial.coeff_mul_C]; congr 1
  have hcoeff := (prefixPairPoly_natDegree_le_and_coeff hL N γ n (le_refl n)).2
  have hblk : prefixBlock L n (le_refl n) = numSlices L := by rw [numSlices_def]; rfl
  rw [hblk] at hcoeff
  exact hcoeff.trans (Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s_i _ ↦ by
    rw [Fin.prod_univ_two])

end TwoNodeEncoding

/-! ### 3. Resilience Threshold, Coding Gain, and `TensorNetworkTopology` Bridge -/

/-- The $f$-resilient worker count $f + 2N - 1$ of the 2-node code across $N$ slices. -/
def twoNodeResilientNumber (N f : ℕ) : ℕ := f + 2 * N - 1

/-- Definitional expansion of `twoNodeResilientNumber`. -/
theorem twoNodeResilientNumber_def (N f : ℕ) : twoNodeResilientNumber N f = f + 2 * N - 1 := by
  rw [twoNodeResilientNumber]

/-- Whenever `1 ≤ N`, `twoNodeResilientNumber N f = polyCodeResilientNumber (2 * (N - 1)) f`. -/
theorem twoNodeResilientNumber_eq_polyCodeResilientNumber {N : ℕ} (hN : 1 ≤ N) (f : ℕ) :
    twoNodeResilientNumber N f = polyCodeResilientNumber (2 * (N - 1)) f := by
  rw [twoNodeResilientNumber_def, polyCodeResilientNumber_def]; omega

/-- Positivity of `numSlices L` whenever all dimensions `L i` are positive. -/
theorem numSlices_pos {n : ℕ} {L : Fin n → ℕ} (hL : ∀ i, 0 < L i) : 1 ≤ numSlices L := by
  rw [numSlices_def]; exact Finset.prod_pos fun i _ ↦ hL i

/-- Coding gain $\Delta = N(f + 1) - (f + 2N - 1)$ of the 2-node code over naive replication. -/
def twoNodeCodingGain (N f : ℤ) : ℤ := codingGain N f (2 * (N - 1))

/-- Definitional expansion of `twoNodeCodingGain`. -/
theorem twoNodeCodingGain_def (N f : ℤ) :
    twoNodeCodingGain N f = codingGain N f (2 * (N - 1)) := by rw [twoNodeCodingGain]

/-- Closed-form expression $\Delta = (N - 1)(f - 1)$ for the 2-node coding gain. -/
@[simp, grind =] theorem twoNodeCodingGain_eq (N f : ℤ) :
    twoNodeCodingGain N f = (N - 1) * (f - 1) := by
  rw [twoNodeCodingGain_def, codingGain_eq]; ring

/-- Exact difference between naive replication workers and `twoNodeResilientNumber N f`. -/
theorem twoNodeCodingGain_natCast {N : ℕ} (hN : 1 ≤ N) (f : ℕ) :
    twoNodeCodingGain N f =
      (naiveReplicationWorkers N f : ℤ) - (twoNodeResilientNumber N f : ℤ) := by
  rw [twoNodeCodingGain_eq, twoNodeResilientNumber_eq_polyCodeResilientNumber hN f,
    ← codingGain_natCast, codingGain_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hN,
    Nat.cast_one]; ring

/-- The 2-node code requires strictly fewer workers than naive replication when $N > 1, f > 1$.
-/
theorem twoNodeCodingGain_pos_of_one_lt {N f : ℤ} (hN : 1 < N) (hf : 1 < f) :
    0 < twoNodeCodingGain N f := by
  rw [twoNodeCodingGain_eq]; exact mul_pos (sub_pos.mpr hN) (sub_pos.mpr hf)

section FactoredTwoNodeScheme

variable {n : ℕ} (IdxRem : Type*) [Fintype IdxRem] (F : Type*) [Field F] (f : ℕ)

/-- The 2-node distributed coding scheme on a factored 2-node sliced network. -/
@[expose] noncomputable def twoNodeCodingScheme (L : Fin n → ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F) :
    DistributedCodingScheme (FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F) F where
  numWorkers := twoNodeResilientNumber (numSlices L) f
  target := FactoredSlicedNetwork.finalContraction
  workerEval N w := (twoNodeOutputPoly N).eval (v w)
  decode S r := (Lagrange.interpolate S v r).coeff (numSlices L - 1)
  decode_congr S r₁ r₂ hr := by rw [Lagrange.interpolate_eq_of_values_eq_on _ _ hr]

@[simp, grind =] theorem twoNodeCodingScheme_numWorkers (L : Fin n → ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F) :
    (twoNodeCodingScheme IdxRem F f L v).numWorkers =
      twoNodeResilientNumber (numSlices L) f := rfl

@[simp, grind =] theorem twoNodeCodingScheme_target (L : Fin n → ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F)
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F) :
    (twoNodeCodingScheme IdxRem F f L v).target N = N.finalContraction := rfl

@[simp, grind =] theorem twoNodeCodingScheme_workerEval (L : Fin n → ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F)
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F)
    (w : Fin (twoNodeResilientNumber (numSlices L) f)) :
    (twoNodeCodingScheme IdxRem F f L v).workerEval N w = (twoNodeOutputPoly N).eval (v w) := rfl

/-- Each worker's evaluation equals the local contraction of `twoNodeEncodedWorker N (v w)`. -/
theorem twoNodeCodingScheme_workerEval_eq_workerContraction (L : Fin n → ℕ)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F)
    (N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F)
    (w : Fin (twoNodeResilientNumber (numSlices L) f)) :
    (twoNodeCodingScheme IdxRem F f L v).workerEval N w =
      (twoNodeEncodedWorker N (v w)).workerContraction := twoNodeOutputPoly_eval N (v w)

/-- $f$-resilience of `twoNodeCodingScheme` on factored 2-node sliced networks with `L i > 0`. -/
theorem twoNodeCodingScheme_isResilient {L : Fin n → ℕ} (hL : ∀ i, 0 < L i)
    (v : Fin (twoNodeResilientNumber (numSlices L) f) → F) (hv : Function.Injective v) :
    (twoNodeCodingScheme IdxRem F f L v).IsResilient f := by
  rw [DistributedCodingScheme.isResilient_iff]
  intro N S hS; dsimp only [twoNodeCodingScheme] at S hS ⊢
  have hN := numSlices_pos hL; have hW := twoNodeResilientNumber_def (numSlices L) f
  rw [coeff_lagrange_interpolate_eq_of_natDegree_le hv.injOn
    (twoNodeOutputPoly_natDegree_le N) (by omega) (numSlices L - 1)]
  exact twoNodeOutputPoly_coeff_target hL N

/-- Instantiation of the 2-node code via `singleCoeffPolyCodingScheme`. -/
theorem singleCoeffPolyCodingScheme_twoNode_isResilient {L : Fin n → ℕ} (hL : ∀ i, 0 < L i)
    (v : Fin (2 * (numSlices L - 1) + f + 1) → F) (hv : Function.Injective v) :
    (singleCoeffPolyCodingScheme (2 * (numSlices L - 1)) f (numSlices L - 1)
      (fun N : FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F ↦ N.finalContraction)
      twoNodeOutputPoly v).IsResilient f :=
  singleCoeffPolyCodingScheme_isResilient _ _ _ _ _ v hv
    (fun N ↦ twoNodeOutputPoly_natDegree_le N) (fun N ↦ twoNodeOutputPoly_coeff_target hL N)

/-- Existence of an $f$-resilient 2-node coding scheme over any infinite field `F`. -/
theorem exists_twoNodeCodingScheme_isResilient {L : Fin n → ℕ} (hL : ∀ i, 0 < L i) [Infinite F] :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F) F,
      C.numWorkers = twoNodeResilientNumber (numSlices L) f ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (twoNodeEncodedWorker N x).workerContraction) ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F (twoNodeResilientNumber (numSlices L) f)
  exact ⟨twoNodeCodingScheme IdxRem F f L v, rfl, rfl,
    fun w N ↦ ⟨v w, twoNodeOutputPoly_eval N (v w)⟩,
    twoNodeCodingScheme_isResilient IdxRem F f hL v hv⟩

/-- Existence of an $f$-resilient 2-node coding scheme over a finite field `F`. -/
theorem exists_twoNodeCodingScheme_isResilient_of_card_le {L : Fin n → ℕ} (hL : ∀ i, 0 < L i)
    [Fintype F] (hcard : twoNodeResilientNumber (numSlices L) f ≤ Fintype.card F) :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n (fun _ ↦ 2) L IdxRem F) F,
      C.numWorkers = twoNodeResilientNumber (numSlices L) f ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (twoNodeEncodedWorker N x).workerContraction) ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard
  exact ⟨twoNodeCodingScheme IdxRem F f L v, rfl, rfl,
    fun w N ↦ ⟨v w, twoNodeOutputPoly_eval N (v w)⟩,
    twoNodeCodingScheme_isResilient IdxRem F f hL v hv⟩

end FactoredTwoNodeScheme

/-- Recasts the edge-multiplicity index function of a `FactoredSlicedNetwork` along `hm`. -/
def FactoredSlicedNetwork.castMultiplicity {n : ℕ} {m₁ m₂ L : Fin n → ℕ}
    {IdxRem R : Type*} (hm : ∀ i, m₁ i = m₂ i) (N : FactoredSlicedNetwork n m₁ L IdxRem R) :
    FactoredSlicedNetwork n m₂ L IdxRem R where
  slicedTensor i u := N.slicedTensor i (Fin.cast (hm i).symm u)
  remainderTensor := N.remainderTensor

@[simp, grind =] theorem FactoredSlicedNetwork.castMultiplicity_slicedTensor
    {n : ℕ} {m₁ m₂ L : Fin n → ℕ} {IdxRem R : Type*} (hm : ∀ i, m₁ i = m₂ i)
    (N : FactoredSlicedNetwork n m₁ L IdxRem R) (i : Fin n) (u : Fin (m₂ i)) :
    (N.castMultiplicity hm).slicedTensor i u = N.slicedTensor i (Fin.cast (hm i).symm u) := by
  rw [FactoredSlicedNetwork.castMultiplicity]

@[simp, grind =] theorem FactoredSlicedNetwork.castMultiplicity_remainderTensor
    {n : ℕ} {m₁ m₂ L : Fin n → ℕ} {IdxRem R : Type*} (hm : ∀ i, m₁ i = m₂ i)
    (N : FactoredSlicedNetwork n m₁ L IdxRem R) :
    (N.castMultiplicity hm).remainderTensor = N.remainderTensor := by
  rw [FactoredSlicedNetwork.castMultiplicity]

/-- Multiplicity recasting preserves each `sliceContraction`. -/
theorem FactoredSlicedNetwork.castMultiplicity_sliceContraction {n : ℕ} {m₁ m₂ L : Fin n → ℕ}
    {IdxRem R : Type*} [Fintype IdxRem] [CommSemiring R] (hm : ∀ i, m₁ i = m₂ i)
    (N : FactoredSlicedNetwork n m₁ L IdxRem R) (s : SliceIndex L) :
    (N.castMultiplicity hm).sliceContraction s = N.sliceContraction s := by
  rw [FactoredSlicedNetwork.sliceContraction_def, FactoredSlicedNetwork.sliceContraction_def]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [FactoredSlicedNetwork.castMultiplicity_remainderTensor]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Fintype.prod_equiv (finCongr (hm i).symm) _ _ fun u ↦ ?_
  rw [FactoredSlicedNetwork.castMultiplicity_slicedTensor]; rfl

/-- Multiplicity recasting preserves `finalContraction`. -/
theorem FactoredSlicedNetwork.castMultiplicity_finalContraction {n : ℕ} {m₁ m₂ L : Fin n → ℕ}
    {IdxRem R : Type*} [Fintype IdxRem] [CommSemiring R] (hm : ∀ i, m₁ i = m₂ i)
    (N : FactoredSlicedNetwork n m₁ L IdxRem R) :
    (N.castMultiplicity hm).finalContraction = N.finalContraction := by
  rw [FactoredSlicedNetwork.finalContraction_def, FactoredSlicedNetwork.finalContraction_def]
  exact Finset.sum_congr rfl fun s _ ↦ N.castMultiplicity_sliceContraction hm s

section TopologyBridge

variable {V EOpen EClosed : Type*} [Fintype V]
  [DecidableEq EClosed] (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ}
  (sliceEdge : Fin n → EClosed) (hinj : Function.Injective sliceEdge)
  (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
  (h2 : ∀ i, G.IsTwoNodeEdge (sliceEdge i))

/-- Specializes `G.toFactoredSlicedNetwork` along `n` non-adjacent 2-node closed edges. -/
noncomputable def TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork {R : Type*}
    [CommSemiring R] (A : G.NodeTensors R) (ω : G.OpenAssignment) :
    FactoredSlicedNetwork n (fun _ ↦ 2) (fun i ↦ G.closedDim (sliceEdge i))
      (G.RemClosedAssignment sliceEdge) R :=
  (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).castMultiplicity
    (fun i ↦ (G.isTwoNodeEdge_iff (sliceEdge i)).mp (h2 i))

/-- Definitional expansion of `TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork`. -/
theorem TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork_def {R : Type*} [CommSemiring R]
    (A : G.NodeTensors R) (ω : G.OpenAssignment) :
    G.toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω =
      (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj).castMultiplicity
        (fun i ↦ (G.isTwoNodeEdge_iff (sliceEdge i)).mp (h2 i)) := by
  rw [TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork]

/-- Full contraction `G.contract A ω` equals `finalContraction` of the 2-node factored network. -/
theorem TensorNetworkTopology.contract_eq_toTwoNodeFactoredSlicedNetwork [Fintype EClosed]
    {R : Type*} [CommSemiring R] (A : G.NodeTensors R) (ω : G.OpenAssignment) :
    G.contract A ω =
      (G.toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω).finalContraction := by
  rw [TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork_def,
    FactoredSlicedNetwork.castMultiplicity_finalContraction]
  exact G.contract_eq_toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj

/-- Linear-combination scalar weights at evaluation point `x` for the 2-node code on `G`. -/
def TensorNetworkTopology.twoNodeEncodingWeights {R : Type*} [CommSemiring R] (x : R)
    (i : Fin n) (u : Fin (G.edgeMultiplicity (sliceEdge i)))
    (s_i : Fin (G.closedDim (sliceEdge i))) : R :=
  let P := prefixProd (fun j ↦ G.closedDim (sliceEdge j)) i
  if u.1 = 0 then x ^ (s_i.1 * P) else x ^ ((G.closedDim (sliceEdge i) - 1 - s_i.1) * P)

/-- Encoded worker node tensors on the sliced topology
`G.sliceTopology (Finset.univ.image sliceEdge)` produced by the 2-node polynomial encoding at
evaluation point `x`. -/
noncomputable def TensorNetworkTopology.twoNodeEncodedNodeTensors {R : Type*} [CommSemiring R]
    (A : G.NodeTensors R) (x : R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors R :=
  G.linearEncodedNodeTensors A sliceEdge hinj hnonadj (G.twoNodeEncodingWeights sliceEdge x)

/-- Contracting `G.sliceTopology (Finset.univ.image sliceEdge)` with
`G.twoNodeEncodedNodeTensors` at `x` equals the worker contraction of `twoNodeEncodedWorker`. -/
theorem TensorNetworkTopology.sliceTopology_contract_twoNodeEncodedNodeTensors [Fintype EClosed]
    {R : Type*} [CommSemiring R] (A : G.NodeTensors R) (ω : G.OpenAssignment) (x : R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
        (G.twoNodeEncodedNodeTensors sliceEdge hinj hnonadj A x)
        (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) =
      (twoNodeEncodedWorker
        (G.toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω) x).workerContraction := by
  rw [TensorNetworkTopology.twoNodeEncodedNodeTensors,
    G.sliceTopology_contract_linearEncoded A ω sliceEdge hinj hnonadj,
    EncodedWorkerNetwork.workerContraction_def, EncodedWorkerNetwork.workerContraction_def]
  refine Finset.sum_congr rfl fun γRem _ ↦ ?_
  dsimp only
  rw [twoNodeEncodedWorker_remainderTensor,
    TensorNetworkTopology.toTwoNodeFactoredSlicedNetwork_def,
    FactoredSlicedNetwork.castMultiplicity_remainderTensor]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hm_i : G.edgeMultiplicity (sliceEdge i) = 2 :=
    (G.isTwoNodeEdge_iff (sliceEdge i)).mp (h2 i)
  refine (Fintype.prod_equiv (finCongr hm_i.symm) _ _ fun u ↦ rfl).symm.trans ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two,
    twoNodeEncodedWorker_encodedTensor, twoNodeEncodedWorker_encodedTensor,
    twoNodeEncodedPoly_zero, twoNodeEncodedPoly_one,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  congr 1
  · refine Finset.sum_congr rfl fun s_i _ ↦ ?_
    dsimp only [TensorNetworkTopology.twoNodeEncodingWeights,
      FactoredSlicedNetwork.castMultiplicity_slicedTensor]
    have hu0 : (finCongr hm_i.symm 0).1 = 0 := rfl
    simp only [hu0, ↓reduceIte]
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun s_i _ ↦ ?_
    dsimp only [TensorNetworkTopology.twoNodeEncodingWeights,
      FactoredSlicedNetwork.castMultiplicity_slicedTensor]
    have hu1 : (finCongr hm_i.symm 1).1 = 1 := rfl
    simp only [hu1, one_ne_zero, ↓reduceIte]
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
    rfl

section Scheme
variable [Fintype EClosed] {F : Type*} [Field F] (f : ℕ)
  (v : Fin (twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f) → F)

/-- End-to-end 2-node distributed coding scheme attached directly to `TensorNetworkTopology G`:
takes node tensors `A : G.NodeTensors F` and recovers the full open-edge-indexed contracted tensor
`fun ω ↦ G.contract A ω : G.OpenAssignment → F`, with each worker `w` contracting the sliced
topology `G.sliceTopology (Finset.univ.image sliceEdge)` on `G.twoNodeEncodedNodeTensors`. -/
@[expose] noncomputable def topologyTwoNodeCodingScheme :
    DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F) where
  numWorkers := twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f
  target A ω := G.contract A ω
  workerEval A w ω :=
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
      (G.twoNodeEncodedNodeTensors sliceEdge hinj hnonadj A (v w))
      (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)
  decode S r ω :=
    (Lagrange.interpolate S v (fun w ↦ r w ω)).coeff
      (numSlices (fun i ↦ G.closedDim (sliceEdge i)) - 1)
  decode_congr S r₁ r₂ hr := funext fun ω ↦ by
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun w hw ↦ congrFun (hr w hw) ω]

@[simp, grind =] theorem topologyTwoNodeCodingScheme_numWorkers :
    (topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v).numWorkers =
      twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f := rfl

@[simp, grind =] theorem topologyTwoNodeCodingScheme_target
    (A : G.NodeTensors F) (ω : G.OpenAssignment) :
    (topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v).target A ω =
      G.contract A ω := rfl

/-- Worker evaluation in `topologyTwoNodeCodingScheme` equals output polynomial evaluation at each
open-edge assignment `ω`. -/
theorem topologyTwoNodeCodingScheme_workerEval_eq_eval
    (A : G.NodeTensors F) (ω : G.OpenAssignment)
    (w : Fin (twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f)) :
    (topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v).workerEval A w ω =
      (twoNodeOutputPoly
        (G.toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω)).eval (v w) :=
  (G.sliceTopology_contract_twoNodeEncodedNodeTensors sliceEdge hinj hnonadj h2 A ω (v w)).trans
    (twoNodeOutputPoly_eval _ _).symm

/-- Every worker `w` in `topologyTwoNodeCodingScheme` executes a full tensor contraction on the
sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)` with `G.twoNodeEncodedNodeTensors`
(independent of the open-edge assignment `ω`), sharing the exact same residual network topology and
`contractionCost` as any uncoded sliced partition `G.uncodedSliceNodeTensors`. -/
theorem topologyTwoNodeCodingScheme_workerEval_eq_sliceTopology_contract
    (A : G.NodeTensors F)
    (w : Fin (twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f)) :
    (topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v).workerEval A w =
      fun ω ↦
        (G.sliceTopology (Finset.univ.image sliceEdge)).contract
          (G.twoNodeEncodedNodeTensors sliceEdge hinj hnonadj A (v w))
          (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) :=
  rfl

include h2 in
/-- End-to-end $f$-resilience on `TensorNetworkTopology` recovering the full output tensor
`fun ω ↦ G.contract A ω`. -/
theorem topologyTwoNodeCodingScheme_isResilient (hdim : ∀ i, 0 < G.closedDim (sliceEdge i))
    (hv : Function.Injective v) :
    (topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v).IsResilient f := by
  rw [DistributedCodingScheme.isResilient_iff]
  intro A S hS; ext ω; dsimp only [topologyTwoNodeCodingScheme] at S hS ⊢
  let N := G.toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω
  have hres := (twoNodeCodingScheme_isResilient (G.RemClosedAssignment sliceEdge) F f hdim v hv
    ).decode_eq N (S := S) (by simpa [twoNodeCodingScheme_numWorkers] using hS)
  rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun w _ ↦
    (G.sliceTopology_contract_twoNodeEncodedNodeTensors sliceEdge hinj hnonadj h2 A ω (v w)).trans
      (twoNodeOutputPoly_eval N (v w)).symm]
  exact hres.trans
    (G.contract_eq_toTwoNodeFactoredSlicedNetwork sliceEdge hinj hnonadj h2 A ω).symm

end Scheme

end TopologyBridge

/-- End-to-end Theorem 1 over any infinite field `F`: existence of an $f$-resilient 2-node coding
scheme recovering the full contracted output tensor `fun ω ↦ G.contract A ω`, with worker count
$f + 2\prod_{i=1}^n L_i - 1$, per-worker realization on `G.sliceTopology` (using one encoded node
tensor family per worker, independent of `ω`), and coding gain
$\Delta = (\prod_{i=1}^n L_i - 1)(f - 1)$. -/
theorem exists_topologyTwoNodeCodingScheme_isResilient {V EOpen EClosed F : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [Field F] [Infinite F]
    (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (h2 : ∀ i, G.IsTwoNodeEdge (sliceEdge i))
    (hdim : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f : ℤ) -
        (C.numWorkers : ℤ) =
        ((numSlices (fun i ↦ G.closedDim (sliceEdge i)) : ℤ) - 1) * ((f : ℤ) - 1) := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F
    (twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f)
  refine ⟨topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v, rfl, rfl,
    fun w A ↦ ⟨G.twoNodeEncodedNodeTensors sliceEdge hinj hnonadj A (v w), rfl⟩,
    topologyTwoNodeCodingScheme_isResilient G sliceEdge hinj hnonadj h2 f v hdim hv, ?_⟩
  rw [topologyTwoNodeCodingScheme_numWorkers, ← twoNodeCodingGain_natCast (numSlices_pos hdim) f,
    twoNodeCodingGain_eq]

/-- End-to-end Theorem 1 over a finite field `F` of cardinality at least `twoNodeResilientNumber`:
existence of an $f$-resilient 2-node coding scheme recovering `fun ω ↦ G.contract A ω` with
per-worker realization on `G.sliceTopology` and coding gain
$\Delta = (\prod_{i=1}^n L_i - 1)(f - 1)$. -/
theorem exists_topologyTwoNodeCodingScheme_isResilient_of_card_le {V EOpen EClosed F : Type*}
    [Fintype V] [Fintype EClosed] [DecidableEq EClosed] [Field F] [Fintype F]
    (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed)
    (hinj : Function.Injective sliceEdge)
    (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))
    (h2 : ∀ i, G.IsTwoNodeEdge (sliceEdge i))
    (hdim : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ)
    (hcard : twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f ≤
      Fintype.card F) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = twoNodeResilientNumber (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f : ℤ) -
        (C.numWorkers : ℤ) =
        ((numSlices (fun i ↦ G.closedDim (sliceEdge i)) : ℤ) - 1) * ((f : ℤ) - 1) := by
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard
  refine ⟨topologyTwoNodeCodingScheme G sliceEdge hinj hnonadj f v, rfl, rfl,
    fun w A ↦ ⟨G.twoNodeEncodedNodeTensors sliceEdge hinj hnonadj A (v w), rfl⟩,
    topologyTwoNodeCodingScheme_isResilient G sliceEdge hinj hnonadj h2 f v hdim hv, ?_⟩
  rw [topologyTwoNodeCodingScheme_numWorkers, ← twoNodeCodingGain_natCast (numSlices_pos hdim) f,
    twoNodeCodingGain_eq]

end

end Papers.arxiv_2405_13946
