module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheela Orgler, Mark Blacher, "Optimizing
   Tensor Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions",
   arXiv:2405.09644, https://arxiv.org/abs/2405.09644. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2405_09644.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction-Order Invariance, Matrix Bridges, and Section 1–2 Examples

This module proves the algebraic semantics and path-independence results from Sections 1 and 2 of
Sheela Orgler and Mark Blacher, "Optimizing Tensor Contraction Paths: A Greedy Algorithm Approach
With Improved Cost Functions" (`arXiv:2405.09644`, `main.tex`):

- Algebraic specializations of `contractPair`: commutativity (`contractPair_comm`), Hadamard
  product (`contractPair_hadamard`, Section 4.1 Phase 1), outer / no-sum product
  (`contractPair_noSum`, Section 4.1 Phase 3), and canonical equivalences with Mathlib's
  `Matrix.mul`, `Matrix.hadamard`, and `Matrix.vecMul` (Sections 1, 2.1, and 4.2).
- One-step invariance (`evalEinsum_step`) and general contraction-order invariance for arbitrary
  closed tensor hypernetworks over any commutative semiring (`evalPath_eq_evalEinsum`,
  `evalPath_invariant`, Section 2.4, `main.tex:160`).
- Verification of the paper's Section 1 matrix-chain associativity and unbounded cost separation
  (`matrixChain_eval_invariant`, `matrixChain_cost_separation`, `main.tex:66-68`), the Section 2.1
  tensor rank/size example (`tensor_size_example_sec2_1`, `main.tex:107-109`), the Section 2.2
  binary contraction formula (`binary_contraction_example_sec2_2`, `main.tex:120-123`), and the
  Section 2.3–2.4 three-tensor hypernetwork (`hypernetwork_sec2_4_isHypernetwork`,
  `hypernetwork_sec2_4_three_orders_invariant`, `main.tex:141, 151-160`).
-/

public section

namespace Papers.arxiv_2405_09644

open scoped Matrix

/-! ### Algebraic Properties of Pairwise Contraction -/

section PairwiseAlgebra

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- Pairwise tensor contraction is commutative in its two input tensors. -/
theorem contractPair_comm {dim : ι → ℕ} {S₁ S₂ S_out : Finset ι}
    (h₁ : S_out ⊆ S₁ ∪ S₂) (h₂ : S_out ⊆ S₂ ∪ S₁)
    (A : Tensor dim R S₁) (B : Tensor dim R S₂) :
    contractPair h₁ A B = contractPair h₂ B A := by
  funext σ
  simp only [contractPair_apply]
  have heq : (S₁ ∪ S₂) \ S_out = (S₂ ∪ S₁) \ S_out := by rw [Finset.union_comm]
  refine Fintype.sum_equiv (castAssignmentEquiv dim heq) _ _ fun τ ↦ ?_
  rw [mul_comm]
  congr 1
  · congr 1
    funext ⟨a, ha⟩
    by_cases hmem : a ∈ S_out
    · simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hmem]
    · simp only [restrictAssignment_apply, mergeAssignment_apply_of_notMem, hmem,
        not_false_eq_true, castAssignmentEquiv_apply, castAssignment_apply]
  · congr 1
    funext ⟨a, ha⟩
    by_cases hmem : a ∈ S_out
    · simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hmem]
    · simp only [restrictAssignment_apply, mergeAssignment_apply_of_notMem, hmem,
        not_false_eq_true, castAssignmentEquiv_apply, castAssignment_apply]

/-- When two tensors share the same index set `S` and `S_out = S`, pairwise contraction reduces
to the elementwise Hadamard product (Section 4.1 Phase 1, `main.tex:204`). -/
theorem contractPair_hadamard {dim : ι → ℕ} {S : Finset ι}
    (A B : Tensor dim R S) (σ : IndexAssignment dim S) :
    contractPair (by simp : S ⊆ S ∪ S) A B σ = A σ * B σ := by
  simp only [contractPair_apply]
  have hempty : (S ∪ S) \ S = ∅ := by simp
  have : Unique (IndexAssignment dim ((S ∪ S) \ S)) :=
    { default := fun a ↦ False.elim (by simpa [hempty] using a.2)
      uniq := fun f ↦ funext fun a ↦ False.elim (by simpa [hempty] using a.2) }
  rw [Fintype.sum_unique]
  congr 1
  · congr 1
    funext ⟨a, ha⟩
    simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, ha]
  · congr 1
    funext ⟨a, ha⟩
    simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, ha]

/-- When `S_out = S₁ ∪ S₂` (no indices summed out, including disjoint outer products in Section 4.1
Phase 3, `main.tex:206`), pairwise contraction reduces to multiplying restricted entries without
summation. -/
theorem contractPair_noSum {dim : ι → ℕ} {S₁ S₂ : Finset ι}
    (A : Tensor dim R S₁) (B : Tensor dim R S₂) (σ : IndexAssignment dim (S₁ ∪ S₂)) :
    contractPair Finset.Subset.rfl A B σ =
      A (restrictAssignment Finset.subset_union_left σ) *
        B (restrictAssignment Finset.subset_union_right σ) := by
  simp only [contractPair_apply]
  have hempty : (S₁ ∪ S₂) \ (S₁ ∪ S₂) = ∅ := Finset.sdiff_self _
  have : Unique (IndexAssignment dim ((S₁ ∪ S₂) \ (S₁ ∪ S₂))) :=
    { default := fun a ↦ False.elim (by simpa [hempty] using a.2)
      uniq := fun f ↦ funext fun a ↦ False.elim (by simpa [hempty] using a.2) }
  rw [Fintype.sum_unique]
  congr 1
  · congr 1
    funext ⟨a, ha⟩
    have hu : a ∈ S₁ ∪ S₂ := Finset.subset_union_left ha
    simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hu]
  · congr 1
    funext ⟨a, ha⟩
    have hu : a ∈ S₁ ∪ S₂ := Finset.subset_union_right ha
    simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hu]

end PairwiseAlgebra

/-! ### Canonical Bridges to Vectors and Matrices (Sections 1, 2.1, 2.2, 4.2) -/

section MatrixBridges

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- View a vector `Fin (dim i) → R` as a rank-1 tensor on `{i}`. -/
@[expose]
def vecToTensor {dim : ι → ℕ} (i : ι) (v : Fin (dim i) → R) : Tensor dim R {i} :=
  fun σ ↦ v (σ ⟨i, Finset.mem_singleton_self i⟩)

/-- View a matrix `Matrix (Fin (dim i)) (Fin (dim j)) R` as a rank-2 tensor on `{i, j}`
(Section 2.1, `main.tex:104`). -/
@[expose]
def matrixToTensor {dim : ι → ℕ} {i j : ι} (_hij : i ≠ j)
    (M : Matrix (Fin (dim i)) (Fin (dim j)) R) : Tensor dim R {i, j} :=
  fun σ ↦ M (σ ⟨i, by simp⟩) (σ ⟨j, by simp⟩)

/-- Canonical equivalence between index assignments on a singleton `{k}` and `Fin (dim k)`. -/
def singletonAssignmentEquiv (dim : ι → ℕ) (k : ι) :
    IndexAssignment dim {k} ≃ Fin (dim k) where
  toFun τ := τ ⟨k, Finset.mem_singleton_self k⟩
  invFun c a := (Finset.mem_singleton.mp a.2).symm ▸ c
  left_inv τ := by
    funext ⟨a, ha⟩
    rcases Finset.mem_singleton.mp ha with rfl
    rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
/-- Forward action of `singletonAssignmentEquiv`. -/
@[simp]
theorem singletonAssignmentEquiv_apply (dim : ι → ℕ) (k : ι) (τ : IndexAssignment dim {k}) :
    singletonAssignmentEquiv dim k τ = τ ⟨k, Finset.mem_singleton_self k⟩ := by
  rfl

/-- Contracting two rank-2 tensors `{i, j}` and `{j, k}` into `{i, k}` coincides with standard
matrix multiplication `Matrix.mul` (Section 1, `main.tex:66-68`). -/
theorem contractPair_matrix_mul {dim : ι → ℕ} {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (A : Matrix (Fin (dim i)) (Fin (dim j)) R)
    (B : Matrix (Fin (dim j)) (Fin (dim k)) R) :
    contractPair (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union] at ha ⊢; tauto : ({i, k} : Finset ι) ⊆ {i, j} ∪ {j, k})
      (matrixToTensor hij A) (matrixToTensor hjk B) =
      matrixToTensor hik (A * B) := by
  funext σ
  simp only [contractPair_apply, matrixToTensor, Matrix.mul_apply]
  have hsdiff : ({i, j} ∪ {j, k}) \ ({i, k} : Finset ι) = {j} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hnot⟩ <;> tauto
    · rintro rfl
      refine ⟨Or.inl (Or.inr rfl), ?_⟩
      rintro (h1 | h2)
      · exact hij h1.symm
      · exact hjk h2
  let e : IndexAssignment dim (({i, j} ∪ {j, k}) \ {i, k}) ≃ Fin (dim j) :=
    (castAssignmentEquiv dim hsdiff).trans (singletonAssignmentEquiv dim j)
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have hjnot : j ∉ ({i, k} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij.symm, hjk⟩
  have himem : i ∈ ({i, k} : Finset ι) := by simp
  have hkmem : k ∈ ({i, k} : Finset ι) := by simp
  simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem,
    mergeAssignment_apply_of_notMem, himem, hkmem, hjnot, not_false_eq_true, e, Equiv.trans_apply,
    castAssignmentEquiv_apply, castAssignment_apply, singletonAssignmentEquiv_apply]

/-- Hadamard contraction of two rank-2 tensors `{i, j}` coincides with Mathlib's `Matrix.hadamard`
(Section 4.1 Phase 1, `main.tex:204`). -/
theorem contractPair_matrix_hadamard {dim : ι → ℕ} {i j : ι} (hij : i ≠ j)
    (A B : Matrix (Fin (dim i)) (Fin (dim j)) R) :
    contractPair (by simp : ({i, j} : Finset ι) ⊆ {i, j} ∪ {i, j})
      (matrixToTensor hij A) (matrixToTensor hij B) =
      matrixToTensor hij (A ⊙ B) := by
  funext σ
  rw [contractPair_hadamard]
  rfl

/-- Contracting a rank-1 tensor `{i}` with a rank-2 tensor `{i, j}` into `{j}` coincides with
vector-matrix multiplication `Matrix.vecMul` (Section 4.2, `main.tex:270-272`). -/
theorem contractPair_vecMul {dim : ι → ℕ} {i j : ι} (hij : i ≠ j)
    (v : Fin (dim i) → R) (A : Matrix (Fin (dim i)) (Fin (dim j)) R) :
    contractPair (by intro a ha; simp only [Finset.mem_singleton, Finset.mem_union,
        Finset.mem_insert] at ha ⊢; tauto : ({j} : Finset ι) ⊆ {i} ∪ {i, j})
      (vecToTensor i v) (matrixToTensor hij A) =
      vecToTensor j (Matrix.vecMul v A) := by
  funext σ
  simp only [contractPair_apply, vecToTensor, matrixToTensor, Matrix.vecMul, dotProduct]
  have hsdiff : ({i} ∪ {i, j}) \ ({j} : Finset ι) = {i} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | (rfl | rfl), hnot⟩ <;> tauto
    · rintro rfl
      exact ⟨Or.inl rfl, hij⟩
  let e : IndexAssignment dim (({i} ∪ {i, j}) \ {j}) ≃ Fin (dim i) :=
    (castAssignmentEquiv dim hsdiff).trans (singletonAssignmentEquiv dim i)
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have hinot : i ∉ ({j} : Finset ι) := by simp [hij]
  have hjmem : j ∈ ({j} : Finset ι) := Finset.mem_singleton_self j
  simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem,
    mergeAssignment_apply_of_notMem, hinot, hjmem, not_false_eq_true, e, Equiv.trans_apply,
    castAssignmentEquiv_apply, castAssignment_apply, singletonAssignmentEquiv_apply]

/-- Section 2.2 binary contraction example (`main.tex:120-123`): contracting `A_{ijk}` and `B_{kln}`
over the shared index `k` computes `C_{ijln} = ∑_k A_{ijk} * B_{kln}`. -/
theorem binary_contraction_example_sec2_2 {dim : ι → ℕ} {i j k l n : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hlk : l ≠ k) (hnk : n ≠ k)
    (A : Tensor dim R {i, j, k}) (B : Tensor dim R {k, l, n})
    (σ : IndexAssignment dim {i, j, l, n}) :
    contractPair
      (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ha ⊢
          tauto : ({i, j, l, n} : Finset ι) ⊆ {i, j, k} ∪ {k, l, n})
      A B σ =
      ∑ c : Fin (dim k),
        A (fun a ↦ if ha : a.1 = k then ha.symm ▸ c else
            σ ⟨a.1, by have h := a.2; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                       tauto⟩) *
        B (fun a ↦ if ha : a.1 = k then ha.symm ▸ c else
            σ ⟨a.1, by have h := a.2; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
                       tauto⟩) := by
  simp only [contractPair_apply]
  have hsdiff : ({i, j, k} ∪ {k, l, n}) \ ({i, j, l, n} : Finset ι) = {k} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl) | (rfl | rfl | rfl), hnot⟩ <;> tauto
    · rintro rfl
      refine ⟨Or.inl (Or.inr (Or.inr rfl)), ?_⟩
      rintro (h1 | h2 | h3 | h4)
      · exact hik h1.symm
      · exact hjk h2.symm
      · exact hlk h3.symm
      · exact hnk h4.symm
  let e : IndexAssignment dim (({i, j, k} ∪ {k, l, n}) \ {i, j, l, n}) ≃ Fin (dim k) :=
    (castAssignmentEquiv dim hsdiff).trans (singletonAssignmentEquiv dim k)
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have hknot : k ∉ ({i, j, l, n} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hik.symm, hjk.symm, hlk.symm, hnk.symm⟩
  congr 1
  · congr 1
    funext ⟨a, ha⟩
    by_cases hak : a = k
    · subst hak
      simp only [restrictAssignment_apply, mergeAssignment_apply_of_notMem, hknot,
        not_false_eq_true, ↓reduceDIte, e, Equiv.trans_apply, castAssignmentEquiv_apply,
        castAssignment_apply, singletonAssignmentEquiv_apply]
    · have hmem : a ∈ ({i, j, l, n} : Finset ι) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        tauto
      simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hak, hmem, ↓reduceDIte]
  · congr 1
    funext ⟨a, ha⟩
    by_cases hak : a = k
    · subst hak
      simp only [restrictAssignment_apply, mergeAssignment_apply_of_notMem, hknot,
        not_false_eq_true, ↓reduceDIte, e, Equiv.trans_apply, castAssignmentEquiv_apply,
        castAssignment_apply, singletonAssignmentEquiv_apply]
    · have hmem : a ∈ ({i, j, l, n} : Finset ι) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        tauto
      simp only [restrictAssignment_apply, mergeAssignment_apply_of_mem, hak, hmem, ↓reduceDIte]

end MatrixBridges

/-! ### General Contraction-Order Invariance (Section 2.4, `main.tex:160`) -/

section OrderInvariance

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- Map a position `i` in `removeTwo l p q` back to its original position in `l` (`p < q`). -/
private def origIdx (p q i : ℕ) : ℕ :=
  if i < p then i else if i + 1 < q then i + 1 else i + 2

private theorem origIdx_lt {n p q i : ℕ} (hpq : p < q) (hq : q < n) (hi : i < n - 2) :
    origIdx p q i < n := by
  unfold origIdx
  split_ifs <;> omega

private theorem origIdx_ne_p {p q i : ℕ} : origIdx p q i ≠ p := by
  unfold origIdx
  split_ifs <;> omega

private theorem origIdx_ne_q {p q i : ℕ} (hpq : p < q) : origIdx p q i ≠ q := by
  unfold origIdx
  split_ifs <;> omega

private theorem getElem_removeTwo {α : Type*} (l : List α) {p q : ℕ}
    (hpq : p < q) (hq : q < l.length) (i : ℕ) (hi : i < (removeTwo l p q).length) :
    (removeTwo l p q)[i] = l[origIdx p q i]'(origIdx_lt hpq hq (by
      rw [length_removeTwo l hpq hq] at hi; exact hi)) := by
  have h1 : (l.eraseIdx q).length = l.length - 1 := List.length_eraseIdx_of_lt hq
  have hp1 : p < (l.eraseIdx q).length := by omega
  have hi' : i < ((l.eraseIdx q).eraseIdx p).length := hi
  change ((l.eraseIdx q).eraseIdx p)[i]'hi' = _
  rw [List.getElem_eraseIdx]
  unfold origIdx
  split_ifs with hlt1 hlt2
  · rw [List.getElem_eraseIdx]
    split_ifs <;> first | rfl | omega
  · rw [List.getElem_eraseIdx]
    split_ifs
    rfl
  · rw [List.getElem_eraseIdx]
    split_ifs
    rfl

/-- Bijection between `Fin n` and the disjoint union of the contracted pair `{p, q}` with the
remaining `n - 2` positions mapped via `origIdx`. -/
private def finRemoveTwoEquiv {n p q : ℕ} (hpq : p < q) (hq : q < n) :
    (Unit ⊕ Unit) ⊕ Fin (n - 2) ≃ Fin n where
  toFun
    | .inl (.inl ()) => ⟨p, Nat.lt_trans hpq hq⟩
    | .inl (.inr ()) => ⟨q, hq⟩
    | .inr i => ⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩
  invFun k :=
    if _hkp : k.1 = p then .inl (.inl ())
    else if _hkq : k.1 = q then .inl (.inr ())
    else if _h1 : k.1 < p then .inr ⟨k.1, by omega⟩
    else if _h2 : k.1 < q then .inr ⟨k.1 - 1, by omega⟩
    else .inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with (⟨⟩ | ⟨⟩) | ⟨i, hi⟩
    · simp
    · have hqp : q ≠ p := Nat.ne_of_gt hpq
      simp [hqp]
    · have hnp : origIdx p q i ≠ p := origIdx_ne_p
      have hnq : origIdx p q i ≠ q := origIdx_ne_q hpq
      dsimp only
      simp only [hnp, hnq, ↓reduceDIte]
      by_cases h1 : i < p
      · have horig : origIdx p q i = i := by simp [origIdx, h1]
        have h1' : origIdx p q i < p := by omega
        simp only [h1', ↓reduceDIte]
        congr 1; exact Fin.ext horig
      · by_cases h2 : i + 1 < q
        · have horig : origIdx p q i = i + 1 := by simp [origIdx, h1, h2]
          have h1' : ¬ (origIdx p q i < p) := by omega
          have h2' : origIdx p q i < q := by omega
          simp only [h1', h2', ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have horig : origIdx p q i = i + 2 := by simp [origIdx, h1, h2]
          have h1' : ¬ (origIdx p q i < p) := by omega
          have h2' : ¬ (origIdx p q i < q) := by omega
          simp only [h1', h2', ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
  right_inv k := by
    dsimp only
    split_ifs with hkp hkq h1 h2
    · exact Fin.ext hkp.symm
    · exact Fin.ext hkq.symm
    · apply Fin.ext; dsimp only [origIdx]; split_ifs; omega
    · apply Fin.ext; dsimp only [origIdx]; split_ifs <;> omega
    · apply Fin.ext; dsimp only [origIdx]; split_ifs <;> omega

/-- Update tensor values along a single pairwise contraction step `(p, q)` (`p < q < n`). -/
def stepValues (net : ContractionNetwork ι) (vals : net.TensorValues R)
    {p q : ℕ} (hpq : p < q) (hq : q < net.tensors.length) :
    (net.step p q (Nat.lt_trans hpq hq) hq).TensorValues R :=
  fun k ↦
    if hk : k.1 < (removeTwo net.tensors p q).length then
      let hget : (net.step p q (Nat.lt_trans hpq hq) hq).tensors[k] =
          net.tensors[origIdx p q k.1]'(origIdx_lt hpq hq (by
            rw [length_removeTwo net.tensors hpq hq] at hk; exact hk)) := by
        have hk2 : k.1 < (removeTwo net.tensors p q ++
            [stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq]).length := k.2
        change (removeTwo net.tensors p q ++
            [stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq])[k.1]'hk2 = _
        rw [List.getElem_append]
        simp only [hk, ↓reduceDIte]
        exact getElem_removeTwo net.tensors hpq hq k.1 hk
      fun σ ↦ vals ⟨origIdx p q k.1, origIdx_lt hpq hq (by
          rw [length_removeTwo net.tensors hpq hq] at hk; exact hk)⟩ (castAssignment hget σ)
    else
      let hget : (net.step p q (Nat.lt_trans hpq hq) hq).tensors[k] =
          stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq := by
        have hk_eq : k.1 = (removeTwo net.tensors p q).length := by
          have hklt := k.2
          simp only [ContractionNetwork.step_tensors, List.length_append,
            List.length_singleton] at hklt
          omega
        have hk2 : k.1 < (removeTwo net.tensors p q ++
            [stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq]).length := k.2
        change (removeTwo net.tensors p q ++
            [stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq])[k.1]'hk2 = _
        rw [List.getElem_append]
        simp only [hk, ↓reduceDIte]
        simp [hk_eq]
      fun σ ↦
        contractPair
          (stepOutputIndices_subset_union net.tensors net.output p q (Nat.lt_trans hpq hq) hq)
          (vals ⟨p, Nat.lt_trans hpq hq⟩) (vals ⟨q, hq⟩) (castAssignment hget σ)

/-- One pairwise contraction step preserves the exact Einstein summation tensor `evalEinsum`
over any commutative semiring `R` (Sections 2.2 and 2.4, `main.tex:157-160`). -/
theorem evalEinsum_step (net : ContractionNetwork ι) (hclosed : net.IsClosed)
    (vals : net.TensorValues R) {p q : ℕ} (hpq : p < q) (hq : q < net.tensors.length) :
    (net.step p q (Nat.lt_trans hpq hq) hq).evalEinsum
        (net.isClosed_step hpq hq hclosed) (stepValues net vals hpq hq) =
      net.evalEinsum hclosed vals := by
  set hp : p < net.tensors.length := Nat.lt_trans hpq hq
  set net' := net.step p q hp hq
  set S_out := stepOutputIndices net.tensors net.output p q hp hq
  set D := (net.tensors[p] ∪ net.tensors[q]) \ S_out
  set U := net.allIndices
  set U' := net'.allIndices
  -- Step 1: Establish exact index-set partition `U \ output = (U' \ output) ⊔ D`.
  have hU'_mem : ∀ a, a ∈ U' ↔ a ∈ remainingIndices net.tensors p q ∨ a ∈ S_out := by
    intro a
    rw [ContractionNetwork.mem_allIndices_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hmem : net'.tensors[k] ∈ removeTwo net.tensors p q ++ [S_out] := List.getElem_mem k.2
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hrem | hnew
      · left
        rw [mem_remainingIndices_iff net.tensors hpq hq]
        rcases (mem_removeTwo_iff net.tensors hpq hq _).mp hrem with ⟨j, hjp, hjq, hj⟩
        exact ⟨j, hjp, hjq, hj ▸ hk⟩
      · right; exact hnew ▸ hk
    · rintro (hrem | hnew)
      · rw [mem_remainingIndices_iff net.tensors hpq hq] at hrem
        rcases hrem with ⟨j, hjp, hjq, hj⟩
        have hmem : net.tensors[j] ∈ net'.tensors := by
          simp only [net', ContractionNetwork.step_tensors, List.mem_append]
          exact Or.inl ((mem_removeTwo_iff net.tensors hpq hq _).mpr ⟨j, hjp, hjq, rfl⟩)
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
        exact ⟨⟨idx, hidx⟩, heq ▸ hj⟩
      · have hmem : S_out ∈ net'.tensors := by
          simp [net', ContractionNetwork.step_tensors, S_out]
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
        exact ⟨⟨idx, hidx⟩, heq ▸ hnew⟩
  have hD_not_out : ∀ a ∈ D, a ∉ net.output := by
    intro a ha hout
    rcases Finset.mem_sdiff.mp ha with ⟨hu, hnot⟩
    exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_left _ hout⟩)
  have hD_not_rem : ∀ a ∈ D, a ∉ remainingIndices net.tensors p q := by
    intro a ha hrem
    rcases Finset.mem_sdiff.mp ha with ⟨hu, hnot⟩
    exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_right _ hrem⟩)
  have hD_not_U' : ∀ a ∈ D, a ∉ U' := by
    intro a ha hu'
    rw [hU'_mem] at hu'
    rcases hu' with hrem | hout
    · exact hD_not_rem a ha hrem
    · exact (Finset.mem_sdiff.mp ha).2 hout
  have hU'_sub_U : U' ⊆ U := net.allIndices_step_subset hpq hq
  have hsub : U' \ net.output ⊆ U \ net.output := Finset.sdiff_subset_sdiff hU'_sub_U le_rfl
  have hsdiff_eq : (U \ net.output) \ (U' \ net.output) = D := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨haU, haNotOut⟩, hnotU'⟩
      have haNotU' : a ∉ U' := fun h ↦ hnotU' ⟨h, haNotOut⟩
      rw [ContractionNetwork.mem_allIndices_iff] at haU
      rcases haU with ⟨k, hk⟩
      have ha_pq : a ∈ net.tensors[p] ∪ net.tensors[q] := by
        by_cases hkp : k.1 = p
        · exact Finset.mem_union_left _ (by subst hkp; exact hk)
        · by_cases hkq : k.1 = q
          · exact Finset.mem_union_right _ (by subst hkq; exact hk)
          · exfalso
            apply haNotU'
            rw [hU'_mem]
            left
            rw [mem_remainingIndices_iff net.tensors hpq hq]
            exact ⟨k, hkp, hkq, hk⟩
      exact Finset.mem_sdiff.mpr ⟨ha_pq, fun hS ↦ haNotU' ((hU'_mem a).mpr (Or.inr hS))⟩
    · intro haD
      have haU : a ∈ U := by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp haD).1 with h1 | h2
        · exact net.tensor_subset_allIndices ⟨p, hp⟩ h1
        · exact net.tensor_subset_allIndices ⟨q, hq⟩ h2
      exact ⟨⟨haU, hD_not_out a haD⟩, fun h ↦ hD_not_U' a haD h.1⟩
  -- Step 2: Compare both sides entrywise via the assignment splitting equivalence.
  change (fun (σ : IndexAssignment net.dim net.output) ↦
      net'.evalEinsum (net.isClosed_step hpq hq hclosed) (stepValues net vals hpq hq) σ) =
    net.evalEinsum hclosed vals
  funext σ
  rw [ContractionNetwork.evalEinsum_apply net' (net.isClosed_step hpq hq hclosed)
      (stepValues net vals hpq hq) σ,
    ContractionNetwork.evalEinsum_apply net hclosed vals σ]
  let eSplit : IndexAssignment net.dim (U \ net.output) ≃
      IndexAssignment net.dim (U' \ net.output) × IndexAssignment net.dim D :=
    (splitAssignmentEquiv net.dim hsub).trans
      (Equiv.prodCongr (Equiv.refl _) (castAssignmentEquiv net.dim hsdiff_eq))
  conv_rhs =>
    rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  change (∑ τ' : IndexAssignment net.dim (U' \ net.output),
      ∏ k : Fin net'.tensors.length,
        stepValues net vals hpq hq k
          (restrictAssignment (net'.tensor_subset_allIndices k) (mergeAssignment σ τ'))) = _
  refine Finset.sum_congr rfl fun τ' _ ↦ ?_
  -- Step 3: Split the product over `net'.tensors` into remaining tensors and the last tensor.
  have hlen_rem : (removeTwo net.tensors p q).length = net.tensors.length - 2 :=
    length_removeTwo net.tensors hpq hq
  have hlen' : net'.tensors.length = (net.tensors.length - 2) + 1 := by
    simp [net', ContractionNetwork.step_tensors, hlen_rem]
  have hlhs_prod :
      (∏ k : Fin net'.tensors.length,
        stepValues net vals hpq hq k
          (restrictAssignment (net'.tensor_subset_allIndices k) (mergeAssignment σ τ'))) =
      (∏ i : Fin (net.tensors.length - 2),
        vals ⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩
          (restrictAssignment (by
            intro a ha
            exact (hU'_mem a).mpr (Or.inl ((mem_remainingIndices_iff net.tensors hpq hq).mpr
              ⟨⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩,
                origIdx_ne_p, origIdx_ne_q hpq, ha⟩)))
            (mergeAssignment σ τ'))) *
      contractPair (stepOutputIndices_subset_union net.tensors net.output p q hp hq)
        (vals ⟨p, hp⟩) (vals ⟨q, hq⟩)
        (restrictAssignment (fun a ha ↦ (hU'_mem a).mpr (Or.inr ha)) (mergeAssignment σ τ')) := by
    rw [← Fintype.prod_equiv (finCongr hlen').symm _ _ (fun _ ↦ rfl), Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hik : i.1 < (removeTwo net.tensors p q).length := by omega
      simp only [finCongr_symm, finCongr_apply, stepValues, Fin.val_cast,
        Fin.val_castSucc, hik, ↓reduceDIte]
      congr 1
    · have hnot : ¬ (net.tensors.length - 2 < (removeTwo net.tensors p q).length) := by omega
      simp only [finCongr_symm, finCongr_apply, stepValues, Fin.val_cast, Fin.val_last, hnot,
        ↓reduceDIte]
      congr 1
  rw [hlhs_prod, contractPair_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have heSplit_val : ∀ (a : (U \ net.output : Finset ι)),
      eSplit.symm (τ', δ) a =
        if h : a.1 ∈ U' \ net.output then τ' ⟨a.1, h⟩
        else δ ⟨a.1, by
          have hs : a.1 ∈ (U \ net.output) \ (U' \ net.output) := Finset.mem_sdiff.mpr ⟨a.2, h⟩
          rwa [hsdiff_eq] at hs⟩ := by
    intro ⟨a, ha⟩
    have h1 : eSplit.symm (τ', δ) = mergeAssignment (S := U' \ net.output) (T := U \ net.output) τ'
        (castAssignment hsdiff_eq.symm δ) := by
      simp only [eSplit, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
        Equiv.prodCongr_apply, splitAssignmentEquiv_symm_apply, Prod.map_fst, Prod.map_snd,
        castAssignmentEquiv_symm_apply]
      rfl
    rw [h1]
    by_cases h : a ∈ U' \ net.output
    · simp only [h, ↓reduceDIte]
      exact mergeAssignment_apply_of_mem (S := U' \ net.output) τ' _ h
    · simp only [h, ↓reduceDIte]
      rw [mergeAssignment_apply_of_notMem (S := U' \ net.output) τ' _ h, castAssignment_apply]
  -- Step 4: Split RHS product over `net.tensors` using `finRemoveTwoEquiv hpq hq`.
  conv_rhs =>
    rw [← Fintype.prod_equiv (finRemoveTwoEquiv hpq hq)
        (fun x ↦ match x with
          | .inl (.inl ()) => vals ⟨p, hp⟩
              (restrictAssignment (net.tensor_subset_allIndices ⟨p, hp⟩)
                (mergeAssignment σ (eSplit.symm (τ', δ))))
          | .inl (.inr ()) => vals ⟨q, hq⟩
              (restrictAssignment (net.tensor_subset_allIndices ⟨q, hq⟩)
                (mergeAssignment σ (eSplit.symm (τ', δ))))
          | .inr i => vals ⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩
              (restrictAssignment
                (net.tensor_subset_allIndices ⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩)
                (mergeAssignment σ (eSplit.symm (τ', δ)))))
        _ (fun x ↦ by rcases x with (⟨⟩ | ⟨⟩) | i <;> rfl),
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique,
      mul_comm]
  congr 1
  · -- Remaining tensors do not depend on `δ`.
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    funext ⟨a, ha⟩
    have haU' : a ∈ U' :=
      (hU'_mem a).mpr (Or.inl ((mem_remainingIndices_iff net.tensors hpq hq).mpr
        ⟨⟨origIdx p q i.1, origIdx_lt hpq hq i.2⟩, origIdx_ne_p, origIdx_ne_q hpq, ha⟩))
    by_cases haout : a ∈ net.output
    · rw [restrictAssignment_apply, restrictAssignment_apply,
        mergeAssignment_apply_of_mem (S := net.output) _ _ haout,
        mergeAssignment_apply_of_mem (S := net.output) _ _ haout]
    · have haU's : a ∈ U' \ net.output := Finset.mem_sdiff.mpr ⟨haU', haout⟩
      rw [restrictAssignment_apply, restrictAssignment_apply,
        mergeAssignment_apply_of_notMem (S := net.output) _ _ haout,
        mergeAssignment_apply_of_notMem (S := net.output) _ _ haout, heSplit_val]
      simp only [haU's, ↓reduceDIte]
  · -- Contracted pair `(p, q)` matches `mergeAssignment` with `δ`.
    congr 1
    · congr 1
      funext ⟨a, ha⟩
      by_cases haS : a ∈ S_out
      · by_cases haout : a ∈ net.output
        · rw [restrictAssignment_apply, restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := S_out) _ _ haS,
            restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := net.output) _ _ haout,
            mergeAssignment_apply_of_mem (S := net.output) _ _ haout]
        · have haU's : a ∈ U' \ net.output :=
            Finset.mem_sdiff.mpr ⟨(hU'_mem a).mpr (Or.inr haS), haout⟩
          rw [restrictAssignment_apply, restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := S_out) _ _ haS,
            restrictAssignment_apply,
            mergeAssignment_apply_of_notMem (S := net.output) _ _ haout,
            mergeAssignment_apply_of_notMem (S := net.output) _ _ haout, heSplit_val]
          simp only [haU's, ↓reduceDIte]
      · have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha, haS⟩
        have haout : a ∉ net.output := hD_not_out a haD
        have haNotU's : a ∉ U' \ net.output := fun h ↦ hD_not_U' a haD (Finset.mem_sdiff.mp h).1
        rw [restrictAssignment_apply, restrictAssignment_apply,
          mergeAssignment_apply_of_notMem (S := S_out) _ _ haS,
          mergeAssignment_apply_of_notMem (S := net.output) _ _ haout, heSplit_val]
        simp only [haNotU's, ↓reduceDIte]
    · congr 1
      funext ⟨a, ha⟩
      by_cases haS : a ∈ S_out
      · by_cases haout : a ∈ net.output
        · rw [restrictAssignment_apply, restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := S_out) _ _ haS,
            restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := net.output) _ _ haout,
            mergeAssignment_apply_of_mem (S := net.output) _ _ haout]
        · have haU's : a ∈ U' \ net.output :=
            Finset.mem_sdiff.mpr ⟨(hU'_mem a).mpr (Or.inr haS), haout⟩
          rw [restrictAssignment_apply, restrictAssignment_apply,
            mergeAssignment_apply_of_mem (S := S_out) _ _ haS,
            restrictAssignment_apply,
            mergeAssignment_apply_of_notMem (S := net.output) _ _ haout,
            mergeAssignment_apply_of_notMem (S := net.output) _ _ haout, heSplit_val]
          simp only [haU's, ↓reduceDIte]
      · have haD : a ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha, haS⟩
        have haout : a ∉ net.output := hD_not_out a haD
        have haNotU's : a ∉ U' \ net.output := fun h ↦ hD_not_U' a haD (Finset.mem_sdiff.mp h).1
        rw [restrictAssignment_apply, restrictAssignment_apply,
          mergeAssignment_apply_of_notMem (S := S_out) _ _ haS,
          mergeAssignment_apply_of_notMem (S := net.output) _ _ haout, heSplit_val]
        simp only [haNotU's, ↓reduceDIte]

private theorem length_eq_one_of_isValidPath_nil {n : ℕ} (h : IsValidPath n []) : n = 1 := by
  cases n with
  | zero => exact False.elim h
  | succ m =>
    cases m with
    | zero => rfl
    | succ _ => exact False.elim h

/-- Execute a valid contraction path sequentially by pairwise `contractPair` operations and return
the final tensor on `net.output`. -/
def evalPath : (path : List (ℕ × ℕ)) → (net : ContractionNetwork ι) →
    (hclosed : net.IsClosed) → (vals : net.TensorValues R) →
    IsValidPath net.tensors.length path → Tensor net.dim R net.output
  | [], net, _hclosed, vals, hvalid =>
    have h1 : net.tensors.length = 1 := length_eq_one_of_isValidPath_nil hvalid
    fun σ ↦
      ∑ τ : IndexAssignment net.dim (net.tensors[0]'(by omega) \ net.output),
        vals ⟨0, by omega⟩ (mergeAssignment σ τ)
  | (p, q) :: rest, net, hclosed, vals, hvalid =>
    have hge2 : ∃ m, net.tensors.length = m + 2 := by
      cases hlen : net.tensors.length with
      | zero => rw [hlen] at hvalid; exact False.elim hvalid
      | succ k =>
        cases k with
        | zero => rw [hlen] at hvalid; exact False.elim hvalid
        | succ m => exact ⟨m, rfl⟩
    have hstep : p < q ∧ q < net.tensors.length ∧
        IsValidPath (net.tensors.length - 1) rest := by
      rcases hge2 with ⟨m, hm⟩
      rw [hm] at hvalid ⊢
      exact hvalid
    let hpq : p < q := hstep.1
    let hq : q < net.tensors.length := hstep.2.1
    let net' := net.step p q (Nat.lt_trans hpq hq) hq
    have hlen' : net'.tensors.length = net.tensors.length - 1 := net.length_step hpq hq
    evalPath rest net' (net.isClosed_step hpq hq hclosed) (stepValues net vals hpq hq)
      (hlen'.symm ▸ hstep.2.2)

/-- **Contraction-Order Invariance Theorem** (Section 2.4, `main.tex:160`): executing any valid
contraction path sequentially via pairwise contractions yields the exact Einstein summation
tensor `evalEinsum`, independent of the contraction order. -/
theorem evalPath_eq_evalEinsum :
    ∀ (path : List (ℕ × ℕ)) (net : ContractionNetwork ι) (hclosed : net.IsClosed)
      (vals : net.TensorValues R) (hvalid : IsValidPath net.tensors.length path),
      evalPath path net hclosed vals hvalid = net.evalEinsum hclosed vals
  | [], net, hclosed, vals, hvalid => by
    have h1 : net.tensors.length = 1 := length_eq_one_of_isValidPath_nil hvalid
    have hall : net.allIndices = net.tensors[0]'(by omega) := net.allIndices_eq_getElem_zero h1
    funext σ
    simp only [evalPath, ContractionNetwork.evalEinsum_apply]
    have hsdiff : net.tensors[0]'(by omega) \ net.output = net.allIndices \ net.output := by
      rw [hall]
    refine Fintype.sum_equiv (castAssignmentEquiv net.dim hsdiff) _ _ fun τ ↦ ?_
    rw [← Fintype.prod_equiv (finCongr h1).symm _ _ (fun _ ↦ rfl), Fin.prod_univ_one]
    have h0 : (finCongr h1).symm 0 = ⟨0, by omega⟩ := rfl
    rw [h0]
    congr 1
    funext ⟨a, ha⟩
    by_cases haout : a ∈ net.output
    · rw [mergeAssignment_apply_of_mem _ _ haout, restrictAssignment_apply,
        mergeAssignment_apply_of_mem _ _ haout]
    · rw [mergeAssignment_apply_of_notMem _ _ haout, restrictAssignment_apply,
        mergeAssignment_apply_of_notMem _ _ haout, castAssignmentEquiv_apply, castAssignment_apply]
  | (p, q) :: rest, net, hclosed, vals, hvalid => by
    simp only [evalPath]
    rw [evalPath_eq_evalEinsum rest, evalEinsum_step]

/-- Any two valid contraction paths for the same closed tensor hypernetwork evaluate to the exact
same tensor (Section 2.4, `main.tex:160`). -/
theorem evalPath_invariant (net : ContractionNetwork ι) (hclosed : net.IsClosed)
    (vals : net.TensorValues R) {path₁ path₂ : List (ℕ × ℕ)}
    (h₁ : IsValidPath net.tensors.length path₁) (h₂ : IsValidPath net.tensors.length path₂) :
    evalPath path₁ net hclosed vals h₁ = evalPath path₂ net hclosed vals h₂ := by
  rw [evalPath_eq_evalEinsum, evalPath_eq_evalEinsum]

end OrderInvariance

/-! ### Verification of Section 1 and Section 2 Paper Examples -/

section PaperExamplesSec1Sec2

/-- Section 2.1 example (`main.tex:107-109`): tensor `A` with indices `i, j, k` and ranges
`5, 3, 2` has rank `3` and size `5 * 3 * 2 = 30`. -/
theorem tensor_size_example_sec2_1 :
    let dim : Fin 3 → ℕ := ![5, 3, 2]
    let S : Finset (Fin 3) := {0, 1, 2}
    tensorRank S = 3 ∧ tensorSize dim S = 30 := by
  decide

/-- Three-matrix chain network `i j, j k, k l -> i l` (Section 1, `main.tex:66-68`). -/
@[expose]
def matrixChainNetwork (d₀ d₁ d₂ d₃ : ℕ) : ContractionNetwork (Fin 4) where
  tensors := [{0, 1}, {1, 2}, {2, 3}]
  output := {0, 3}
  dim := ![d₀, d₁, d₂, d₃]

/-- `matrixChainNetwork` is closed for all dimensions. -/
theorem matrixChainNetwork_isClosed (d₀ d₁ d₂ d₃ : ℕ) :
    (matrixChainNetwork d₀ d₁ d₂ d₃).IsClosed := by
  rw [ContractionNetwork.isClosed_iff]
  change ({0, 3} : Finset (Fin 4)) ⊆ [{0, 1}, {1, 2}, {2, 3}].foldr (· ∪ ·) ∅
  decide

/-- Path `[(0, 1), (0, 1)]` corresponding to `(AB)C` is valid for `matrixChainNetwork`. -/
theorem matrixChain_left_valid : IsValidPath 3 [(0, 1), (0, 1)] :=
  isValidPath_cons_iff.mpr
    ⟨by decide, by decide, isValidPath_cons_iff.mpr ⟨by decide, by decide, isValidPath_one_nil⟩⟩

/-- Path `[(1, 2), (0, 1)]` corresponding to `A(BC)` is valid for `matrixChainNetwork`. -/
theorem matrixChain_right_valid : IsValidPath 3 [(1, 2), (0, 1)] :=
  isValidPath_cons_iff.mpr
    ⟨by decide, by decide, isValidPath_cons_iff.mpr ⟨by decide, by decide, isValidPath_one_nil⟩⟩

/-- Section 1 matrix-chain associativity (`main.tex:66-68`): evaluating `(AB)C` and `A(BC)`
always yields the same tensor. -/
theorem matrixChain_eval_invariant {R : Type*} [CommSemiring R] (d₀ d₁ d₂ d₃ : ℕ)
    (vals : (matrixChainNetwork d₀ d₁ d₂ d₃).TensorValues R) :
    evalPath [(0, 1), (0, 1)] (matrixChainNetwork d₀ d₁ d₂ d₃)
        (matrixChainNetwork_isClosed d₀ d₁ d₂ d₃) vals matrixChain_left_valid =
      evalPath [(1, 2), (0, 1)] (matrixChainNetwork d₀ d₁ d₂ d₃)
        (matrixChainNetwork_isClosed d₀ d₁ d₂ d₃) vals matrixChain_right_valid :=
  evalPath_invariant _ _ vals matrixChain_left_valid matrixChain_right_valid

/-- Exact FLOP count of `(AB)C` on `matrixChainNetwork d₀ d₁ d₂ d₃`. -/
theorem matrixChain_left_flops (d₀ d₁ d₂ d₃ : ℕ) :
    pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(0, 1), (0, 1)] =
      2 * (d₀ * d₁ * d₂) + 2 * (d₀ * d₂ * d₃) := by
  let net0 := matrixChainNetwork d₀ d₁ d₂ d₃
  have hlen0 : net0.tensors.length = 3 := rfl
  have h1 : stepOutputIndices net0.tensors net0.output 0 1 (by omega) (by omega) = {0, 2} := by
    change stepOutputIndices ([{0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) {0, 3} 0 1
      (by decide) (by decide) = {0, 2}
    decide
  have hrem1 : removeTwo net0.tensors 0 1 = [{2, 3}] := by
    change removeTwo ([{0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) 0 1 = [{2, 3}]
    decide
  let net1 := net0.step 0 1 (by omega) (by omega)
  have ht1 : net1.tensors = [{2, 3}, {0, 2}] := by
    simp only [net1, ContractionNetwork.step_tensors, hrem1, h1, List.cons_append, List.nil_append]
  have hlen1 : net1.tensors.length = 2 := by rw [ht1]; rfl
  have h2 : stepOutputIndices net1.tensors net1.output 0 1 (by omega) (by omega) = {0, 3} := by
    simp only [ht1, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{2, 3}, {0, 2}] : List (Finset (Fin 4))) {0, 3} 0 1
      (by decide) (by decide) = {0, 3}
    decide
  rw [pathFlops_cons_of_valid net0 (by omega) (by omega),
    pathFlops_cons_of_valid net1 (by omega) (by omega), pathFlops_nil, add_zero]
  simp only [h1, h2, net1, ContractionNetwork.step_dim]
  have hg1 : net0.tensors[0]'(by omega) = ({0, 1} : Finset (Fin 4)) := rfl
  have hg2 : net0.tensors[1]'(by omega) = ({1, 2} : Finset (Fin 4)) := rfl
  have hg3 : net1.tensors[0]'(by omega) = ({2, 3} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_zero]
  have hg4 : net1.tensors[1]'(by omega) = ({0, 2} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hg1, hg2, hg3, hg4, pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide)]
  have hu1 : ({0, 1} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
  have hu2 : ({2, 3} : Finset (Fin 4)) ∪ {0, 2} = {0, 2, 3} := by decide
  rw [hu1, hu2,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_insert_of_notMem _ (by decide),
    tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_insert_of_notMem _ (by decide),
    tensorSize_singleton]
  change 2 * (d₀ * (d₁ * d₂)) + 2 * (d₀ * (d₂ * d₃)) = _
  ring

/-- Exact FLOP count of `A(BC)` on `matrixChainNetwork d₀ d₁ d₂ d₃`. -/
theorem matrixChain_right_flops (d₀ d₁ d₂ d₃ : ℕ) :
    pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(1, 2), (0, 1)] =
      2 * (d₁ * d₂ * d₃) + 2 * (d₀ * d₁ * d₃) := by
  let net0 := matrixChainNetwork d₀ d₁ d₂ d₃
  have hlen0 : net0.tensors.length = 3 := rfl
  have h1 : stepOutputIndices net0.tensors net0.output 1 2 (by omega) (by omega) = {1, 3} := by
    change stepOutputIndices ([{0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) {0, 3} 1 2
      (by decide) (by decide) = {1, 3}
    decide
  have hrem1 : removeTwo net0.tensors 1 2 = [{0, 1}] := by
    change removeTwo ([{0, 1}, {1, 2}, {2, 3}] : List (Finset (Fin 4))) 1 2 = [{0, 1}]
    decide
  let net1 := net0.step 1 2 (by omega) (by omega)
  have ht1 : net1.tensors = [{0, 1}, {1, 3}] := by
    simp only [net1, ContractionNetwork.step_tensors, hrem1, h1, List.cons_append, List.nil_append]
  have hlen1 : net1.tensors.length = 2 := by rw [ht1]; rfl
  have h2 : stepOutputIndices net1.tensors net1.output 0 1 (by omega) (by omega) = {0, 3} := by
    simp only [ht1, net1, ContractionNetwork.step_output]
    change stepOutputIndices ([{0, 1}, {1, 3}] : List (Finset (Fin 4))) {0, 3} 0 1
      (by decide) (by decide) = {0, 3}
    decide
  rw [pathFlops_cons_of_valid net0 (by omega) (by omega),
    pathFlops_cons_of_valid net1 (by omega) (by omega), pathFlops_nil, add_zero]
  simp only [h1, h2, net1, ContractionNetwork.step_dim]
  have hg1 : net0.tensors[1]'(by omega) = ({1, 2} : Finset (Fin 4)) := rfl
  have hg2 : net0.tensors[2]'(by omega) = ({2, 3} : Finset (Fin 4)) := rfl
  have hg3 : net1.tensors[0]'(by omega) = ({0, 1} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_zero]
  have hg4 : net1.tensors[1]'(by omega) = ({1, 3} : Finset (Fin 4)) := by
    simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hg1, hg2, hg3, hg4, pairFlops_of_ne _ (by decide), pairFlops_of_ne _ (by decide)]
  have hu1 : ({1, 2} : Finset (Fin 4)) ∪ {2, 3} = {1, 2, 3} := by decide
  have hu2 : ({0, 1} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
  rw [hu1, hu2,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_insert_of_notMem _ (by decide),
    tensorSize_singleton,
    tensorSize_insert_of_notMem _ (by decide), tensorSize_insert_of_notMem _ (by decide),
    tensorSize_singleton]
  change 2 * (d₁ * (d₂ * d₃)) + 2 * (d₀ * (d₁ * d₃)) = _
  ring

/-- Section 1 cost-separation theorem (`main.tex:66-68`): for every ratio `M ≥ 1`, there exist
matrix dimensions where `(AB)C` is more than `M` times cheaper than `A(BC)`, and dimensions
where `A(BC)` is more than `M` times cheaper than `(AB)C`. -/
theorem matrixChain_cost_separation (M : ℕ) :
    (∃ d₀ d₁ d₂ d₃ : ℕ, 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      M * pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(0, 1), (0, 1)] <
        pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(1, 2), (0, 1)]) ∧
    (∃ d₀ d₁ d₂ d₃ : ℕ, 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      M * pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(1, 2), (0, 1)] <
        pathFlops (matrixChainNetwork d₀ d₁ d₂ d₃) [(0, 1), (0, 1)]) := by
  constructor
  · refine ⟨1, 2 * M + 1, 1, 2 * M + 1, by omega, by omega, by omega, by omega, ?_⟩
    rw [matrixChain_left_flops, matrixChain_right_flops]
    nlinarith
  · refine ⟨2 * M + 1, 1, 2 * M + 1, 1, by omega, by omega, by omega, by omega, ?_⟩
    rw [matrixChain_left_flops, matrixChain_right_flops]
    nlinarith

/-- The three-tensor hypernetwork `ijk, klm, jkn -> ijlmn` from Sections 2.3 and 2.4
(`main.tex:141, 151-160`), with indices `0=i, 1=j, 2=k, 3=l, 4=m, 5=n`. -/
@[expose]
def hypernetworkSec2_4 (dim : Fin 6 → ℕ) : ContractionNetwork (Fin 6) where
  tensors := [{0, 1, 2}, {2, 3, 4}, {1, 2, 5}]
  output := {0, 1, 3, 4, 5}
  dim := dim

/-- `hypernetworkSec2_4` is closed for all index dimensions. -/
theorem hypernetworkSec2_4_isClosed (dim : Fin 6 → ℕ) :
    (hypernetworkSec2_4 dim).IsClosed := by
  rw [ContractionNetwork.isClosed_iff]
  change ({0, 1, 3, 4, 5} : Finset (Fin 6)) ⊆ [{0, 1, 2}, {2, 3, 4}, {1, 2, 5}].foldr (· ∪ ·) ∅
  decide

/-- Index `k` (`2 : Fin 6`) is shared by all three tensors `A, B, C`, forming a hyperedge of size
`3` so `hypernetworkSec2_4` is a genuine tensor hypernetwork (Section 2.3, `main.tex:140-141`). -/
theorem hypernetwork_sec2_4_isHypernetwork (dim : Fin 6 → ℕ) :
    (hypernetworkSec2_4 dim).IsHyperedge 2 ∧ (hypernetworkSec2_4 dim).IsHypernetwork := by
  have hk : (hypernetworkSec2_4 dim).IsHyperedge 2 := by
    rw [ContractionNetwork.isHyperedge_iff]
    have hall : (2 : Fin 6) ∈ (hypernetworkSec2_4 dim).allIndices := by
      change (2 : Fin 6) ∈
        ([{0, 1, 2}, {2, 3, 4}, {1, 2, 5}] : List (Finset (Fin 6))).foldr (· ∪ ·) ∅
      decide
    rw [(hypernetworkSec2_4 dim).toMultiHypergraph_inc_of_mem hall]
    have hcard :
        (Finset.univ.filter fun k : Fin 3 ↦
          (2 : Fin 6) ∈ ([{0, 1, 2}, {2, 3, 4}, {1, 2, 5}] : List (Finset (Fin 6)))[k]).card =
        3 := by
      decide
    change 3 ≤ (Finset.univ.filter fun k : Fin 3 ↦
      (2 : Fin 6) ∈ ([{0, 1, 2}, {2, 3, 4}, {1, 2, 5}] : List (Finset (Fin 6)))[k]).card
    omega
  exact ⟨hk, (ContractionNetwork.isHypernetwork_iff _).mpr ⟨2, hk⟩⟩

/-- All three contraction orders `(AB)C`, `(AC)B`, and `(BC)A` of the Section 2.4 hypernetwork
`ijk, klm, jkn -> ijlmn` produce the exact same result tensor (`main.tex:157-160`). -/
theorem hypernetwork_sec2_4_three_orders_invariant {R : Type*} [CommSemiring R]
    (dim : Fin 6 → ℕ) (vals : (hypernetworkSec2_4 dim).TensorValues R) :
    let net := hypernetworkSec2_4 dim
    have hclosed : net.IsClosed := hypernetworkSec2_4_isClosed dim
    have hAB : IsValidPath net.tensors.length [(0, 1), (0, 1)] :=
      isValidPath_cons_iff.mpr
        ⟨by decide, by decide, isValidPath_cons_iff.mpr ⟨by decide, by decide, isValidPath_one_nil⟩⟩
    have hAC : IsValidPath net.tensors.length [(0, 2), (0, 1)] :=
      isValidPath_cons_iff.mpr
        ⟨by decide, by decide, isValidPath_cons_iff.mpr ⟨by decide, by decide, isValidPath_one_nil⟩⟩
    have hBC : IsValidPath net.tensors.length [(1, 2), (0, 1)] :=
      isValidPath_cons_iff.mpr
        ⟨by decide, by decide, isValidPath_cons_iff.mpr ⟨by decide, by decide, isValidPath_one_nil⟩⟩
    evalPath [(0, 1), (0, 1)] net hclosed vals hAB =
      evalPath [(0, 2), (0, 1)] net hclosed vals hAC ∧
    evalPath [(0, 2), (0, 1)] net hclosed vals hAC =
      evalPath [(1, 2), (0, 1)] net hclosed vals hBC := by
  intro net hclosed hAB hAC hBC
  exact ⟨evalPath_invariant net hclosed vals hAB hAC, evalPath_invariant net hclosed vals hAC hBC⟩

end PaperExamplesSec1Sec2

end Papers.arxiv_2405_09644
