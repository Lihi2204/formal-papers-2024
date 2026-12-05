

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Beyond directed hypergraphs: heterogeneous hypergraphs and spectral
   centralities", arXiv:2403.11825, https://arxiv.org/abs/2403.11825, DOI:
   https://doi.org/10.1093/comnet/cnae037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

/-!
# $k$-Step Hypergraphs and Strong Connectivity Preservation

Formalization of Section 4.3 (`kstep_hypergraphs.tex`, `\label{subsec:acyclic-kstep}`) of
Gonzalo Contreras-Aso, Regino Criado, and Miguel Romance,
*Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*
(`arXiv:2403.11825`).

Given a directed or undirected graph with adjacency matrix `A : Matrix V V R`, its `k`-step tensor
encodes all length-`(k - 1)` walks `i_1 → i_2 → … → i_k` via the product of consecutive matrix
entries. Reversing the mode order via `Fin.revPerm` coincides with forming the `k`-step tensor of
the transposed matrix `Aᵀ`, preserving symmetry for undirected graphs. When the positive support
digraph of an entrywise nonnegative real matrix `A` is strongly connected, the projected Benson
digraph of both `kStepTensor k A` and its mode-reversal transpose is strongly connected, yielding
weak irreducibility and existence and uniqueness of the strictly positive `k`-step hypergraph
eigenvector centrality (HEC) via weak Perron–Frobenius theory.

## Main declarations

- `Papers.arxiv_2403_11825.matrixDigraph`, `Papers.arxiv_2403_11825.matrixDigraph_transpose`,
  `Papers.arxiv_2403_11825.isStronglyConnected_matrixDigraph_transpose_iff`:
  positive-entry digraph of a square matrix and its compatibility with matrix transposition.
- `Papers.arxiv_2403_11825.kStepTensor`, `Papers.arxiv_2403_11825.kStepTensor_two_apply`,
  `Papers.arxiv_2403_11825.kStepTensor_three_apply`, `Papers.arxiv_2403_11825.kStepTensor_isNonneg`,
  `Papers.arxiv_2403_11825.kStepTensor_pos_iff`:
  the order-`k` walk-product hypermatrix (`2`-step and `k`-step tensors) and walk-positivity
  characterization.
- `Papers.arxiv_2403_11825.kStepTensor_transposeTensor_revPerm`,
  `Papers.arxiv_2403_11825.kStepTensor_transposeTensor_revPerm_of_isSymm`,
  `Papers.arxiv_2403_11825.contract_kStepTensor_transpose_apply`:
  mode-reversal transposition identity, undirected symmetry invariance, and explicit contraction
  formula for the transposed `k`-step tensor.
- `Papers.arxiv_2403_11825.exists_walk_of_isStronglyConnected_of_adj`,
  `Papers.arxiv_2403_11825.le_bensonMatrix_kStepTensor`,
  `Papers.arxiv_2403_11825.bensonMatrix_kStepTensor_pos_of_pos`,
  `Papers.arxiv_2403_11825.matrixDigraph_le_bensonDigraph_kStepTensor`,
  `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_kStepTensor`,
  `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_kStepTensor_transpose`,
  `Papers.arxiv_2403_11825.existsUnique_kStep_hec`,
  `Papers.arxiv_2403_11825.eq_spectralRadius_of_kStep_hec`,
  `Papers.arxiv_2403_11825.spectralRadius_kStepTensor_transpose_pos`:
  unweighted Benson-matrix domination, positively weighted positivity, strong connectivity
  preservation for the `k`-step hypergraph and its transpose, and existence, uniqueness, and
  positivity of the `k`-step hypergraph eigenvector centrality.
- `Papers.arxiv_2403_11825.eq_IV_9_literal_not_rescalable`:
  explicit `K_2` counterexample showing that the literal missing-exponent equation from the
  source 2-step definition fails scale invariance of H-eigenvectors.
- `Papers.arxiv_2403_11825.directedCycleThreeMatrix`,
  `Papers.arxiv_2403_11825.directedCycleThreeMatrix_properties`:
  concrete non-symmetric strongly connected `Fin 3` witness verifying all main-theorem hypotheses
  and computing the exact positive `3`-step eigenpair and spectral radius.

## Source correspondence

- `Sections/kstep_hypergraphs.tex`,
  `\label{subsec:acyclic-kstep}`:
  - Definition 4.6 (lines 5–10, eq. (IV.9)): `kStepTensor_three_apply`,
    `eq_IV_9_literal_not_rescalable`.
  - Definition 4.7 (lines 14–20, eq. (IV.10)): `kStepTensor`, `kStepTensor_pos_iff`.
  - Transposition & contraction (lines 25–36, eqs. (IV.11)–(IV.12)):
    `kStepTensor_transposeTensor_revPerm`, `kStepTensor_transposeTensor_revPerm_of_isSymm`,
    `contract_kStepTensor_transpose_apply`.
  - Theorem 4.8 & weighted remark (lines 53–64, eq. (IV.13)):
    `le_bensonMatrix_kStepTensor`, `bensonMatrix_kStepTensor_pos_of_pos`,
    `matrixDigraph_le_bensonDigraph_kStepTensor`,
    `isStronglyConnected_bensonDigraph_kStepTensor`,
    `isStronglyConnected_bensonDigraph_kStepTensor_transpose`, `existsUnique_kStep_hec`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2403_11825

/-! ### Section 1: Induced digraph of a matrix -/

section MatrixDigraph

/-- The directed graph on `V` whose arcs `(u, v)` are the strictly positive entries `0 < A u v`
of a matrix `A : Matrix V V R`. -/
def matrixDigraph {V R : Type*} [Zero R] [LT R] (A : Matrix V V R) : Digraph V where
  Adj u v := 0 < A u v

theorem matrixDigraph_def {V R : Type*} [Zero R] [LT R] (A : Matrix V V R) :
    matrixDigraph A = ⟨fun u v ↦ 0 < A u v⟩ := rfl

@[simp, grind =] theorem matrixDigraph_adj {V R : Type*} [Zero R] [LT R] (A : Matrix V V R)
    (u v : V) : (matrixDigraph A).Adj u v ↔ 0 < A u v := .rfl

/-- The positive-entry digraph of the transposed matrix `Aᵀ` is the arc-reversed digraph of `A`. -/
theorem matrixDigraph_transpose {V R : Type*} [Zero R] [LT R] (A : Matrix V V R) :
    matrixDigraph Aᵀ = (matrixDigraph A).reverse := rfl

/-- Strong connectivity of the positive-entry digraph is invariant under matrix transposition. -/
theorem isStronglyConnected_matrixDigraph_transpose_iff {V R : Type*} [Zero R] [LT R]
    (A : Matrix V V R) :
    (matrixDigraph Aᵀ).IsStronglyConnected ↔ (matrixDigraph A).IsStronglyConnected := by
  rw [matrixDigraph_transpose]
  exact Digraph.isStronglyConnected_reverse_iff

end MatrixDigraph

/-! ### Section 2: The `k`-step tensor -/

section KStepTensor

/-- The order-`k` `k`-step hypermatrix associated to a square matrix `A : Matrix V V R`, whose
entry at `m : Fin k → V` is the walk-weight product
`∏ j : Fin (k - 1), A (m j) (m (j + 1))`. -/
def kStepTensor (k : ℕ) {V R : Type*} [CommMonoid R] (A : Matrix V V R) : Hypermatrix k V R :=
  fun m ↦ ∏ j : Fin (k - 1), A (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩)

theorem kStepTensor_def (k : ℕ) {V R : Type*} [CommMonoid R] (A : Matrix V V R) :
    kStepTensor k A =
      fun m ↦ ∏ j : Fin (k - 1), A (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩) := rfl

@[simp, grind =] theorem kStepTensor_apply (k : ℕ) {V R : Type*} [CommMonoid R] (A : Matrix V V R)
    (m : Fin k → V) :
    kStepTensor k A m = ∏ j : Fin (k - 1), A (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩) := rfl

/-- For `k = 2`, the `2`-step hypermatrix recovers the underlying matrix entries `A i j`. -/
theorem kStepTensor_two_apply {V R : Type*} [CommMonoid R] (A : Matrix V V R) (i j : V) :
    kStepTensor 2 A ![i, j] = A i j := by
  simp [kStepTensor_apply]

/-- For `k = 3`, the `3`-step hypermatrix recovers the `2`-step tensor entry `A i j * A j l`. -/
theorem kStepTensor_three_apply {V R : Type*} [CommMonoid R] (A : Matrix V V R) (i j l : V) :
    kStepTensor 3 A ![i, j, l] = A i j * A j l := by
  simp [kStepTensor_apply, Fin.prod_univ_two]

/-- If `A` is entrywise nonnegative over `ℝ`, then `kStepTensor k A` is entrywise nonnegative. -/
theorem kStepTensor_isNonneg (k : ℕ) {V : Type*} {A : Matrix V V ℝ}
    (hNonneg : ∀ u v : V, 0 ≤ A u v) : (kStepTensor k A).IsNonneg := fun m ↦ by
  rw [kStepTensor_apply]
  exact Finset.prod_nonneg fun j _ ↦ hNonneg _ _

/-- For an entrywise nonnegative real matrix `A`, the `k`-step tensor entry at `m` is strictly
positive if and only if every consecutive pair `(m j, m (j + 1))` has a strictly positive entry in
`A` (i.e. `m` is a directed walk in `matrixDigraph A`). -/
theorem kStepTensor_pos_iff (k : ℕ) {V : Type*} {A : Matrix V V ℝ}
    (hNonneg : ∀ u v : V, 0 ≤ A u v) (m : Fin k → V) :
    0 < kStepTensor k A m ↔
      ∀ j : Fin (k - 1), 0 < A (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩) := by
  rw [kStepTensor_apply]
  constructor
  · intro hpos j
    rcases (hNonneg (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩)).eq_or_lt with h0 | hlt
    · exfalso
      have hprod0 :
          ∏ s : Fin (k - 1), A (m ⟨s.1, by omega⟩) (m ⟨s.1 + 1, by omega⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
      linarith
    · exact hlt
  · intro hall
    exact Finset.prod_pos fun j _ ↦ hall j

end KStepTensor

/-! ### Section 3: Transposition and contraction of the `k`-step tensor -/

section TranspositionAndContraction

/-- Reversing the mode order of `kStepTensor k A` via `Fin.revPerm` equals the `k`-step tensor of
the transposed matrix `Aᵀ`. -/
theorem kStepTensor_transposeTensor_revPerm (k : ℕ) {V R : Type*} [CommSemiring R]
    (A : Matrix V V R) :
    (kStepTensor k A).transposeTensor Fin.revPerm = kStepTensor k Aᵀ := by
  funext m
  rw [Hypermatrix.transposeTensor_apply, kStepTensor_apply, kStepTensor_apply]
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Matrix.transpose_apply, Fin.revPerm_apply]
  congr 1
  · congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · congr 1
    ext
    simp only [Fin.val_rev]
    omega

/-- For a symmetric matrix `A` (an undirected graph), `kStepTensor k A` is invariant under
mode reversal `Fin.revPerm`. -/
theorem kStepTensor_transposeTensor_revPerm_of_isSymm (k : ℕ) {V R : Type*} [CommSemiring R]
    {A : Matrix V V R} (hSymm : A.IsSymm) :
    (kStepTensor k A).transposeTensor Fin.revPerm = kStepTensor k A := by
  rw [kStepTensor_transposeTensor_revPerm, hSymm.eq]

/-- Explicit contraction formula for the mode-reversed `k`-step tensor `(kStepTensor k A)^t`:
contracting against `c : V → R` at target vertex `i` sums `T (m ∘ rev) * ∏ j, c (m j)` over all
`(k - 1)`-tuples `m` of ancestor vertices. -/
theorem contract_kStepTensor_transpose_apply {k' : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Matrix V V R) (c : V → R) (i : V) :
    Hypermatrix.contract ((kStepTensor (k' + 1) A).transposeTensor Fin.revPerm) c i =
      ∑ m : Fin k' → V,
        kStepTensor (k' + 1) A (Fin.cons i m ∘ Fin.revPerm) * ∏ j : Fin k', c (m j) := by
  rw [Hypermatrix.contract_apply_succ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Hypermatrix.transposeTensor_apply]

end TranspositionAndContraction

/-! ### Section 4: Strong connectedness of the `k`-step hypergraph and `k`-step HEC -/

section StrongConnectedness

/-- In any strongly connected digraph `D` on `V` (even when `V` is a `Subsingleton`), every
directed arc `(i, j)` can be extended to a directed walk of arbitrary length `L` starting at `j`. -/
theorem exists_walk_of_isStronglyConnected_of_adj {V : Type*} {D : Digraph V}
    (hConn : D.IsStronglyConnected) {i j : V} (hij : D.Adj i j) (L : ℕ) :
    ∃ w : Fin (L + 1) → V, w 0 = j ∧ ∀ t : Fin L, D.Adj (w t.castSucc) (w t.succ) := by
  have hout : ∀ v : V, ∃ u : V, D.Adj v u := by
    intro v
    rcases subsingleton_or_nontrivial V with hSub | hNontriv
    · exact ⟨j, Subsingleton.elim v i ▸ hij⟩
    · obtain ⟨u, huv⟩ := exists_ne v
      have hreach : Relation.ReflTransGen D.Adj v u := hConn v u
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact (huv rfl).elim
      | head hvw _ => exact ⟨_, hvw⟩
  choose next hnext using hout
  let f : ℕ → V := fun n ↦ next^[n] j
  have hf_step : ∀ n : ℕ, D.Adj (f n) (f (n + 1)) := fun n ↦ by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hnext (next^[n] j)
  refine ⟨fun t ↦ f t.1, rfl, fun t ↦ ?_⟩
  simpa only [Fin.val_castSucc, Fin.val_succ] using hf_step t.1

private lemma kStepTensor_cons_cons {r' : ℕ} {V R : Type*} [CommMonoid R] (A : Matrix V V R)
    (i j : V) (t : Fin r' → V) :
    kStepTensor (r' + 2) A (Fin.cons i (Fin.cons j t)) =
      A i j * ∏ s : Fin r', A ((Fin.cons j t : Fin (r' + 1) → V) s.castSucc)
        ((Fin.cons j t : Fin (r' + 1) → V) s.succ) := by
  rw [kStepTensor_apply]
  let m : Fin (r' + 2) → V := Fin.cons i (Fin.cons j t)
  change ∏ s : Fin (r' + 1), A (m ⟨s.1, by omega⟩) (m ⟨s.1 + 1, by omega⟩) =
    A i j * ∏ s : Fin r', A ((Fin.cons j t : Fin (r' + 1) → V) s.castSucc)
      ((Fin.cons j t : Fin (r' + 1) → V) s.succ)
  rw [Fin.prod_univ_succ]
  rfl

/-- **Unweighted / unit-lower-bound Benson matrix inequality**: if `A` is an entrywise nonnegative
real matrix whose positive entries are at least `1` and whose positive-entry digraph is strongly
connected, then `A u v ≤ (kStepTensor k A).bensonMatrix u v` for all `u, v : V` and `2 ≤ k`. -/
theorem le_bensonMatrix_kStepTensor {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hNonneg : ∀ u v : V, 0 ≤ A u v)
    (hUnit : ∀ u v : V, 0 < A u v → 1 ≤ A u v)
    (hConn : (matrixDigraph A).IsStronglyConnected) (u v : V) :
    A u v ≤ (kStepTensor k A).bensonMatrix u v := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases (hNonneg u v).eq_or_lt with h0 | huv_pos
  · rw [← h0]
    exact Hypermatrix.bensonMatrix_nonneg (kStepTensor_isNonneg (r' + 2) hNonneg) u v
  · obtain ⟨w, hw0, hwadj⟩ := exists_walk_of_isStronglyConnected_of_adj hConn huv_pos r'
    let t : Fin r' → V := Fin.tail w
    have hcons : Fin.cons v t = w := by
      have hw : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      simpa only [hw0] using hw
    have hprod_ge_one :
        1 ≤ ∏ s : Fin r', A ((Fin.cons v t : Fin (r' + 1) → V) s.castSucc)
          ((Fin.cons v t : Fin (r' + 1) → V) s.succ) := by
      rw [hcons]
      calc (1 : ℝ) = ∏ _s : Fin r', (1 : ℝ) := by simp
        _ ≤ ∏ s : Fin r', A (w s.castSucc) (w s.succ) := by
          gcongr with s; exact hUnit _ _ (hwadj s)
    have hterm_ge : A u v ≤ kStepTensor (r' + 2) A (Fin.cons u (Fin.cons v t)) := by
      rw [kStepTensor_cons_cons]
      calc A u v = A u v * 1 := (mul_one _).symm
        _ ≤ A u v * ∏ s : Fin r', A ((Fin.cons v t : Fin (r' + 1) → V) s.castSucc)
              ((Fin.cons v t : Fin (r' + 1) → V) s.succ) :=
            mul_le_mul_of_nonneg_left hprod_ge_one huv_pos.le
    rw [Hypermatrix.bensonMatrix_apply_succ_succ]
    exact hterm_ge.trans (Finset.single_le_sum
      (f := fun t' : Fin r' → V ↦ kStepTensor (r' + 2) A (Fin.cons u (Fin.cons v t')))
      (fun t' _ ↦ kStepTensor_isNonneg (r' + 2) hNonneg _) (Finset.mem_univ t))

/-- **Positively weighted Benson matrix positivity**: if `A` is entrywise nonnegative over `ℝ` and
`matrixDigraph A` is strongly connected, then every strictly positive entry `0 < A u v` yields a
strictly positive entry `0 < (kStepTensor k A).bensonMatrix u v` for all `2 ≤ k`. -/
theorem bensonMatrix_kStepTensor_pos_of_pos {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hNonneg : ∀ u v : V, 0 ≤ A u v)
    (hConn : (matrixDigraph A).IsStronglyConnected) (u v : V) (huv : 0 < A u v) :
    0 < (kStepTensor k A).bensonMatrix u v := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨w, hw0, hwadj⟩ := exists_walk_of_isStronglyConnected_of_adj hConn huv r'
  let t : Fin r' → V := Fin.tail w
  have hcons : Fin.cons v t = w := by
    have hw : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    simpa only [hw0] using hw
  have hterm_pos : 0 < kStepTensor (r' + 2) A (Fin.cons u (Fin.cons v t)) := by
    rw [kStepTensor_cons_cons, hcons]
    exact mul_pos huv (Finset.prod_pos fun s _ ↦ hwadj s)
  exact (Hypermatrix.bensonMatrix_pos_iff (kStepTensor_isNonneg (r' + 2) hNonneg) u v).mpr
    ⟨t, hterm_pos⟩

/-- For `2 ≤ k` and a real matrix `A` with strongly connected `matrixDigraph A`, the base digraph
`matrixDigraph A` is a spanning subdigraph of `(kStepTensor k A).bensonDigraph`. -/
theorem matrixDigraph_le_bensonDigraph_kStepTensor {k : ℕ} {V : Type*} (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hConn : (matrixDigraph A).IsStronglyConnected) :
    matrixDigraph A ≤ (kStepTensor k A).bensonDigraph := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro u v huv
  obtain ⟨w, hw0, hwadj⟩ := exists_walk_of_isStronglyConnected_of_adj hConn huv r'
  let t : Fin r' → V := Fin.tail w
  have hcons : Fin.cons v t = w := by
    have hw : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    simpa only [hw0] using hw
  have hterm_pos : 0 < kStepTensor (r' + 2) A (Fin.cons u (Fin.cons v t)) := by
    rw [kStepTensor_cons_cons, hcons]
    exact mul_pos huv (Finset.prod_pos fun s _ ↦ hwadj s)
  exact ⟨Fin.cons u (Fin.cons v t), hterm_pos, by omega, rfl, rfl⟩

/-- **Strong connectedness of the `k`-step hypergraph**: if `A : Matrix V V ℝ` has strongly
connected positive-entry digraph `matrixDigraph A`, then `(kStepTensor k A).bensonDigraph` is
strongly connected for every `2 ≤ k`. -/
theorem isStronglyConnected_bensonDigraph_kStepTensor {k : ℕ} {V : Type*} (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hConn : (matrixDigraph A).IsStronglyConnected) :
    (kStepTensor k A).bensonDigraph.IsStronglyConnected :=
  hConn.mono (matrixDigraph_le_bensonDigraph_kStepTensor hk hConn)

/-- Strong connectedness of the Benson digraph of the transposed `k`-step tensor
`(kStepTensor k A).transposeTensor Fin.revPerm`. -/
theorem isStronglyConnected_bensonDigraph_kStepTensor_transpose {k : ℕ} {V : Type*}
    (hk : 2 ≤ k) {A : Matrix V V ℝ} (hConn : (matrixDigraph A).IsStronglyConnected) :
    ((kStepTensor k A).transposeTensor Fin.revPerm).bensonDigraph.IsStronglyConnected := by
  rw [kStepTensor_transposeTensor_revPerm]
  exact isStronglyConnected_bensonDigraph_kStepTensor hk
    ((isStronglyConnected_matrixDigraph_transpose_iff A).mpr hConn)

/-- **Existence and uniqueness of the `k`-step hypergraph eigenvector centrality (HEC)**: for any
entrywise nonnegative real matrix `A` on a nonempty finite vertex set `V` whose positive-entry
digraph is strongly connected and any `2 ≤ k`, the transposed `k`-step tensor admits a unique
strictly positive eigenvector on `Hypermatrix.unitSphereNonneg k V`. -/
theorem existsUnique_kStep_hec {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hNonneg : ∀ u v : V, 0 ≤ A u v)
    (hConn : (matrixDigraph A).IsStronglyConnected) :
    ∃! c : V → ℝ, c ∈ Hypermatrix.unitSphereNonneg k V ∧ c ∈ Hypermatrix.posOrthant V ∧
      ∃ μ : ℝ, ((kStepTensor k A).transposeTensor Fin.revPerm).IsEigenvector μ c := by
  have hTNonneg : ((kStepTensor k A).transposeTensor Fin.revPerm).IsNonneg :=
    (kStepTensor_isNonneg k hNonneg).transposeTensor Fin.revPerm
  have hIrr : ((kStepTensor k A).transposeTensor Fin.revPerm).IsWeaklyIrreducible :=
    Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hk
      (isStronglyConnected_bensonDigraph_kStepTensor_transpose hk hConn)
  exact Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isNonneg hk
    hTNonneg hIrr

/-- Any strictly positive eigenvector `c` of the transposed `k`-step tensor has eigenvalue equal to
the spectral radius of `(kStepTensor k A).transposeTensor Fin.revPerm`. -/
theorem eq_spectralRadius_of_kStep_hec {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    {A : Matrix V V ℝ} (hNonneg : ∀ u v : V, 0 ≤ A u v) {c : V → ℝ}
    (hc_pos : c ∈ Hypermatrix.posOrthant V) {μ : ℝ}
    (hc_eig : ((kStepTensor k A).transposeTensor Fin.revPerm).IsEigenvector μ c) :
    μ = ((kStepTensor k A).transposeTensor Fin.revPerm).spectralRadius :=
  Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
    ((kStepTensor_isNonneg k hNonneg).transposeTensor Fin.revPerm) hc_pos hc_eig

/-- On a nontrivial finite vertex set, the spectral radius of the transposed `k`-step tensor of a
strongly connected nonnegative matrix is strictly positive (`2 ≤ k`). -/
theorem spectralRadius_kStepTensor_transpose_pos {k : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hk : 2 ≤ k) {A : Matrix V V ℝ} (hNonneg : ∀ u v : V, 0 ≤ A u v)
    (hConn : (matrixDigraph A).IsStronglyConnected) :
    0 < ((kStepTensor k A).transposeTensor Fin.revPerm).spectralRadius :=
  Hypermatrix.spectralRadius_pos_of_isWeaklyIrreducible_of_isNonneg hk
    ((kStepTensor_isNonneg k hNonneg).transposeTensor Fin.revPerm)
    (Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph hk
      (isStronglyConnected_bensonDigraph_kStepTensor_transpose hk hConn))

end StrongConnectedness

/-! ### Section 5: Source erratum disproof for the missing exponent in the 2-step eigenproblem -/

section ErratumDisproof

/-- Counterexample on the complete graph `K_2` (`Fin 2`) demonstrating that the literal equation
`λ c_i = ∑_{j,k} T_{ijk} c_j c_k` (missing the exponent `2` on `c_i`) fails positive rescaling
invariance: for `T = kStepTensor 3 A` and `c = ![1, 1]`, both `1 * c i ^ 2 = contract T c i` and
`1 * c i = contract T c i` hold, and the rescaled vector `2 • c` still satisfies the genuine
order-3 H-eigenproblem `1 * (2 • c) i ^ 2 = contract T (2 • c) i`, yet fails the literal equation
`1 * (2 • c) i = contract T (2 • c) i` (`2 ≠ 4`). -/
theorem eq_IV_9_literal_not_rescalable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let T : Hypermatrix 3 (Fin 2) ℝ := kStepTensor 3 A
    let c : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 2, 1 * c i ^ 2 = Hypermatrix.contract T c i) ∧
      (∀ i : Fin 2, 1 * c i = Hypermatrix.contract T c i) ∧
      (∀ i : Fin 2, 1 * ((2 : ℝ) • c) i ^ 2 = Hypermatrix.contract T ((2 : ℝ) • c) i) ∧
      ¬ (∀ i : Fin 2, 1 * ((2 : ℝ) • c) i = Hypermatrix.contract T ((2 : ℝ) • c) i) := by
  intro A T c
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun m ↦ (m 0, m 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun m ↦ funext fun k ↦ by fin_cases k <;> rfl }
  have hcontract : ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      Hypermatrix.contract T x i =
        ∑ p : Fin 2 × Fin 2, A i p.1 * A p.1 p.2 * (x p.1 * x p.2) := by
    intro x i
    rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcons : Fin.cons i (e p) = ![i, p.1, p.2] := by
      funext k; fin_cases k <;> rfl
    rw [hcons, Fin.prod_univ_two]
    dsimp only [T, e]
    rw [kStepTensor_three_apply]
    rfl
  have hc_eval : ∀ i : Fin 2, Hypermatrix.contract T c i = 1 := by
    intro i
    rw [hcontract, Fintype.sum_prod_type]
    fin_cases i <;> simp [A, c, Fin.sum_univ_two]
  have h2c_eval : ∀ i : Fin 2, Hypermatrix.contract T ((2 : ℝ) • c) i = 4 := by
    intro i
    have hsmul :
        Hypermatrix.contract T ((2 : ℝ) • c) = ((2 : ℝ) ^ (3 - 1)) • Hypermatrix.contract T c :=
      Hypermatrix.contract_smul_right (by omega) T 2 c
    have hi := congrFun hsmul i
    rw [Pi.smul_apply, smul_eq_mul, hc_eval i] at hi
    exact hi.trans (by norm_num)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun hbad ↦ ?_⟩
  · rw [hc_eval i]; fin_cases i <;> norm_num [c]
  · rw [hc_eval i]; fin_cases i <;> norm_num [c]
  · rw [h2c_eval i]; fin_cases i <;> norm_num [c]
  · have h0 := hbad 0
    rw [h2c_eval 0] at h0
    norm_num [c] at h0

end ErratumDisproof

/-! ### Section 6: Concrete non-symmetric intended-domain witness -/

section Witness

/-- Adjacency matrix of the directed `3`-cycle `0 → 1 → 2 → 0` on `Fin 3`, providing a
non-symmetric, strongly connected intended-domain witness. -/
def directedCycleThreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

theorem directedCycleThreeMatrix_def :
    directedCycleThreeMatrix =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := rfl

@[simp, grind =] theorem directedCycleThreeMatrix_apply (i j : Fin 3) :
    directedCycleThreeMatrix i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := rfl

/-- Verification on the directed `3`-cycle `directedCycleThreeMatrix`: it is entrywise
nonnegative, non-symmetric, and strongly connected; its transposed `3`-step tensor has a strongly
connected Benson digraph, admits the strictly positive eigenpair `(1, ![1, 1, 1])`, and has
spectral radius `1`. -/
theorem directedCycleThreeMatrix_properties :
    (∀ u v : Fin 3, 0 ≤ directedCycleThreeMatrix u v) ∧
      ¬ directedCycleThreeMatrix.IsSymm ∧
      (matrixDigraph directedCycleThreeMatrix).IsStronglyConnected ∧
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor
        Fin.revPerm).bensonDigraph.IsStronglyConnected ∧
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor Fin.revPerm).IsEigenvector 1
        ![1, 1, 1] ∧
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor Fin.revPerm).spectralRadius =
        1 := by
  have hNonneg : ∀ u v : Fin 3, 0 ≤ directedCycleThreeMatrix u v := fun u v ↦ by
    dsimp only [directedCycleThreeMatrix_apply]
    split_ifs <;> norm_num
  have hNotSymm : ¬ directedCycleThreeMatrix.IsSymm := fun h ↦ by
    have h01 : directedCycleThreeMatrixᵀ 0 1 = directedCycleThreeMatrix 0 1 :=
      congrFun (congrFun h.eq 0) 1
    simp [Matrix.transpose_apply, directedCycleThreeMatrix_apply] at h01
  have hConn : (matrixDigraph directedCycleThreeMatrix).IsStronglyConnected := by
    have h01 : (matrixDigraph directedCycleThreeMatrix).Adj 0 1 := by
      simp [matrixDigraph_adj, directedCycleThreeMatrix_apply]
    have h12 : (matrixDigraph directedCycleThreeMatrix).Adj 1 2 := by
      simp [matrixDigraph_adj, directedCycleThreeMatrix_apply]
    have h20 : (matrixDigraph directedCycleThreeMatrix).Adj 2 0 := by
      simp [matrixDigraph_adj, directedCycleThreeMatrix_apply]
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact .single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact (Relation.ReflTransGen.single h12).tail h20
    · exact .refl
    · exact .single h12
    · exact .single h20
    · exact (Relation.ReflTransGen.single h20).tail h01
    · exact .refl
  have hBensonConn :
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor
        Fin.revPerm).bensonDigraph.IsStronglyConnected :=
    isStronglyConnected_bensonDigraph_kStepTensor_transpose (by omega) hConn
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun m ↦ (m 0, m 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun m ↦ funext fun k ↦ by fin_cases k <;> rfl }
  have hEig :
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor Fin.revPerm).IsEigenvector 1
        ![1, 1, 1] := by
    refine ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ ?_⟩
    rw [kStepTensor_transposeTensor_revPerm, Hypermatrix.contract_apply_succ, ← Equiv.sum_comp e,
      Fintype.sum_prod_type]
    have hterm : ∀ p : Fin 3 × Fin 3,
        kStepTensor 3 directedCycleThreeMatrixᵀ (Fin.cons i (e p)) *
            ∏ j : Fin 2, (![(1 : ℝ), 1, 1] : Fin 3 → ℝ) (e p j) =
          directedCycleThreeMatrix p.1 i * directedCycleThreeMatrix p.2 p.1 := by
      rintro ⟨a, b⟩
      have hcons : Fin.cons i (e (a, b)) = ![i, a, b] := by
        funext k; fin_cases k <;> rfl
      have hprod1 : ∏ j : Fin 2, (![(1 : ℝ), 1, 1] : Fin 3 → ℝ) (e (a, b) j) = 1 := by
        rw [Fin.prod_univ_two]
        dsimp only [e]
        fin_cases a <;> fin_cases b <;> norm_num
      rw [hcons, kStepTensor_three_apply, hprod1, mul_one]
      rfl
    simp_rw [hterm]
    fin_cases i <;> simp [directedCycleThreeMatrix_apply, Fin.sum_univ_three]
  have hpos : ![(1 : ℝ), 1, 1] ∈ Hypermatrix.posOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> norm_num
  have hρ :
      ((kStepTensor 3 directedCycleThreeMatrix).transposeTensor Fin.revPerm).spectralRadius = 1 :=
    (eq_spectralRadius_of_kStep_hec (by omega) hNonneg hpos hEig).symm
  exact ⟨hNonneg, hNotSymm, hConn, hBensonConn, hEig, hρ⟩

end Witness

end Papers.arxiv_2403_11825
