module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_08053.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Transfer Matrix Theorems for Grid, Cylinder, and Torus Graphs

Transfer matrix formulas for domination polynomials of $m \times n$ grid, cylinder, and torus
graphs, proved uniformly via a general horizontal-graph transfer matrix on $H \square P_n$ and
$H \square C_n$.

## Main declarations

- **General horizontal-graph transfer**: `RowSig`, `rowAllCovered`, `rowCompatible`,
  `rowTransferMatrix`, `almostDomPoly_boxProd_pathGraph_one`,
  `almostDomPoly_boxProd_pathGraph_succ`, `almostDomPoly_boxProd_pathGraph_eq_pow`.
- **Grid and cylinder transfer theorem**: `gridSigEquivRowSig`, `cyclicSigEquivRowSig`,
  `gridTransferMatrix_eq_reindex`, `cylTransferMatrix_eq_reindex`,
  `almostDomPoly_gridGraph_eq_pow`, `almostDomPoly_cylinderGraph_eq_pow`,
  `dominationPolynomial_gridGraph_eq_sum_pow`, `dominationPolynomial_cylinderGraph_eq_sum_pow`.
- **Torus diagonal generating function and trace theorem**: `torusRowSignature`,
  `torusDomFinsetsWithSig`, `torusDomPolyWithSig`,
  `torusDomPolyWithSig_eq_cylTransferMatrix_pow_diag`,
  `dominationPolynomial_torusGraph_eq_sum_torusDomPolyWithSig`,
  `dominationPolynomial_boxProd_cycleGraph_eq_trace`, `dominationPolynomial_torusGraph_eq_trace`,
  `dominationPolynomial_torusGraph_eq_trace_of_one_le`.
- **Signature counts and concrete checks**: `card_gridSignature_two`,
  `card_cyclicSignature_three`, `almostDomPoly_gridGraph_two_one_occ_cov`, and concrete transfer
  matrix/evaluation checks on `gridGraph 2 2`, `cylinderGraph 3 3`, `torusGraph 3 3`, and
  `torusGraph 3 6`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`),
Section `\label{sec:transfermatrix}` (lines 386–522):
- Transfer matrices for $m = 2$ grid and $m = 3$ cylinder
  (`\label{tab:transfermatrix}`, `\label{tab:cyltransfermatrix}`).
- Grid and cylinder transfer matrix theorem (`\label{the:G-transfer}`,
  `\label{eq:G-transfer-grid}`, `\label{eq:G-transfer-cyl}`,
  `\label{eq:transfer-matrix-single-iteration}`–`\label{eq:transfer-matrix-initial-value}`):
  `almostDomPoly_boxProd_pathGraph_succ`, `almostDomPoly_boxProd_pathGraph_one`,
  `dominationPolynomial_gridGraph_eq_sum_pow`, `dominationPolynomial_cylinderGraph_eq_sum_pow`.
- Torus diagonal generating function and trace theorem (`\label{the:G-transfer-torus}`,
  `\label{eq:T-transfer-proof}`, `\label{eq:G-transfer-torus}`):
  `torusDomPolyWithSig_eq_cylTransferMatrix_pow_diag`, `dominationPolynomial_torusGraph_eq_trace`,
  `dominationPolynomial_torusGraph_eq_trace_of_one_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. General Horizontal-Graph Transfer Matrices -/

section GeneralRowTransfer

/-- Row signatures over an arbitrary horizontal graph `H` on `Fin m`: state assignments mapping
every edge of `H` to a valid pair of vertex states. -/
abbrev RowSig {m : ℕ} (H : SimpleGraph (Fin m)) : Type :=
  {σ : Fin m → VertexState // ∀ u v, H.Adj u v → ValidPair (σ u) (σ v)}

/-- The all-covered row signature over `H`. -/
def rowAllCovered {m : ℕ} (H : SimpleGraph (Fin m)) : RowSig H :=
  ⟨allCovered m, fun _ _ _ ↦ validPair_covered_left _⟩
lemma rowAllCovered_def {m : ℕ} (H : SimpleGraph (Fin m)) :
    rowAllCovered H = ⟨allCovered m, fun _ _ _ ↦ validPair_covered_left _⟩ := rfl
@[simp] lemma coe_rowAllCovered {m : ℕ} (H : SimpleGraph (Fin m)) :
    (rowAllCovered H : Fin m → VertexState) = allCovered m := rfl

/-- Compatibility of two row signatures `τ` (new row) and `σ` (previous row) over `H`. -/
def rowCompatible {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : RowSig H) : Prop :=
  IsCompatible H τ.1 σ.1
lemma rowCompatible_def {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : RowSig H) :
    rowCompatible H τ σ = IsCompatible H τ.1 σ.1 := rfl
@[simp, grind =] lemma rowCompatible_iff {m : ℕ} (H : SimpleGraph (Fin m)) (τ σ : RowSig H) :
    rowCompatible H τ σ ↔ IsCompatible H τ.1 σ.1 := Iff.rfl

/-- Decidability of `rowCompatible`. -/
instance instDecidableRowCompatible {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (τ σ : RowSig H) : Decidable (rowCompatible H τ σ) :=
  decidable_of_iff' _ (rowCompatible_iff H τ σ)

/-- The transfer matrix over an arbitrary horizontal graph `H` on `Fin m`, with entry
$x^{\mathrm{occ}(\tau)}$ when `τ` is compatible with `σ` and `0` otherwise. -/
noncomputable def rowTransferMatrix {m : ℕ} (H : SimpleGraph (Fin m)) :
    Matrix (RowSig H) (RowSig H) (Polynomial ℤ) := by
  classical exact Matrix.of fun τ σ ↦
    if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0
lemma rowTransferMatrix_def {m : ℕ} (H : SimpleGraph (Fin m)) :
    rowTransferMatrix H = by
      classical exact Matrix.of fun τ σ ↦
        if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0 := rfl

lemma rowTransferMatrix_apply_of_isCompatible {m : ℕ} (H : SimpleGraph (Fin m))
    {τ σ : RowSig H} (h : IsCompatible H τ.1 σ.1) :
    rowTransferMatrix H τ σ = Polynomial.X ^ occCount τ.1 := by
  rw [rowTransferMatrix_def]; classical rw [Matrix.of_apply]; split_ifs; rfl
lemma rowTransferMatrix_apply_of_not_isCompatible {m : ℕ} (H : SimpleGraph (Fin m))
    {τ σ : RowSig H} (h : ¬ IsCompatible H τ.1 σ.1) : rowTransferMatrix H τ σ = 0 := by
  rw [rowTransferMatrix_def]; classical rw [Matrix.of_apply]; split_ifs; rfl

@[simp, grind =] lemma rowTransferMatrix_apply {m : ℕ} (H : SimpleGraph (Fin m))
    [DecidableRel H.Adj] (τ σ : RowSig H) :
    rowTransferMatrix H τ σ =
      if IsCompatible H τ.1 σ.1 then Polynomial.X ^ occCount τ.1 else 0 := by
  split_ifs with h
  · exact rowTransferMatrix_apply_of_isCompatible H h
  · exact rowTransferMatrix_apply_of_not_isCompatible H h

private lemma lastRowSignature_boxProd_mem_rowSig {m n : ℕ} (H : SimpleGraph (Fin m))
    (G₂ : SimpleGraph (Fin (n + 1))) (S : Set (Fin m × Fin (n + 1))) :
    ∀ u v, H.Adj u v →
      ValidPair (lastRowSignature (H □ G₂) S u) (lastRowSignature (H □ G₂) S v) := fun u v huv ↦
  lastRowSignature_apply _ _ u ▸ lastRowSignature_apply _ _ v ▸
    validPair_vertexStateOf_of_adj (boxProd_adj_left.mpr huv)

private lemma vertexStateOf_boxProd_pathGraph_one {m : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin 1)) (i : Fin m) :
    (vertexStateOf (H □ pathGraph 1) S (i, 0) = .occupied ↔ (i, 0) ∈ S) ∧
    (vertexStateOf (H □ pathGraph 1) S (i, 0) = .covered ↔
      (i, 0) ∉ S ∧ ∃ j : Fin m, (j, 0) ∈ S ∧ H.Adj i j) ∧
    (vertexStateOf (H □ pathGraph 1) S (i, 0) = .uncovered ↔
      (i, 0) ∉ S ∧ ∀ j : Fin m, (j, 0) ∈ S → ¬ H.Adj i j) := by
  have hadj : ∀ (j : Fin m) (k : Fin 1), (H □ pathGraph 1).Adj (i, 0) (j, k) ↔ H.Adj i j :=
    fun j k ↦ by rw [show k = 0 from Fin.ext (by omega)]; exact boxProd_adj_left
  refine ⟨vertexStateOf_eq_occupied_iff _ _ _, ?_, ?_⟩
  · rw [vertexStateOf_eq_covered_iff]; refine and_congr_right fun _ ↦ ⟨?_, fun ⟨j, hj, hij⟩ ↦
      ⟨(j, 0), hj, (hadj j 0).mpr hij⟩⟩
    rintro ⟨⟨j, k⟩, hjk, h⟩; rw [show k = 0 from Fin.ext (by omega)] at hjk h
    exact ⟨j, hjk, (hadj j 0).mp h⟩
  · rw [vertexStateOf_eq_uncovered_iff]; refine and_congr_right fun _ ↦
      ⟨fun h j hj hij ↦ h (j, 0) hj ((hadj j 0).mpr hij), fun h ⟨j, k⟩ hjk ↦ ?_⟩
    rw [show k = 0 from Fin.ext (by omega)] at hjk ⊢; exact (hadj j 0).not.mpr (h j hjk)

/-- Initial row formula (`1` row, `n = 0`): for any horizontal graph `H`, the almost-dominating
polynomial on `H □ pathGraph 1` with last-row signature `τ` equals the `(τ, rowAllCovered H)`
entry of `rowTransferMatrix H`. -/
theorem almostDomPoly_boxProd_pathGraph_one {m : ℕ} (H : SimpleGraph (Fin m)) (τ : RowSig H) :
    almostDomPoly (H □ pathGraph 1) τ.1 = (rowTransferMatrix H) τ (rowAllCovered H) := by
  classical
  rw [almostDomPoly_def]
  let S₀ : Finset (Fin m × Fin 1) := Finset.univ.filter fun p ↦ τ.1 p.1 = .occupied
  have hcard : S₀.card = occCount τ.1 := by
    rw [occCount_def]; exact Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by simpa [S₀] using hp) (fun _ _ _ _ h ↦ Prod.ext h (Fin.ext (by omega)))
      (fun i hi ↦ ⟨(i, 0), by simpa [S₀] using hi, rfl⟩)
  by_cases hcompat : IsCompatible H τ.1 (allCovered m)
  · have hmem_set : almostDomFinsetsWithSig (H □ pathGraph 1) τ.1 = {S₀} := by
      ext S; rw [mem_almostDomFinsetsWithSig, Finset.mem_singleton]
      refine ⟨fun ⟨_, hsig⟩ ↦ ?_, ?_⟩
      · ext ⟨i, k⟩; rw [show k = 0 from Fin.ext (by omega)]
        have heq := congrFun hsig i; rw [lastRowSignature_apply, Fin.last_zero] at heq
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Finset.mem_coe, ← (vertexStateOf_boxProd_pathGraph_one H (S : Set _) i).1, heq]
      · rintro rfl; refine ⟨isAlmostDominating_one _ _, funext fun i ↦ ?_⟩
        rw [lastRowSignature_apply, Fin.last_zero]
        have hst := vertexStateOf_boxProd_pathGraph_one H (S₀ : Set _) i
        cases hτ : τ.1 i
        · refine hst.2.2.mpr ⟨by simp [S₀, hτ], fun j hj hij ↦ ?_⟩
          simp only [Finset.mem_coe, S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (τ.2 i j hij).1 ⟨hτ, hj⟩
        · obtain ⟨j, hij, hj⟩ := (isCompatible_allCovered_iff H τ.1).mp hcompat i hτ
          exact hst.2.1.mpr ⟨by simp [S₀, hτ], j, by simp [S₀, hj], hij⟩
        · exact hst.1.mpr (by simp [S₀, hτ])
    rw [hmem_set, Finset.sum_singleton, hcard,
      rowTransferMatrix_apply_of_isCompatible H (by simpa using hcompat)]
  · have hempty : almostDomFinsetsWithSig (H □ pathGraph 1) τ.1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS; rw [mem_almostDomFinsetsWithSig] at hS
      rw [isCompatible_allCovered_iff] at hcompat; push Not at hcompat
      obtain ⟨i, hiτ, hno⟩ := hcompat
      have heq : vertexStateOf (H □ pathGraph 1) (S : Set _) (i, 0) = .covered := by
        simpa [lastRowSignature_apply, Fin.last_zero, hiτ] using congrFun hS.2 i
      obtain ⟨_, j, hj, hij⟩ := (vertexStateOf_boxProd_pathGraph_one H (S : Set _) i).2.1.mp heq
      have hjeq : τ.1 j = .occupied := by
        have hv := congrFun hS.2 j; rw [lastRowSignature_apply, Fin.last_zero] at hv
        rw [← hv]; exact (vertexStateOf_boxProd_pathGraph_one H (S : Set _) j).1.mpr hj
      exact hno j hij hjeq
    rw [hempty, Finset.sum_empty,
      rowTransferMatrix_apply_of_not_isCompatible H (by simpa using hcompat)]

private def restrictRows {m n : ℕ} (S : Finset (Fin m × Fin (n + 2))) :
    Finset (Fin m × Fin (n + 1)) := Finset.univ.filter fun p ↦ (p.1, p.2.castSucc) ∈ S
private lemma mem_restrictRows {m n : ℕ} (S : Finset (Fin m × Fin (n + 2)))
    (p : Fin m × Fin (n + 1)) : p ∈ restrictRows S ↔ (p.1, p.2.castSucc) ∈ S := by
  simp [restrictRows]

private def extendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : Finset (Fin m × Fin (n + 2)) :=
  Finset.univ.filter fun p ↦
    if h : p.2.1 < n + 1 then (p.1, ⟨p.2.1, h⟩) ∈ S₁ else τ p.1 = .occupied
private lemma mem_extendRow_castSucc {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) (i : Fin m) (j : Fin (n + 1)) :
    (i, j.castSucc) ∈ extendRow τ S₁ ↔ (i, j) ∈ S₁ := by
  rw [extendRow, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h
private lemma mem_extendRow_last {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) (i : Fin m) :
    (i, Fin.last (n + 1)) ∈ extendRow τ S₁ ↔ τ i = .occupied := by simp [extendRow]
private lemma restrictRows_extendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : restrictRows (extendRow τ S₁) = S₁ := by
  ext ⟨i, j⟩; rw [mem_restrictRows, mem_extendRow_castSucc]
private lemma extendRow_restrictRows {m n : ℕ} {τ : Fin m → VertexState}
    {S : Finset (Fin m × Fin (n + 2))}
    (hlast : ∀ i : Fin m, (i, Fin.last (n + 1)) ∈ S ↔ τ i = .occupied) :
    extendRow τ (restrictRows S) = S := by
  ext ⟨i, k⟩; by_cases hk : k = Fin.last (n + 1)
  · subst hk; rw [mem_extendRow_last, hlast]
  · have hklt : (k : ℕ) < n + 1 := by
      have hne : (k : ℕ) ≠ n + 1 := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    have hkeq : (⟨k.1, hklt⟩ : Fin (n + 1)).castSucc = k := Fin.ext rfl
    rw [← hkeq, mem_extendRow_castSucc, mem_restrictRows]

private lemma card_finset_prod {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (T : Finset (Fin m × β)) : T.card = ∑ i : Fin m, ∑ k : β, if (i, k) ∈ T then 1 else 0 := by
  conv_lhs => rw [Finset.card_eq_sum_ones, ← Finset.univ_inter T, ← Finset.filter_mem_eq_inter,
    Finset.sum_filter, Fintype.sum_prod_type]
private lemma card_extendRow {m n : ℕ} (τ : Fin m → VertexState)
    (S₁ : Finset (Fin m × Fin (n + 1))) : (extendRow τ S₁).card = S₁.card + occCount τ := by
  classical
  rw [card_finset_prod, card_finset_prod, occCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp only [mem_extendRow_castSucc, mem_extendRow_last]

private lemma adj_boxProd_pathGraph_castSucc_iff {m n : ℕ} (H : SimpleGraph (Fin m))
    (i i' : Fin m) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (H □ pathGraph (n + 2)).Adj (i, j.castSucc) (i', k) ↔
      (H.Adj i i' ∧ k = j.castSucc) ∨
        (i = i' ∧ ((∃ hk : (k : ℕ) < n + 1, (pathGraph (n + 1)).Adj j ⟨k.1, hk⟩) ∨
          (j = Fin.last n ∧ k = Fin.last (n + 1)))) := by
  rw [boxProd_adj]; dsimp only; constructor
  · rintro (⟨hi, hkj⟩ | ⟨hadj, rfl⟩)
    · exact Or.inl ⟨hi, hkj.symm⟩
    · rw [pathGraph_adj, Fin.val_castSucc] at hadj
      by_cases hk : (k : ℕ) < n + 1
      · exact Or.inr ⟨rfl, Or.inl ⟨hk, pathGraph_adj.mpr hadj⟩⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega),
          Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)⟩⟩
  · rintro (⟨hi, rfl⟩ | ⟨rfl, ⟨hk, hadj⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨hi, rfl⟩
    · rw [pathGraph_adj] at hadj; exact Or.inr ⟨pathGraph_adj.mpr (by simpa using hadj), rfl⟩
    · refine Or.inr ⟨pathGraph_adj.mpr ?_, rfl⟩
      rw [Fin.val_castSucc, Fin.val_last, Fin.val_last]; exact Or.inl rfl

private lemma vertexStateOf_boxProd_pathGraph_succ_lt {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Finset (Fin m × Fin (n + 2))) (i : Fin m) (j : Fin (n + 1)) (hj : (j : ℕ) + 1 < n + 1) :
    vertexStateOf (H □ pathGraph (n + 2)) (S : Set _) (i, j.castSucc) =
      vertexStateOf (H □ pathGraph (n + 1)) (restrictRows S : Set _) (i, j) := by
  classical
  rw [vertexStateOf_def, vertexStateOf_def]
  have hmem : (i, j.castSucc) ∈ (S : Set _) ↔ (i, j) ∈ (restrictRows S : Set _) := by
    simp [mem_restrictRows]
  have hex : (∃ w ∈ (S : Set _), (H □ pathGraph (n + 2)).Adj (i, j.castSucc) w) ↔
      (∃ w ∈ (restrictRows S : Set _), (H □ pathGraph (n + 1)).Adj (i, j) w) := by
    constructor
    · rintro ⟨⟨i', k⟩, hk, hadj⟩
      rcases (adj_boxProd_pathGraph_castSucc_iff H i i' j k).mp hadj with
        ⟨hi, rfl⟩ | ⟨rfl, ⟨hklt, hkj⟩ | ⟨rfl, _⟩⟩
      · exact ⟨(i', j), by simpa [mem_restrictRows] using hk, boxProd_adj_left.mpr hi⟩
      · exact ⟨(i, ⟨k.1, hklt⟩), by simpa [mem_restrictRows] using hk, boxProd_adj_right.mpr hkj⟩
      · simp at hj
    · rintro ⟨⟨i', k'⟩, hk', hadj⟩
      rw [SetLike.mem_coe, mem_restrictRows] at hk'; rw [boxProd_adj] at hadj; dsimp only at hadj
      refine ⟨(i', k'.castSucc), hk', (adj_boxProd_pathGraph_castSucc_iff H i i' j _).mpr ?_⟩
      rcases hadj with ⟨hi, hkj⟩ | ⟨hkj, rfl⟩
      · exact Or.inl ⟨hi, congrArg Fin.castSucc hkj.symm⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨k'.isLt, hkj⟩⟩
  simp only [hmem, hex]; split_ifs <;> rfl

private lemma vertexStateOf_boxProd_pathGraph_succ_penultimate_ne_uncovered {m n : ℕ}
    (H : SimpleGraph (Fin m)) (S : Finset (Fin m × Fin (n + 2))) (i : Fin m) :
    vertexStateOf (H □ pathGraph (n + 2)) (S : Set _) (i, (Fin.last n).castSucc) ≠ .uncovered ↔
      lastRowSignature (H □ pathGraph (n + 1)) (restrictRows S : Set _) i ≠ .uncovered ∨
        (i, Fin.last (n + 1)) ∈ S := by
  rw [ne_eq, ne_eq, vertexStateOf_eq_uncovered_iff, lastRowSignature_apply,
    vertexStateOf_eq_uncovered_iff, not_and_or, not_not, not_and_or, not_not, not_forall,
    not_forall]
  simp only [not_imp, not_not]
  have hmem : (i, (Fin.last n).castSucc) ∈ (S : Set _) ↔
      (i, Fin.last n) ∈ (restrictRows S : Set _) := by simp [mem_restrictRows]
  constructor
  · rintro (h | ⟨⟨i', k⟩, hk, hadj⟩)
    · exact Or.inl (Or.inl (hmem.mp h))
    · rcases (adj_boxProd_pathGraph_castSucc_iff H i i' (Fin.last n) k).mp hadj with
        ⟨hi, rfl⟩ | ⟨rfl, ⟨hklt, hkj⟩ | ⟨_, rfl⟩⟩
      · exact Or.inl (Or.inr ⟨(i', Fin.last n), by simpa [mem_restrictRows] using hk,
          boxProd_adj_left.mpr hi⟩)
      · exact Or.inl (Or.inr ⟨(i, ⟨k.1, hklt⟩), by simpa [mem_restrictRows] using hk,
          boxProd_adj_right.mpr hkj⟩)
      · exact Or.inr (Finset.mem_coe.mp hk)
  · rintro ((h | ⟨⟨i', k'⟩, hk', hadj⟩) | hlast)
    · exact Or.inl (hmem.mpr h)
    · rw [SetLike.mem_coe, mem_restrictRows] at hk'; rw [boxProd_adj] at hadj; dsimp only at hadj
      refine Or.inr ⟨(i', k'.castSucc), hk',
        (adj_boxProd_pathGraph_castSucc_iff H i i' (Fin.last n) _).mpr ?_⟩
      rcases hadj with ⟨hi, hkj⟩ | ⟨hkj, rfl⟩
      · exact Or.inl ⟨hi, congrArg Fin.castSucc hkj.symm⟩
      · exact Or.inr ⟨rfl, Or.inl ⟨k'.isLt, hkj⟩⟩
    · exact Or.inr ⟨(i, Fin.last (n + 1)), hlast,
        (adj_boxProd_pathGraph_castSucc_iff H i i (Fin.last n) _).mpr
          (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩

private lemma exists_adj_lastRow_succ_iff {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Finset (Fin m × Fin (n + 2))) (i : Fin m) :
    (∃ w ∈ (S : Set _), (H □ pathGraph (n + 2)).Adj (i, Fin.last (n + 1)) w) ↔
      lastRowSignature (H □ pathGraph (n + 1)) (restrictRows S : Set _) i = .occupied ∨
        ∃ j : Fin m, H.Adj i j ∧ (j, Fin.last (n + 1)) ∈ S := by
  rw [lastRowSignature_apply, vertexStateOf_eq_occupied_iff, SetLike.mem_coe, mem_restrictRows]
  constructor
  · rintro ⟨⟨i', k⟩, hk, hadj⟩
    rw [boxProd_adj] at hadj; dsimp only at hadj
    rcases hadj with ⟨hi, hkeq⟩ | ⟨hadj, rfl⟩
    · subst hkeq; exact Or.inr ⟨i', hi, hk⟩
    · rw [pathGraph_adj, Fin.val_last] at hadj
      have hkeq : k = (Fin.last n).castSucc :=
        Fin.ext (by rw [Fin.val_castSucc, Fin.val_last]; omega)
      exact Or.inl (hkeq ▸ hk)
  · rintro (h | ⟨j, hij, hj⟩)
    · refine ⟨(i, (Fin.last n).castSucc), h, boxProd_adj_right.mpr ?_⟩
      rw [pathGraph_adj, Fin.val_last, Fin.val_castSucc, Fin.val_last]; exact Or.inr rfl
    · exact ⟨(j, Fin.last (n + 1)), hj, boxProd_adj_left.mpr hij⟩

private lemma sum_rowTransferMatrix_mul_almostDomPoly {m : ℕ} (H : SimpleGraph (Fin m))
    [Fintype (RowSig H)] (n : ℕ) (τ : RowSig H)
    [DecidablePred (fun S₁ : Finset (Fin m × Fin (n + 1)) ↦
      IsCompatible H τ.1 (lastRowSignature (H □ pathGraph (n + 1)) (S₁ : Set _)))] :
    (∑ σ : RowSig H, rowTransferMatrix H τ σ * almostDomPoly (H □ pathGraph (n + 1)) σ.1) =
      ∑ S₁ ∈ (almostDominatingFinsets (H □ pathGraph (n + 1))).filter
          (fun S₁ : Finset (Fin m × Fin (n + 1)) ↦
            IsCompatible H τ.1 (lastRowSignature (H □ pathGraph (n + 1)) (S₁ : Set _))),
        Polynomial.X ^ (S₁.card + occCount τ.1) := by
  classical
  let ℱ : Finset (Finset (Fin m × Fin (n + 1))) :=
    (almostDominatingFinsets (H □ pathGraph (n + 1))).filter fun S₁ ↦
      IsCompatible H τ.1 (lastRowSignature (H □ pathGraph (n + 1)) (S₁ : Set _))
  have hsplit :
      (∑ σ : RowSig H, rowTransferMatrix H τ σ * almostDomPoly (H □ pathGraph (n + 1)) σ.1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : RowSig H ↦ IsCompatible H τ.1 σ.1),
          ∑ S₁ ∈ almostDomFinsetsWithSig (H □ pathGraph (n + 1)) σ.1,
            Polynomial.X ^ (S₁.card + occCount τ.1) := by
    trans ∑ σ : RowSig H, if IsCompatible H τ.1 σ.1 then
        ∑ S₁ ∈ almostDomFinsetsWithSig (H □ pathGraph (n + 1)) σ.1,
          Polynomial.X ^ (S₁.card + occCount τ.1) else 0
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs with hc
      · rw [rowTransferMatrix_apply_of_isCompatible H hc, almostDomPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₁ _ ↦ ?_; rw [← pow_add, add_comm]
      · rw [rowTransferMatrix_apply_of_not_isCompatible H hc, zero_mul]
    · rw [Finset.sum_filter]
  rw [hsplit]
  let f : Finset (Fin m × Fin (n + 1)) → RowSig H := fun S₁ ↦
    ⟨lastRowSignature (H □ pathGraph (n + 1)) (S₁ : Set _),
      lastRowSignature_boxProd_mem_rowSig H (pathGraph (n + 1)) (S₁ : Set _)⟩
  have hmaps : ∀ S₁ ∈ ℱ, f S₁ ∈ Finset.univ.filter (fun σ : RowSig H ↦ IsCompatible H τ.1 σ.1) :=
    fun S₁ hS₁ ↦ by rw [Finset.mem_filter] at hS₁ ⊢; exact ⟨Finset.mem_univ _, hS₁.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun σ hσ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  have hcompat : IsCompatible H τ.1 σ.1 := (Finset.mem_filter.mp hσ).2
  ext S₁; simp only [ℱ, Finset.mem_filter, mem_almostDominatingFinsets, mem_almostDomFinsetsWithSig]
  exact ⟨fun ⟨halm, hsig⟩ ↦ ⟨⟨halm, hsig ▸ hcompat⟩, Subtype.ext hsig⟩,
    fun ⟨⟨halm, _⟩, hfs⟩ ↦ ⟨halm, congrArg Subtype.val hfs⟩⟩

private lemma restrictRows_compatible {m n : ℕ} (H : SimpleGraph (Fin m)) (τ : RowSig H)
    {S : Finset (Fin m × Fin (n + 2))}
    (halm : IsAlmostDominating (H □ pathGraph (n + 2)) (S : Set _))
    (hsig : lastRowSignature (H □ pathGraph (n + 2)) (S : Set _) = τ.1) :
    IsCompatible H τ.1 (lastRowSignature (H □ pathGraph (n + 1)) (restrictRows S : Set _)) := by
  rw [isCompatible_iff]; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hne := halm i (Fin.last n).castSucc (by rw [Fin.val_castSucc, Fin.val_last]; omega)
    rcases (vertexStateOf_boxProd_pathGraph_succ_penultimate_ne_uncovered H S i).mp hne with
      hbad | hlast
    · exact absurd hi hbad
    · have heq := congrFun hsig i; rw [lastRowSignature_apply] at heq
      rw [← heq]; exact (vertexStateOf_eq_occupied_iff _ _ _).mpr hlast
  · rw [lastRowSignature_apply, vertexStateOf_eq_occupied_iff, SetLike.mem_coe,
      mem_restrictRows] at hi
    have hadj : (H □ pathGraph (n + 2)).Adj (i, Fin.last (n + 1)) (i, (Fin.last n).castSucc) :=
      boxProd_adj_right.mpr (pathGraph_adj.mpr (by
        rw [Fin.val_last, Fin.val_castSucc, Fin.val_last]; exact Or.inr rfl))
    have hnot := not_vertexStateOf_uncovered_occupied_of_adj (S := (S : Set _)) hadj
    have hocc : vertexStateOf (H □ pathGraph (n + 2)) (S : Set _)
        (i, (Fin.last n).castSucc) = .occupied := (vertexStateOf_eq_occupied_iff _ _ _).mpr hi
    have hne : τ.1 i ≠ .uncovered := fun htu ↦ by
      have heq := congrFun hsig i; rw [lastRowSignature_apply] at heq
      exact hnot ⟨heq.trans htu, hocc⟩
    cases hτ : τ.1 i <;> simp_all
  · have hst :
        vertexStateOf (H □ pathGraph (n + 2)) (S : Set _) (i, Fin.last (n + 1)) = .covered := by
      have heq := congrFun hsig i; rw [lastRowSignature_apply] at heq; exact heq.trans hi
    obtain ⟨_, hex⟩ := (vertexStateOf_eq_covered_iff _ _ _).mp hst
    rcases (exists_adj_lastRow_succ_iff H S i).mp hex with hocc | ⟨j, hij, hj⟩
    · exact Or.inl hocc
    · have heq := congrFun hsig j; rw [lastRowSignature_apply] at heq
      exact Or.inr ⟨j, hij, by rw [← heq]; exact (vertexStateOf_eq_occupied_iff _ _ _).mpr hj⟩

private lemma extendRow_restrictRows_of_sig {m n : ℕ} {H : SimpleGraph (Fin m)}
    {τ : Fin m → VertexState} {S : Finset (Fin m × Fin (n + 2))}
    (hsig : lastRowSignature (H □ pathGraph (n + 2)) (S : Set _) = τ) :
    extendRow τ (restrictRows S) = S := by
  refine extendRow_restrictRows fun i ↦ ?_
  have heq := congrFun hsig i; rw [lastRowSignature_apply] at heq
  rw [← Finset.mem_coe, ← heq]; exact (vertexStateOf_eq_occupied_iff _ _ _).symm

/-- Row recurrence for `almostDomPoly` over any horizontal graph `H`: adding one row multiplies
each compatible prior polynomial by `rowTransferMatrix H τ σ` and sums over all `σ : RowSig H`. -/
theorem almostDomPoly_boxProd_pathGraph_succ {m : ℕ} (H : SimpleGraph (Fin m))
    [Fintype (RowSig H)] (n : ℕ) (τ : RowSig H) :
    almostDomPoly (H □ pathGraph (n + 2)) τ.1 =
      ∑ σ : RowSig H, rowTransferMatrix H τ σ * almostDomPoly (H □ pathGraph (n + 1)) σ.1 := by
  classical
  rw [sum_rowTransferMatrix_mul_almostDomPoly, almostDomPoly_def]
  refine Finset.sum_nbij' (fun S ↦ restrictRows S) (fun S₁ ↦ extendRow τ.1 S₁) ?_ ?_ ?_ ?_ ?_
  · intro S hS; rw [mem_almostDomFinsetsWithSig] at hS
    rw [Finset.mem_filter, mem_almostDominatingFinsets, isAlmostDominating_iff]
    refine ⟨fun i j hj ↦ ?_, restrictRows_compatible H τ hS.1 hS.2⟩
    rw [← vertexStateOf_boxProd_pathGraph_succ_lt H S i j hj]
    exact hS.1 i j.castSucc (by rw [Fin.val_castSucc]; omega)
  · intro S₁ hS₁; rw [Finset.mem_filter, mem_almostDominatingFinsets, isAlmostDominating_iff] at hS₁
    rcases hS₁ with ⟨halm₁, hcompat⟩; rw [mem_almostDomFinsetsWithSig, isAlmostDominating_iff]
    let S := extendRow τ.1 S₁; have hrest : restrictRows S = S₁ := restrictRows_extendRow τ.1 S₁
    refine ⟨fun i k hk ↦ ?_, funext fun i ↦ ?_⟩
    · let j : Fin (n + 1) := ⟨k.1, by omega⟩
      have hkeq : j.castSucc = k := Fin.ext rfl; rw [← hkeq]
      by_cases hj : (j : ℕ) + 1 < n + 1
      · rw [vertexStateOf_boxProd_pathGraph_succ_lt H S i j hj, hrest]; exact halm₁ i j hj
      · have hjlast : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        rw [hjlast, vertexStateOf_boxProd_pathGraph_succ_penultimate_ne_uncovered, hrest]
        by_cases hunc : lastRowSignature (H □ pathGraph (n + 1)) (S₁ : Set _) i = .uncovered
        · exact Or.inr ((mem_extendRow_last τ.1 S₁ i).mpr
            (((isCompatible_iff H _ _).mp hcompat).1 i hunc))
        · exact Or.inl hunc
    · rw [lastRowSignature_apply]; rcases (isCompatible_iff H _ _).mp hcompat with ⟨_, h2, h3⟩
      cases hτ : τ.1 i
      · rw [vertexStateOf_eq_uncovered_iff]
        refine ⟨by simp [mem_extendRow_last, hτ], fun w hw hadj ↦ ?_⟩
        have hex : ∃ w ∈ (S : Set _), (H □ pathGraph (n + 2)).Adj (i, Fin.last (n + 1)) w :=
          ⟨w, hw, hadj⟩
        rw [exists_adj_lastRow_succ_iff, hrest] at hex
        rcases hex with hocc | ⟨j, hij, hj⟩
        · rcases h2 i hocc with h' | h' <;> simp [hτ] at h'
        · rw [mem_extendRow_last] at hj; exact (τ.2 i j hij).1 ⟨hτ, hj⟩
      · rw [vertexStateOf_eq_covered_iff]; refine ⟨by simp [mem_extendRow_last, hτ], ?_⟩
        rw [exists_adj_lastRow_succ_iff, hrest]
        rcases h3 i hτ with hocc | ⟨j, hij, hj⟩
        · exact Or.inl hocc
        · exact Or.inr ⟨j, hij, (mem_extendRow_last τ.1 S₁ j).mpr hj⟩
      · exact (vertexStateOf_eq_occupied_iff _ _ _).mpr ((mem_extendRow_last τ.1 S₁ i).mpr hτ)
  · intro S hS; rw [mem_almostDomFinsetsWithSig] at hS; exact extendRow_restrictRows_of_sig hS.2
  · intro S₁ _; exact restrictRows_extendRow τ.1 S₁
  · intro S hS; rw [mem_almostDomFinsetsWithSig] at hS
    conv_lhs => rw [← extendRow_restrictRows_of_sig hS.2, card_extendRow]

/-- Matrix power formula for `almostDomPoly` on `H □ pathGraph (n + 1)`: for any horizontal
graph `H`, `almostDomPoly (H □ pathGraph (n + 1)) τ.1` equals the `(τ, rowAllCovered H)` entry
of `(rowTransferMatrix H) ^ (n + 1)`. -/
theorem almostDomPoly_boxProd_pathGraph_eq_pow {m : ℕ} (H : SimpleGraph (Fin m))
    [Fintype (RowSig H)] (n : ℕ) (τ : RowSig H) :
    almostDomPoly (H □ pathGraph (n + 1)) τ.1 =
      ((rowTransferMatrix H) ^ (n + 1)) τ (rowAllCovered H) := by
  induction n generalizing τ with
  | zero => rw [pow_one]; exact almostDomPoly_boxProd_pathGraph_one H τ
  | succ k ih =>
    rw [almostDomPoly_boxProd_pathGraph_succ, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [ih σ]

end GeneralRowTransfer

/-! ### 2. Grid and Cylinder Transfer Matrix Theorems -/

section GridAndCylinder

/-- Equivalence between `GridSignature m` and `RowSig (pathGraph m)`. -/
def gridSigEquivRowSig (m : ℕ) : GridSignature m ≃ RowSig (pathGraph m) where
  toFun σ := ⟨σ.1, (isGridSignature_iff_pathGraph σ.1).mp σ.2⟩
  invFun σ := ⟨σ.1, (isGridSignature_iff_pathGraph σ.1).mpr σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma gridSigEquivRowSig_apply {m : ℕ} (σ : GridSignature m) :
    (gridSigEquivRowSig m σ : Fin m → VertexState) = σ.1 := rfl
@[simp] lemma gridSigEquivRowSig_symm_apply {m : ℕ} (σ : RowSig (pathGraph m)) :
    ((gridSigEquivRowSig m).symm σ : Fin m → VertexState) = σ.1 := rfl
@[simp] lemma gridSigEquivRowSig_gridAllCovered (m : ℕ) :
    gridSigEquivRowSig m (gridAllCovered m) = rowAllCovered (pathGraph m) := by ext i; simp

/-- Equivalence between `CyclicSignature m` and `RowSig (cycleGraph m)`. -/
def cyclicSigEquivRowSig (m : ℕ) : CyclicSignature m ≃ RowSig (cycleGraph m) where
  toFun σ := ⟨σ.1, (isCyclicSignature_iff σ.1).mp σ.2⟩
  invFun σ := ⟨σ.1, (isCyclicSignature_iff σ.1).mpr σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma cyclicSigEquivRowSig_apply {m : ℕ} (σ : CyclicSignature m) :
    (cyclicSigEquivRowSig m σ : Fin m → VertexState) = σ.1 := rfl
@[simp] lemma cyclicSigEquivRowSig_symm_apply {m : ℕ} (σ : RowSig (cycleGraph m)) :
    ((cyclicSigEquivRowSig m).symm σ : Fin m → VertexState) = σ.1 := rfl
@[simp] lemma cyclicSigEquivRowSig_cyclicAllCovered (m : ℕ) :
    cyclicSigEquivRowSig m (cyclicAllCovered m) = rowAllCovered (cycleGraph m) := by ext i; simp

/-- `gridTransferMatrix m` is the reindexing of `rowTransferMatrix (pathGraph m)` under
`gridSigEquivRowSig m`. -/
theorem gridTransferMatrix_eq_reindex (m : ℕ) :
    gridTransferMatrix m = Matrix.reindex (gridSigEquivRowSig m).symm (gridSigEquivRowSig m).symm
      (rowTransferMatrix (pathGraph m)) := by
  refine Matrix.ext fun τ σ ↦ ?_
  rw [gridTransferMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    rowTransferMatrix_apply, gridSigEquivRowSig_apply, gridSigEquivRowSig_apply]
  simp only [gridCompatible_iff]

/-- `cylTransferMatrix m` is the reindexing of `rowTransferMatrix (cycleGraph m)` under
`cyclicSigEquivRowSig m`. -/
theorem cylTransferMatrix_eq_reindex (m : ℕ) :
    cylTransferMatrix m = Matrix.reindex (cyclicSigEquivRowSig m).symm
      (cyclicSigEquivRowSig m).symm (rowTransferMatrix (cycleGraph m)) := by
  refine Matrix.ext fun τ σ ↦ ?_
  rw [cylTransferMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    rowTransferMatrix_apply, cyclicSigEquivRowSig_apply, cyclicSigEquivRowSig_apply]
  simp only [cyclicCompatible_iff]

private lemma reindex_pow {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Semiring R] (e : α ≃ β) (M : Matrix α α R) (k : ℕ) :
    (Matrix.reindex e e M) ^ k = Matrix.reindex e e (M ^ k) := by
  rw [← Matrix.coe_reindexRingEquiv (R := R) e, ← map_pow]

/-- Matrix power formula for `almostDomPoly` on `gridGraph m (n + 1)`. -/
theorem almostDomPoly_gridGraph_eq_pow (m n : ℕ) (τ : GridSignature m) :
    almostDomPoly (gridGraph m (n + 1)) τ.1 =
      ((gridTransferMatrix m) ^ (n + 1)) τ (gridAllCovered m) := by
  rw [gridGraph_def, ← gridSigEquivRowSig_apply τ,
    almostDomPoly_boxProd_pathGraph_eq_pow (pathGraph m) n (gridSigEquivRowSig m τ),
    gridTransferMatrix_eq_reindex, reindex_pow, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, gridSigEquivRowSig_gridAllCovered]

/-- Matrix power formula for `almostDomPoly` on `cylinderGraph m (n + 1)`. -/
theorem almostDomPoly_cylinderGraph_eq_pow (m n : ℕ) (τ : CyclicSignature m) :
    almostDomPoly (cylinderGraph m (n + 1)) τ.1 =
      ((cylTransferMatrix m) ^ (n + 1)) τ (cyclicAllCovered m) := by
  rw [cylinderGraph_def, ← cyclicSigEquivRowSig_apply τ,
    almostDomPoly_boxProd_pathGraph_eq_pow (cycleGraph m) n (cyclicSigEquivRowSig m τ),
    cylTransferMatrix_eq_reindex, reindex_pow, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, cyclicSigEquivRowSig_cyclicAllCovered]

private lemma sum_filter_one_apply {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∈ s) : ∑ x ∈ s, (1 : Matrix α α (Polynomial ℤ)) x a = 1 := by
  trans ∑ x ∈ s, if x = a then (1 : Polynomial ℤ) else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Matrix.one_apply]
  · simp [Finset.sum_ite_eq', ha]

/-- **Transfer matrix formula for the grid graph**: the domination polynomial of `gridGraph m n`
equals the sum over all grid signatures with no uncovered entries of
`((gridTransferMatrix m) ^ n) σ (gridAllCovered m)`. -/
theorem dominationPolynomial_gridGraph_eq_sum_pow (m n : ℕ) :
    (gridGraph m n).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : GridSignature m ↦ uncCount σ.1 = 0),
        ((gridTransferMatrix m) ^ n) σ (gridAllCovered m) := by
  cases n with
  | zero =>
    rw [dominationPolynomial_of_isEmpty, pow_zero]
    exact (sum_filter_one_apply _ (by simp)).symm
  | succ k =>
    rw [dominationPolynomial_gridGraph_eq_sum_almostDomPoly]
    exact Finset.sum_congr rfl fun σ _ ↦ almostDomPoly_gridGraph_eq_pow m k σ

/-- **Transfer matrix formula for the cylinder graph**: the domination polynomial of
`cylinderGraph m n` equals the sum over all cyclic signatures with no uncovered entries of
`((cylTransferMatrix m) ^ n) σ (cyclicAllCovered m)`. -/
theorem dominationPolynomial_cylinderGraph_eq_sum_pow (m n : ℕ) :
    (cylinderGraph m n).dominationPolynomial =
      ∑ σ ∈ Finset.univ.filter (fun σ : CyclicSignature m ↦ uncCount σ.1 = 0),
        ((cylTransferMatrix m) ^ n) σ (cyclicAllCovered m) := by
  cases n with
  | zero =>
    rw [dominationPolynomial_of_isEmpty, pow_zero]
    exact (sum_filter_one_apply _ (by simp)).symm
  | succ k =>
    rw [dominationPolynomial_cylinderGraph_eq_sum_almostDomPoly]
    exact Finset.sum_congr rfl fun σ _ ↦ almostDomPoly_cylinderGraph_eq_pow m k σ

end GridAndCylinder

/-! ### 3. Torus Transfer Matrix Trace Theorem -/

section TorusTrace

private def snocConst {n : ℕ} {α : Type*} (p : Fin n → α) (a : α) : Fin (n + 1) → α := Fin.snoc p a
private def consConst {n : ℕ} {α : Type*} (b : α) (p : Fin n → α) : Fin (n + 1) → α := Fin.cons b p
private lemma snocConst_castSucc {n : ℕ} {α : Type*} (p : Fin n → α) (a : α) (i : Fin n) :
    snocConst p a i.castSucc = p i := Fin.snoc_castSucc (α := fun _ ↦ α) a p i
private lemma snocConst_last {n : ℕ} {α : Type*} (p : Fin n → α) (a : α) :
    snocConst p a (Fin.last n) = a := Fin.snoc_last (α := fun _ ↦ α) a p
private lemma consConst_zero {n : ℕ} {α : Type*} (b : α) (p : Fin n → α) :
    consConst b p 0 = b := Fin.cons_zero (α := fun _ ↦ α) b p
private lemma consConst_succ {n : ℕ} {α : Type*} (b : α) (p : Fin n → α) (i : Fin n) :
    consConst b p i.succ = p i := Fin.cons_succ (α := fun _ ↦ α) b p i

private lemma matrix_pow_succ_apply {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (M : Matrix α α R) (k : ℕ) (a b : α) :
    (M ^ (k + 1)) a b = ∑ g : Fin k → α, ∏ i : Fin (k + 1),
        M (snocConst (consConst b g) a i.succ) (snocConst (consConst b g) a i.castSucc) := by
  induction k generalizing a with
  | zero =>
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, snocConst_last, snocConst_castSucc,
      consConst_zero]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hsum : (∑ c : α, M a c * (M ^ (k + 1)) c b) =
        ∑ p : α × (Fin k → α), M a p.1 * ∏ i : Fin (k + 1),
          M (snocConst (consConst b p.2) p.1 i.succ)
            (snocConst (consConst b p.2) p.1 i.castSucc) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [ih c, Finset.mul_sum]
    rw [hsum]
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.snocEquiv (fun _ ↦ α)
    refine Fintype.sum_equiv e _ _ fun ⟨c, g⟩ ↦ ?_
    have he : e (c, g) = snocConst g c := rfl
    rw [he]; conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · rw [Fin.succ_last, snocConst_last, snocConst_castSucc,
        show Fin.last (k + 1) = (Fin.last k).succ from rfl, consConst_succ, snocConst_last]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast : ∀ j : Fin (k + 2),
          snocConst (consConst b (snocConst g c)) a j.castSucc = snocConst (consConst b g) c j := by
        intro j; rw [snocConst_castSucc]
        refine Fin.cases (by rw [consConst_zero, ← Fin.castSucc_zero, snocConst_castSucc,
          consConst_zero]) (fun l ↦ ?_) j
        rw [consConst_succ]
        exact Fin.lastCases (by rw [snocConst_last, Fin.succ_last, snocConst_last])
          (fun r ↦ by rw [snocConst_castSucc, Fin.succ_castSucc, snocConst_castSucc,
            consConst_succ]) l
      rw [Fin.succ_castSucc, hcast i.succ, hcast i.castSucc]

private lemma trace_pow_succ_eq_sum_prod {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (M : Matrix α α R) (n : ℕ) :
    Matrix.trace (M ^ (n + 1)) =
      ∑ f : Fin (n + 1) → α, ∏ t : Fin (n + 1), M (f (t + 1)) (f t) := by
  rw [Matrix.trace]
  trans ∑ p : α × (Fin n → α), ∏ i : Fin (n + 1),
      M (snocConst (consConst p.1 p.2) p.1 i.succ) (snocConst (consConst p.1 p.2) p.1 i.castSucc)
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s₀ _ ↦ matrix_pow_succ_apply M n s₀ s₀
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) := Fin.consEquiv (fun _ ↦ α)
  refine Fintype.sum_equiv e _ _ fun ⟨s₀, g⟩ ↦ ?_
  have he : e (s₀, g) = consConst s₀ g := rfl
  rw [he]; refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hcast : snocConst (consConst s₀ g) s₀ t.castSucc = consConst s₀ g t :=
    snocConst_castSucc _ _ _
  have hsucc : snocConst (consConst s₀ g) s₀ t.succ = consConst s₀ g (t + 1) := by
    by_cases ht : t = Fin.last n
    · subst ht; rw [Fin.succ_last, snocConst_last,
        show Fin.last n + 1 = (0 : Fin (n + 1)) from by ext; rw [Fin.val_add, Fin.val_last]; simp,
        consConst_zero]
    · have hlt : t.1 + 1 < n + 1 := by
        have hne : t.1 ≠ n := fun h ↦ ht (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      let t' : Fin (n + 1) := ⟨t.1 + 1, hlt⟩
      have h1lt : 1 < n + 1 := by omega
      have ht2 : t + 1 = t' := by
        ext; rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt]
        exact Nat.mod_eq_of_lt hlt
      rw [show t.succ = t'.castSucc from Fin.ext rfl, snocConst_castSucc, ht2]
  rw [hcast, hsucc]

private noncomputable def torusRowState {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin (n + 1))) (t : Fin (n + 1)) (i : Fin m) : VertexState := by
  classical
  exact if (i, t) ∈ S then .occupied
    else if (i, t - 1) ∈ S ∨ ∃ j : Fin m, H.Adj i j ∧ (j, t) ∈ S then .covered else .uncovered

private lemma torusRowState_eq_occupied_iff {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin (n + 1))) (t : Fin (n + 1)) (i : Fin m) :
    torusRowState H S t i = .occupied ↔ (i, t) ∈ S := by
  classical rw [torusRowState]; split_ifs <;> simp_all

private lemma torusRowState_eq_covered_iff {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin (n + 1))) (t : Fin (n + 1)) (i : Fin m) :
    torusRowState H S t i = .covered ↔
      (i, t) ∉ S ∧ ((i, t - 1) ∈ S ∨ ∃ j : Fin m, H.Adj i j ∧ (j, t) ∈ S) := by
  classical rw [torusRowState]; split_ifs <;> simp_all

private lemma torusRowState_eq_uncovered_iff {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin (n + 1))) (t : Fin (n + 1)) (i : Fin m) :
    torusRowState H S t i = .uncovered ↔
      (i, t) ∉ S ∧ (i, t - 1) ∉ S ∧ ∀ j : Fin m, H.Adj i j → (j, t) ∉ S := by
  classical rw [torusRowState]; split_ifs with h1 h2
  · simp [h1]
  · simp only [false_iff, not_and, not_forall, not_not]; intro _; tauto
  · push Not at h2; exact ⟨fun _ ↦ ⟨h1, h2.1, fun j hij hm ↦ h2.2 j hij hm⟩, fun _ ↦ rfl⟩

private lemma torusRowState_mem_rowSig {m n : ℕ} (H : SimpleGraph (Fin m))
    (S : Set (Fin m × Fin (n + 1))) (t : Fin (n + 1)) :
    ∀ u v, H.Adj u v → ValidPair (torusRowState H S t u) (torusRowState H S t v) := by
  intro u v huv; rw [validPair_iff]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · rw [torusRowState_eq_uncovered_iff] at hu; rw [torusRowState_eq_occupied_iff] at hv
    exact hu.2.2 v huv hv
  · rw [torusRowState_eq_occupied_iff] at hu; rw [torusRowState_eq_uncovered_iff] at hv
    exact hv.2.2 u huv.symm hu

private lemma isCompatible_torusRowState_of_isDominatingSet {m n : ℕ} (H : SimpleGraph (Fin m))
    {S : Set (Fin m × Fin (n + 1))} (hS : (H □ cycleGraph (n + 1)).IsDominatingSet S)
    (t : Fin (n + 1)) : IsCompatible H (torusRowState H S (t + 1)) (torusRowState H S t) := by
  rw [isCompatible_iff]; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [torusRowState_eq_uncovered_iff] at hi; rw [torusRowState_eq_occupied_iff]
    obtain ⟨⟨j, k⟩, hjk, hadj⟩ := hS (i, t) hi.1; rw [boxProd_adj] at hadj; dsimp only at hadj
    rcases hadj with ⟨hij, hkt⟩ | ⟨hadj, rfl⟩
    · subst hkt; exact absurd hjk (hi.2.2 j hij)
    · cases n with
      | zero => exact absurd hadj cycleGraph_one_adj
      | succ d =>
        have hmem : k ∈ (cycleGraph (d + 2)).neighborSet t := hadj
        rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with rfl | rfl
        · exact absurd hjk hi.2.1
        · exact hjk
  · rw [torusRowState_eq_occupied_iff] at hi
    by_cases hnext : (i, t + 1) ∈ S
    · exact Or.inr ((torusRowState_eq_occupied_iff H S (t + 1) i).mpr hnext)
    · refine Or.inl ((torusRowState_eq_covered_iff H S (t + 1) i).mpr ⟨hnext, Or.inl ?_⟩)
      simpa [add_sub_cancel_right] using hi
  · rw [torusRowState_eq_covered_iff] at hi
    rcases hi.2 with hprev | ⟨j, hij, hj⟩
    · rw [add_sub_cancel_right] at hprev
      exact Or.inl ((torusRowState_eq_occupied_iff H S t i).mpr hprev)
    · exact Or.inr ⟨j, hij, (torusRowState_eq_occupied_iff H S (t + 1) j).mpr hj⟩

private lemma isDominatingSet_of_loop {m n : ℕ} (H : SimpleGraph (Fin m))
    (f : Fin (n + 1) → RowSig H) (hf : ∀ t, IsCompatible H (f (t + 1)).1 (f t).1) :
    (H □ cycleGraph (n + 1)).IsDominatingSet ((Finset.univ.filter fun p : Fin m × Fin (n + 1) ↦
      (f p.2).1 p.1 = .occupied : Finset (Fin m × Fin (n + 1))) : Set _) := by
  intro ⟨i, t⟩ hit; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hit
  cases hst : (f t).1 i
  · have hocc : (f (t + 1)).1 i = .occupied := ((isCompatible_iff H _ _).mp (hf t)).1 i hst
    cases n with
    | zero => rw [show t + 1 = t from Fin.ext (by omega), hst] at hocc; cases hocc
    | succ d =>
      refine ⟨(i, t + 1), by simp [hocc], boxProd_adj_right.mpr ?_⟩
      change t + 1 ∈ (cycleGraph (d + 2)).neighborSet t; rw [cycleGraph_neighborSet]; simp
  · have hcompat : IsCompatible H (f t).1 (f (t - 1)).1 := by
      simpa [sub_add_cancel] using hf (t - 1)
    rcases ((isCompatible_iff H _ _).mp hcompat).2.2 i hst with hprev | ⟨j, hij, hj⟩
    · cases n with
      | zero => rw [show t - 1 = t from Fin.ext (by omega), hst] at hprev; cases hprev
      | succ d =>
        refine ⟨(i, t - 1), by simp [hprev], boxProd_adj_right.mpr ?_⟩
        change t - 1 ∈ (cycleGraph (d + 2)).neighborSet t; rw [cycleGraph_neighborSet]; simp
    · exact ⟨(j, t), by simp [hj], boxProd_adj_left.mpr hij⟩
  · exact absurd hst hit

private lemma torusRowState_of_loop {m n : ℕ} (H : SimpleGraph (Fin m))
    (f : Fin (n + 1) → RowSig H) (hf : ∀ t, IsCompatible H (f (t + 1)).1 (f t).1)
    (t : Fin (n + 1)) (i : Fin m) :
    torusRowState H ((Finset.univ.filter fun p : Fin m × Fin (n + 1) ↦
        (f p.2).1 p.1 = .occupied : Finset (Fin m × Fin (n + 1))) : Set _) t i = (f t).1 i := by
  have hcompat : IsCompatible H (f t).1 (f (t - 1)).1 := by simpa [sub_add_cancel] using hf (t - 1)
  cases hst : (f t).1 i
  · rw [torusRowState_eq_uncovered_iff]; refine ⟨by simp [hst], ?_, fun j hij hmem ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hprev
      rcases ((isCompatible_iff H _ _).mp hcompat).2.1 i hprev with h' | h' <;> simp [hst] at h'
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ((f t).2 i j hij).1 ⟨hst, hmem⟩
  · rw [torusRowState_eq_covered_iff]; refine ⟨by simp [hst], ?_⟩
    rcases ((isCompatible_iff H _ _).mp hcompat).2.2 i hst with hprev | ⟨j, hij, hj⟩
    · exact Or.inl (by simp [hprev])
    · exact Or.inr ⟨j, hij, by simp [hj]⟩
  · exact (torusRowState_eq_occupied_iff _ _ _ _).mpr (by simp [hst])

/-- **General horizontal-graph torus trace theorem**: for any horizontal graph `H` on `Fin m`
and any `n : ℕ` (so `n + 1 ≥ 1` rows), the domination polynomial of `H □ cycleGraph (n + 1)`
equals `Matrix.trace ((rowTransferMatrix H) ^ (n + 1))`. -/
theorem dominationPolynomial_boxProd_cycleGraph_eq_trace {m : ℕ} (H : SimpleGraph (Fin m))
    [Fintype (RowSig H)] (n : ℕ) :
    (H □ cycleGraph (n + 1)).dominationPolynomial =
      Matrix.trace ((rowTransferMatrix H) ^ (n + 1)) := by
  classical
  rw [dominationPolynomial_eq_sum_dominatingFinsets, trace_pow_succ_eq_sum_prod]
  let loops : Finset (Fin (n + 1) → RowSig H) :=
    Finset.univ.filter fun f ↦ ∀ t, IsCompatible H (f (t + 1)).1 (f t).1
  have htrace : (∑ f : Fin (n + 1) → RowSig H,
      ∏ t : Fin (n + 1), rowTransferMatrix H (f (t + 1)) (f t)) =
      ∑ f ∈ loops, Polynomial.X ^ (∑ t : Fin (n + 1), occCount (f t).1) := by
    trans ∑ f : Fin (n + 1) → RowSig H, if ∀ t : Fin (n + 1), IsCompatible H (f (t + 1)).1 (f t).1
        then Polynomial.X ^ (∑ t : Fin (n + 1), occCount (f t).1) else 0
    · refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs with hf
      · trans ∏ t : Fin (n + 1), Polynomial.X ^ occCount (f (t + 1)).1
        · exact Finset.prod_congr rfl fun t _ ↦ rowTransferMatrix_apply_of_isCompatible H (hf t)
        · rw [Finset.prod_pow_eq_pow_sum]; congr 1
          exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun _ ↦ rfl
      · push Not at hf; obtain ⟨t₀, ht₀⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ t₀)
          (rowTransferMatrix_apply_of_not_isCompatible H ht₀)
    · rw [Finset.sum_filter]
  rw [htrace]
  let toLoop : Finset (Fin m × Fin (n + 1)) → (Fin (n + 1) → RowSig H) := fun S t ↦
    ⟨torusRowState H (S : Set _) t, torusRowState_mem_rowSig H (S : Set _) t⟩
  let ofLoop : (Fin (n + 1) → RowSig H) → Finset (Fin m × Fin (n + 1)) := fun f ↦
    Finset.univ.filter fun p ↦ (f p.2).1 p.1 = .occupied
  refine Finset.sum_nbij' toLoop ofLoop ?_ ?_ ?_ ?_ ?_
  · intro S hS; rw [mem_dominatingFinsets] at hS; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun t ↦ isCompatible_torusRowState_of_isDominatingSet H hS t⟩
  · intro f hf; rw [Finset.mem_filter] at hf; rw [mem_dominatingFinsets]
    exact isDominatingSet_of_loop H f hf.2
  · intro S _; ext ⟨i, t⟩
    simp only [ofLoop, toLoop, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [torusRowState_eq_occupied_iff, Finset.mem_coe]
  · intro f hf; rw [Finset.mem_filter] at hf; ext t i; exact torusRowState_of_loop H f hf.2 t i
  · intro S _
    rw [show S.card = ∑ p : Fin m × Fin (n + 1), if p ∈ S then 1 else 0 by simp,
      Fintype.sum_prod_type_right]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [occCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLoop, torusRowState_eq_occupied_iff, Finset.mem_coe]

private lemma trace_reindex {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (M : Matrix α α R) : Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  rw [Matrix.trace, Matrix.trace]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- **Transfer matrix trace theorem for the torus graph**: for any `m, n : ℕ`, the domination
polynomial of `torusGraph m (n + 1)` equals `Matrix.trace ((cylTransferMatrix m) ^ (n + 1))`. -/
theorem dominationPolynomial_torusGraph_eq_trace (m n : ℕ) :
    (torusGraph m (n + 1)).dominationPolynomial =
      Matrix.trace ((cylTransferMatrix m) ^ (n + 1)) := by
  rw [torusGraph_def, dominationPolynomial_boxProd_cycleGraph_eq_trace (cycleGraph m) n,
    cylTransferMatrix_eq_reindex, reindex_pow, trace_reindex]

/-- **Transfer matrix trace theorem for the torus graph** (stated for `1 ≤ n` rows). -/
theorem dominationPolynomial_torusGraph_eq_trace_of_one_le {m n : ℕ} (hn : 1 ≤ n) :
    (torusGraph m n).dominationPolynomial = Matrix.trace ((cylTransferMatrix m) ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact dominationPolynomial_torusGraph_eq_trace m k

private lemma pow_succ_diag_eq_sum_prod {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (M : Matrix α α R) (n : ℕ) (s₀ : α) :
    (M ^ (n + 1)) s₀ s₀ =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → α ↦ f (Fin.last n) = s₀),
        ∏ t : Fin (n + 1), M (f (t + 1)) (f t) := by
  rw [matrix_pow_succ_apply M n s₀ s₀]
  have hlast1 : (Fin.last n : Fin (n + 1)) + 1 = 0 := by
    ext; rw [Fin.val_add, Fin.val_last]; simp
  have hstep : ∀ (g : Fin n → α) (t : Fin (n + 1)),
      snocConst (consConst s₀ g) s₀ t.castSucc = consConst s₀ g t ∧
        snocConst (consConst s₀ g) s₀ t.succ = consConst s₀ g (t + 1) := by
    intro g t; refine ⟨snocConst_castSucc _ _ _, ?_⟩
    by_cases ht : t = Fin.last n
    · subst ht; rw [Fin.succ_last, snocConst_last, hlast1, consConst_zero]
    · have hlt : t.1 + 1 < n + 1 := by
        have hne : t.1 ≠ n := fun h ↦ ht (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      let t' : Fin (n + 1) := ⟨t.1 + 1, hlt⟩
      have ht2 : t + 1 = t' := by
        ext; rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
        exact Nat.mod_eq_of_lt hlt
      rw [show t.succ = t'.castSucc from Fin.ext rfl, snocConst_castSucc, ht2]
  let toLoop : (Fin n → α) → (Fin (n + 1) → α) := fun g t ↦ consConst s₀ g (t + 1)
  let ofLoop : (Fin (n + 1) → α) → (Fin n → α) := fun f i ↦ f i.castSucc
  have hcast_add : ∀ i : Fin n, i.castSucc + 1 = i.succ := fun i ↦ by
    have hi := i.isLt
    ext; rw [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.coe_ofNat_eq_mod,
      Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
    exact Nat.mod_eq_of_lt (by omega)
  refine Finset.sum_nbij' toLoop ofLoop
    (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [toLoop, hlast1, consConst_zero]⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun g _ ↦ funext fun i ↦ by simp [ofLoop, toLoop, hcast_add, consConst_succ])
    (fun f hf ↦ funext fun t ↦ by
      have hflast : f (Fin.last n) = s₀ := (Finset.mem_filter.mp hf).2
      dsimp only [toLoop]
      by_cases ht : t = Fin.last n
      · subst ht; rw [hlast1, consConst_zero, hflast]
      · have hlt : t.1 < n := by
          have hne : t.1 ≠ n := fun h ↦ ht (Fin.ext (by rw [Fin.val_last]; exact h))
          have := t.isLt; omega
        let i : Fin n := ⟨t.1, hlt⟩
        rw [show t = i.castSucc from Fin.ext rfl, hcast_add, consConst_succ])
    (fun g _ ↦ ?_)
  trans ∏ t : Fin (n + 1), M (consConst s₀ g (t + 1)) (consConst s₀ g t)
  · exact Finset.prod_congr rfl fun t _ ↦ by rw [(hstep g t).1, (hstep g t).2]
  · symm
    exact Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun t ↦ rfl

/-- Cyclic row signature on row `t` of `torusGraph m (n + 1)` induced by a vertex subset `S`,
where vertical coverage of row `t` comes from row `t - 1` modulo `n + 1`. -/
noncomputable def torusRowSignature {m n : ℕ} (S : Set (Fin m × Fin (n + 1)))
    (t : Fin (n + 1)) (i : Fin m) : VertexState := by
  classical
  exact if (i, t) ∈ S then .occupied
    else if (i, t - 1) ∈ S ∨ ∃ j : Fin m, (cycleGraph m).Adj i j ∧ (j, t) ∈ S then .covered
    else .uncovered

private lemma torusRowSignature_eq_torusRowState {m n : ℕ} (S : Set (Fin m × Fin (n + 1)))
    (t : Fin (n + 1)) (i : Fin m) :
    torusRowSignature S t i = torusRowState (cycleGraph m) S t i := by
  classical rw [torusRowSignature, torusRowState]; split_ifs <;> rfl

/-- Dominating subsets of `torusGraph m (n + 1)` whose final row `Fin.last n` has cyclic
signature `σ`. -/
noncomputable def torusDomFinsetsWithSig (m n : ℕ) (σ : Fin m → VertexState) :
    Finset (Finset (Fin m × Fin (n + 1))) := by
  classical
  exact (torusGraph m (n + 1)).dominatingFinsets.filter fun S ↦
    torusRowSignature (S : Set _) (Fin.last n) = σ

lemma torusDomFinsetsWithSig_def (m n : ℕ) (σ : Fin m → VertexState) :
    torusDomFinsetsWithSig m n σ = by
      classical exact (torusGraph m (n + 1)).dominatingFinsets.filter fun S ↦
        torusRowSignature (S : Set _) (Fin.last n) = σ := rfl

/-- Generating polynomial $G^\sigma_{\overline{m} \times \overline{n + 1}}(z)$ of dominating sets
on `torusGraph m (n + 1)` with final-row cyclic signature `σ`. -/
noncomputable def torusDomPolyWithSig (m n : ℕ) (σ : Fin m → VertexState) : Polynomial ℤ :=
  ∑ S ∈ torusDomFinsetsWithSig m n σ, Polynomial.X ^ S.card

lemma torusDomPolyWithSig_def (m n : ℕ) (σ : Fin m → VertexState) :
    torusDomPolyWithSig m n σ = ∑ S ∈ torusDomFinsetsWithSig m n σ, Polynomial.X ^ S.card := rfl

/-- **Torus diagonal transfer-matrix formula**: the generating polynomial of dominating sets on
`torusGraph m (n + 1)` with final-row cyclic signature `σ` equals the diagonal `(σ, σ)` entry of
`(cylTransferMatrix m) ^ (n + 1)`. -/
theorem torusDomPolyWithSig_eq_cylTransferMatrix_pow_diag (m n : ℕ) (σ : CyclicSignature m) :
    torusDomPolyWithSig m n σ.1 = ((cylTransferMatrix m) ^ (n + 1)) σ σ := by
  classical
  let H := cycleGraph m
  let s₀ : RowSig H := cyclicSigEquivRowSig m σ
  have hdiag : ((cylTransferMatrix m) ^ (n + 1)) σ σ = ((rowTransferMatrix H) ^ (n + 1)) s₀ s₀ := by
    rw [cylTransferMatrix_eq_reindex, reindex_pow, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
  rw [hdiag, pow_succ_diag_eq_sum_prod, torusDomPolyWithSig_def, torusDomFinsetsWithSig_def]
  let loops₀ : Finset (Fin (n + 1) → RowSig H) :=
    Finset.univ.filter fun f ↦ f (Fin.last n) = s₀ ∧ ∀ t, IsCompatible H (f (t + 1)).1 (f t).1
  have hprod_sum :
      (∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → RowSig H ↦ f (Fin.last n) = s₀),
        ∏ t : Fin (n + 1), rowTransferMatrix H (f (t + 1)) (f t)) =
      ∑ f ∈ loops₀, Polynomial.X ^ (∑ t : Fin (n + 1), occCount (f t).1) := by
    trans ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → RowSig H ↦ f (Fin.last n) = s₀),
        if ∀ t : Fin (n + 1), IsCompatible H (f (t + 1)).1 (f t).1
        then Polynomial.X ^ (∑ t : Fin (n + 1), occCount (f t).1) else 0
    · refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs with hf
      · trans ∏ t : Fin (n + 1), Polynomial.X ^ occCount (f (t + 1)).1
        · exact Finset.prod_congr rfl fun t _ ↦ rowTransferMatrix_apply_of_isCompatible H (hf t)
        · rw [Finset.prod_pow_eq_pow_sum]; congr 1
          exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun _ ↦ rfl
      · push Not at hf; obtain ⟨t₀, ht₀⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ t₀)
          (rowTransferMatrix_apply_of_not_isCompatible H ht₀)
    · rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hprod_sum]
  let toLoop : Finset (Fin m × Fin (n + 1)) → (Fin (n + 1) → RowSig H) := fun S t ↦
    ⟨torusRowState H (S : Set _) t, torusRowState_mem_rowSig H (S : Set _) t⟩
  let ofLoop : (Fin (n + 1) → RowSig H) → Finset (Fin m × Fin (n + 1)) := fun f ↦
    Finset.univ.filter fun p ↦ (f p.2).1 p.1 = .occupied
  refine Finset.sum_nbij' toLoop ofLoop ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, torusGraph_def] at hS
    rw [mem_dominatingFinsets] at hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun i ↦ by
      dsimp only [toLoop, s₀, H]
      rw [← torusRowSignature_eq_torusRowState, hS.2]; rfl),
      fun t ↦ isCompatible_torusRowState_of_isDominatingSet H hS.1 t⟩
  · intro f hf
    obtain ⟨_, hlast, hcomp⟩ := Finset.mem_filter.mp hf
    simp only [Finset.mem_filter, torusGraph_def, mem_dominatingFinsets]
    refine ⟨isDominatingSet_of_loop H f hcomp, funext fun i ↦ ?_⟩
    rw [torusRowSignature_eq_torusRowState, torusRowState_of_loop H f hcomp (Fin.last n) i, hlast]
    rfl
  · intro S _; ext ⟨i, t⟩
    simp only [ofLoop, toLoop, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [torusRowState_eq_occupied_iff, Finset.mem_coe]
  · intro f hf
    obtain ⟨_, _, hcomp⟩ := Finset.mem_filter.mp hf
    ext t i; exact torusRowState_of_loop H f hcomp t i
  · intro S _
    rw [show S.card = ∑ p : Fin m × Fin (n + 1), if p ∈ S then 1 else 0 by simp,
      Fintype.sum_prod_type_right]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [occCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLoop, torusRowState_eq_occupied_iff, Finset.mem_coe]

/-- Decomposition of the torus domination polynomial over final-row cyclic signatures. -/
theorem dominationPolynomial_torusGraph_eq_sum_torusDomPolyWithSig (m n : ℕ) :
    (torusGraph m (n + 1)).dominationPolynomial =
      ∑ σ : CyclicSignature m, torusDomPolyWithSig m n σ.1 := by
  rw [dominationPolynomial_torusGraph_eq_trace, Matrix.trace]
  exact Finset.sum_congr rfl fun σ _ ↦
    (torusDomPolyWithSig_eq_cylTransferMatrix_pow_diag m n σ).symm

end TorusTrace

/-! ### 4. Signature Counts and Concrete Transfer-Matrix Checks -/

section ConcreteChecks

/-- There are `a(2) = 7` grid signatures of length `2`. -/
theorem card_gridSignature_two : Fintype.card (GridSignature 2) = 7 := by decide

/-- There are `\overline{a}(3) = 15` cyclic signatures of length `3`. -/
theorem card_cyclicSignature_three : Fintype.card (CyclicSignature 3) = 15 := by decide

/-- On the width-`2` grid, `(uncovered, uncovered)` is compatible with `(covered, covered)`
with transfer weight `1`. -/
theorem gridTransferMatrix_two_unc_unc_cov_cov :
    gridTransferMatrix 2 ⟨![.uncovered, .uncovered], by decide⟩
      ⟨![.covered, .covered], by decide⟩ = 1 := by
  rw [gridTransferMatrix_apply, ite_eq_left_iff.mpr (by decide),
    show occCount ![VertexState.uncovered, .uncovered] = 0 by decide, pow_zero]

/-- On the width-`2` grid, `(occupied, occupied)` is compatible with `(uncovered, uncovered)`
with transfer weight `X^2`. -/
theorem gridTransferMatrix_two_occ_occ_unc_unc :
    gridTransferMatrix 2 ⟨![.occupied, .occupied], by decide⟩
      ⟨![.uncovered, .uncovered], by decide⟩ = Polynomial.X ^ 2 := by
  rw [gridTransferMatrix_apply, ite_eq_left_iff.mpr (by decide),
    show occCount ![VertexState.occupied, .occupied] = 2 by decide]

/-- On the width-`2` grid, `(occupied, covered)` is incompatible with `(covered, uncovered)`. -/
theorem gridTransferMatrix_two_occ_cov_cov_unc :
    gridTransferMatrix 2 ⟨![.occupied, .covered], by decide⟩
      ⟨![.covered, .uncovered], by decide⟩ = 0 := by
  rw [gridTransferMatrix_apply, ite_eq_right_iff.mpr (by decide)]

/-- On the width-`3` cylinder, `(occupied, covered, covered)` is compatible with
`(covered, covered, occupied)` with transfer weight `X`. -/
theorem cylTransferMatrix_three_occ_cov_cov_cov_cov_occ :
    cylTransferMatrix 3 ⟨![.occupied, .covered, .covered], by decide⟩
      ⟨![.covered, .covered, .occupied], by decide⟩ = Polynomial.X := by
  rw [cylTransferMatrix_apply, ite_eq_left_iff.mpr (by decide),
    show occCount ![VertexState.occupied, .covered, .covered] = 1 by decide, pow_one]

/-- On the width-`3` cylinder, `(covered, uncovered, covered)` is incompatible with
`(occupied, occupied, occupied)`. -/
theorem cylTransferMatrix_three_cov_unc_cov_occ_occ_occ :
    cylTransferMatrix 3 ⟨![.covered, .uncovered, .covered], by decide⟩
      ⟨![.occupied, .occupied, .occupied], by decide⟩ = 0 := by
  rw [cylTransferMatrix_apply, ite_eq_right_iff.mpr (by decide)]

/-- Single-row counterexample to the prose characterization in the proof of the grid transfer
theorem: on `gridGraph 2 1`, the signature `(occupied, covered)` contains `.covered`, is compatible
with `gridAllCovered 2`, and has non-zero generating polynomial `X`. -/
theorem almostDomPoly_gridGraph_two_one_occ_cov :
    almostDomPoly (gridGraph 2 1) ![.occupied, .covered] = Polynomial.X := by
  let τ : GridSignature 2 := ⟨![.occupied, .covered], by decide⟩
  change almostDomPoly (gridGraph 2 1) τ.1 = Polynomial.X
  rw [almostDomPoly_gridGraph_eq_pow 2 0 τ, pow_one, gridTransferMatrix_apply,
    ite_eq_left_iff.mpr (by decide),
    show occCount ![VertexState.occupied, .covered] = 1 by decide, pow_one]

private def cyc3Triples : Fin 15 → VertexState × VertexState × VertexState :=
  ![(.uncovered, .uncovered, .uncovered), (.uncovered, .uncovered, .covered),
    (.uncovered, .covered, .uncovered), (.uncovered, .covered, .covered),
    (.occupied, .occupied, .occupied), (.occupied, .occupied, .covered),
    (.occupied, .covered, .occupied), (.occupied, .covered, .covered),
    (.covered, .uncovered, .uncovered), (.covered, .uncovered, .covered),
    (.covered, .occupied, .occupied), (.covered, .occupied, .covered),
    (.covered, .covered, .uncovered), (.covered, .covered, .occupied),
    (.covered, .covered, .covered)]
private def cyc3Vec (i : Fin 15) : Fin 3 → VertexState := fun j ↦
  match j with | 0 => (cyc3Triples i).1 | 1 => (cyc3Triples i).2.1 | 2 => (cyc3Triples i).2.2

private noncomputable def fin15EquivCyclic3 : Fin 15 ≃ CyclicSignature 3 :=
  Equiv.ofBijective (fun i ↦ ⟨cyc3Vec i, by revert i; decide⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
      have hinj : Function.Injective cyc3Vec := by decide
      exact hinj (congrArg Subtype.val h), by simp [card_cyclicSignature_three]⟩

private def cyl3EvalMat : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of fun i j ↦ if IsCompatible (cycleGraph 3) (cyc3Vec i) (cyc3Vec j) then 1 else 0

private lemma reindex_eval_cylTransferMatrix_three :
    Matrix.reindex fin15EquivCyclic3.symm fin15EquivCyclic3.symm
      ((Polynomial.evalRingHom 1).mapMatrix (cylTransferMatrix 3)) = cyl3EvalMat := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, RingHom.mapMatrix_apply,
    Matrix.map_apply, cylTransferMatrix_apply, cyl3EvalMat, Matrix.of_apply]
  change (Polynomial.evalRingHom 1) (if IsCompatible (cycleGraph 3) (cyc3Vec i) (cyc3Vec j) then
    Polynomial.X ^ occCount (cyc3Vec i) else 0) = _
  split_ifs <;> simp

/-- Concrete transfer-matrix evaluation check on the $3 \times 3$ cylinder:
$G_{\overline{3} \times 3}(1) = 383$. -/
theorem eval_one_dominationPolynomial_cylinderGraph_three_three :
    (cylinderGraph 3 3).dominationPolynomial.eval 1 = 383 := by
  rw [dominationPolynomial_cylinderGraph_eq_sum_pow 3 3]
  change (Polynomial.evalRingHom 1) _ = 383; rw [map_sum]
  have h1 : ∀ σ : CyclicSignature 3, (Polynomial.evalRingHom 1)
      (((cylTransferMatrix 3) ^ 3) σ (cyclicAllCovered 3)) =
      ((Matrix.reindex fin15EquivCyclic3.symm fin15EquivCyclic3.symm
        (((Polynomial.evalRingHom 1).mapMatrix (cylTransferMatrix 3)) ^ 3))
        (fin15EquivCyclic3.symm σ) 14) := fun σ ↦ by
    rw [← map_pow, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hcov : fin15EquivCyclic3 14 = cyclicAllCovered 3 := by ext i; fin_cases i <;> rfl
    rw [hcov]
  rw [Finset.sum_congr rfl fun σ _ ↦ h1 σ, ← reindex_pow, reindex_eval_cylTransferMatrix_three]
  let s15 : Finset (Fin 15) := Finset.univ.filter fun i ↦ uncCount (cyc3Vec i) = 0
  have heq : (∑ σ ∈ Finset.univ.filter (fun σ : CyclicSignature 3 ↦ uncCount σ.1 = 0),
      (cyl3EvalMat ^ 3) (fin15EquivCyclic3.symm σ) 14) = ∑ i ∈ s15, (cyl3EvalMat ^ 3) i 14 := by
    refine Finset.sum_nbij' (fun σ ↦ fin15EquivCyclic3.symm σ) (fun i ↦ fin15EquivCyclic3 i)
      ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [show cyc3Vec (fin15EquivCyclic3.symm σ) = σ.1 from
        congrArg Subtype.val (fin15EquivCyclic3.apply_symm_apply σ)]
      exact hσ.2
    · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
  rw [heq]; decide

/-- Concrete transfer-matrix evaluation check on the $3 \times 3$ torus:
$G_{\overline{3} \times \overline{3}}(1) = 421$. -/
theorem eval_one_dominationPolynomial_torusGraph_three_three :
    (torusGraph 3 3).dominationPolynomial.eval 1 = 421 := by
  rw [dominationPolynomial_torusGraph_eq_trace 3 2]
  change (Polynomial.evalRingHom 1) (Matrix.trace ((cylTransferMatrix 3) ^ 3)) = 421
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow,
    ← trace_reindex fin15EquivCyclic3.symm, ← reindex_pow, reindex_eval_cylTransferMatrix_three]
  decide

/-- Concrete transfer-matrix evaluation check on the $3 \times 6$ torus:
$G_{\overline{3} \times \overline{6}}(1) = 176055$. -/
theorem eval_one_dominationPolynomial_torusGraph_three_six :
    (torusGraph 3 6).dominationPolynomial.eval 1 = 176055 := by
  rw [dominationPolynomial_torusGraph_eq_trace 3 5]
  change (Polynomial.evalRingHom 1) (Matrix.trace ((cylTransferMatrix 3) ^ 6)) = 176055
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow,
    ← trace_reindex fin15EquivCyclic3.symm, ← reindex_pow, reindex_eval_cylTransferMatrix_three]
  decide

end ConcreteChecks

end Papers.arxiv_2408_08053
