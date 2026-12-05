/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Raisa DSouza, "Two
   Laplacians for the resistance distance matrix of a graph", arXiv:2401.15300 (v1),
   https://arxiv.org/abs/2401.15300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2401_15300.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Auxiliary Matrix, Spectral, and Distance-Energy Theorems

Matrix-analytic and graph-energy preliminaries from Sections 1, 2, and 3 of
"Two Laplacians for the resistance distance matrix of a graph" (`arXiv:2401.15300v1`), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Yang–You–Gutman identity (`1main.tex:68-70`): zero sum and squared sum `2S` of centered
  distance Laplacian eigenvalues;
- Equitable quotient spectrum membership (`1main.tex:127-130`);
- Exact eigenvalues of `a • 1 + b • J` (`1main.tex:132-135`);
- Polynomial lifting of eigenvalue-eigenvector pairs (`1main.tex:136-139`);
- Circulant eigenvalues as `f(ω^k)` (`1main.tex:140-154`);
- Diagonally dominant symmetric matrices with nonnegative diagonal entries are PSD
  (`1main.tex:551-574`);
- Weyl's eigenvalue inequalities for `C = A + B` (`1main.tex:592-594`);
- Diagonal upper bound by largest eigenvalue for PSD matrices (`1main.tex:728-730`).

## Main declarations

* `Papers.arxiv_2401_15300.sum_distLapCentered`,
  `Papers.arxiv_2401_15300.sum_sq_distLapCentered`:
  Yang–You–Gutman identities for the centered eigenvalues of `D^L(G)`.
* `Papers.arxiv_2401_15300.equitable_quotient_isRoot_charpoly`:
  every eigenvalue of an equitable quotient matrix is a characteristic root of `A`.
* `Papers.arxiv_2401_15300.roots_charpoly_smul_one_add_smul_allOnes`:
  characteristic roots of `a • 1 + b • J` are `a` with multiplicity `n - 1` and `a + n b`
  with multiplicity `1`.
* `Papers.arxiv_2401_15300.hasEigenvector_aeval`:
  `(p(λ), x)` is an eigenpair of `p(A)` when `(λ, x)` is an eigenpair of `A`.
* `Papers.arxiv_2401_15300.posSemidef_of_isSymm_of_diagDom`:
  symmetric diagonally dominant real matrices with `0 ≤ A i i` are positive semidefinite.
* `Papers.arxiv_2401_15300.weyl_eigenvalues₀_add_bounds`:
  Weyl additive bounds `λᵢ(A) + λₙ(B) ≤ λᵢ(A + B) ≤ λᵢ(A) + λ₁(B)`.
* `Papers.arxiv_2401_15300.diag_le_maxEigenvalue_of_posSemidef`:
  diagonal upper bound `a_{ii} ≤ λ₁(A)` for positive semidefinite `A`.

## Source correspondence

* `1main.tex` (`arXiv:2401.15300v1`):
  - Theorem (`1main.tex:68-70`, citing Yang–You–Gutman 2013 Lemma 2.1):
    `sum_distLapCentered`, `sum_sq_distLapCentered`
  - Definition & Theorem `\label{equitable quotient}` (`1main.tex:114-130`):
    `Matrix.IsEquitablePartition`, `equitable_quotient_isRoot_charpoly`
  - Lemma `\label{aibj}` (`1main.tex:132-135`): `roots_charpoly_smul_one_add_smul_allOnes`
  - Lemma `\label{evev}` (`1main.tex:136-139`): `hasEigenvector_aeval`
  - Theorem `\label{circulant matrix}` (`1main.tex:140-154`): `roots_charpoly_circulant_complex`
  - Definition & Proposition `\label{diad dom}` (`1main.tex:551-574`):
    `posSemidef_of_isSymm_of_diagDom`
  - Lemma `\label{inequality}` (`1main.tex:592-594`): `weyl_eigenvalues₀_add_bounds`
  - Lemma `\label{spectral radius}` (`1main.tex:728-730`): `diag_le_maxEigenvalue_of_posSemidef`

## Formalization Notes

* `1main.tex:68-70` (Yang–You–Gutman Lemma 2.1) requires `1 ≤ n` (`[Nonempty V]`) so the
  average transmission `(1/n) ∑ Tr(j)` avoids division by zero.
* `1main.tex:132-135` requires `1 ≤ n` (`[Nonempty V]`) for multiplicity `n - 1`
  and `1`.
* `1main.tex:148` has a typographical subscript `c_n` in the displayed circulant matrix example;
  the formal statement uses `Matrix.rowCirculant` / `Matrix.circulant`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_15300

section YangYouGutman

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Centered eigenvalue `ξᵢ = δᵢ^L - (1/n) ∑ j, Tr(j)` of the distance Laplacian `D^L(G)`. -/
noncomputable def distLapCentered (G : SimpleGraph V) (i : Fin (Fintype.card V)) : ℝ :=
  (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i -
    (∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ)

theorem distLapCentered_def (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    distLapCentered G i =
      (G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i -
        (∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- Helper identity connecting `(∑ i, (M i i)^2 + ∑_{i ≠ j} (M i j)^2)` and `(M * M).trace`
for real symmetric `M`. -/
lemma trace_sq_realSymm_lapStyle {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (M * M).trace =
      (∑ i : V, (M i i) ^ 2) + ∑ i : V, ∑ j ∈ Finset.univ.erase i, (M i j) ^ 2 := by
  rw [hM.trace_mul_self_eq_sum_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

/-- Sum of centered eigenvalues of `D^L(G)` vanishes (`∑ i, ξᵢ = 0`). -/
theorem sum_distLapCentered [Nonempty V] (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), distLapCentered G i = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [distLapCentered_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real, Matrix.trace]
  have htr : ∑ i : V, G.distLapMatrix ℝ i i = ∑ j : V, (G.transmission j : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ G.distLapMatrix_apply_self ℝ i
  change (∑ i : V, G.distLapMatrix ℝ i i) -
      (Fintype.card V : ℝ) * ((∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ)) = 0
  rw [htr, mul_div_cancel₀ _ hn, sub_self]

/-- Second moment identity for centered distance Laplacian eigenvalues: for any finite nonempty
graph `G` of order `n`, `∑ i, ξᵢ^2 = 2 S`, where `s = (1/2) ∑_{i, j} d(i, j)^2` and
`S = s + (1/2) ∑ i, (Tr(i) - (1/n) ∑ j, Tr(j))^2`. -/
theorem sum_sq_distLapCentered [Nonempty V] (G : SimpleGraph V) :
    let avgTr : ℝ := (∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ)
    let s : ℝ := (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (G.dist i j : ℝ) ^ 2
    let S : ℝ := s + (1 / 2 : ℝ) * ∑ i : V, ((G.transmission i : ℝ) - avgTr) ^ 2
    ∑ i : Fin (Fintype.card V), distLapCentered G i ^ 2 = 2 * S := by
  intro avgTr s S
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let hD := G.isHermitian_distLapMatrix ℝ
  have hsum_eig : ∑ i : Fin (Fintype.card V), hD.eigenvalues₀ i =
      ∑ j : V, (G.transmission j : ℝ) := by
    rw [Matrix.IsHermitian.sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ G.distLapMatrix_apply_self ℝ i
  have htr_sq :
      ∑ i : Fin (Fintype.card V), hD.eigenvalues₀ i ^ 2 =
        (∑ i : V, (G.transmission i : ℝ) ^ 2) + ∑ i : V, ∑ j : V, (G.dist i j : ℝ) ^ 2 := by
    rw [← hD.trace_mul_self_eq_sum_sq_eigenvalues₀,
      trace_sq_realSymm_lapStyle (G.isSymm_distLapMatrix ℝ)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [G.distLapMatrix_apply_self]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), G.dist_self, Nat.cast_zero,
        zero_pow two_ne_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [G.distLapMatrix_apply_of_ne ℝ (Finset.ne_of_mem_erase hj).symm, neg_sq]
  have hvar : ∑ i : V, ((G.transmission i : ℝ) - avgTr) ^ 2 =
      (∑ i : V, (G.transmission i : ℝ) ^ 2) - (Fintype.card V : ℝ) * avgTr ^ 2 := by
    have hsum_T : ∑ i : V, (G.transmission i : ℝ) = (Fintype.card V : ℝ) * avgTr := by
      dsimp only [avgTr]; rw [mul_div_cancel₀ _ hn]
    calc ∑ i : V, ((G.transmission i : ℝ) - avgTr) ^ 2
        = ∑ i : V,
            ((G.transmission i : ℝ) ^ 2 - 2 * avgTr * (G.transmission i : ℝ) + avgTr ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : V, (G.transmission i : ℝ) ^ 2) -
            2 * avgTr * (∑ i : V, (G.transmission i : ℝ)) +
            (Fintype.card V : ℝ) * avgTr ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : V, (G.transmission i : ℝ) ^ 2) - (Fintype.card V : ℝ) * avgTr ^ 2 := by
          rw [hsum_T]; ring
  calc ∑ i : Fin (Fintype.card V), distLapCentered G i ^ 2
      = ∑ i : Fin (Fintype.card V),
          (hD.eigenvalues₀ i ^ 2 - 2 * avgTr * hD.eigenvalues₀ i + avgTr ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [distLapCentered_def]; ring
    _ = (∑ i : Fin (Fintype.card V), hD.eigenvalues₀ i ^ 2) -
          2 * avgTr * (∑ i : Fin (Fintype.card V), hD.eigenvalues₀ i) +
          (Fintype.card V : ℝ) * avgTr ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i : V, (G.transmission i : ℝ) ^ 2) + (∑ i : V, ∑ j : V, (G.dist i j : ℝ) ^ 2) -
          2 * avgTr * ((Fintype.card V : ℝ) * avgTr) + (Fintype.card V : ℝ) * avgTr ^ 2 := by
        rw [htr_sq, hsum_eig, show ∑ j : V, (G.transmission j : ℝ) = (Fintype.card V : ℝ) * avgTr
          from by dsimp only [avgTr]; rw [mul_div_cancel₀ _ hn]]
    _ = (∑ i : V, ∑ j : V, (G.dist i j : ℝ) ^ 2) +
          ((∑ i : V, (G.transmission i : ℝ) ^ 2) - (Fintype.card V : ℝ) * avgTr ^ 2) := by ring
    _ = 2 * S := by rw [← hvar]; dsimp only [S, s]; ring

end YangYouGutman

section EquitableAndBasicSpectrum

/-- Every characteristic root of an equitable quotient matrix `M` under a surjective partition
`π : n → k` is a characteristic root of `A`. -/
theorem equitable_quotient_isRoot_charpoly {n k K : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] [Field K] {π : n → k} (hπ : Function.Surjective π)
    {M : Matrix k k K} {A : Matrix n n K} (h : Matrix.IsEquitablePartition π M A)
    {μ : K} (hμ : M.charpoly.IsRoot μ) : A.charpoly.IsRoot μ :=
  h.isRoot_charpoly hπ hμ

/-- Exact eigenvalue multiset of `a • 1 + b • J` on a nonempty finite vertex set of size `n`:
`a` with multiplicity `n - 1` and `a + n * b` with multiplicity `1`. -/
theorem roots_charpoly_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • ElectricalNetwork.allOnesMatrix V).charpoly.roots =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
  classical
  let e : V ≃ (Σ _ : Unit, Fin (Fintype.card V)) :=
    (Fintype.equivFin V).trans ⟨fun i ↦ ⟨(), i⟩, fun p ↦ p.2,
      fun _ ↦ rfl, fun ⟨(), _⟩ ↦ rfl⟩
  let M : Matrix (Σ _ : Unit, Fin (Fintype.card V)) (Σ _ : Unit, Fin (Fintype.card V)) ℝ :=
    Matrix.shiftedBlockEquitableMatrix (fun _ ↦ Fintype.card V) (fun _ ↦ a + b) (fun _ ↦ b) 0
  have hreidx :
      (a • (1 : Matrix V V ℝ) + b • ElectricalNetwork.allOnesMatrix V).reindex e e = M := by
    ext ⟨u, i⟩ ⟨v, j⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ElectricalNetwork.allOnesMatrix_apply, mul_one, M,
      Matrix.shiftedBlockEquitableMatrix_apply]
    by_cases hij : (⟨u, i⟩ : Σ _ : Unit, Fin (Fintype.card V)) = ⟨v, j⟩
    · simp only [hij, ↓reduceIte]
      have he : e.symm ⟨u, i⟩ = e.symm ⟨v, j⟩ := by rw [hij]
      rw [he, Matrix.one_apply_eq]; ring
    · have he : e.symm ⟨u, i⟩ ≠ e.symm ⟨v, j⟩ := fun h ↦ hij (e.symm.injective h)
      simp [hij, Matrix.one_apply_ne he]
  have hchar :
      (a • (1 : Matrix V V ℝ) + b • ElectricalNetwork.allOnesMatrix V).charpoly = M.charpoly := by
    rw [← hreidx, Matrix.charpoly_reindex]
  have hroots := Matrix.roots_charpoly_shiftedBlockEquitableMatrix (ι := Unit)
    (fun _ ↦ Fintype.card V) (fun _ ↦ Fintype.card_pos) (fun _ ↦ a + b) (fun _ ↦ b) 0
  have hQ_char : (Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ Fintype.card V)
      (fun _ ↦ a + b) (fun _ ↦ b) 0).charpoly =
      Polynomial.X - Polynomial.C (a + (Fintype.card V : ℝ) * b) := by
    let Q := Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ Fintype.card V)
      (fun _ ↦ a + b) (fun _ ↦ b) 0
    have hQ_eq : Q = Matrix.diagonal (fun _ : Unit ↦ a + (Fintype.card V : ℝ) * b) := by
      ext i j
      rw [Subsingleton.elim i (), Subsingleton.elim j ()]
      simp only [Q, Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte,
        Matrix.diagonal_apply_eq]
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      ring
    rw [show Matrix.shiftedBlockEquitableQuotient (fun _ : Unit ↦ Fintype.card V)
      (fun _ ↦ a + b) (fun _ ↦ b) 0 = Q from rfl, hQ_eq, Matrix.charpoly_diagonal]
    simp
  rw [hchar, hroots, hQ_char, Polynomial.roots_X_sub_C]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, add_sub_cancel_right]
  rw [Multiset.singleton_add]

/-- Helper: if two antitone functions `f g : Fin n → ℝ` have equal image multisets on
`Finset.univ`, then `f = g`. -/
private lemma eq_of_antitone_of_map_eq {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f)
    (hg : Antitone g) (hms : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have huniv : (Finset.univ : Finset (Fin n)).val = Multiset.ofList (List.finRange n) := rfl
  have hsf : (Multiset.map f Finset.univ.val).sort (· ≥ ·) = List.ofFn f := by
    have hsort : List.Pairwise (· ≥ ·) (List.ofFn f) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le
    have heq : Multiset.map f Finset.univ.val = Multiset.ofList (List.ofFn f) := by
      rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map]
    rw [heq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) hsort
  have hsg : (Multiset.map g Finset.univ.val).sort (· ≥ ·) = List.ofFn g := by
    have hsort : List.Pairwise (· ≥ ·) (List.ofFn g) :=
      List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le
    have heq : Multiset.map g Finset.univ.val = Multiset.ofList (List.ofFn g) := by
      rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map]
    rw [heq, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≥ ·)) hsort
  have hlist : List.ofFn f = List.ofFn g := by rw [← hsf, ← hsg, hms]
  exact List.ofFn_injective hlist

/-- Sorted descending eigenvalues of `a • 1 + b • J` when `0 ≤ b`: `a + n * b` followed by
`n - 1` copies of `a`. -/
theorem eigenvalues₀_smul_one_add_smul_allOnes_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    let hM : (a • (1 : Matrix V V ℝ) + b • ElectricalNetwork.allOnesMatrix V).IsHermitian :=
      (Matrix.IsHermitian.smul_one_real a).add
        (ElectricalNetwork.isHermitian_allOnesMatrix.smul_real b)
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = a + (Fintype.card V : ℝ) * b ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val → hM.eigenvalues₀ k = a := by
  intro hM
  have hn : 0 < Fintype.card V := Fintype.card_pos
  let f : Fin (Fintype.card V) → ℝ :=
    fun k ↦ if k.val = 0 then a + (Fintype.card V : ℝ) * b else a
  have hf_anti : Antitone f := by
    intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · dsimp only [f]; simp [hi, hj]
    · dsimp only [f]; simp [hi, hj]
      linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card V)) hb]
    · exact absurd (Nat.le_zero.mp (hj ▸ hij)) hi
    · dsimp only [f]; simp [hi, hj]
  have hf_ms : Multiset.map f Finset.univ.val =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
    have hmem : (⟨0, hn⟩ : Fin (Fintype.card V)) ∈ Finset.univ := Finset.mem_univ _
    have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
        (⟨0, hn⟩ : Fin (Fintype.card V)) ::ₘ
          (Finset.univ.erase (⟨0, hn⟩ : Fin (Fintype.card V))).val :=
      (Multiset.cons_erase hmem).symm
    rw [hval, Multiset.map_cons]
    have h0 : f ⟨0, hn⟩ = a + (Fintype.card V : ℝ) * b := by dsimp only [f]; simp
    rw [h0]
    congr 1
    have hconst : Multiset.map f (Finset.univ.erase (⟨0, hn⟩ : Fin (Fintype.card V))).val =
        Multiset.map (fun _ : Fin (Fintype.card V) ↦ a)
          (Finset.univ.erase (⟨0, hn⟩ : Fin (Fintype.card V))).val := by
      refine Multiset.map_congr rfl fun k hk ↦ ?_
      have hne : k ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp (Finset.mem_val.mp hk)).1
      have hk0 : k.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      dsimp only [f]; simp [hk0]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem hmem,
      Finset.card_univ, Fintype.card_fin]
  have hM_ms : Multiset.map hM.eigenvalues₀ Finset.univ.val =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
    have hroots := hM.roots_charpoly_eq_eigenvalues₀
    have hmap := congrArg (Multiset.map RCLike.re) hroots
    simp only [RCLike.re_to_real, Multiset.map_map, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] at hmap
    change Multiset.map (fun x ↦ hM.eigenvalues₀ x) Finset.univ.val = _
    rw [← hmap, roots_charpoly_smul_one_add_smul_allOnes a b]
    simp [Multiset.map_replicate]
  have heq : hM.eigenvalues₀ = f :=
    eq_of_antitone_of_map_eq hM.eigenvalues₀_antitone hf_anti (hM_ms.trans hf_ms.symm)
  refine ⟨by rw [heq]; dsimp only [f]; simp, fun k hk ↦ ?_⟩
  rw [heq]; dsimp only [f]; simp [hk.ne']

/-- Sorted descending eigenvalues of `a • 1 + b • J` when `b ≤ 0`: `n - 1` copies of `a`
followed by `a + n * b`. -/
theorem eigenvalues₀_smul_one_add_smul_allOnes_of_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    let hM : (a • (1 : Matrix V V ℝ) + b • ElectricalNetwork.allOnesMatrix V).IsHermitian :=
      (Matrix.IsHermitian.smul_one_real a).add
        (ElectricalNetwork.isHermitian_allOnesMatrix.smul_real b)
    (∀ k : Fin (Fintype.card V), k.val + 1 < Fintype.card V → hM.eigenvalues₀ k = a) ∧
      hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
        a + (Fintype.card V : ℝ) * b := by
  intro hM
  have hn : 0 < Fintype.card V := Fintype.card_pos
  let f : Fin (Fintype.card V) → ℝ :=
    fun k ↦ if k.val + 1 < Fintype.card V then a else a + (Fintype.card V : ℝ) * b
  have hf_anti : Antitone f := by
    intro i j hij
    by_cases hi : i.val + 1 < Fintype.card V <;> by_cases hj : j.val + 1 < Fintype.card V
    · dsimp only [f]; simp [hi, hj]
    · dsimp only [f]; simp [hi, hj]
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card V)) hb]
    · exfalso; have := j.2; have : i.val ≤ j.val := hij; omega
    · dsimp only [f]; simp [hi, hj]
  have hf_ms : Multiset.map f Finset.univ.val =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hn one_pos⟩
    have hmem : last ∈ (Finset.univ : Finset (Fin (Fintype.card V))) := Finset.mem_univ _
    have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
        last ::ₘ (Finset.univ.erase last).val :=
      (Multiset.cons_erase hmem).symm
    rw [hval, Multiset.map_cons]
    have hnot : ¬ (last.val + 1 < Fintype.card V) := by
      dsimp only [last]; omega
    have hlast : f last = a + (Fintype.card V : ℝ) * b := by
      dsimp only [f]; simp [hnot]
    rw [hlast]
    congr 1
    have hconst : Multiset.map f (Finset.univ.erase last).val =
        Multiset.map (fun _ : Fin (Fintype.card V) ↦ a) (Finset.univ.erase last).val := by
      refine Multiset.map_congr rfl fun k hk ↦ ?_
      have hne : k ≠ last := (Finset.mem_erase.mp (Finset.mem_val.mp hk)).1
      have hlt : k.val + 1 < Fintype.card V := by
        have hklt := k.2
        have hkval : k.val ≠ Fintype.card V - 1 := fun h ↦ hne (Fin.ext h)
        omega
      dsimp only [f]; simp [hlt]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_erase_of_mem hmem,
      Finset.card_univ, Fintype.card_fin]
  have hM_ms : Multiset.map hM.eigenvalues₀ Finset.univ.val =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
    have hroots := hM.roots_charpoly_eq_eigenvalues₀
    have hmap := congrArg (Multiset.map RCLike.re) hroots
    simp only [RCLike.re_to_real, Multiset.map_map, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] at hmap
    change Multiset.map (fun x ↦ hM.eigenvalues₀ x) Finset.univ.val = _
    rw [← hmap, roots_charpoly_smul_one_add_smul_allOnes a b]
    simp [Multiset.map_replicate]
  have heq : hM.eigenvalues₀ = f :=
    eq_of_antitone_of_map_eq hM.eigenvalues₀_antitone hf_anti (hM_ms.trans hf_ms.symm)
  refine ⟨fun k hk ↦ by rw [heq]; dsimp only [f]; simp [hk], ?_⟩
  rw [heq]; dsimp only [f]
  have hnot : ¬ (Fintype.card V - 1 + 1 < Fintype.card V) := by omega
  simp [hnot]

/-- Polynomial eigenvalue-eigenvector lifting: if `(μ, x)` is an eigenvalue-eigenvector pair of `A`,
then `(p.eval μ, x)` is an eigenvalue-eigenvector pair of `Polynomial.aeval A p`. -/
theorem hasEigenvector_aeval {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n K} (p : K[X]) {μ : K} {x : n → K}
    (hx : Module.End.HasEigenvector A.mulVecLin μ x) :
    Module.End.HasEigenvector (Polynomial.aeval A p).mulVecLin (p.eval μ) x := by
  rw [Module.End.hasEigenvector_iff] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx ⊢
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Matrix.add_mulVec, add_smul, hp, hq]
  | monomial k c =>
    have hpow : ∀ m : ℕ, (A ^ m) *ᵥ x = μ ^ m • x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx.1, smul_smul,
          mul_comm (μ ^ m) μ, ← pow_succ']
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Matrix.algebraMap_eq_diagonal]
    rw [← Matrix.mulVec_mulVec, hpow k]
    funext i
    simp [Matrix.mulVec_diagonal, smul_eq_mul, mul_assoc]

/-- Eigenvalues of a circulant matrix `Matrix.circulant c` over `ℂ`: for any primitive `n`-th root
of unity `ω`, the characteristic polynomial roots are `(circulantPoly (fun r ↦ c (-r))).eval (ω^k)`
for `k : Fin n`. -/
theorem roots_charpoly_circulant_complex {n : ℕ} (c : Fin n → ℂ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    (Matrix.circulant c).charpoly.roots =
      Finset.univ.val.map
        (fun k : Fin n ↦ (Matrix.circulantPoly (fun r ↦ c (-r))).eval (ω ^ (k : ℕ))) := by
  rw [PaperLib.Matrix.roots_charpoly_circulant c hω]
  exact congrArg (Multiset.map · Finset.univ.val)
    (funext fun k ↦ PaperLib.Matrix.circulantEigenvalue_eq_eval_circulantPoly c ω k)

end EquitableAndBasicSpectrum

section MatrixInequalities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real symmetric diagonally dominant matrix with nonnegative diagonal entries is positive
semidefinite. -/
theorem posSemidef_of_isSymm_of_diagDom {A : Matrix V V ℝ} (hSymm : A.IsSymm)
    (hdiag : ∀ i : V, 0 ≤ A i i) (hdom : ∀ i : V, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|) :
    A.PosSemidef := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hRow : A.IsRowDiagDominant := fun i ↦ by
    rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using hdom i
  exact hHerm.posSemidef_of_isRowDiagDominant (fun i ↦ by simpa using hdiag i) hRow

/-- Weyl additive eigenvalue bounds: for real symmetric matrices `A, B` on a nonempty finite vertex
set of size `n` with descending eigenvalues `λ₀ ≥ λ₁ ≥ ... ≥ λ_{n-1}`,
`λᵢ(A) + λ_{n-1}(B) ≤ λᵢ(A + B) ≤ λᵢ(A) + λ₀(B)`. -/
theorem weyl_eigenvalues₀_add_bounds [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        (hA.add hB).eigenvalues₀ i ∧
      (hA.add hB).eigenvalues₀ i ≤
        hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  refine ⟨?_, ?_⟩
  · exact hA.le_eigenvalues₀_add hB (by have := i.2; dsimp only [Fin.val_mk]; omega)
  · exact hA.eigenvalues₀_add_le hB (by dsimp only [Fin.val_mk]; omega)

/-- Every diagonal entry of a positive semidefinite matrix on a nonempty finite vertex set is at
most its largest eigenvalue. -/
theorem diag_le_maxEigenvalue_of_posSemidef [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (i : V) :
    A i i ≤ hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [← Matrix.IsHermitian.maxEigenvalue_def]
  exact hA.isHermitian.apply_self_le_maxEigenvalue i

end MatrixInequalities

end Papers.arxiv_2401_15300
