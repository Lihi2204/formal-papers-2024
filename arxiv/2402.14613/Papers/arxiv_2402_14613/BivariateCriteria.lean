module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2402_14613.PhiCore

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Bivariate Coefficient Matrices, Subfield-Generation Criteria, and Rank/Degree Bounds

Subsections 3.2 and 3.4 of Kölsch, Krompholz, and Kyureghyan (`arXiv:2402.14613v1`).

## Main declarations
- `bivariateFromMatrix`, `rowPoly`, `colPoly`, `phiOp_bivariateFromMatrix`,
  `exists_linearIndependent_bivariateTensorSum_eq_rank`,
  `rank_eq_of_bivariateFromMatrix_eq_bivariateTensorSum`
- `linearIndependent_aeval_frobeniusPow_of_coprime`, `exists_phi_composedProduct_eq`,
  `satisfiesConjugateCancellationFor_bivariateTensorSum_iff`,
  `satisfiesConjugateCancellation_bivariateTensorSum_iff`
- `natDegree_lt_of_bivariate_coeff_repr`,
  `satisfiesConjugateCancellationFor_bivariateFromMatrix_iff`,
  `satisfiesConjugateCancellationFor_coeff_polys_iff`
- `satisfiesConjugateCancellation_of_max_div_minFac_lt_rank`, `orderOf_phiOp_rank_one_le`,
  `orderOf_phiOp_rank_one_lt`, `orderOf_rank_one_phiOp_lt`,
  `not_exists_unit_zpowers_eq_top_of_phiOp_rank_one`, `le_finrank_adjoin_aeval_mul_natDegree`,
  `munemasa_deg_zero_counterexample`,
  `satisfiesConjugateCancellation_of_exists_natDegree_lt_minFac`,
  `simple_criterion_const_counterexample`, `example_xy_y_add_one_cc`

## Source correspondence
- `conjugate-cancellation.tex:546–604`: Subsection 3.2.
- `conjugate-cancellation.tex:736–786` (,
  , Remark 3.15): Subsection 3.4.

## Formalization Notes
- `conjugate-cancellation.tex:754–757`, `764–767` (`arXiv:2402.14613v1`): requires positive degree
  on the witnessing coefficient polynomials (`le_finrank_adjoin_aeval_mul_natDegree`,
  `munemasa_deg_zero_counterexample`, `simple_criterion_const_counterexample`).
-/

public section
open scoped IntermediateField Matrix Polynomial Polynomial.Bivariate
namespace Papers.arxiv_2402_14613

section BivariateMatrix
variable {F : Type*} [Field F] {m n : ℕ}
private lemma natDegree_sum_lt {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) {d : ℕ} (hd
    : 0 < d) (hf : ∀ i ∈ s, (f i).natDegree < d) : (∑ i ∈ s, f i).natDegree < d :=
  (Polynomial.natDegree_sum_le_of_forall_le s f fun i hi ↦
    Nat.le_sub_one_of_lt (hf i hi)).trans_lt (Nat.sub_lt hd Nat.one_pos)
private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {d : ℕ} (f : Fin d → R) (k : ℕ) : (∑ i
    : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff k = if hk : k < d then f ⟨k, hk⟩
    else 0 := by
  change Polynomial.lcoeff R k _ = _; rw [map_sum]; split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]; · simp
    · exact fun i _ hi ↦ by
        simp [Polynomial.coeff_X_pow, show k ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [Polynomial.coeff_X_pow, show k ≠ (i : ℕ) by omega]
private lemma linearIndependent_X_pow (d : ℕ) : LinearIndependent F (fun k : Fin d ↦ (Polynomial.X
    : F[X]) ^ (k : ℕ)) :=
  Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    have hck : (∑ k' : Fin d, Polynomial.C (c k') * Polynomial.X ^ (k' : ℕ)).coeff (k : ℕ) = 0 :=
      by simpa [Polynomial.C_mul'] using congrArg (fun p : F[X] ↦ p.coeff (k : ℕ)) hc
    rw [coeff_sum_C_mul_X_pow] at hck; simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using hck
/-- The bivariate polynomial $\sum_{i < m}\sum_{j < n} C_{i,j} X^i Y^j \in F[X][Y]$. -/
noncomputable def bivariateFromMatrix (C : Matrix (Fin m) (Fin n) F) : F[X][Y] :=
  ∑ i : Fin m, ∑ j : Fin n,
    Polynomial.C (Polynomial.C (C i j) * Polynomial.X ^ (i : ℕ)) * Polynomial.X ^ (j : ℕ)
/-- The `i`-th row polynomial $\chi_i(Y) = \sum_{j < n} C_{i,j} Y^j \in F[X]$ of `C`. -/
noncomputable def rowPoly (C : Matrix (Fin m) (Fin n) F) (i : Fin m) : F[X] := ∑ j : Fin n,
  Polynomial.C (C i j) * Polynomial.X ^ (j : ℕ)
/-- The `j`-th column polynomial $\psi_j(X) = \sum_{i < m} C_{i,j} X^i \in F[X]$ of `C`. -/
noncomputable def colPoly (C : Matrix (Fin m) (Fin n) F) (j : Fin n) : F[X] :=
  ∑ i : Fin m, Polynomial.C (C i j) * Polynomial.X ^ (i : ℕ)
/-- Row polynomials of `C` coincide with column polynomials of `Cᵀ`. -/
theorem rowPoly_eq_colPoly_transpose (C : Matrix (Fin m) (Fin n) F) (i : Fin m) : rowPoly C i =
    colPoly Cᵀ i := by rfl
@[simp] theorem coeff_colPoly (C : Matrix (Fin m) (Fin n) F) (j : Fin n) (i : Fin m) : (colPoly C
    j).coeff (i : ℕ) = C i j := by
  rw [colPoly, coeff_sum_C_mul_X_pow]; simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
@[simp] theorem coeff_rowPoly (C : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : (rowPoly C
    i).coeff (j : ℕ) = C i j := coeff_colPoly Cᵀ i j
/-- Every column polynomial of `C : Matrix (Fin m) (Fin n) F` (`0 < m`) has degree `< m`. -/
theorem natDegree_colPoly_lt (hm : 0 < m) (C : Matrix (Fin m) (Fin n) F) (j : Fin n) : (colPoly C
    j).natDegree < m :=
  natDegree_sum_lt _ _ hm fun i _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.2
/-- Every row polynomial of `C : Matrix (Fin m) (Fin n) F` (`0 < n`) has degree `< n`. -/
theorem natDegree_rowPoly_lt (hn : 0 < n) (C : Matrix (Fin m) (Fin n) F) (i : Fin m) : (rowPoly C
    i).natDegree < n := natDegree_colPoly_lt hn Cᵀ i
/-- Row-polynomial decomposition `bivariateFromMatrix C = ∑ i, C (X ^ i) * (rowPoly C i).map C`. -/
theorem bivariateFromMatrix_eq_sum_rowPoly (C : Matrix (Fin m) (Fin n) F) : bivariateFromMatrix C =
    ∑ i : Fin m, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (rowPoly C i).map Polynomial.C := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [rowPoly, Polynomial.map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ← mul_assoc, ←
      Polynomial.C_mul, mul_comm (Polynomial.X ^ (i : ℕ)) (Polynomial.C (C i j))]
/-- Column-polynomial decomposition `bivariateFromMatrix C = ∑ j, C (colPoly C j) * Y ^ j`. -/
theorem bivariateFromMatrix_eq_sum_colPoly (C : Matrix (Fin m) (Fin n) F) : bivariateFromMatrix C =
    ∑ j : Fin n, Polynomial.C (colPoly C j) * Polynomial.X ^ (j : ℕ) := by
  rw [bivariateFromMatrix, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [colPoly, map_sum, Finset.sum_mul]
private lemma bivariateFromMatrix_eq_tensorSum_colPoly (C : Matrix (Fin m) (Fin n) F) :
    bivariateFromMatrix C = bivariateTensorSum (colPoly C) (fun j : Fin n ↦ Polynomial.X ^ (j : ℕ))
    := by
  rw [bivariateFromMatrix_eq_sum_colPoly, bivariateTensorSum_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.map_pow, Polynomial.map_X]
/-- Evaluating `phiOp F K (bivariateFromMatrix C)` at `(α, β)` expands to `∑ i, ∑ j, algebraMap F K
(C i j) * α ^ i * β ^ j`. -/
@[simp] theorem phiOp_bivariateFromMatrix {K : Type*} [Field K] [Algebra F K] (C : Matrix (Fin m)
    (Fin n) F) (α β : K) : phiOp F K (bivariateFromMatrix C) α β = ∑ i : Fin m, ∑ j : Fin n,
    algebraMap F K (C i j) * α ^ (i : ℕ) * β ^ (j : ℕ) := by
  rw [phiOp_apply, bivariateFromMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, map_pow, Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y]; simp [mul_assoc]
private lemma linearIndependent_colPoly_iff {r : ℕ} (A : Matrix (Fin m) (Fin r) F) :
    LinearIndependent F (colPoly A) ↔ LinearIndependent F Aᵀ.row := by
  simp only [Fintype.linearIndependent_iff]
  refine forall_congr' fun c ↦ imp_congr ⟨fun hc ↦ funext fun i ↦ ?_, fun hc ↦ ?_⟩ Iff.rfl
  · have hci : Polynomial.lcoeff F (i : ℕ) (∑ s, c s • colPoly A s) = 0 := by rw [hc, map_zero]
    rw [Finset.sum_apply, Pi.zero_apply]; simpa [map_sum, smul_eq_mul] using hci
  · ext k
    change Polynomial.lcoeff F k (∑ s, c s • colPoly A s) = 0; rw [map_sum]
    by_cases hk : k < m
    · have hck := congrFun hc ⟨k, hk⟩; rw [Finset.sum_apply, Pi.zero_apply] at hck; rw [← hck]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, colPoly,
          coeff_sum_C_mul_X_pow]
        simp only [hk, ↓reduceDIte]; rfl
    · exact Finset.sum_eq_zero fun s _ ↦ by
        rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, colPoly,
          coeff_sum_C_mul_X_pow]
        split_ifs; exact smul_zero _
private lemma bivariateFromMatrix_mul {r : ℕ} (A : Matrix (Fin m) (Fin r) F) (W : Matrix (Fin r)
    (Fin n) F) : bivariateFromMatrix (A * W) = bivariateTensorSum (colPoly A) (rowPoly W) := by
  simp only [bivariateFromMatrix, bivariateTensorSum_def, colPoly, rowPoly, Matrix.mul_apply,
    map_sum, Polynomial.map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ← mul_assoc,
        ← Polynomial.C_mul, mul_right_comm (Polynomial.C (A i s)), ← Polynomial.C_mul]
/-- Rank Decomposition (Existence): every `bivariateFromMatrix C` (`0 < m`, `0 < n`) admits
`F`-linearly independent `u, v : Fin C.rank → F[X]` of degrees `< m` and `< n` with
`bivariateFromMatrix C = bivariateTensorSum u v`. -/
theorem exists_linearIndependent_bivariateTensorSum_eq_rank (hm : 0 < m) (hn : 0 < n) (C : Matrix
    (Fin m) (Fin n) F) : ∃ u v : Fin C.rank → F[X], (∀ s : Fin C.rank, (u s).natDegree < m) ∧ (∀ s
    : Fin C.rank, (v s).natDegree < n) ∧ LinearIndependent F u ∧ LinearIndependent F v ∧
    bivariateFromMatrix C = bivariateTensorSum u v := by
  let S : Submodule F (Fin m → F) := Submodule.span F (Set.range C.col)
  let b := (Module.finBasis F S).reindex (finCongr C.rank_eq_finrank_span_cols.symm)
  let colMem : Fin n → S := fun j ↦ ⟨C.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let A : Matrix (Fin m) (Fin C.rank) F := Matrix.of fun i s ↦ (b s : Fin m → F) i
  let W : Matrix (Fin C.rank) (Fin n) F := Matrix.of fun s j ↦ b.repr (colMem j) s
  have hCAW : C = A * W := Matrix.ext fun i j ↦ by
    have hi := congrFun (congrArg Subtype.val (b.sum_repr (colMem j))) i
    rw [Submodule.coe_sum, Finset.sum_apply] at hi
    rw [show C i j = (colMem j : Fin m → F) i from rfl, ← hi, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [A, W, smul_eq_mul, mul_comm]
  have hW_lin : LinearIndependent F W.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← W.rank_eq_finrank_span_row,
      Fintype.card_fin]
    exact le_antisymm ((congrArg Matrix.rank hCAW).trans_le (Matrix.rank_mul_le_right A W))
      W.rank_le_height
  exact ⟨colPoly A, rowPoly W, natDegree_colPoly_lt hm A, natDegree_rowPoly_lt hn W,
    (linearIndependent_colPoly_iff A).mpr (b.linearIndependent.map' S.subtype S.ker_subtype),
    (linearIndependent_colPoly_iff Wᵀ).mpr hW_lin, (congrArg bivariateFromMatrix hCAW).trans
    (bivariateFromMatrix_mul A W)⟩
/-- Rank Decomposition (Uniqueness): if `bivariateFromMatrix C = bivariateTensorSum u v` where `u,
v : Fin r → F[X]` are `F`-linearly independent of degrees `< m` and `< n`, then `C.rank = r`. -/
theorem rank_eq_of_bivariateFromMatrix_eq_bivariateTensorSum {r : ℕ} {C : Matrix (Fin m) (Fin n) F}
    {u v : Fin r → F[X]} (hu_deg : ∀ s : Fin r, (u s).natDegree < m) (hv_deg : ∀ s : Fin r, (v
    s).natDegree < n) (hu_lin : LinearIndependent F u) (hv_lin : LinearIndependent F v) (heq :
    bivariateFromMatrix C = bivariateTensorSum u v) : C.rank = r := by
  have hcol : ∀ {d : ℕ} (w : Fin r → F[X]), (∀ s, (w s).natDegree < d) → w = colPoly (Matrix.of fun
    (i : Fin d) (s : Fin r) ↦ (w s).coeff (i : ℕ)) :=
    fun w hw ↦ funext fun s ↦ by
      ext k
      rw [colPoly, coeff_sum_C_mul_X_pow]; split_ifs with hk; · rfl
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hw s).trans_le (Nat.le_of_not_lt hk))
  let A : Matrix (Fin m) (Fin r) F := Matrix.of fun i s ↦ (u s).coeff (i : ℕ)
  let W : Matrix (Fin r) (Fin n) F := Matrix.of fun s j ↦ (v s).coeff (j : ℕ)
  have huA : u = colPoly A := hcol u hu_deg; have hvW : v = colPoly Wᵀ := hcol v hv_deg
  have hbm : bivariateFromMatrix C = bivariateFromMatrix (A * W) := by
    rw [heq, huA, hvW]; exact (bivariateFromMatrix_mul A W).symm
  have hCAW : C = A * W := Matrix.ext fun i j ↦ by
    simpa only [bivariateFromMatrix_eq_sum_colPoly, coeff_sum_C_mul_X_pow, Fin.is_lt, ↓reduceDIte,
      Fin.eta, coeff_colPoly] using
      congrArg (fun P : F[X][Y] ↦ (P.coeff (j : ℕ)).coeff (i : ℕ)) hbm
  have hArank : A.rank = r := by
    rw [← A.rank_transpose, ((linearIndependent_colPoly_iff A).mp (huA ▸ hu_lin)).rank_matrix,
      Fintype.card_fin]
  have hWlin := (linearIndependent_colPoly_iff Wᵀ).mp (hvW ▸ hv_lin)
  rw [Matrix.transpose_transpose] at hWlin; have hWrank : W.rank = r := by
    rw [hWlin.rank_matrix, Fintype.card_fin]
  have hle : (A * W).rank ≤ r := (Matrix.rank_mul_le_left A W).trans_eq hArank
  have hge := Matrix.rank_mul_ge A W; rw [hArank, hWrank, Fintype.card_fin] at hge; rw [hCAW]; omega
private lemma eq_bivariateFromMatrix_of_coeff_repr {χ : Fin m → F[X]} {ψ : Fin n → F[X]} {φ :
    F[X][Y]} (hχ : φ = ∑ i : Fin m, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ i).map Polynomial.C)
    (hψ : φ = ∑ j : Fin n, Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ)) : ∃ C : Matrix (Fin m) (Fin
    n) F, φ = bivariateFromMatrix C ∧ χ = rowPoly C ∧ ψ = colPoly C := by
  let C : Matrix (Fin m) (Fin n) F := Matrix.of fun i j ↦ (χ i).coeff (j : ℕ)
  have hφ_coeff : ∀ k : ℕ,
      φ.coeff k = ∑ i : Fin m, Polynomial.C ((χ i).coeff k) * Polynomial.X ^ (i : ℕ) := fun k ↦ by
    change Polynomial.lcoeff F[X] k φ = _; rw [hχ, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  have hψ_eq : ψ = colPoly C := funext fun j ↦ by
    have hj : φ.coeff (j : ℕ) = ψ j := by
      rw [hψ, coeff_sum_C_mul_X_pow]; simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [← hj, hφ_coeff]; rfl
  have hχ_eq : χ = rowPoly C := funext fun i ↦ by
    ext k
    rw [rowPoly, coeff_sum_C_mul_X_pow]; split_ifs with hk; · rfl
    have hk0 : φ.coeff k = 0 := by rw [hψ, coeff_sum_C_mul_X_pow]; split_ifs; rfl
    have hci : (φ.coeff k).coeff (i : ℕ) = 0 := by rw [hk0, Polynomial.coeff_zero]
    rw [hφ_coeff k, coeff_sum_C_mul_X_pow] at hci
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using hci
  exact ⟨C, hψ.trans (hψ_eq ▸ (bivariateFromMatrix_eq_sum_colPoly C).symm), hχ_eq, hψ_eq⟩
/-- Any bivariate polynomial represented simultaneously as `∑ i : Fin m, C (X ^ i) * (χ i).map C`
and `∑ j : Fin n, C (ψ j) * Y ^ j` (`0 < m`, `0 < n`) satisfies `(χ i).natDegree < n` and `(ψ
j).natDegree < m`. -/
theorem natDegree_lt_of_bivariate_coeff_repr (hm : 0 < m) (hn : 0 < n) {χ : Fin m → F[X]} {ψ : Fin
    n → F[X]} {φ : F[X][Y]} (hχ : φ = ∑ i : Fin m, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ
    i).map Polynomial.C) (hψ : φ = ∑ j : Fin n, Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ)) : (∀ i
    : Fin m, (χ i).natDegree < n) ∧ (∀ j : Fin n, (ψ j).natDegree < m) := by
  rcases eq_bivariateFromMatrix_of_coeff_repr hχ hψ with ⟨C, _, rfl, rfl⟩; exact
    ⟨natDegree_rowPoly_lt hn C, natDegree_colPoly_lt hm C⟩
end BivariateMatrix

private lemma aevalAeval_map_C_eq_aeval {F K : Type*} [Field F] [Field K] [Algebra F K] (α β : K)
    (v : F[X]) : Polynomial.aevalAeval α β (v.map Polynomial.C) = Polynomial.aeval β v := by
  rw [← Polynomial.Bivariate.swap_C, Polynomial.Bivariate.aevalAeval_swap,
    Polynomial.aevalAeval_C]
/-- Evaluating a rank-1 bivariate polynomial `φ = C u₁ * v₁.map C` at `(α, β)` equals
`Polynomial.aeval α u₁ * Polynomial.aeval β v₁`. -/
@[simp] theorem phiOp_C_mul_map_C {F K : Type*} [Field F] [Field K] [Algebra F K] (u₁ v₁ : F[X])
    (α β : K) : phiOp F K (Polynomial.C u₁ * v₁.map Polynomial.C) α β =
      Polynomial.aeval α u₁ * Polynomial.aeval β v₁ := by
  rw [phiOp_apply, map_mul, Polynomial.aevalAeval_C, aevalAeval_map_C_eq_aeval]

section FieldCriteria
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
private lemma aeval_mem_frobeniusPow {m : ℕ} {α : K} (hα : α ∈ IntermediateField.frobeniusPow F K
    m) (p : F[X]) : Polynomial.aeval α p ∈ IntermediateField.frobeniusPow F K m :=
  let E := IntermediateField.frobeniusPow F K m
  (Polynomial.aeval_algHom_apply E.val (⟨α, hα⟩ : E) p).symm ▸ (Polynomial.aeval (⟨α, hα⟩ : E) p).2
private lemma pow_natCard_pow_mod_of_mem_frobeniusPow {m : ℕ} {α : K} (hα : α ∈
    IntermediateField.frobeniusPow F K m) (t : ℕ) : α ^ Nat.card F ^ t = α ^ Nat.card F ^ (t % m)
    := by
  have hfix : α ^ Nat.card F ^ m = α := IntermediateField.mem_frobeniusPow.mp hα
  have hmul : ∀ k : ℕ, α ^ Nat.card F ^ (m * k) = α := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hfix]
  conv_lhs => rw [(Nat.div_add_mod t m).symm, pow_add, pow_mul, hmul (t / m)]
/-- **Remark 3.15 (Order Bounds for Rank-1 $\phi$-Products)**: for `1 < m`, `1 < n`,
`φ = C u₁ * v₁.map C`, `α ∈ frobeniusPow F K m`, and `β ∈ frobeniusPow F K n`, the multiplicative
order of `phiOp F K φ α β` satisfies `orderOf (phiOp F K φ α β) ≤ (q ^ m - 1) * (q ^ n - 1)` and
`(q ^ m - 1) * (q ^ n - 1) < q ^ (m * n) - 1` (with `q = Nat.card F`). -/
theorem orderOf_phiOp_rank_one_le {m n : ℕ} (hm : 1 < m) (hn : 1 < n) {u₁ v₁ : F[X]}
    {φ : F[X][Y]} (hφ : φ = Polynomial.C u₁ * v₁.map Polynomial.C) {α β : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m)
    (hβ : β ∈ IntermediateField.frobeniusPow F K n) :
    orderOf (phiOp F K φ α β) ≤ (Nat.card F ^ m - 1) * (Nat.card F ^ n - 1) ∧
      (Nat.card F ^ m - 1) * (Nat.card F ^ n - 1) < Nat.card F ^ (m * n) - 1 := by
  set q := Nat.card F; have hq : 2 ≤ q := Finite.one_lt_card
  have hq4 : ∀ {d : ℕ}, 1 < d → 4 ≤ q ^ d := fun hd ↦ (by decide : 4 ≤ 2 ^ 2).trans
    ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hd))
  have hqm := hq4 hm; have hqn := hq4 hn; have hmn : q ^ m * q ^ n ≤ q ^ (m * n) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hprod_lt : (q ^ m - 1) * (q ^ n - 1) < q ^ (m * n) - 1 := by
    have : (q ^ m - 1) * (q ^ n - 1) + 1 < q ^ m * q ^ n := by
      zify [show 1 ≤ q ^ m by omega, show 1 ≤ q ^ n by omega]; nlinarith
    omega
  rw [hφ, phiOp_C_mul_map_C]; set x := Polynomial.aeval α u₁; set y := Polynomial.aeval β v₁
  refine ⟨?_, hprod_lt⟩
  by_cases hxy0 : x * y = 0
  · rw [hxy0, orderOf_zero]; exact Nat.zero_le _
  · have hord : ∀ {d : ℕ} {z : K}, 1 < d → z ≠ 0 → z ∈ IntermediateField.frobeniusPow F K d →
        0 < orderOf z ∧ orderOf z ≤ q ^ d - 1 := fun {d} {z} hd hzne hz ↦ by
      have hqd := hq4 hd; have hzpow : z ^ (q ^ d - 1) = 1 := mul_right_cancel₀ hzne <| by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q ^ d)]
        exact IntermediateField.mem_frobeniusPow.mp hz
      exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q ^ d - 1, by omega, hzpow⟩),
        Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hzpow)⟩
    obtain ⟨hox_pos, hox_le⟩ := hord hm (left_ne_zero_of_mul hxy0) (aeval_mem_frobeniusPow hα u₁)
    obtain ⟨hoy_pos, hoy_le⟩ := hord hn (right_ne_zero_of_mul hxy0) (aeval_mem_frobeniusPow hβ v₁)
    have hxy_L : (x * y) ^ Nat.lcm (orderOf x) (orderOf y) = 1 := by
      rw [mul_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
        orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), one_mul]
    have hoxy_le := Nat.le_of_dvd (Nat.lcm_pos hox_pos hoy_pos) (orderOf_dvd_of_pow_eq_one hxy_L)
    exact hoxy_le.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hox_le hoy_le))
/-- **Remark 3.15 (Strict Order Bound for Rank-1 $\phi$-Products)**: for `1 < m`, `1 < n`,
`φ = C u₁ * v₁.map C`, `α ∈ frobeniusPow F K m`, and `β ∈ frobeniusPow F K n`,
`orderOf (phiOp F K φ α β) < Nat.card F ^ (m * n) - 1`. -/
theorem orderOf_phiOp_rank_one_lt {m n : ℕ} (hm : 1 < m) (hn : 1 < n) {u₁ v₁ : F[X]}
    {φ : F[X][Y]} (hφ : φ = Polynomial.C u₁ * v₁.map Polynomial.C) {α β : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m)
    (hβ : β ∈ IntermediateField.frobeniusPow F K n) :
    orderOf (phiOp F K φ α β) < Nat.card F ^ (m * n) - 1 :=
  let h := orderOf_phiOp_rank_one_le hm hn hφ hα hβ
  h.1.trans_lt h.2
/-- Multiplicative Order Bound for Rank-$1$ $\phi$-Products: for `1 < m`, `1 < n`, any `u₁, v₁ :
F[X]`, and any `α ∈ frobeniusPow F K m`, `β ∈ frobeniusPow F K n`, the multiplicative order of
`aeval α u₁ * aeval β v₁` is strictly less than `Nat.card F ^ (m * n) - 1`. -/
theorem orderOf_rank_one_phiOp_lt {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (u₁ v₁ : F[X]) {α β : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m)
    (hβ : β ∈ IntermediateField.frobeniusPow F K n) :
    orderOf (Polynomial.aeval α u₁ * Polynomial.aeval β v₁) < Nat.card F ^ (m * n) - 1 := by
  simpa [phiOp_C_mul_map_C] using orderOf_phiOp_rank_one_lt hm hn rfl hα hβ
private lemma satisfiesCCFor_iff_conjugates [Algebra.IsAlgebraic F K] {op : K → K → K} {m n : ℕ}
    (hcop : Nat.Coprime m n) {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈
    primitiveElements F K n) : SatisfiesConjugateCancellationFor F K op m n α β ↔ (∀ (k : ℤ) (i j :
    ℕ), op (α ^ Nat.card F ^ i) (β ^ Nat.card F ^ j) = op (frobZPow F K k (α ^ Nat.card F ^ i)) (β
    ^ Nat.card F ^ j) → α ^ Nat.card F ^ i = frobZPow F K k (α ^ Nat.card F ^ i)) ∧ (∀ (k : ℤ) (i j
    : ℕ), op (α ^ Nat.card F ^ i) (β ^ Nat.card F ^ j) = op (α ^ Nat.card F ^ i) (frobZPow F K k (β
    ^ Nat.card F ^ j)) → β ^ Nat.card F ^ j = frobZPow F K k (β ^ Nat.card F ^ j)) := by
  rw [satisfiesConjugateCancellationFor_def, satisfiesConjugateCancellation_iff_orig F K _ _ _
    hcop, satisfiesOrigConjugateCancellation_def]
  have hmem : ∀ {d : ℕ} {γ : K}, γ ∈ primitiveElements F K d → ∀ t : ℕ, γ ^ Nat.card F ^ t ∈
    primitiveSlice F K (Set.range fun u : ℕ ↦ γ ^ Nat.card F ^ u) d := fun hγ t ↦
    mem_primitiveSlice.mpr ⟨⟨t, rfl⟩, (isFrobeniusInvariant_primitiveElements F K
    _).pow_natCard_pow hγ t⟩
  refine ⟨fun h ↦ ⟨fun k i j ↦ (h k (hmem hα i) (hmem hβ j)).1, fun k i j ↦ (h k (hmem hα i) (hmem
    hβ j)).2⟩, fun ⟨h1, h2⟩ k α' hα' β' hβ' ↦ ?_⟩
  rcases (mem_primitiveSlice.mp hα').1 with ⟨i, rfl⟩
  rcases (mem_primitiveSlice.mp hβ').1 with ⟨j, rfl⟩; exact ⟨h1 k i j, h2 k i j⟩
end FieldCriteria

section AlgClosedCriteria
variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]
private lemma linearIndependent_aeval_of_primitiveElements {r d : ℕ} (hd : 0 < d) {w : Fin r →
    F[X]} (hw_deg : ∀ s, (w s).natDegree < d) (hw_lin : LinearIndependent F w) {α : K} (hα : α ∈
    primitiveElements F K d) : LinearIndependent F (fun s : Fin r ↦ Polynomial.aeval α (w s)) :=
  Fintype.linearIndependent_iff.mpr fun c hc ↦ Fintype.linearIndependent_iff.mp hw_lin c <| by
    by_contra hne
    have haev : Polynomial.aeval α (∑ s, c s • w s) = 0 := by
      simpa [map_sum, Algebra.smul_def] using hc
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F α haev) hne
    have hlt := natDegree_sum_lt Finset.univ (fun s ↦ c s • w s) hd fun s _ ↦
      (Polynomial.natDegree_smul_le _ _).trans_lt (hw_deg s)
    have := (mem_primitiveElements_iff_natDegree_minpoly d α).mp hα; omega
/-- If `Nat.Coprime m n` (`0 < m`, `0 < n`), `β ∈ primitiveElements F K n`, and `v : Fin r → F[X]`
is `F`-linearly independent with `(v s).natDegree < n` for all `s`, then `aeval β (v s)` is
linearly independent over `IntermediateField.frobeniusPow F K m`. -/
theorem linearIndependent_aeval_frobeniusPow_of_coprime {r m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop
    : Nat.Coprime m n) {v : Fin r → F[X]} (hv_deg : ∀ s : Fin r, (v s).natDegree < n) (hv_lin :
    LinearIndependent F v) {β : K} (hβ : β ∈ primitiveElements F K n) : LinearIndependent
    ↥(IntermediateField.frobeniusPow F K m) (fun s : Fin r ↦ Polynomial.aeval β (v s)) := by
  set E := IntermediateField.frobeniusPow F K m
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hm
  have hdegβ := (mem_primitiveElements_iff_natDegree_minpoly n β).mp hβ
  have hdegEβ : (minpoly E β).natDegree = n := by
    rw [IntermediateField.natDegree_minpoly_of_coprime E (Algebra.IsAlgebraic.isAlgebraic β)
      (by rw [finrank_frobeniusPow_eq hm, hdegβ]; exact hcop), hdegβ]
  rw [Fintype.linearIndependent_iff]; intro c hc
  let P : E[X] := ∑ s : Fin r, Polynomial.C (c s) * (v s).map (algebraMap F E)
  have haevalP : Polynomial.aeval β P = 0 := by
    rw [← hc, map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_def, Polynomial.eval₂_map, ←
        IsScalarTower.algebraMap_eq F E K, ← Polynomial.aeval_def, Algebra.smul_def]
  have hP0 : P = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd E β haevalP) hne
    have hlt : P.natDegree < n := natDegree_sum_lt _ _ hn fun s _ ↦
      Polynomial.natDegree_mul_le.trans_lt (by simp [hv_deg s])
    omega
  let B := Module.finBasis F E
  have hcoord0 : ∀ b : Fin (Module.finrank F E), ∀ s : Fin r, B.coord b (c s) = 0 := fun b ↦
    Fintype.linearIndependent_iff.mp hv_lin (fun s ↦ B.coord b (c s)) <| by
      ext j
      change Polynomial.lcoeff F j (∑ s : Fin r, B.coord b (c s) • v s) = 0
      have hPj : ∑ s : Fin r, (v s).coeff j • c s = 0 := by
        have h0 : Polynomial.lcoeff E j P = 0 := by rw [hP0, map_zero]
        rw [← h0, map_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map,
            Algebra.smul_def, mul_comm]
      have hb0 := congrArg (B.coord b) hPj; rw [map_sum, map_zero] at hb0
      rw [map_sum, ← hb0]; exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_eq_mul, mul_comm]
  exact fun s ↦ (B.sum_repr (c s)).symm.trans <|
    Finset.sum_eq_zero fun b _ ↦ by change B.coord b (c s) • B b = 0; rw [hcoord0 b s, zero_smul]
private lemma adjoin_range_aeval_pow_natCard_pow_iff {ι : Type*} {m : ℕ} (hm : 0 < m) (u : ι →
    F[X]) {α : K} (hα : α ∈ IntermediateField.frobeniusPow F K m) (i : ℕ) :
    IntermediateField.adjoin F (Set.range fun s : ι ↦ Polynomial.aeval (α ^ Nat.card F ^ i) (u s))
    = IntermediateField.frobeniusPow F K m ↔ IntermediateField.adjoin F (Set.range fun s : ι ↦
    Polynomial.aeval α (u s)) = IntermediateField.frobeniusPow F K m := by
  have hαi := (isFrobeniusInvariant_frobeniusPow F K m).pow_natCard_pow hα i
  rw [adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hm (fun s ↦ aeval_mem_frobeniusPow hαi (u
    s)), adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hm (fun s ↦ aeval_mem_frobeniusPow hα (u
    s))]
  refine forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun s ↦
    not_congr ?_
  let σ : K ≃ₐ[F] K := frobZPow F K (i : ℤ)
  have haev : Polynomial.aeval (α ^ Nat.card F ^ i) (u s) = σ (Polynomial.aeval α (u s)) := by
    rw [← frobZPow_natCast F K i α]; exact Polynomial.aeval_algHom_apply σ.toAlgHom α (u s)
  rw [haev, ← map_pow, σ.injective.eq_iff]
private lemma forall_conjugate_left_bivariateTensorSum_iff {r m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {u v : Fin r → F[X]} (hv_deg : ∀ s, (v s).natDegree < n) (hv_lin :
    LinearIndependent F v) {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements
    F K n) : (∀ (k : ℤ) (i j : ℕ), phiOp F K (bivariateTensorSum u v) (α ^ Nat.card F ^ i) (β ^
    Nat.card F ^ j) = phiOp F K (bivariateTensorSum u v) (frobZPow F K k (α ^ Nat.card F ^ i)) (β ^
    Nat.card F ^ j) → α ^ Nat.card F ^ i = frobZPow F K k (α ^ Nat.card F ^ i)) ↔
    IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
    IntermediateField.frobeniusPow F K m := by
  refine ⟨fun h ↦ (forall_phiOp_frobZPow_left_imp_iff hm hα
    (linearIndependent_aeval_frobeniusPow_of_coprime hm hn hcop hv_deg hv_lin hβ)).mp
      fun k hk ↦ by simpa using h k 0 0 (by simpa using hk),
    fun hadj k i j ↦ (forall_phiOp_frobZPow_left_imp_iff hm
      ((isFrobeniusInvariant_primitiveElements F K m).pow_natCard_pow hα i)
      (linearIndependent_aeval_frobeniusPow_of_coprime hm hn hcop hv_deg hv_lin
        ((isFrobeniusInvariant_primitiveElements F K n).pow_natCard_pow hβ j))).mpr
      ((adjoin_range_aeval_pow_natCard_pow_iff hm u (mem_primitiveElements.mp hα).1 i).mpr hadj) k⟩
/-- Subfield-Generation Criterion for Tensor-Sum $\phi$-Products (Pointwise Form). -/
theorem satisfiesConjugateCancellationFor_bivariateTensorSum_iff {r m n : ℕ} (hm : 0 < m) (hn : 0 <
    n) (hcop : Nat.Coprime m n) {u v : Fin r → F[X]} (hu_deg : ∀ s : Fin r, (u s).natDegree < m)
    (hv_deg : ∀ s : Fin r, (v s).natDegree < n) (hu_lin : LinearIndependent F u) (hv_lin :
    LinearIndependent F v) {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements
    F K n) : SatisfiesConjugateCancellationFor F K (phiOp F K (bivariateTensorSum u v)) m n α β ↔
    IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
    IntermediateField.frobeniusPow F K m ∧ IntermediateField.adjoin F (Set.range fun s : Fin r ↦
    Polynomial.aeval β (v s)) = IntermediateField.frobeniusPow F K n := by
  have hswap : ∀ x y : K, phiOp F K (bivariateTensorSum u v) x y = phiOp F K (bivariateTensorSum v
    u) y x :=
    fun _ _ ↦ by simp_rw [phiOp_bivariateTensorSum, mul_comm]
  rw [satisfiesCCFor_iff_conjugates hcop hα hβ, ← forall_conjugate_left_bivariateTensorSum_iff hm
    hn hcop hv_deg hv_lin hα hβ, ← forall_conjugate_left_bivariateTensorSum_iff hn hm hcop.symm
    hu_deg hu_lin hβ hα]
  exact and_congr_right' ⟨fun h k j i heq ↦ h k i j (by rwa [hswap, hswap]), fun h k i j heq ↦ h k
    j i (by rwa [← hswap, ← hswap])⟩
/-- Subfield-Generation Criterion for Tensor-Sum $\phi$-Products (Slice Form). -/
theorem satisfiesConjugateCancellation_bivariateTensorSum_iff {A B : Set K} (hA :
    IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B) {r m n : ℕ} (hm : 0 < m) (hn : 0
    < n) (hcop : Nat.Coprime m n) {u v : Fin r → F[X]} (hu_deg : ∀ s : Fin r, (u s).natDegree < m)
    (hv_deg : ∀ s : Fin r, (v s).natDegree < n) (hu_lin : LinearIndependent F u) (hv_lin :
    LinearIndependent F v) : SatisfiesConjugateCancellation F K A B (phiOp F K (bivariateTensorSum
    u v)) m n ↔ ∀ ⦃α : K⦄, α ∈ primitiveSlice F K A m → ∀ ⦃β : K⦄, β ∈ primitiveSlice F K B n →
    IntermediateField.adjoin F (Set.range fun s : Fin r ↦ Polynomial.aeval α (u s)) =
    IntermediateField.frobeniusPow F K m ∧ IntermediateField.adjoin F (Set.range fun s : Fin r ↦
    Polynomial.aeval β (v s)) = IntermediateField.frobeniusPow F K n := by
  rw [satisfiesConjugateCancellation_iff_for hA hB]
  exact forall₂_congr fun _ hα ↦ forall₂_congr fun _ hβ ↦
    satisfiesConjugateCancellationFor_bivariateTensorSum_iff hm hn hcop hu_deg hv_deg hu_lin hv_lin
    (mem_primitiveSlice.mp hα).2 (mem_primitiveSlice.mp hβ).2
/-- Row/Column Coefficient-Polynomial Criterion for `bivariateFromMatrix C`. -/
theorem satisfiesConjugateCancellationFor_bivariateFromMatrix_iff {m n : ℕ} (hm : 0 < m) (hn : 0 <
    n) (hcop : Nat.Coprime m n) (C : Matrix (Fin m) (Fin n) F) {α β : K} (hα : α ∈
    primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) : SatisfiesConjugateCancellationFor
    F K (phiOp F K (bivariateFromMatrix C)) m n α β ↔ IntermediateField.adjoin F (Set.range fun j :
    Fin n ↦ Polynomial.aeval α (colPoly C j)) = IntermediateField.frobeniusPow F K m ∧
    IntermediateField.adjoin F (Set.range fun i : Fin m ↦ Polynomial.aeval β (rowPoly C i)) =
    IntermediateField.frobeniusPow F K n := by
  have hχ_t := (bivariateFromMatrix_eq_sum_rowPoly C).trans (bivariateTensorSum_def _ _).symm
  have hψ_t := bivariateFromMatrix_eq_tensorSum_colPoly C
  have hpow_deg : ∀ {d : ℕ} (k : Fin d), ((Polynomial.X : F[X]) ^ (k : ℕ)).natDegree < d := fun k ↦
    (Polynomial.natDegree_X_pow _).trans_lt k.2
  have hswap : ∀ x y : K, phiOp F K (bivariateFromMatrix C) x y = phiOp F K (bivariateTensorSum
    (rowPoly C) (fun i : Fin m ↦ Polynomial.X ^ (i : ℕ))) y x :=
    fun _ _ ↦ by simp_rw [hχ_t, phiOp_bivariateTensorSum, mul_comm]
  rw [satisfiesCCFor_iff_conjugates hcop hα hβ, ← forall_conjugate_left_bivariateTensorSum_iff hm
    hn hcop hpow_deg (linearIndependent_X_pow n) hα hβ (u := colPoly C), ←
    forall_conjugate_left_bivariateTensorSum_iff hn hm hcop.symm hpow_deg (linearIndependent_X_pow
    m) hβ hα (u := rowPoly C)]
  exact and_congr (by simp_rw [← hψ_t]) ⟨fun h k j i heq ↦ h k i j (by rwa [hswap, hswap]), fun h k
    i j heq ↦ h k j i (by rwa [← hswap, ← hswap])⟩
/-- Row/Column Coefficient-Polynomial Criterion (Pointwise Form). -/
theorem satisfiesConjugateCancellationFor_coeff_polys_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop
    : Nat.Coprime m n) {χ : Fin m → F[X]} {ψ : Fin n → F[X]} {φ : F[X][Y]} (hχ : φ = ∑ i : Fin m,
    Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ i).map Polynomial.C) (hψ : φ = ∑ j : Fin n,
    Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ)) {α β : K} (hα : α ∈ primitiveElements F K m) (hβ :
    β ∈ primitiveElements F K n) : SatisfiesConjugateCancellationFor F K (phiOp F K φ) m n α β ↔
    IntermediateField.adjoin F (Set.range fun j : Fin n ↦ Polynomial.aeval α (ψ j)) =
    IntermediateField.frobeniusPow F K m ∧ IntermediateField.adjoin F (Set.range fun i : Fin m ↦
    Polynomial.aeval β (χ i)) = IntermediateField.frobeniusPow F K n := by
  rcases eq_bivariateFromMatrix_of_coeff_repr hχ hψ with ⟨C, rfl, rfl, rfl⟩
  exact satisfiesConjugateCancellationFor_bivariateFromMatrix_iff hm hn hcop C hα hβ
private lemma exists_root_mem_primitiveElements_and_minpoly_eq {m : ℕ} (hm : 0 < m) {f : F[X]}
    (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = m) : ∃ α : K, α ∈
    primitiveElements F K m ∧ minpoly F α = f := by
  have hdeg_ne : (f.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap F K).injective,
      Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]; exact_mod_cast hm.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root _ hdeg_ne
  have haeval : Polynomial.aeval α f = 0 := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hα_root
  have hmin : minpoly F α = f := (minpoly.eq_of_irreducible_of_monic hf_irr haeval hf_mon).symm
  exact ⟨α, (mem_primitiveElements_iff_natDegree_minpoly m α).mpr ((congrArg Polynomial.natDegree
    hmin).trans hf_deg), hmin⟩
private lemma composedProduct_eq_minpoly_of_op_mem_primitiveElements {m n : ℕ} (hm : 0 < m) (hn : 0
    < n) (hcop : Nat.Coprime m n) {op : K → K → K} (hop : IsDiamondProduct F K Set.univ Set.univ
    op) {α β : K} (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) (hγ : op α
    β ∈ primitiveElements F K (m * n)) : composedProduct F K op (minpoly F α) (minpoly F β) =
    minpoly F (op α β) := by
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [map_composedProduct_minpoly (isFrobeniusInvariant_univ F K) (isFrobeniusInvariant_univ F K)
    hop hm hn (Set.mem_univ α) (Set.mem_univ β) hα hβ]
  set γ := op α β; have hmn := Nat.mul_pos hm hn
  have hmon_map : ((minpoly F γ).map (algebraMap F K)).Monic := (minpoly.monic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) γ).isIntegral).map (algebraMap F K)
  have hsplit : ((minpoly F γ).map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hγ_prod : ((minpoly F γ).map (algebraMap F K)) =
      ∏ t : Fin (m * n), (Polynomial.X - Polynomial.C (γ ^ Nat.card F ^ (t : ℕ))) := by
    conv_lhs => rw [hsplit.eq_prod_roots, hmon_map.leadingCoeff, Polynomial.C_1, one_mul]
    rw [roots_minpoly_of_mem_primitiveElements hmn hγ, Multiset.map_map, ←
      Finset.prod_eq_multiset_prod, ← Fin.prod_univ_eq_prod_range]; rfl
  let e : Fin (m * n) → Fin m × Fin n := fun t ↦ (⟨(t : ℕ) % m, Nat.mod_lt _ hm⟩, ⟨(t : ℕ) % n,
    Nat.mod_lt _ hn⟩)
  have he_inj : Function.Injective e := fun t₁ t₂ ht ↦ by
    have hmn_eq := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg (fun p : Fin m × Fin n ↦
      (p.1 : ℕ)) ht, congrArg (fun p : Fin m × Fin n ↦ (p.2 : ℕ)) ht⟩
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] using hmn_eq)
  let eqv := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨he_inj, by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩)
  simp_rw [← Fin.prod_univ_eq_prod_range]; rw [← Fintype.prod_prod_type (fun p : Fin m × Fin n ↦
    Polynomial.X - Polynomial.C (op (α ^ Nat.card F ^ (p.1 : ℕ)) (β ^ Nat.card F ^ (p.2 : ℕ)))),
    hγ_prod, ← eqv.prod_comp]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [hop.pow_natCard_pow (isFrobeniusInvariant_univ F K) (isFrobeniusInvariant_univ F K)
    (Set.mem_univ α) (Set.mem_univ β) (t : ℕ), pow_natCard_pow_mod_of_mem_frobeniusPow
    (mem_primitiveElements.mp hα).1 (t : ℕ), pow_natCard_pow_mod_of_mem_frobeniusPow
    (mem_primitiveElements.mp hβ).1 (t : ℕ)]; rfl
private lemma adjoin_colPoly_eq_of_phiOp_mem_primitiveElements {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (N : Matrix (Fin d) (Fin e) F) {x y : K} (hx : x ∈ IntermediateField.frobeniusPow F K d) (hy :
    y ∈ IntermediateField.frobeniusPow F K e) (hprim : phiOp F K (bivariateFromMatrix N) x y ∈
    primitiveElements F K (d * e)) : IntermediateField.adjoin F (Set.range fun j : Fin e ↦
    Polynomial.aeval x (colPoly N j)) = IntermediateField.frobeniusPow F K d := by
  rw [adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hd (fun j ↦ aeval_mem_frobeniusPow hx
    (colPoly N j))]
  intro p hp hpd; by_contra hall; push Not at hall
  have hde_pos := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos) he
  have hde_lt := Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hd hp.one_lt) he
  have hγ_de : phiOp F K (bivariateFromMatrix N) x y ∈
      IntermediateField.frobeniusPow F K ((d / p) * e) := by
    rw [bivariateFromMatrix_eq_tensorSum_colPoly, phiOp_bivariateTensorSum]
    refine sum_mem fun j _ ↦ ?_; rw [map_pow, Polynomial.aeval_X]
    exact mul_mem (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_right (d / p) e)
      (IntermediateField.mem_frobeniusPow.mpr (hall j))) (pow_mem
      (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left e (d / p)) hy) _)
  have hfd := finiteDimensional_frobeniusPow_of_pos F K hde_pos
  have hle : IntermediateField.frobeniusPow F K (d * e) ≤ IntermediateField.frobeniusPow F K ((d /
    p) * e) := (mem_primitiveElements.mp hprim).2 ▸ IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr hγ_de)
  have hfr := (finrank_le_of_intermediateField_le hle).trans_eq (finrank_frobeniusPow_eq hde_pos)
  rw [finrank_frobeniusPow_eq (Nat.mul_pos hd he)] at hfr; omega
/-- Universality of Bounded-Degree Coprime $\phi$-Products: for coprime `0 < m`, `0 < n` and monic
irreducible `f, g, h : F[X]` of degrees `m`, `n`, and `m * n`, there exists `C` with
`composedProduct F K (phiOp F K (bivariateFromMatrix C)) f g = h` and conjugate cancellation on all
roots of `f` and `g`. -/
theorem exists_phi_composedProduct_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    {f g h : F[X]} (hf_mon : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = m) (hg_mon :
    g.Monic) (hg_irr : Irreducible g) (hg_deg : g.natDegree = n) (hh_mon : h.Monic) (hh_irr :
    Irreducible h) (hh_deg : h.natDegree = m * n) : ∃ C : Matrix (Fin m) (Fin n) F, composedProduct
    F K (phiOp F K (bivariateFromMatrix C)) f g = h ∧ ∀ α ∈ (f.map (algebraMap F K)).roots, ∀ β ∈
    (g.map (algebraMap F K)).roots, SatisfiesConjugateCancellationFor F K (phiOp F K
    (bivariateFromMatrix C)) m n α β := by
  have hmn := Nat.mul_pos hm hn
  obtain ⟨α, hα, hminα⟩ :=
    exists_root_mem_primitiveElements_and_minpoly_eq (K := K) hm hf_mon hf_irr hf_deg
  obtain ⟨β, hβ, hminβ⟩ :=
    exists_root_mem_primitiveElements_and_minpoly_eq (K := K) hn hg_mon hg_irr hg_deg
  obtain ⟨γ, hγ, hminγ⟩ :=
    exists_root_mem_primitiveElements_and_minpoly_eq (K := K) hmn hh_mon hh_irr hh_deg
  let E := IntermediateField.frobeniusPow F K (m * n)
  have hfdE := finiteDimensional_frobeniusPow_of_pos F K hmn; have hαE :=
    IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_right m n) (mem_primitiveElements.mp hα).1
  have hβE := IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left n m) (mem_primitiveElements.mp
    hβ).1
  let T : Matrix (Fin m) (Fin n) F →ₗ[F] E :=
    { toFun := fun M ↦ ⟨phiOp F K (bivariateFromMatrix M) α β, by
        rw [phiOp_bivariateFromMatrix]; exact sum_mem fun _ _ ↦ sum_mem fun _ _ ↦ mul_mem (mul_mem
          (IntermediateField.algebraMap_mem _ _) (pow_mem hαE _)) (pow_mem hβE _)⟩
      map_add' := fun A B ↦ Subtype.ext <| by
        simp [phiOp_bivariateFromMatrix, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ Subtype.ext <| by
        simp [phiOp_bivariateFromMatrix, Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  have hli_β := linearIndependent_aeval_frobeniusPow_of_coprime hm hn hcop (fun j : Fin n ↦
    (Polynomial.natDegree_X_pow _).trans_lt j.2) (linearIndependent_X_pow n) hβ
  have hli_α := linearIndependent_aeval_of_primitiveElements hm (fun i : Fin m ↦
    (Polynomial.natDegree_X_pow _).trans_lt i.2) (linearIndependent_X_pow m) hα
  have hinjT : Function.Injective T := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun N hN ↦
    Matrix.ext fun i j ↦ by
      have hval : phiOp F K (bivariateFromMatrix N) α β = 0 := congrArg Subtype.val hN
      rw [bivariateFromMatrix_eq_tensorSum_colPoly, phiOp_bivariateTensorSum] at hval
      let d : Fin n → ↥(IntermediateField.frobeniusPow F K m) := fun j' ↦ ⟨Polynomial.aeval α
        (colPoly N j'), aeval_mem_frobeniusPow (mem_primitiveElements.mp hα).1 _⟩
      have hd0 : ∑ j' : Fin n, d j' • Polynomial.aeval β ((Polynomial.X : F[X]) ^ (j' : ℕ)) = 0 :=
        by simpa [d, Algebra.smul_def] using hval
      have hdj : Polynomial.aeval α (colPoly N j) = 0 := congrArg Subtype.val
        (Fintype.linearIndependent_iff.mp hli_β d hd0 j)
      exact Fintype.linearIndependent_iff.mp hli_α (fun i' ↦ N i' j) (by simpa [colPoly, map_sum,
        Algebra.smul_def] using hdj) i
  have hrngT : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq <|
    (LinearMap.finrank_range_of_inj hinjT).trans (by rw [Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one, finrank_frobeniusPow_eq hmn])
  obtain ⟨M, hM⟩ := LinearMap.mem_range.mp (hrngT.symm ▸ Submodule.mem_top : (⟨γ,
    (mem_primitiveElements.mp hγ).1⟩ : E) ∈ _)
  have hphi_eq : phiOp F K (bivariateFromMatrix M) α β = γ := congrArg Subtype.val hM
  have hadj_col := adjoin_colPoly_eq_of_phiOp_mem_primitiveElements hm hn M
    (mem_primitiveElements.mp hα).1 (mem_primitiveElements.mp hβ).1 (hphi_eq.symm ▸ hγ)
  have hphi_tr : phiOp F K (bivariateFromMatrix Mᵀ) β α = γ := by
    rw [← hphi_eq, phiOp_bivariateFromMatrix, phiOp_bivariateFromMatrix, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp [Matrix.transpose_apply]; ring
  have hadj_row := adjoin_colPoly_eq_of_phiOp_mem_primitiveElements hn hm Mᵀ
    (mem_primitiveElements.mp hβ).1 (mem_primitiveElements.mp hα).1 (mul_comm m n ▸ hphi_tr.symm ▸
    hγ)
  refine ⟨M, ?_, fun α' hα' β' hβ' ↦ ?_⟩
  · have hcomp := composedProduct_eq_minpoly_of_op_mem_primitiveElements hm hn hcop
      (isDiamondProduct_phiOp F K Set.univ Set.univ (bivariateFromMatrix M)) hα hβ
      (hphi_eq.symm ▸ hγ)
    rwa [hminα, hminβ, hphi_eq, hminγ] at hcomp
  · rw [← hminα, roots_minpoly_of_mem_primitiveElements hm hα, Multiset.mem_map] at hα'
    rw [← hminβ, roots_minpoly_of_mem_primitiveElements hn hβ, Multiset.mem_map] at hβ'
    rcases hα' with ⟨u₀, _, rfl⟩; rcases hβ' with ⟨v₀, _, rfl⟩
    rw [satisfiesConjugateCancellationFor_bivariateFromMatrix_iff hm hn hcop M
      ((isFrobeniusInvariant_primitiveElements F K m).pow_natCard_pow hα u₀)
      ((isFrobeniusInvariant_primitiveElements F K n).pow_natCard_pow hβ v₀)]
    exact ⟨(adjoin_range_aeval_pow_natCard_pow_iff hm (colPoly M) (mem_primitiveElements.mp hα).1
      u₀).mpr hadj_col, (adjoin_range_aeval_pow_natCard_pow_iff hn (rowPoly M)
      (mem_primitiveElements.mp hβ).1 v₀).mpr hadj_row⟩
private lemma finiteDimensional_of_le_frobeniusPow {d : ℕ} (hd : 0 < d) {L : IntermediateField F K}
    (hLE : L ≤ IntermediateField.frobeniusPow F K d) : FiniteDimensional F L := by
  let E := IntermediateField.frobeniusPow F K d
  have hfdE : Module.Finite F ↥E.toSubalgebra.toSubmodule := finiteDimensional_frobeniusPow_of_pos
    F K hd
  exact Submodule.finiteDimensional_of_le (show L.toSubalgebra.toSubmodule ≤
    E.toSubalgebra.toSubmodule from hLE)
private lemma adjoin_range_eq_frobeniusPow_of_div_minFac_lt_finrank {ι : Type*} {d : ℕ} (hd : 1 <
    d) {z : ι → K} (hz : ∀ s : ι, z s ∈ IntermediateField.frobeniusPow F K d) (hlt : d / d.minFac <
    Module.finrank F ↥(IntermediateField.adjoin F (Set.range z))) : IntermediateField.adjoin F
    (Set.range z) = IntermediateField.frobeniusPow F K d := by
  have hd0 := Nat.zero_lt_of_lt hd; rw [adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd hd0 hz]
  intro p hp hpd; by_contra hall; push Not at hall
  have hdp_pos := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos
  have hfd_dp := finiteDimensional_frobeniusPow_of_pos F K hdp_pos
  have hle_dp : IntermediateField.adjoin F (Set.range z) ≤ IntermediateField.frobeniusPow F K (d /
    p) := IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun s ↦
    IntermediateField.mem_frobeniusPow.mpr (hall s))
  have hfin_le := (finrank_le_of_intermediateField_le hle_dp).trans_eq (finrank_frobeniusPow_eq
    hdp_pos)
  have hdiv_le := Nat.div_le_div_left (a := d) (Nat.minFac_le_of_dvd hp.two_le hpd) (Nat.minFac_pos
    d)
  omega
private lemma adjoin_aeval_eq_of_div_minFac_lt {r d : ℕ} (hd : 1 < d) {w : Fin r → F[X]} (hw_deg :
    ∀ s, (w s).natDegree < d) (hw_lin : LinearIndependent F w) (hdiv : d / d.minFac < r) {γ : K}
    (hγ : γ ∈ primitiveElements F K d) : IntermediateField.adjoin F (Set.range fun s ↦
    Polynomial.aeval γ (w s)) = IntermediateField.frobeniusPow F K d := by
  have hd0 := Nat.zero_lt_of_lt hd
  have hz : ∀ s, Polynomial.aeval γ (w s) ∈ IntermediateField.frobeniusPow F K d := fun s ↦
    aeval_mem_frobeniusPow (mem_primitiveElements.mp hγ).1 (w s)
  set L := IntermediateField.adjoin F (Set.range fun s ↦ Polynomial.aeval γ (w s))
  have hfdL := finiteDimensional_of_le_frobeniusPow hd0 (IntermediateField.adjoin_le_iff.mpr
    (Set.range_subset_iff.mpr hz))
  have hli_K := linearIndependent_aeval_of_primitiveElements hd0 hw_deg hw_lin hγ
  have hspan_le : Submodule.span F (Set.range fun s ↦ Polynomial.aeval γ (w s)) ≤
    L.toSubalgebra.toSubmodule := Submodule.span_le.mpr (IntermediateField.subset_adjoin F _)
  have hr_le : r ≤ Module.finrank F L := by
    have hcard := finrank_span_eq_card hli_K; rw [Fintype.card_fin] at hcard
    exact hcard.symm.trans_le (Submodule.finrank_mono hspan_le)
  exact adjoin_range_eq_frobeniusPow_of_div_minFac_lt_finrank hd hz (hdiv.trans_le hr_le)
/-- Matrix-Rank Sufficient Criterion: for coprime `1 < m`, `1 < n`, if `max (m / m.minFac) (n /
n.minFac) < C.rank`, then `phiOp F K (bivariateFromMatrix C)` satisfies conjugate cancellation on
`Set.univ × Set.univ` at `(m, n)`. -/
theorem satisfiesConjugateCancellation_of_max_div_minFac_lt_rank {m n : ℕ} (hm : 1 < m) (hn : 1 <
    n) (hcop : Nat.Coprime m n) {C : Matrix (Fin m) (Fin n) F} (hrank : max (m / m.minFac) (n /
    n.minFac) < C.rank) : SatisfiesConjugateCancellation F K Set.univ Set.univ (phiOp F K
    (bivariateFromMatrix C)) m n := by
  have hm0 := Nat.zero_lt_of_lt hm; have hn0 := Nat.zero_lt_of_lt hn
  obtain ⟨u, v, hu_deg, hv_deg, hu_lin, hv_lin, hC_eq⟩ :=
    exists_linearIndependent_bivariateTensorSum_eq_rank hm0 hn0 C
  rw [hC_eq, satisfiesConjugateCancellation_bivariateTensorSum_iff (isFrobeniusInvariant_univ F K)
    (isFrobeniusInvariant_univ F K) hm0 hn0 hcop hu_deg hv_deg hu_lin hv_lin]
  exact fun _ hα _ hβ ↦ ⟨adjoin_aeval_eq_of_div_minFac_lt hm hu_deg hu_lin ((le_max_left _
    _).trans_lt hrank) (mem_primitiveSlice.mp hα).2, adjoin_aeval_eq_of_div_minFac_lt hn hv_deg
    hv_lin ((le_max_right _ _).trans_lt hrank) (mem_primitiveSlice.mp hβ).2⟩
/-- Degree-Extension Inequality for Nonconstant Coefficient Polynomials (`0 < ψ.natDegree`). -/
theorem le_finrank_adjoin_aeval_mul_natDegree {m : ℕ} {α : K} (hα : α ∈ primitiveElements F K m) {ψ
    : F[X]} (hψ : 0 < ψ.natDegree) : m ≤ Module.finrank F ↥(IntermediateField.adjoin F
    {Polynomial.aeval α ψ}) * ψ.natDegree := by
  have hintψ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (Polynomial.aeval α ψ)).isIntegral
  let h := minpoly F (Polynomial.aeval α ψ); have hdvd : minpoly F α ∣ h.comp ψ := minpoly.dvd F α
    (by rw [Polynomial.aeval_comp, minpoly.aeval])
  have hcomp_deg : (h.comp ψ).natDegree = h.natDegree * ψ.natDegree := Polynomial.natDegree_comp
  have hcomp_pos : 0 < (h.comp ψ).natDegree := hcomp_deg ▸ Nat.mul_pos (minpoly.natDegree_pos
    hintψ) hψ
  calc
    m = (minpoly F α).natDegree := ((mem_primitiveElements_iff_natDegree_minpoly m α).mp hα).symm
    _ ≤ (h.comp ψ).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd fun h0 ↦ by simp [h0] at hcomp_pos
    _ = Module.finrank F ↥(IntermediateField.adjoin F {Polynomial.aeval α ψ}) * ψ.natDegree := by
      rw [hcomp_deg, IntermediateField.adjoin.finrank hintψ]
/-- Small-Degree Coefficient-Polynomial Criterion: for coprime `1 < m`, `1 < n`, if some `0 < (χ
i).natDegree < n.minFac` and some `0 < (ψ j).natDegree < m.minFac`, then `phiOp F K φ` satisfies
conjugate cancellation on `Set.univ × Set.univ` at `(m, n)`. -/
theorem satisfiesConjugateCancellation_of_exists_natDegree_lt_minFac {m n : ℕ} (hm : 1 < m) (hn : 1
    < n) (hcop : Nat.Coprime m n) {χ : Fin m → F[X]} {ψ : Fin n → F[X]} {φ : F[X][Y]} (hχ : φ = ∑ i
    : Fin m, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ i).map Polynomial.C) (hψ : φ = ∑ j : Fin n,
    Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ)) (hχ_deg : ∃ i : Fin m, 0 < (χ i).natDegree ∧ (χ
    i).natDegree < n.minFac) (hψ_deg : ∃ j : Fin n, 0 < (ψ j).natDegree ∧ (ψ j).natDegree <
    m.minFac) : SatisfiesConjugateCancellation F K Set.univ Set.univ (phiOp F K φ) m n := by
  rw [satisfiesConjugateCancellation_iff_for (isFrobeniusInvariant_univ F K)
    (isFrobeniusInvariant_univ F K)]
  have hsingle : ∀ {d r : ℕ}, 1 < d → ∀ (w : Fin r → F[X]) (s : Fin r), 0 < (w s).natDegree → (w
    s).natDegree < d.minFac → ∀ {γ : K}, γ ∈ primitiveElements F K d → IntermediateField.adjoin F
    (Set.range fun t ↦ Polynomial.aeval γ (w t)) =
        IntermediateField.frobeniusPow F K d := by
    intro d r hd w s hs_pos hs_lt γ hγ
    have hd0 := Nat.zero_lt_of_lt hd; set E := IntermediateField.frobeniusPow F K d
    have hz : ∀ t, Polynomial.aeval γ (w t) ∈ E := fun t ↦ aeval_mem_frobeniusPow
      (mem_primitiveElements.mp hγ).1 (w t)
    have hmul_le := le_finrank_adjoin_aeval_mul_natDegree hγ hs_pos; have hdiv_lt : d / d.minFac <
        Module.finrank F ↥(IntermediateField.adjoin F {Polynomial.aeval γ (w s)}) := by
      by_contra hle
      have hdiv_pos := Nat.pos_of_dvd_of_pos (Nat.div_minFac_dvd_and_lt hd).1 hd0
      have hstrict := (Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)).trans_lt
        ((Nat.mul_lt_mul_of_pos_left hs_lt hdiv_pos).trans_eq (Nat.div_mul_cancel (Nat.minFac_dvd
        d)))
      omega
    have hrng : ({Polynomial.aeval γ (w s)} : Set K) =
        Set.range (fun _ : Unit ↦ Polynomial.aeval γ (w s)) := by ext; simp
    have hL₁_eq : IntermediateField.adjoin F {Polynomial.aeval γ (w s)} = E := by
      rw [hrng] at hdiv_lt ⊢
      exact adjoin_range_eq_frobeniusPow_of_div_minFac_lt_finrank hd (fun _ ↦ hz s) hdiv_lt
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hz)) ?_
    rw [← hL₁_eq]; exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin F _ ⟨s, rfl⟩))
  obtain ⟨i, hi_pos, hi_lt⟩ := hχ_deg; obtain ⟨j, hj_pos, hj_lt⟩ := hψ_deg; intro α hα β hβ
  rw [satisfiesConjugateCancellationFor_coeff_polys_iff (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt
    hn) hcop hχ hψ (mem_primitiveSlice.mp hα).2 (mem_primitiveSlice.mp hβ).2]
  exact ⟨hsingle hm ψ j hj_pos hj_lt (mem_primitiveSlice.mp hα).2, hsingle hn χ i hi_pos hi_lt
    (mem_primitiveSlice.mp hβ).2⟩
/-- **Remark 3.15 (Non-Primitivity of Rank-1 $\phi$-Products)**: for `1 < m`, `1 < n`,
`φ = C u₁ * v₁.map C`, `α ∈ frobeniusPow F K m`, and `β ∈ frobeniusPow F K n`,
`phiOp F K φ α β` lies in `frobeniusPow F K (m * n)` and cannot be a multiplicative generator of
`(frobeniusPow F K (m * n))ˣ`. -/
theorem not_exists_unit_zpowers_eq_top_of_phiOp_rank_one {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    {u₁ v₁ : F[X]} {φ : F[X][Y]} (hφ : φ = Polynomial.C u₁ * v₁.map Polynomial.C) {α β : K}
    (hα : α ∈ IntermediateField.frobeniusPow F K m)
    (hβ : β ∈ IntermediateField.frobeniusPow F K n) :
    phiOp F K φ α β ∈ IntermediateField.frobeniusPow F K (m * n) ∧
      ¬ ∃ g : (↥(IntermediateField.frobeniusPow F K (m * n)))ˣ,
        (g : K) = phiOp F K φ α β ∧ Subgroup.zpowers g = ⊤ := by
  set E := IntermediateField.frobeniusPow F K (m * n)
  have hmem : phiOp F K φ α β ∈ E := by
    rw [hφ, phiOp_C_mul_map_C]
    exact mul_mem
      (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_right m n)
        (aeval_mem_frobeniusPow hα u₁))
      (IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left n m)
        (aeval_mem_frobeniusPow hβ v₁))
  refine ⟨hmem, ?_⟩
  classical
  rintro ⟨g, hg_eq, hg_top⟩
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have hfdE : FiniteDimensional F E := finiteDimensional_frobeniusPow_of_pos F K hmn
  have hfinE : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let ι : (↥E)ˣ →* K := E.val.toMonoidHom.comp (Units.coeHom (↥E))
  have hι_inj : Function.Injective ι := E.val.injective.comp Units.coeHom_injective
  have hord_eq : orderOf g = orderOf (phiOp F K φ α β) := by
    rw [← hg_eq]; exact (orderOf_injective ι hι_inj g).symm
  have hcard_z : Nat.card (Subgroup.zpowers g) = Nat.card (↥E)ˣ := by
    rw [hg_top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hord_card : orderOf g = Nat.card F ^ (m * n) - 1 := by
    rw [← Nat.card_zpowers, hcard_z, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E),
      finrank_frobeniusPow_eq hmn]
  exact (orderOf_phiOp_rank_one_lt hm hn hφ hα hβ).ne (hord_eq.symm.trans hord_card)
end AlgClosedCriteria

section ConcreteExamples
/-- Counterexample for Constant Coefficient Polynomials: over `F = ZMod 2` at `m = 2`, the nonzero
constant polynomial `ψ = 1` (`ψ.natDegree = 0`) violates `2 ≤ [F(ψ(α)) : F] * ψ.natDegree`. -/
theorem munemasa_deg_zero_counterexample : ∃ α ∈ primitiveElements (ZMod 2) (AlgebraicClosure (ZMod
    2)) 2, (1 : (ZMod 2)[X]) ≠ 0 ∧ ¬ (2 ≤ Module.finrank (ZMod 2) ↥(IntermediateField.adjoin (ZMod
    2) {Polynomial.aeval α (1 : (ZMod 2)[X])}) * (1 : (ZMod 2)[X]).natDegree) := by
  obtain ⟨α, hα⟩ := primitiveElements_nonempty (ZMod 2) (AlgebraicClosure (ZMod 2)) (by decide : 0
    < 2)
  exact ⟨α, hα, one_ne_zero, by simp⟩
/-- Nonconstant Bivariate Counterexample When Degree-Zero Coefficient Polynomials Are Allowed: over
`F = ZMod 3` at `(m, n) = (4, 3)`, `φ(X, Y) = 1 + X ^ 2 * Y` has `(χ 0).natDegree = 0 < 3` and `(ψ
0).natDegree = 0 < 2`, yet fails conjugate cancellation at `(4, 3)`. -/
theorem simple_criterion_const_counterexample :
    let χ : Fin 4 → (ZMod 3)[X] := ![1, 0, Polynomial.X, 0]
    let ψ : Fin 3 → (ZMod 3)[X] := ![1, Polynomial.X ^ 2, 0]
    let φ : (ZMod 3)[X][Y] := 1 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X
    φ = ∑ i : Fin 4, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ i).map Polynomial.C ∧
    φ = ∑ j : Fin 3, Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ) ∧
    (∃ i : Fin 4, (χ i).natDegree < (3 : ℕ).minFac) ∧
    (∃ j : Fin 3, (ψ j).natDegree < (4 : ℕ).minFac) ∧
    ¬ SatisfiesConjugateCancellation (ZMod 3) (AlgebraicClosure (ZMod 3))
        Set.univ Set.univ (phiOp (ZMod 3) (AlgebraicClosure (ZMod 3)) φ) 4 3 := by
  intro χ ψ φ; have hmin3 : (3 : ℕ).minFac = 3 := Nat.Prime.minFac_eq (by decide)
  have hmin4 : (4 : ℕ).minFac = 2 := le_antisymm (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (by
    decide : 2 ∣ 4)) (Nat.Prime.two_le (Nat.minFac_prime (by decide : 4 ≠ 1)))
  refine ⟨by rw [Fin.sum_univ_four]; simp [χ, φ], by rw [Fin.sum_univ_three]; simp [ψ, φ],
    ⟨0, by simp [χ, hmin3]⟩, ⟨0, by simp [ψ, hmin4]⟩, fun hcc ↦ ?_⟩
  let K := AlgebraicClosure (ZMod 3)
  have hthree : (3 : K) = 0 := @CharP.cast_eq_zero K _ 3
    (charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3)
  have h2ne0 : (2 : K) ≠ 0 := fun h20 ↦ one_ne_zero (by linear_combination hthree - h20)
  have hdegP : (Polynomial.X ^ 8 + 1 : K[X]).degree ≠ 0 := by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_add_C (by decide : 0 < 8)]; decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 8 + 1 : K[X]) hdegP
  have hα8 : α ^ 8 = -1 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hα_root; linear_combination hα_root
  have hα_ne0 : α ≠ 0 := by rintro rfl; simp at hα8
  have hα_mem4 : α ∈ IntermediateField.frobeniusPow (ZMod 3) K 4 := by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod,
      show α ^ 3 ^ 4 = (α ^ 8) ^ 10 * α by ring, hα8]; ring
  have hα9_eq : α ^ Nat.card (ZMod 3) ^ 2 = -α := by
    rw [Nat.card_zmod, show α ^ 3 ^ 2 = α ^ 8 * α by ring, hα8, neg_one_mul]
  have hα9_ne : α ^ Nat.card (ZMod 3) ^ 2 ≠ α := hα9_eq ▸ fun h ↦ mul_ne_zero h2ne0 hα_ne0 (by
    linear_combination -h)
  have hα_prim : α ∈ primitiveElements (ZMod 3) K 4 := mem_primitiveElements.mpr ⟨hα_mem4, by
    have hrng : ({α} : Set K) = Set.range (fun _ : Unit ↦ α) := by ext; simp
    rw [hrng, adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd (by decide) (fun _ ↦ hα_mem4)]
    exact fun p hp hp4 ↦ ⟨(), by
      have := hp.two_le; have := Nat.le_of_dvd (by decide) hp4; interval_cases p <;> simp_all⟩⟩
  obtain ⟨β, hβ_prim⟩ := primitiveElements_nonempty (ZMod 3) K (by decide : 0 < 3)
  have hfrob2 : frobZPow (ZMod 3) K 2 α = -α :=
    (frobZPow_natCast (ZMod 3) K 2 α).trans hα9_eq
  have hphi_eq : phiOp (ZMod 3) K φ α β = phiOp (ZMod 3) K φ (frobZPow (ZMod 3) K 2 α) β := by
    rw [phiOp_apply, phiOp_apply, hfrob2]; simp only [φ, map_add, map_one, map_mul,
      Polynomial.aevalAeval_C, Polynomial.aevalAeval_Y, map_pow, Polynomial.aeval_X]; ring
  rw [satisfiesConjugateCancellation_def] at hcc
  have hα_eq := (hcc 2 (by decide) (mem_primitiveSlice.mpr ⟨Set.mem_univ α, hα_prim⟩)
    (mem_primitiveSlice.mpr ⟨Set.mem_univ β, hβ_prim⟩)).1 hphi_eq
  rw [hfrob2] at hα_eq; exact mul_ne_zero h2ne0 hα_ne0 (by linear_combination hα_eq)
/-- Conjugate Cancellation of $\phi(X, Y) = X Y (Y + 1)$ over $\mathbb{F}_2$ at `(2, 3)`. -/
theorem example_xy_y_add_one_cc :
    let φ : (ZMod 2)[X][Y] := Polynomial.C Polynomial.X * (Polynomial.X * (Polynomial.X + 1))
    SatisfiesConjugateCancellation (ZMod 2) (AlgebraicClosure (ZMod 2)) Set.univ Set.univ
        (phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) φ) 2 3 ∧
      ¬ SatisfiesWeakCancellation (ZMod 2) (AlgebraicClosure (ZMod 2)) Set.univ Set.univ
          (phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) φ) 2 3 := by
  intro φ; let χ : Fin 2 → (ZMod 2)[X] := ![0, Polynomial.X * (Polynomial.X + 1)]
  let ψ : Fin 3 → (ZMod 2)[X] := ![0, Polynomial.X, Polynomial.X]
  have hχ : φ = ∑ i : Fin 2, Polynomial.C (Polynomial.X ^ (i : ℕ)) * (χ i).map Polynomial.C := by
    rw [Fin.sum_univ_two]; simp [χ, φ]
  have hψ : φ = ∑ j : Fin 3, Polynomial.C (ψ j) * Polynomial.X ^ (j : ℕ) := by
    rw [Fin.sum_univ_three]; simp only [ψ, φ, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_zero, zero_mul, zero_add, pow_one]; ring
  have hdeg_χ1 : (χ 1).natDegree = 2 := by
    change (Polynomial.X * (Polynomial.X + 1) : (ZMod 2)[X]).natDegree = 2; rw [← Polynomial.C_1,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_add_C_ne_zero 1),
      Polynomial.natDegree_X, Polynomial.natDegree_X_add_C]
  have hcc := satisfiesConjugateCancellation_of_exists_natDegree_lt_minFac (K := AlgebraicClosure
    (ZMod 2)) (by decide) (by decide) (by decide) hχ hψ
    ⟨1, by rw [hdeg_χ1]; decide, by rw [hdeg_χ1, Nat.Prime.minFac_eq (by decide)]; decide⟩
    ⟨1, by simp [ψ], by rw [show (ψ 1).natDegree = 1 from Polynomial.natDegree_X,
      Nat.Prime.minFac_eq (by decide)]; decide⟩
  have hop_eq : phiOp (ZMod 2) (AlgebraicClosure (ZMod 2)) φ =
      fun x y ↦ x * (y * (y + 1)) := funext fun x ↦ funext fun y ↦ by rw [phiOp_apply]; simp [φ]
  exact ⟨hcc, hop_eq ▸ example_cc_not_weak_setup.2.1⟩
end ConcreteExamples
end Papers.arxiv_2402_14613
