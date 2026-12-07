module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Order.WithTop

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributionally Robust Covariance Estimation: Core Formulations and Assumptions

Core definitions, spectral decomposition helpers, optimization formulations, structural
assumptions, dual characterization of minimax solutions, and a non-degenerate $2 \times 2$
witness for distributionally robust covariance shrinkage estimation. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.frobNormSq`, `Papers.arxiv_2405_20124.euclidNormSq`,
  `Papers.arxiv_2405_20124.eigAsc`, `Papers.arxiv_2405_20124.condNumber`:
  squared Frobenius norm, squared Euclidean norm, ascending eigenvalues of real symmetric matrices,
  orthogonal spectral decomposition, and matrix condition number.
- `Papers.arxiv_2405_20124.MatrixDiv`, `Papers.arxiv_2405_20124.GenDiv`,
  `Papers.arxiv_2405_20124.UncertaintySet`, `Papers.arxiv_2405_20124.cseLoss`:
  extended-real matrix and univariate divergences, divergence ambiguity sets, and quadratic
  covariance estimation loss.
- `Papers.arxiv_2405_20124.IsPrimalOpt`, `Papers.arxiv_2405_20124.IsDualOpt`,
  `Papers.arxiv_2405_20124.IsMatOpt`, `Papers.arxiv_2405_20124.IsVecOpt`,
  `Papers.arxiv_2405_20124.IsVecBoxOpt`, `Papers.arxiv_2405_20124.IsVecDomOpt`:
  primal and dual minimax covariance estimation problems, minimum-Frobenius-norm matrix
  reformulation, and univariate spectral vector reformulations.
- `Papers.arxiv_2405_20124.MinimaxProp`, `Papers.arxiv_2405_20124.prop_exist_i`,
  `Papers.arxiv_2405_20124.prop_exist_ii`, `Papers.arxiv_2405_20124.prop_exist`:
  minimax strong duality assumption and equivalence between the minimax game and minimum-Frobenius
  estimation over the ambiguity set.
- `Papers.arxiv_2405_20124.SpectralDivergence`,
  `Papers.arxiv_2405_20124.LiteralRearrangementEquality`,
  `Papers.arxiv_2405_20124.InputRegularity`,
  `Papers.arxiv_2405_20124.GeneratorConvexSmooth`,
  `Papers.arxiv_2405_20124.GeneratorDiffIneq`,
  `Papers.arxiv_2405_20124.exists_core_witness_fin_two`:
  spectral divergence axioms, parameter regularity, generator smoothness/convexity and second-order
  differential inequality, and a joint $2 \times 2$ non-diagonal positive definite witness.

## Source correspondence

- `main.tex` (Section 1 notation, Section 2.1 minimax and
  minimum-Frobenius formulations, Section 2.2 spectral divergence and parameter regularity axioms,
  and Section 2.3.3 generator convexity and second-order differential inequality).

## Formalization Notes

- In the spectral divergence rearrangement equality condition of Section 2.2, the literal equality
  characterization $\mathrm{Diag}(x^\uparrow) = V \mathrm{Diag}(x^\uparrow) V^\top$ fails when
  $y^\uparrow$ or $x^\uparrow$ has repeated entries (e.g., $y^\uparrow = (1, 1)$ with
  $x^\uparrow = (1, 2)$ and $V$ a swap matrix). `SpectralDivergence` uses the exact
  simultaneous-eigenbasis characterization and `LiteralRearrangementEquality` records the literal
  statement separately.
-/

@[expose] public section

namespace Papers.arxiv_2405_20124

open Matrix Finset

section NormsAndSpectrum

/-- Squared Frobenius norm of a real square matrix, defined as $\mathrm{Tr}(A^\top A)$. -/
def frobNormSq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : ℝ := (Aᵀ * A).trace

theorem frobNormSq_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq A = (Aᵀ * A).trace := rfl

/-- Squared Euclidean norm of a real vector, defined as $\sum_i x_i^2$. -/
def euclidNormSq {p : ℕ} (x : Fin p → ℝ) : ℝ := ∑ i, x i ^ 2

theorem euclidNormSq_def {p : ℕ} (x : Fin p → ℝ) : euclidNormSq x = ∑ i, x i ^ 2 := rfl

@[simp]
theorem frobNormSq_zero {p : ℕ} : frobNormSq (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [frobNormSq]

@[simp]
theorem euclidNormSq_zero {p : ℕ} : euclidNormSq (0 : Fin p → ℝ) = 0 := by simp [euclidNormSq]

theorem frobNormSq_eq_sum_sq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq A = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

@[simp]
theorem frobNormSq_transpose {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq, Finset.sum_comm]; simp

theorem frobNormSq_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ frobNormSq A :=
  frobNormSq_eq_sum_sq A ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem euclidNormSq_nonneg {p : ℕ} (x : Fin p → ℝ) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_eq_zero_iff {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin p)), ∑ j, A i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))

theorem euclidNormSq_eq_zero_iff {p : ℕ} (x : Fin p → ℝ) : euclidNormSq x = 0 ↔ x = 0 := by
  simp [euclidNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i)), funext_iff]

@[simp]
theorem frobNormSq_diagonal {p : ℕ} (x : Fin p → ℝ) :
    frobNormSq (Matrix.diagonal x) = euclidNormSq x := by
  simp [frobNormSq_eq_sum_sq, euclidNormSq, Matrix.diagonal_apply]

theorem frobNormSq_conj_orthogonal {p : ℕ} {V A : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    frobNormSq (V * A * Vᵀ) = frobNormSq A := by
  have hVtV : Vᵀ * V = 1 := hV.1
  calc frobNormSq (V * A * Vᵀ) = ((V * A * Vᵀ)ᵀ * (V * A * Vᵀ)).trace := rfl
    _ = (V * (Aᵀ * (Vᵀ * V) * A) * Vᵀ).trace := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (V * (Aᵀ * A) * Vᵀ).trace := by rw [hVtV, Matrix.mul_one]
    _ = (Vᵀ * V * (Aᵀ * A)).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = frobNormSq A := by rw [hVtV, Matrix.one_mul]; rfl

theorem trace_transpose_mul_sq_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    ((Aᵀ * B).trace) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  let s := (Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin p))
  have hA : frobNormSq A = ∑ x ∈ s, A x.2 x.1 ^ 2 := by
    rw [Finset.sum_product, frobNormSq_eq_sum_sq, Finset.sum_comm]
  have hB : frobNormSq B = ∑ x ∈ s, B x.2 x.1 ^ 2 := by
    rw [Finset.sum_product, frobNormSq_eq_sum_sq, Finset.sum_comm]
  rw [show (Aᵀ * B).trace = ∑ x ∈ s, A x.2 x.1 * B x.2 x.1 by
    rw [Finset.sum_product]; simp [Matrix.trace, Matrix.mul_apply], hA, hB]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Eigenvalues of a real symmetric matrix arranged in non-decreasing order
$\lambda_1(A) \le \cdots \le \lambda_p(A)$. -/
noncomputable def eigAsc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (i : Fin p) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm (Fin.rev i))

theorem eigAsc_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (i : Fin p) :
    eigAsc hA i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm (Fin.rev i)) := rfl

theorem monotone_eigAsc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    Monotone (eigAsc hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

theorem eigAsc_posSemidef_nonneg {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (i : Fin p) : 0 ≤ eigAsc hA.1 i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let j : Fin (Fintype.card (Fin p)) := Fin.cast (Fintype.card_fin p).symm (Fin.rev i)
  simpa [eigAsc, Matrix.IsHermitian.eigenvalues, e, j] using hA.eigenvalues_nonneg (e j)

theorem eigAsc_posDef_pos {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (i : Fin p) : 0 < eigAsc hA.1 i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let j : Fin (Fintype.card (Fin p)) := Fin.cast (Fintype.card_fin p).symm (Fin.rev i)
  simpa [eigAsc, Matrix.IsHermitian.eigenvalues, e, j] using hA.eigenvalues_pos (e j)

/-- Spectral decomposition of a real symmetric matrix with eigenvalues in non-decreasing order. -/
theorem exists_orthogonal_spectral_asc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin p) ℝ, A = V * Matrix.diagonal (eigAsc hA) * Vᵀ := by
  let U : Matrix (Fin p) (Fin p) ℝ := hA.eigenvectorUnitary
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let σ : Fin p ≃ Fin p :=
    { toFun := fun i ↦ e (Fin.cast (Fintype.card_fin p).symm (Fin.rev i))
      invFun := fun m ↦ Fin.rev (Fin.cast (Fintype.card_fin p) (e.symm m))
      left_inv := fun i ↦ by simp, right_inv := fun m ↦ by simp }
  let V : Matrix (Fin p) (Fin p) ℝ := U.submatrix id σ
  have hUtU : Uᵀ * U = 1 := hA.eigenvectorUnitary.prop.1
  have hUUt : U * Uᵀ = 1 := hA.eigenvectorUnitary.prop.2
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · ext i k
    calc (Vᵀ * V) i k = (Uᵀ * U) (σ i) (σ k) := by simp [V, Matrix.mul_apply]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) (σ i) (σ k) := by rw [hUtU]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) i k := by simp [Matrix.one_apply]
  · ext i k
    calc (V * Vᵀ) i k = ∑ j, U i (σ j) * U k (σ j) := by simp [V, Matrix.mul_apply]
      _ = ∑ m, U i m * U k m := Equiv.sum_comp σ (fun m ↦ U i m * U k m)
      _ = (U * Uᵀ) i k := by simp [Matrix.mul_apply]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) i k := by rw [hUUt]
  · have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
      have hs := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs; exact hs
    conv_lhs => rw [hspec]
    ext i k
    have heig : ∀ j, eigAsc hA j = hA.eigenvalues (σ j) := fun j ↦ by
      simp only [eigAsc, σ, e, Equiv.coe_fn_mk, Matrix.IsHermitian.eigenvalues,
        Equiv.symm_apply_apply]
    calc (U * Matrix.diagonal hA.eigenvalues * Uᵀ) i k
        = ∑ m, U i m * hA.eigenvalues m * U k m := by simp [Matrix.mul_apply, Matrix.diagonal_apply]
      _ = ∑ j, U i (σ j) * hA.eigenvalues (σ j) * U k (σ j) :=
          (Equiv.sum_comp σ (fun m ↦ U i m * hA.eigenvalues m * U k m)).symm
      _ = (V * Matrix.diagonal (eigAsc hA) * Vᵀ) i k := by
          simp [V, heig, Matrix.mul_apply, Matrix.diagonal_apply]

theorem eigAsc_conj_orthogonal {p : ℕ} {A V : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hVAV : (V * A * Vᵀ).IsHermitian) : eigAsc hVAV = eigAsc hA := by
  have hcp : (V * A * Vᵀ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, show Vᵀ * V = 1 from hV.1, Matrix.one_mul]
  have hev := (hVAV.eigenvalues_eq_eigenvalues_iff hA).mpr hcp
  ext i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  let j : Fin (Fintype.card (Fin p)) := Fin.cast (Fintype.card_fin p).symm (Fin.rev i)
  simpa [eigAsc, Matrix.IsHermitian.eigenvalues, e, j] using congrFun hev (e j)

theorem eigAsc_diagonal_of_monotone {p : ℕ} {x : Fin p → ℝ} (hx : Monotone x)
    (hD : (Matrix.diagonal x).IsHermitian) :
    eigAsc hD = x := by
  have hsort := hD.sort_roots_charpoly_eq_eigenvalues₀
  let φ : Fin (Fintype.card (Fin p)) → ℝ := x ∘ Fin.rev ∘ Fin.cast (Fintype.card_fin p)
  have hroots : (Matrix.diagonal x).charpoly.roots = ↑(List.ofFn φ) := by
    rw [Matrix.charpoly_diagonal]
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin p)),
        (Polynomial.X - Polynomial.C (x i)) ≠ 0 :=
      fun i _ ↦ Polynomial.X_sub_C_ne_zero (x i)
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hrev : (Finset.univ : Finset (Fin p)).val.map Fin.rev =
        (Finset.univ : Finset (Fin p)).val :=
      congrArg Finset.val (Finset.map_univ_equiv Fin.revPerm)
    conv_lhs => rw [← hrev]
    rw [Multiset.map_map]
    simp only [Fin.univ_val_map]
    exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun k hk1 hk2 ↦ by simp [φ])
  have hanti : Antitone φ := fun _ _ hij ↦ hx (Fin.rev_le_rev.mpr hij)
  have hsorted : ((↑(List.ofFn φ) : Multiset ℝ).map RCLike.re).sort (· ≥ ·) = List.ofFn φ := by
    simp only [RCLike.re_to_real, Multiset.map_id', Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  rw [hroots, hsorted] at hsort
  have hev0 : hD.eigenvalues₀ = φ := List.ofFn_inj.mp hsort.symm
  ext i; rw [eigAsc, hev0]; simp [φ]

theorem frobNormSq_eq_sum_sq_eigAsc {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    frobNormSq A = euclidNormSq (eigAsc hA) := by
  obtain ⟨V, hV, hspec⟩ := exists_orthogonal_spectral_asc hA
  conv_lhs => rw [hspec]
  rw [frobNormSq_conj_orthogonal hV, frobNormSq_diagonal]

/-- Condition number $\kappa(A) = \lambda_p(A) / \lambda_1(A)$ of a positive definite matrix. -/
noncomputable def condNumber {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hp : 0 < p) (hA : A.PosDef) : ℝ :=
  eigAsc hA.1 ⟨p - 1, by omega⟩ / eigAsc hA.1 ⟨0, hp⟩

theorem condNumber_def {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hp : 0 < p) (hA : A.PosDef) :
    condNumber hp hA = eigAsc hA.1 ⟨p - 1, by omega⟩ / eigAsc hA.1 ⟨0, hp⟩ := rfl

theorem one_le_condNumber {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hp : 0 < p) (hA : A.PosDef) : 1 ≤ condNumber hp hA := by
  rw [condNumber_def, one_le_div (eigAsc_posDef_pos hA ⟨0, hp⟩)]
  exact monotone_eigAsc hA.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))

end NormsAndSpectrum

section DivergencesAndProblems

/-- Extended-real divergence $D : \mathbb{R}^{p \times p} \times \mathbb{R}^{p \times p} \to
\overline{\mathbb{R}}$ on square matrices. -/
abbrev MatrixDiv (p : ℕ) : Type :=
  Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ → WithTop ℝ

/-- Extended-real generator $d : \mathbb{R} \times \mathbb{R} \to \overline{\mathbb{R}}$ for a
spectral matrix divergence. -/
abbrev GenDiv : Type := ℝ → ℝ → WithTop ℝ

/-- Ambiguity set $\mathcal{B}_\varepsilon(\widehat{\Sigma}) = \{\Sigma \in \mathbb{S}_+^p :
D(\Sigma, \widehat{\Sigma}) \le \varepsilon\}$ around a nominal covariance matrix. -/
def UncertaintySet {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S | S.PosSemidef ∧ D S Shat ≤ (ε : WithTop ℝ)}

theorem mem_uncertaintySet_iff {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} {S : Matrix (Fin p) (Fin p) ℝ} :
    S ∈ UncertaintySet D Shat ε ↔ S.PosSemidef ∧ D S Shat ≤ (ε : WithTop ℝ) := Iff.rfl

/-- Covariance estimation loss $\mathrm{Tr}(X^2) - 2\,\mathrm{Tr}(\Sigma X)$. -/
def cseLoss {p : ℕ} (S X : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (X * X).trace - 2 * (S * X).trace

theorem cseLoss_def {p : ℕ} (S X : Matrix (Fin p) (Fin p) ℝ) :
    cseLoss S X = (X * X).trace - 2 * (S * X).trace := rfl

theorem cseLoss_eq_frobNormSq_sub {p : ℕ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsHermitian) (hX : X.IsHermitian) :
    cseLoss S X = frobNormSq (X - S) - frobNormSq S := by
  have hXt : Xᵀ = X := hX.eq
  have hSt : Sᵀ = S := hS.eq
  have h1 : frobNormSq (X - S) = (X * X).trace - 2 * (S * X).trace + (S * S).trace := by
    rw [frobNormSq, Matrix.transpose_sub, hXt, hSt]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm X S]; ring
  rw [cseLoss, h1, show frobNormSq S = (S * S).trace by rw [frobNormSq, hSt]]; ring

theorem cseLoss_self_le {p : ℕ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : X.PosSemidef) : cseLoss S S ≤ cseLoss S X := by
  rw [cseLoss_eq_frobNormSq_sub hS.1 hS.1, cseLoss_eq_frobNormSq_sub hS.1 hX.1, sub_self,
    frobNormSq_zero]
  linarith [frobNormSq_nonneg (X - S)]

theorem cseLoss_eq_self_iff {p : ℕ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : X.PosSemidef) : cseLoss S X = cseLoss S S ↔ X = S := by
  rw [cseLoss_eq_frobNormSq_sub hS.1 hX.1, cseLoss_eq_frobNormSq_sub hS.1 hS.1, sub_self,
    frobNormSq_zero, sub_left_inj, frobNormSq_eq_zero_iff, sub_eq_zero]

theorem cseLoss_strict_min_of_posSemidef {p : ℕ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : X.PosSemidef) (hle : cseLoss S X ≤ -frobNormSq S) : X = S := by
  have hself : cseLoss S S = -frobNormSq S := by
    rw [cseLoss_eq_frobNormSq_sub hS.1 hS.1, sub_self, frobNormSq_zero, zero_sub]
  rw [← cseLoss_eq_self_iff hS hX]
  exact le_antisymm (hself ▸ hle) (cseLoss_self_le hS hX)

theorem isMinOn_cseLoss {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    IsMinOn (cseLoss S) {X | X.PosSemidef} S := fun _ hX ↦ cseLoss_self_le hS hX

theorem cseLoss_inner_sInf {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    IsGLB ((fun X ↦ cseLoss S X) '' {X | X.PosSemidef}) (-frobNormSq S) := by
  have hself : cseLoss S S = -frobNormSq S := by
    rw [cseLoss_eq_frobNormSq_sub hS.1 hS.1, sub_self, frobNormSq_zero, zero_sub]
  refine ⟨fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ hself ▸ cseLoss_self_le hS hX, fun _ hb ↦ hb ⟨S, hS, hself⟩⟩

theorem trace_mul_nonneg_of_posSemidef {p : ℕ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (S * X).trace := by
  obtain ⟨V, _, hspec⟩ := exists_orthogonal_spectral_asc hX.1
  have htr : (S * X).trace = ((Vᵀ * S * V) * Matrix.diagonal (eigAsc hX.1)).trace := by
    calc (S * X).trace = (S * (V * Matrix.diagonal (eigAsc hX.1) * Vᵀ)).trace := by
          conv_lhs => rw [hspec]
      _ = ((S * (V * Matrix.diagonal (eigAsc hX.1))) * Vᵀ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (S * (V * Matrix.diagonal (eigAsc hX.1)))).trace :=
          Matrix.trace_mul_comm (S * (V * Matrix.diagonal (eigAsc hX.1))) Vᵀ
      _ = ((Vᵀ * S * V) * Matrix.diagonal (eigAsc hX.1)).trace := by
          simp only [Matrix.mul_assoc]
  have hconj : (Vᵀ * S * V).PosSemidef := by
    have hVt : Vᵀ = Vᴴ := rfl
    rw [hVt]; exact hS.conjTranspose_mul_mul_same V
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hconj.diag_nonneg (eigAsc_posSemidef_nonneg hX i)

/-- Worst-case expected covariance estimation objective over the ambiguity set. -/
noncomputable def primalObj {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup ((fun S ↦ cseLoss S X) '' UncertaintySet D Shat ε)

theorem primalObj_def {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) :
    primalObj D Shat ε X = sSup ((fun S ↦ cseLoss S X) '' UncertaintySet D Shat ε) := rfl

/-- Best-response covariance estimation objective for a fixed adversarial covariance matrix. -/
noncomputable def dualObj {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf ((fun X ↦ cseLoss S X) '' {X | X.PosSemidef})

theorem dualObj_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    dualObj S = sInf ((fun X ↦ cseLoss S X) '' {X | X.PosSemidef}) := rfl

theorem dualObj_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    dualObj S = -frobNormSq S :=
  (cseLoss_inner_sInf hS).csInf_eq ⟨cseLoss S S, ⟨S, hS, rfl⟩⟩

theorem bddAbove_image_cseLoss {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosSemidef) :
    BddAbove ((fun S ↦ cseLoss S X) '' UncertaintySet D Shat ε) := by
  refine ⟨(X * X).trace, fun _ ⟨S, hS, hEq⟩ ↦ ?_⟩
  have htr : 0 ≤ (S * X).trace := trace_mul_nonneg_of_posSemidef hS.1 hX
  rw [← hEq]; change (X * X).trace - 2 * (S * X).trace ≤ (X * X).trace; linarith

theorem dualObj_le_primalObj {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} {S X : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ UncertaintySet D Shat ε) (hX : X.PosSemidef) :
    dualObj S ≤ primalObj D Shat ε X := by
  rw [dualObj_eq hS.1]
  have hself : -frobNormSq S = cseLoss S S := by
    rw [cseLoss_eq_frobNormSq_sub hS.1.1 hS.1.1, sub_self, frobNormSq_zero, zero_sub]
  rw [hself]
  exact le_trans (cseLoss_self_le hS.1 hX)
    (le_csSup (bddAbove_image_cseLoss D Shat ε hX) ⟨S, hS, rfl⟩)

/-- Optimality predicate for the primal distributionally robust covariance estimation problem. -/
def IsPrimalOpt {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (X : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  X.PosSemidef ∧ IsMinOn (primalObj D Shat ε) {X | X.PosSemidef} X

/-- Optimality predicate for the dual distributionally robust covariance estimation problem. -/
def IsDualOpt {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (S : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  S ∈ UncertaintySet D Shat ε ∧ IsMaxOn dualObj (UncertaintySet D Shat ε) S

/-- Optimality predicate for the minimum-Frobenius-norm matrix problem over the ambiguity set. -/
def IsMatOpt {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ)
    (ε : ℝ) (S : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  S ∈ UncertaintySet D Shat ε ∧ IsMinOn frobNormSq (UncertaintySet D Shat ε) S

theorem isDualOpt_iff_isMatOpt {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ}
    {ε : ℝ} {SStar : Matrix (Fin p) (Fin p) ℝ} :
    IsDualOpt D Shat ε SStar ↔ IsMatOpt D Shat ε SStar := by
  refine and_congr_right fun hStar ↦ ⟨fun hMax S hS ↦ ?_, fun hMin S hS ↦ ?_⟩
  · have h1 : dualObj S ≤ dualObj SStar := hMax hS
    rw [dualObj_eq hS.1, dualObj_eq hStar.1] at h1
    change frobNormSq SStar ≤ frobNormSq S; linarith
  · have h1 : frobNormSq SStar ≤ frobNormSq S := hMin hS
    change dualObj S ≤ dualObj SStar
    rw [dualObj_eq hS.1, dualObj_eq hStar.1]; linarith

/-- Feasible region of the spectral vector minimization problem. -/
def VecFeasible {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) : Set (Fin p → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, d (x i) (xhat i) ≤ (ε : WithTop ℝ)}

/-- Optimality predicate for the spectral vector minimization problem. -/
def IsVecOpt {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) (x : Fin p → ℝ) : Prop :=
  x ∈ VecFeasible d xhat ε ∧ IsMinOn euclidNormSq (VecFeasible d xhat ε) x

/-- Box-constrained feasible region for the spectral vector minimization problem. -/
def VecBoxFeasible {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) : Set (Fin p → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ xhat i) ∧ ∑ i, d (x i) (xhat i) ≤ (ε : WithTop ℝ)}

/-- Optimality predicate for the box-constrained spectral vector minimization problem. -/
def IsVecBoxOpt {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) (x : Fin p → ℝ) : Prop :=
  x ∈ VecBoxFeasible d xhat ε ∧ IsMinOn euclidNormSq (VecBoxFeasible d xhat ε) x

/-- Effective domain box for the spectral vector minimization problem. -/
def VecDomSet {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) : Set (Fin p → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ xhat i ∧ d (x i) (xhat i) ≠ ⊤}

/-- Effective-domain feasible region for the spectral vector minimization problem. -/
def VecDomFeasible {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) : Set (Fin p → ℝ) :=
  {x ∈ VecDomSet d xhat | ∑ i, d (x i) (xhat i) ≤ (ε : WithTop ℝ)}

/-- Optimality predicate for the effective-domain spectral vector minimization problem. -/
def IsVecDomOpt {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) (x : Fin p → ℝ) : Prop :=
  x ∈ VecDomFeasible d xhat ε ∧ IsMinOn euclidNormSq (VecDomFeasible d xhat ε) x

theorem vecBoxFeasible_eq_vecDomFeasible {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) :
    VecBoxFeasible d xhat ε = VecDomFeasible d xhat ε := by
  ext x
  simp only [VecBoxFeasible, VecDomFeasible, VecDomSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hbox, hsum⟩
    have hne : ∀ i, d (x i) (xhat i) ≠ ⊤ := fun i hi ↦ by
      rw [WithTop.sum_eq_top.mpr ⟨i, Finset.mem_univ i, hi⟩] at hsum
      exact not_le_of_gt (WithTop.coe_lt_top ε) hsum
    exact ⟨fun i ↦ ⟨(hbox i).1, (hbox i).2, hne i⟩, hsum⟩
  · rintro ⟨hdom, hsum⟩
    exact ⟨fun i ↦ ⟨(hdom i).1, (hdom i).2.1⟩, hsum⟩

theorem isVecBoxOpt_iff_isVecDomOpt {p : ℕ} {d : GenDiv} {xhat : Fin p → ℝ} {ε : ℝ}
    {x : Fin p → ℝ} : IsVecBoxOpt d xhat ε x ↔ IsVecDomOpt d xhat ε x := by
  rw [IsVecBoxOpt, IsVecDomOpt, vecBoxFeasible_eq_vecDomFeasible]

end DivergencesAndProblems

section AssumptionsAndProp1

/-- Minimax strong duality between the primal and dual distributionally robust covariance
estimation problems. -/
def MinimaxProp {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) : Prop :=
  sInf (primalObj D Shat ε '' {X | X.PosSemidef}) =
    sSup (dualObj '' UncertaintySet D Shat ε)

theorem MinimaxProp_def {p : ℕ} (D : MatrixDiv p) (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    MinimaxProp D Shat ε =
      (sInf (primalObj D Shat ε '' {X | X.PosSemidef}) =
        sSup (dualObj '' UncertaintySet D Shat ε)) := rfl

/-- Dual characterization of minimax covariance estimators, part (i): any solution of the
minimum-Frobenius-norm problem over the ambiguity set solves both the primal and dual minimax
problems. -/
theorem prop_exist_i {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ}
    {SStar : Matrix (Fin p) (Fin p) ℝ}
    (hMM : MinimaxProp D Shat ε) (hMat : IsMatOpt D Shat ε SStar) :
    IsPrimalOpt D Shat ε SStar ∧ IsDualOpt D Shat ε SStar := by
  have hDual : IsDualOpt D Shat ε SStar := isDualOpt_iff_isMatOpt.mpr hMat
  refine ⟨⟨hMat.1.1, ?_⟩, hDual⟩
  have hSup : sSup (dualObj '' UncertaintySet D Shat ε) = -frobNormSq SStar := by
    have hLUB : IsLUB (dualObj '' UncertaintySet D Shat ε) (dualObj SStar) :=
      ⟨fun _ ⟨_, hS, hEq⟩ ↦ hEq ▸ hDual.2 hS, fun _ hb ↦ hb ⟨SStar, hMat.1, rfl⟩⟩
    rw [hLUB.csSup_eq ⟨dualObj SStar, ⟨SStar, hMat.1, rfl⟩⟩, dualObj_eq hMat.1.1]
  have hInf : sInf (primalObj D Shat ε '' {X | X.PosSemidef}) = -frobNormSq SStar := hMM.trans hSup
  have hBdd : BddBelow (primalObj D Shat ε '' {X | X.PosSemidef}) :=
    ⟨-frobNormSq SStar, fun _ ⟨_, hX, hEq⟩ ↦
      hEq ▸ dualObj_eq hMat.1.1 ▸ dualObj_le_primalObj hMat.1 hX⟩
  have hPrimalStar : primalObj D Shat ε SStar ≤ -frobNormSq SStar := by
    rw [primalObj]
    have hne_im : ((fun S ↦ cseLoss S SStar) '' UncertaintySet D Shat ε).Nonempty :=
      ⟨cseLoss SStar SStar, ⟨SStar, hMat.1, rfl⟩⟩
    apply csSup_le hne_im
    rintro y ⟨S, hS, rfl⟩
    by_contra! hlt
    set η : ℝ := cseLoss S SStar - (-frobNormSq SStar)
    have hη_pos : 0 < η := sub_pos.mpr hlt
    set C : ℝ := Real.sqrt (frobNormSq (SStar - S))
    have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
    set δ : ℝ := min (η / 4) (η ^ 2 / (16 * (C + 1) ^ 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hex : ∃ y ∈ primalObj D Shat ε '' {X | X.PosSemidef}, y < -frobNormSq SStar + δ := by
      by_contra! hge
      have hle : -frobNormSq SStar + δ ≤ sInf (primalObj D Shat ε '' {X | X.PosSemidef}) :=
        le_csInf ⟨primalObj D Shat ε SStar, ⟨SStar, hMat.1.1, rfl⟩⟩ hge
      linarith
    obtain ⟨_, ⟨X, hX, rfl⟩, hX_lt⟩ := hex
    have hX_cse : cseLoss SStar X ≤ primalObj D Shat ε X :=
      le_csSup (bddAbove_image_cseLoss D Shat ε hX) ⟨SStar, hMat.1, rfl⟩
    have hfrob_lt : frobNormSq (X - SStar) < δ := by
      have hdiff := cseLoss_eq_frobNormSq_sub hMat.1.1.1 hX.1; linarith
    have hX_primal : cseLoss S X ≤ primalObj D Shat ε X :=
      le_csSup (bddAbove_image_cseLoss D Shat ε hX) ⟨S, hS, rfl⟩
    have hSSt : SStarᵀ = SStar := hMat.1.1.1.eq
    have hSt : Sᵀ = S := hS.1.1.eq
    have hXt : Xᵀ = X := hX.1.eq
    have hexpand : cseLoss S SStar - cseLoss S X =
        -2 * ((SStar - S) * (X - SStar)).trace - frobNormSq (X - SStar) := by
      rw [cseLoss, cseLoss, frobNormSq, Matrix.transpose_sub, hXt, hSSt]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm SStar X]
      ring
    have hcs : -((SStar - S) * (X - SStar)).trace ≤ C * Real.sqrt δ := by
      have hst : (SStar - S)ᵀ = SStar - S := by rw [Matrix.transpose_sub, hSSt, hSt]
      have hsq : (-((SStar - S) * (X - SStar)).trace) ^ 2 ≤
          frobNormSq (SStar - S) * frobNormSq (X - SStar) := by
        rw [neg_sq]
        conv_lhs => rw [← hst]
        exact trace_transpose_mul_sq_le (SStar - S) (X - SStar)
      have hsq' : (-((SStar - S) * (X - SStar)).trace) ^ 2 ≤ (C * Real.sqrt δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt hδ_pos.le]
        exact hsq.trans (mul_le_mul_of_nonneg_left hfrob_lt.le (frobNormSq_nonneg _))
      exact le_of_sq_le_sq hsq' (mul_nonneg hC_nonneg (Real.sqrt_nonneg _))
    have hsqrt_δ : Real.sqrt δ ≤ η / (4 * (C + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ η / (4 * (C + 1)))]
      apply Real.sqrt_le_sqrt
      rw [div_pow, show (4 * (C + 1)) ^ 2 = 16 * (C + 1) ^ 2 by ring]
      exact min_le_right _ _
    have h2C : 2 * (C * Real.sqrt δ) ≤ η / 2 := by
      have hne : C + 1 ≠ 0 := by linarith
      calc 2 * (C * Real.sqrt δ) ≤ 2 * ((C + 1) * (η / (4 * (C + 1)))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul (by linarith) hsqrt_δ (Real.sqrt_nonneg _) (by positivity)
        _ = η / 2 := by field_simp; ring
    have hfrob_nn : 0 ≤ frobNormSq (X - SStar) := frobNormSq_nonneg _
    linarith [min_le_left (η / 4) (η ^ 2 / (16 * (C + 1) ^ 2))]
  intro X hX
  calc primalObj D Shat ε SStar ≤ -frobNormSq SStar := hPrimalStar
    _ = sInf (primalObj D Shat ε '' {X | X.PosSemidef}) := hInf.symm
    _ ≤ primalObj D Shat ε X := csInf_le hBdd ⟨X, hX, rfl⟩

/-- Dual characterization of minimax covariance estimators, part (ii): any primal-dual optimal
pair coincides and solves the minimum-Frobenius-norm problem over the ambiguity set. -/
theorem prop_exist_ii {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ}
    {XStar SStar : Matrix (Fin p) (Fin p) ℝ}
    (hMM : MinimaxProp D Shat ε)
    (hPrimal : IsPrimalOpt D Shat ε XStar)
    (hDual : IsDualOpt D Shat ε SStar) :
    XStar = SStar ∧ IsMatOpt D Shat ε SStar := by
  have hMat : IsMatOpt D Shat ε SStar := isDualOpt_iff_isMatOpt.mp hDual
  refine ⟨?_, hMat⟩
  have hInf : sInf (primalObj D Shat ε '' {X | X.PosSemidef}) = primalObj D Shat ε XStar := by
    have hGLB : IsGLB (primalObj D Shat ε '' {X | X.PosSemidef}) (primalObj D Shat ε XStar) :=
      ⟨fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ hPrimal.2 hX, fun _ hb ↦ hb ⟨XStar, hPrimal.1, rfl⟩⟩
    exact hGLB.csInf_eq ⟨primalObj D Shat ε XStar, ⟨XStar, hPrimal.1, rfl⟩⟩
  have hSup : sSup (dualObj '' UncertaintySet D Shat ε) = dualObj SStar := by
    have hLUB : IsLUB (dualObj '' UncertaintySet D Shat ε) (dualObj SStar) :=
      ⟨fun _ ⟨_, hS, hEq⟩ ↦ hEq ▸ hDual.2 hS, fun _ hb ↦ hb ⟨SStar, hDual.1, rfl⟩⟩
    exact hLUB.csSup_eq ⟨dualObj SStar, ⟨SStar, hDual.1, rfl⟩⟩
  have heq : primalObj D Shat ε XStar = -frobNormSq SStar := by
    rw [← hInf, hMM, hSup, dualObj_eq hDual.1.1]
  have hcse : cseLoss SStar XStar ≤ -frobNormSq SStar :=
    heq ▸ le_csSup (bddAbove_image_cseLoss D Shat ε hPrimal.1) ⟨SStar, hDual.1, rfl⟩
  exact cseLoss_strict_min_of_posSemidef hDual.1.1 hPrimal.1 hcse

/-- Equivalence between the primal-dual minimax covariance estimation problems and the
minimum-Frobenius-norm problem over the ambiguity set. -/
theorem prop_exist {p : ℕ} {D : MatrixDiv p} {Shat : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ}
    (hMM : MinimaxProp D Shat ε) :
    (∀ SStar, IsMatOpt D Shat ε SStar →
      IsPrimalOpt D Shat ε SStar ∧ IsDualOpt D Shat ε SStar) ∧
    (∀ XStar SStar, IsPrimalOpt D Shat ε XStar → IsDualOpt D Shat ε SStar →
      XStar = SStar ∧ IsMatOpt D Shat ε SStar) :=
  ⟨fun _ hMat ↦ prop_exist_i hMM hMat, fun _ _ hP hD ↦ prop_exist_ii hMM hP hD⟩

/-- Exact jump-alignment condition for equality in the orthogonal rearrangement inequality on
non-decreasing vectors $x, y : \mathrm{Fin}\,p \to \mathbb{R}$: whenever $V_{ij} \ne 0$, no jump of
$y$ precedes (in index order) a jump of $x$ between $i$ and $j$. When $y$ is strictly increasing,
this is equivalent to $V\,\mathrm{Diag}(x)\,V^\top = \mathrm{Diag}(x)$. -/
def IsRearrangementAligned {p : ℕ} (x y : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ i j : Fin p, V i j ≠ 0 →
    ∀ a a' b b' : Fin p, a'.1 = a.1 + 1 → b'.1 = b.1 + 1 →
      ((i.1 ≤ a.1 ∧ a.1 ≤ b.1 ∧ b.1 < j.1) ∨ (j.1 ≤ b.1 ∧ b.1 ≤ a.1 ∧ a.1 < i.1)) →
      y a = y a' ∨ x b = x b'

/-- Structural axioms for a spectral matrix divergence $D$ with generator $d$: non-negativity,
identity of indiscernibles on $\mathrm{dom}(D)$, orthogonal equivariance, diagonal spectral
decomposition, continuity in the first argument on $\mathbb{R}_+$ for positive second argument,
and the Hardy–Littlewood–Pólya matrix rearrangement inequality with exact equality condition. -/
structure SpectralDivergence {p : ℕ} (D : MatrixDiv p) (d : GenDiv) : Prop where
  nonneg : ∀ X Y : Matrix (Fin p) (Fin p) ℝ, X.PosSemidef → Y.PosSemidef → 0 ≤ D X Y
  eq_zero_iff : ∀ X Y : Matrix (Fin p) (Fin p) ℝ,
    X.PosSemidef → Y.PosSemidef → D X Y ≠ ⊤ → (D X Y = 0 ↔ X = Y)
  orth_equiv : ∀ X Y V : Matrix (Fin p) (Fin p) ℝ,
    X.PosSemidef → Y.PosSemidef → V ∈ Matrix.orthogonalGroup (Fin p) ℝ →
      D (V * X * Vᵀ) (V * Y * Vᵀ) = D X Y
  spectral : ∀ x y : Fin p → ℝ,
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      D (Matrix.diagonal x) (Matrix.diagonal y) = ∑ i, d (x i) (y i)
  continuousOn_first : ∀ b : ℝ, 0 < b → ContinuousOn (fun a : ℝ ↦ d a b) (Set.Ici 0)
  rearrange_le : ∀ x y : Fin p → ℝ,
    Monotone x → Monotone y → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      ∀ V ∈ Matrix.orthogonalGroup (Fin p) ℝ,
        D (Matrix.diagonal x) (Matrix.diagonal y) ≤
          D (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y)
  rearrange_eq_iff : ∀ x y : Fin p → ℝ,
    Monotone x → Monotone y → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      ∀ V ∈ Matrix.orthogonalGroup (Fin p) ℝ,
        D (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤ →
          (D (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
            D (Matrix.diagonal x) (Matrix.diagonal y) ↔
            IsRearrangementAligned x y V)

/-- Un-repaired literal rearrangement equality claim stating that equality holds if and only if
$V$ commutes with $\mathrm{Diag}(x^\uparrow)$. -/
def LiteralRearrangementEquality {p : ℕ} (D : MatrixDiv p) : Prop :=
  ∀ (x y : Fin p → ℝ), Monotone x → Monotone y → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    ∀ V ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      D (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤ →
        (D (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
          D (Matrix.diagonal x) (Matrix.diagonal y) ↔
          Matrix.diagonal x = V * Matrix.diagonal x * Vᵀ)

theorem D_conj_diagonal {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) {x y : Fin p → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    D (V * Matrix.diagonal x * Vᵀ) (V * Matrix.diagonal y * Vᵀ) = ∑ i, d (x i) (y i) := by
  rw [hSpec.orth_equiv _ _ V (Matrix.PosSemidef.diagonal hx) (Matrix.PosSemidef.diagonal hy) hV,
    hSpec.spectral x y hx hy]

theorem SpectralDivergence.d_nonneg {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ d a b := by
  have hnn := hSpec.nonneg _ _ (Matrix.PosSemidef.diagonal fun _ : Fin p ↦ ha)
    (Matrix.PosSemidef.diagonal fun _ : Fin p ↦ hb)
  rw [hSpec.spectral _ _ (fun _ ↦ ha) (fun _ ↦ hb)] at hnn
  cases h : d a b with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    have hsum : (∑ _ : Fin p, (r : WithTop ℝ)) = ↑((p : ℝ) * r) := by
      rw [← WithTop.coe_sum]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [h, hsum, ← WithTop.coe_zero, WithTop.coe_le_coe] at hnn
    exact nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr hp)

theorem SpectralDivergence.d_eq_zero_iff {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfin : d a b ≠ ⊤) : d a b = 0 ↔ a = b := by
  have hspec := hSpec.spectral (fun _ : Fin p ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨r, hr⟩
  have hsum : (∑ _ : Fin p, d a b) = ↑((p : ℝ) * r) := by
    rw [← hr, ← WithTop.coe_sum]; simp [Finset.sum_const, nsmul_eq_mul]
  have hne : D (Matrix.diagonal fun _ : Fin p ↦ a) (Matrix.diagonal fun _ ↦ b) ≠ ⊤ := by
    rw [hspec, hsum]; exact WithTop.coe_ne_top
  have heq := hSpec.eq_zero_iff _ _ (Matrix.PosSemidef.diagonal fun _ : Fin p ↦ ha)
    (Matrix.PosSemidef.diagonal fun _ : Fin p ↦ hb) hne
  rw [hspec, hsum, ← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero,
    or_iff_right (Nat.cast_ne_zero.mpr hp.ne')] at heq
  rw [← hr, ← WithTop.coe_zero, WithTop.coe_eq_coe, heq]
  exact ⟨fun h ↦ by simpa using congrFun (congrFun h ⟨0, hp⟩) ⟨0, hp⟩, fun h ↦ h ▸ rfl⟩

/-- Regularity conditions on the nominal spectrum and ambiguity radius. -/
structure InputRegularity {p : ℕ} (d : GenDiv) (xhat : Fin p → ℝ) (ε : ℝ) : Prop where
  diag_dom : ∀ i, d (xhat i) (xhat i) ≠ ⊤
  eps_pos : 0 < ε
  eps_lt_bar : (ε : WithTop ℝ) < ∑ i, d 0 (xhat i)

/-- Real-valued restriction of an extended-real divergence generator, defaulting to `0` at `⊤`. -/
noncomputable def dReal (d : GenDiv) (a b : ℝ) : ℝ := (d a b).untopD 0

theorem dReal_def (d : GenDiv) (a b : ℝ) : dReal d a b = (d a b).untopD 0 := rfl

@[simp]
theorem coe_dReal {d : GenDiv} {a b : ℝ} (h : d a b ≠ ⊤) :
    (dReal d a b : WithTop ℝ) = d a b := by
  rcases WithTop.ne_top_iff_exists.mp h with ⟨x, hx⟩; rw [dReal, ← hx]; rfl

/-- Smoothness and convexity assumptions on the divergence generator $d(\cdot, b)$ for $b > 0$. -/
structure GeneratorConvexSmooth (d : GenDiv) : Prop where
  finite_on_Ioc : ∀ b : ℝ, 0 < b → ∀ a ∈ Set.Ioc 0 b, d a b ≠ ⊤
  contDiffOn_Ioi : ∀ b : ℝ, 0 < b → ContDiffOn ℝ 2 (fun a ↦ dReal d a b) (Set.Ioi 0)
  convexOn_Ioc : ∀ b : ℝ, 0 < b → ConvexOn ℝ (Set.Ioc 0 b) (fun a ↦ dReal d a b)
  convexOn_Icc_of_ne_top : ∀ b : ℝ, 0 < b →
    d 0 b ≠ ⊤ → ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ dReal d a b)

/-- Second-order partial differential inequality on the divergence generator over
$\mathbb{R}_{++}^2$ ensuring condition number reduction. -/
structure GeneratorDiffIneq (d : GenDiv) : Prop where
  contDiffOn_prod : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ dReal d p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)
  diff_ineq : ∀ a b : ℝ, 0 < a → a < b →
    deriv (fun x ↦ dReal d x b) a ≤
      a * deriv (fun x ↦ deriv (fun y ↦ dReal d y b) x) a +
      b * deriv (fun y ↦ deriv (fun x ↦ dReal d x y) a) b

/-- Predicate expressing that $X$ is a shrinkage estimator relative to $\widehat{\Sigma}$, i.e.,
$X$ and $\widehat{\Sigma}$ share an orthonormal eigenbasis with $0 \le \lambda_i(X) \le
\lambda_i(\widehat{\Sigma})$ for all $i$. -/
def IsShrinkageEstimator {p : ℕ} (X Shat : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ V ∈ Matrix.orthogonalGroup (Fin p) ℝ, ∃ x xhat : Fin p → ℝ,
    (∀ i, 0 ≤ x i ∧ x i ≤ xhat i) ∧
    X = V * Matrix.diagonal x * Vᵀ ∧
    Shat = V * Matrix.diagonal xhat * Vᵀ

end AssumptionsAndProp1

section WitnessFinTwo

/-- Squared Frobenius divergence $D(X, Y) = \|X - Y\|_{\mathrm{F}}^2$ on matrices. -/
def quadDiv {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℝ) : WithTop ℝ := ↑(frobNormSq (X - Y))

/-- Quadratic divergence generator $d(a, b) = (a - b)^2$. -/
def quadGen (a b : ℝ) : WithTop ℝ := ↑((a - b) ^ 2)

private lemma fin2_ortho_entries {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    V 0 0 ^ 2 + V 0 1 ^ 2 = 1 ∧ V 1 0 ^ 2 + V 1 1 ^ 2 = 1 ∧
    V 0 0 * V 1 0 + V 0 1 * V 1 1 = 0 ∧ V 0 0 * V 0 1 + V 1 0 * V 1 1 = 0 := by
  have h1_00 := congrFun (congrFun hV.2 0) 0
  have h1_11 := congrFun (congrFun hV.2 1) 1
  have h1_01 := congrFun (congrFun hV.2 0) 1
  have h2_01 := congrFun (congrFun hV.1 0) 1
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    at h1_00 h1_11 h1_01 h2_01
  refine ⟨?_, ?_, h1_01, h2_01⟩ <;> nlinarith

private lemma fin2_conj_diag_eq (V : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    V * Matrix.diagonal x * Vᵀ =
      !![V 0 0 ^ 2 * x 0 + V 0 1 ^ 2 * x 1, V 0 0 * V 1 0 * x 0 + V 0 1 * V 1 1 * x 1;
         V 0 0 * V 1 0 * x 0 + V 0 1 * V 1 1 * x 1, V 1 0 ^ 2 * x 0 + V 1 1 ^ 2 * x 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> ring

private lemma fin2_conj_const_diag (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (c : ℝ) :
    V * Matrix.diagonal (fun _ ↦ c) * Vᵀ = Matrix.diagonal (fun _ ↦ c) := by
  obtain ⟨h00_01, h10_11, hrow, _⟩ := fin2_ortho_entries hV
  rw [fin2_conj_diag_eq]
  have h1 : V 0 0 ^ 2 * c + V 0 1 ^ 2 * c = c := by rw [← add_mul, h00_01, one_mul]
  have h2 : V 0 0 * V 1 0 * c + V 0 1 * V 1 1 * c = 0 := by rw [← add_mul, hrow, zero_mul]
  have h3 : V 1 0 ^ 2 * c + V 1 1 ^ 2 * c = c := by rw [← add_mul, h10_11, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

private lemma fin2_quad_rearrange_id (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    frobNormSq (V * Matrix.diagonal x * Vᵀ - Matrix.diagonal y) -
      frobNormSq (Matrix.diagonal x - Matrix.diagonal y) =
    2 * V 0 1 ^ 2 * (x 1 - x 0) * (y 1 - y 0) := by
  obtain ⟨h00_01, h10_11, hrow, _⟩ := fin2_ortho_entries hV
  rw [fin2_conj_diag_eq, frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, sub_zero]
  have hb2 : V 1 0 ^ 2 = V 0 1 ^ 2 := by nlinarith
  have ha2 : V 0 0 ^ 2 = 1 - V 0 1 ^ 2 := by linarith
  have hd2 : V 1 1 ^ 2 = 1 - V 0 1 ^ 2 := by linarith
  have h01 : V 0 0 * V 1 0 * x 0 + V 0 1 * V 1 1 * x 1 = V 0 1 * V 1 1 * (x 1 - x 0) := by
    rw [show V 0 0 * V 1 0 = -(V 0 1 * V 1 1) by linarith]; ring
  change (V 0 0 ^ 2 * x 0 + V 0 1 ^ 2 * x 1 - y 0) ^ 2 +
      (V 0 0 * V 1 0 * x 0 + V 0 1 * V 1 1 * x 1) ^ 2 +
      ((V 0 0 * V 1 0 * x 0 + V 0 1 * V 1 1 * x 1) ^ 2 +
      (V 1 0 ^ 2 * x 0 + V 1 1 ^ 2 * x 1 - y 1) ^ 2) -
      ((x 0 - y 0) ^ 2 + 0 ^ 2 + (0 ^ 2 + (x 1 - y 1) ^ 2)) =
    2 * V 0 1 ^ 2 * (x 1 - x 0) * (y 1 - y 0)
  rw [ha2, hb2, hd2, h01]
  have hsq : (V 0 1 * V 1 1 * (x 1 - x 0)) ^ 2 =
      V 0 1 ^ 2 * (1 - V 0 1 ^ 2) * (x 1 - x 0) ^ 2 := by
    rw [mul_pow, mul_pow, hd2]
  rw [hsq]; ring

private lemma spectralDivergence_quad_fin_two :
    SpectralDivergence (p := 2) quadDiv quadGen where
  nonneg X Y _ _ := by
    rw [quadDiv, ← WithTop.coe_zero, WithTop.coe_le_coe]; exact frobNormSq_nonneg _
  eq_zero_iff X Y _ _ _ := by
    rw [quadDiv, ← WithTop.coe_zero, WithTop.coe_eq_coe, frobNormSq_eq_zero_iff, sub_eq_zero]
  orth_equiv X Y V _ _ hV := by
    rw [quadDiv, quadDiv, WithTop.coe_eq_coe, show V * X * Vᵀ - V * Y * Vᵀ = V * (X - Y) * Vᵀ
      by simp only [Matrix.sub_mul, Matrix.mul_sub], frobNormSq_conj_orthogonal hV]
  spectral x y _ _ := by
    simp only [quadDiv, quadGen, ← WithTop.coe_sum, WithTop.coe_eq_coe]
    rw [show Matrix.diagonal x - Matrix.diagonal y = Matrix.diagonal (fun i ↦ x i - y i)
      by ext i j; by_cases hij : i = j <;> simp [hij], frobNormSq_diagonal, euclidNormSq]
  continuousOn_first b _ :=
    (WithTop.continuous_coe.comp ((continuous_id.sub continuous_const).pow 2)).continuousOn
  rearrange_le x y hx hy _ _ V hV := by
    rw [quadDiv, quadDiv, WithTop.coe_le_coe, ← sub_nonneg, fin2_quad_rearrange_id V hV x y]
    have hx01 : 0 ≤ x 1 - x 0 := sub_nonneg.mpr (hx (by decide : (0 : Fin 2) ≤ 1))
    have hy01 : 0 ≤ y 1 - y 0 := sub_nonneg.mpr (hy (by decide : (0 : Fin 2) ≤ 1))
    positivity
  rearrange_eq_iff x y _ _ _ _ V hV _ := by
    rw [quadDiv, quadDiv, WithTop.coe_eq_coe, ← sub_eq_zero, fin2_quad_rearrange_id V hV x y]
    obtain ⟨h00_01, _, hrow, _⟩ := fin2_ortho_entries hV
    have hv10_iff : V 1 0 = 0 ↔ V 0 1 = 0 := by
      refine ⟨fun h10 ↦ ?_, fun h01 ↦ ?_⟩
      · have h01_sq : V 0 1 ^ 2 = 1 - V 0 0 ^ 2 := by linarith
        rw [h10, mul_zero, zero_add] at hrow
        rcases mul_eq_zero.mp hrow with h01 | h11
        · exact h01
        · obtain ⟨_, h10_11, _, _⟩ := fin2_ortho_entries hV
          norm_num [h10, h11] at h10_11
      · rw [h01, zero_pow (by norm_num), add_zero] at h00_01
        rw [h01, zero_mul, add_zero] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (fun h ↦ by norm_num [h] at h00_01)
    constructor
    · intro hdiff i j hij a a' b b' ha hb hab
      have hab01 : a = 0 ∧ a' = 1 ∧ b = 0 ∧ b' = 1 := by
        fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp_all
      rcases hab01 with ⟨rfl, rfl, rfl, rfl⟩
      have hij01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        fin_cases i <;> fin_cases j <;> simp_all
      have hv01_ne : V 0 1 ≠ 0 := by
        rcases hij01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij
        · exact fun h ↦ hij (hv10_iff.mpr h)
      rcases mul_eq_zero.mp hdiff with h12 | hy01
      · rcases mul_eq_zero.mp h12 with h2v | hx01
        · exact absurd (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2v).resolve_left (by norm_num))) hv01_ne
        · exact Or.inr (sub_eq_zero.mp hx01).symm
      · exact Or.inl (sub_eq_zero.mp hy01).symm
    · intro halign
      by_cases hv01 : V 0 1 = 0
      · simp [hv01]
      · rcases halign 0 1 hv01 0 1 0 1 rfl rfl (Or.inl ⟨by simp, by simp, by simp⟩) with hy01 | hx01
        · rw [hy01]; ring
        · rw [hx01]; ring

private lemma dReal_quadGen (a b : ℝ) : dReal quadGen a b = (a - b) ^ 2 := rfl

private lemma quad_convex_ineq {x y b a b' : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b') (hab : a + b' = 1) :
    (a * x + b' * y - b) ^ 2 ≤ a * (x - b) ^ 2 + b' * (y - b) ^ 2 := by
  obtain rfl : b' = 1 - a := by linarith
  have hid : a * (x - b) ^ 2 + (1 - a) * (y - b) ^ 2 - (a * x + (1 - a) * y - b) ^ 2 =
      a * (1 - a) * (x - y) ^ 2 := by ring
  linarith [show 0 ≤ a * (1 - a) * (x - y) ^ 2 by positivity]

private lemma generatorConvexSmooth_quad : GeneratorConvexSmooth quadGen where
  finite_on_Ioc _ _ _ _ := WithTop.coe_ne_top
  contDiffOn_Ioi b _ := by
    simp_rw [dReal_quadGen]; exact ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
  convexOn_Ioc b _ := ⟨convex_Ioc 0 b, fun _ _ _ _ _ _ ha hb' hab ↦ by
    simp_rw [dReal_quadGen, smul_eq_mul]; exact quad_convex_ineq ha hb' hab⟩
  convexOn_Icc_of_ne_top b _ _ := ⟨convex_Icc 0 b, fun _ _ _ _ _ _ ha hb' hab ↦ by
    simp_rw [dReal_quadGen, smul_eq_mul]; exact quad_convex_ineq ha hb' hab⟩

private lemma generatorDiffIneq_quad : GeneratorDiffIneq quadGen where
  contDiffOn_prod := by
    simp_rw [dReal_quadGen]; exact ((contDiff_fst.sub contDiff_snd).pow 2).contDiffOn
  diff_ineq a b _ _ := by
    simp_rw [dReal_quadGen]
    have hd1 : ∀ x y : ℝ, deriv (fun z : ℝ ↦ (z - y) ^ 2) x = 2 * (x - y) := fun x y ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ (z - y) ^ 2) (2 * (x - y)) x := by
        convert ((hasDerivAt_id x).sub_const y).pow 2 using 1 <;> [ext z; skip] <;> simp
      exact hd.deriv
    have hd11 : deriv (fun x : ℝ ↦ deriv (fun z : ℝ ↦ (z - b) ^ 2) x) a = 2 := by
      simp_rw [hd1]
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * (x - b)) 2 a := by
        convert ((hasDerivAt_id a).sub_const b).const_mul 2 using 1 <;> [ext z; skip] <;> simp
      exact hd.deriv
    have hd12 : deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (z - y) ^ 2) a) b = -2 := by
      simp_rw [hd1]
      have hd : HasDerivAt (fun y : ℝ ↦ 2 * (a - y)) (-2) b := by
        convert ((hasDerivAt_const b a).sub (hasDerivAt_id b)).const_mul 2 using 1 <;>
          [ext z; skip] <;> simp
      exact hd.deriv
    rw [hd1 a b, hd11, hd12]; linarith

private lemma minimaxProp_quad {p : ℕ} {Shat : Matrix (Fin p) (Fin p) ℝ}
    (hShat : Shat.PosSemidef) (hFrob : 0 < frobNormSq Shat) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < frobNormSq Shat) : MinimaxProp quadDiv Shat ε := by
  set α : ℝ := Real.sqrt (ε / frobNormSq Shat)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hε_pos hFrob)
  have hα_lt : α < 1 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt (div_nonneg hε_pos.le hFrob.le) ((div_lt_one hFrob).mpr hε_lt)
  set c : ℝ := 1 - α
  have hc_pos : 0 < c := sub_pos.mpr hα_lt
  set SStar : Matrix (Fin p) (Fin p) ℝ := c • Shat
  have hSStar_psd : SStar.PosSemidef := hShat.smul hc_pos.le
  have hSStar_mem : SStar ∈ UncertaintySet quadDiv Shat ε := by
    refine ⟨hSStar_psd, ?_⟩
    rw [quadDiv, WithTop.coe_le_coe, show SStar - Shat = (-α) • Shat from by
      ext i j; simp [SStar, c]; ring]
    have hfrob_smul : frobNormSq ((-α) • Shat) = α ^ 2 * frobNormSq Shat := by
      simp only [frobNormSq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]; ring
    rw [hfrob_smul, Real.sq_sqrt (div_nonneg hε_pos.le hFrob.le), div_mul_cancel₀ _ hFrob.ne']
  have hSStar_frob : frobNormSq SStar = c ^ 2 * frobNormSq Shat := by
    simp only [SStar, frobNormSq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]; ring
  have hBdd_primal : BddBelow (primalObj quadDiv Shat ε '' {X | X.PosSemidef}) :=
    ⟨dualObj SStar, fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ dualObj_le_primalObj hSStar_mem hX⟩
  have hBdd_dual : BddAbove (dualObj '' UncertaintySet quadDiv Shat ε) :=
    ⟨0, fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ dualObj_eq hS.1 ▸ by linarith [frobNormSq_nonneg S]⟩
  have hne_dual : (dualObj '' UncertaintySet quadDiv Shat ε).Nonempty :=
    ⟨dualObj SStar, ⟨SStar, hSStar_mem, rfl⟩⟩
  apply le_antisymm
  · have hprimal_le : primalObj quadDiv Shat ε SStar ≤ -frobNormSq SStar := by
      rw [primalObj]
      have hne_cse : ((fun S ↦ cseLoss S SStar) '' UncertaintySet quadDiv Shat ε).Nonempty :=
        ⟨cseLoss SStar SStar, ⟨SStar, hSStar_mem, rfl⟩⟩
      apply csSup_le hne_cse
      rintro y ⟨S, hS, rfl⟩
      have hcs : ((Shat - S)ᵀ * Shat).trace ≤ α * frobNormSq Shat := by
        have hsq := trace_transpose_mul_sq_le (Shat - S) Shat
        have hfrob_diff : frobNormSq (Shat - S) ≤ ε := by
          have hsym : frobNormSq (Shat - S) = frobNormSq (S - Shat) := by
            rw [frobNormSq_eq_sum_sq, frobNormSq_eq_sum_sq]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.sub_apply]; ring
          exact hsym ▸ WithTop.coe_le_coe.mp hS.2
        have hsq' : (((Shat - S)ᵀ * Shat).trace) ^ 2 ≤ (α * frobNormSq Shat) ^ 2 := by
          calc (((Shat - S)ᵀ * Shat).trace) ^ 2 ≤ frobNormSq (Shat - S) * frobNormSq Shat := hsq
            _ ≤ ε * frobNormSq Shat := mul_le_mul_of_nonneg_right hfrob_diff hFrob.le
            _ = (α * frobNormSq Shat) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (div_nonneg hε_pos.le hFrob.le)]; field_simp [hFrob.ne']
        exact le_of_sq_le_sq hsq' (mul_nonneg hα_pos.le hFrob.le)
      have hcse_exp : cseLoss S SStar =
          c ^ 2 * (Shat * Shat).trace - 2 * c * (S * Shat).trace := by
        simp [cseLoss, SStar, Matrix.trace_smul]; ring
      have hSt : Shatᵀ = Shat := hShat.1.eq
      have hS_t : Sᵀ = S := hS.1.1.eq
      have htr_id : ((Shat - S)ᵀ * Shat).trace = (Shat * Shat).trace - (S * Shat).trace := by
        rw [Matrix.transpose_sub, hSt, hS_t, Matrix.sub_mul, Matrix.trace_sub]
      have hfrob_hat : frobNormSq Shat = (Shat * Shat).trace := by rw [frobNormSq, hSt]
      have h1 : (Shat * Shat).trace - (S * Shat).trace ≤ α * (Shat * Shat).trace := by
        rw [← htr_id, ← hfrob_hat]; exact hcs
      change cseLoss S SStar ≤ -frobNormSq SStar
      rw [hSStar_frob, hfrob_hat, hcse_exp]; nlinarith
    calc sInf (primalObj quadDiv Shat ε '' {X | X.PosSemidef})
        ≤ primalObj quadDiv Shat ε SStar := csInf_le hBdd_primal ⟨SStar, hSStar_psd, rfl⟩
      _ ≤ -frobNormSq SStar := hprimal_le
      _ = dualObj SStar := (dualObj_eq hSStar_psd).symm
      _ ≤ sSup (dualObj '' UncertaintySet quadDiv Shat ε) :=
          le_csSup hBdd_dual ⟨SStar, hSStar_mem, rfl⟩
  · apply csSup_le hne_dual
    rintro y ⟨S, hS, rfl⟩
    have hne_primal : (primalObj quadDiv Shat ε '' {X | X.PosSemidef}).Nonempty :=
      ⟨primalObj quadDiv Shat ε SStar, ⟨SStar, hSStar_psd, rfl⟩⟩
    exact le_csInf hne_primal fun _ ⟨_, hX, hEq⟩ ↦ hEq ▸ dualObj_le_primalObj hS hX

/-- Existence of a non-degenerate $2 \times 2$ non-diagonal positive definite witness satisfying
all five structural assumptions simultaneously under the quadratic divergence. -/
theorem exists_core_witness_fin_two :
    ∃ (Shat : Matrix (Fin 2) (Fin 2) ℝ) (hShat : Shat.PosDef) (ε : ℝ),
      Shat 0 1 ≠ 0 ∧ MinimaxProp quadDiv Shat ε ∧ SpectralDivergence (p := 2) quadDiv quadGen ∧
      InputRegularity quadGen (eigAsc hShat.1) ε ∧ GeneratorConvexSmooth quadGen ∧
      GeneratorDiffIneq quadGen := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  let xspec : Fin 2 → ℝ := ![1, 3]
  let Shat : Matrix (Fin 2) (Fin 2) ℝ := V * Matrix.diagonal xspec * Vᵀ
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := ⟨
    by ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply] <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply] <;> norm_num⟩
  have hD_pd : (Matrix.diagonal xspec).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [xspec]
  have hShat_pd : Shat.PosDef := by
    have hV_unit : IsUnit V := ⟨⟨V, Vᵀ, hV_orth.2, hV_orth.1⟩, rfl⟩
    have hVt : Vᵀ = star V := rfl
    simpa [Shat, ← hVt] using hV_unit.posDef_star_right_conjugate_iff.mpr hD_pd
  have h01 : Shat 0 1 ≠ 0 := by
    rw [show Shat = !![57 / 25, -24 / 25; -24 / 25, 43 / 25] from by
      rw [show Shat = V * Matrix.diagonal xspec * Vᵀ from rfl, fin2_conj_diag_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, xspec] <;> norm_num]; norm_num
  have heig : eigAsc hShat_pd.1 = xspec :=
    (eigAsc_conj_orthogonal hD_pd.1 hV_orth hShat_pd.1).trans (eigAsc_diagonal_of_monotone
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [xspec]) hD_pd.1)
  have hfrob : frobNormSq Shat = 10 := by
    rw [frobNormSq_conj_orthogonal hV_orth, frobNormSq_diagonal, euclidNormSq, Fin.sum_univ_two]
    norm_num [xspec]
  refine ⟨Shat, hShat_pd, 1 / 2, h01,
    minimaxProp_quad hShat_pd.posSemidef (by linarith) (by norm_num) (by linarith),
    spectralDivergence_quad_fin_two, ?_, generatorConvexSmooth_quad, generatorDiffIneq_quad⟩
  rw [heig]
  exact ⟨fun _ ↦ WithTop.coe_ne_top, by norm_num, by
    simp only [quadGen, Fin.sum_univ_two, ← WithTop.coe_add, WithTop.coe_lt_coe]; norm_num [xspec]⟩

end WitnessFinTwo

end Papers.arxiv_2405_20124
