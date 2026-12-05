module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2410_12094.Defs

import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Topology.Circle.Metric

/-! # Generalized Block Andréief and Centered Unit-Circle Vandermonde Identities

Under standard Lean axioms, this module establishes the two determinantal identities underlying
normality of Laurent multiple orthogonal polynomials for Angelesco and AT systems on the unit
circle:

1. The **generalized block Andréief identity** (`det_blockStackMatrix_integral_eq` and its
   probability-measure $L^2(\mu)$ specialization `det_blockStackMatrix_integral_of_memLp`),
   expressing the determinant of an $N \times N$ matrix whose top $M$ rows are integral pairings
   $\int_X f_j(x) g_k(x)\,d\mu(x)$ and whose bottom $N - M$ rows form an arbitrary matrix $A$ as a
   $(1 / M!)$-weighted $M$-fold product integral, together with its iterated multi-block form
   (`det_multiBlockMatrix_integral_eq` and `det_multiBlockMatrix_integral_rev_eq`) for $r$ measures
   $\mu_1, \dots, \mu_r$ with block sizes $n_1, \dots, n_r$ summing to $N$.
2. The **centered unit-circle Vandermonde determinant** (`centeredVandermonde`), its factorization
   through the classical Vandermonde product (`centeredVandermonde_eq_prod_mul_vandermonde`), row
   permutation antisymmetry (`centeredVandermonde_comp_perm` and `centeredVandermonde_sigmaPerm`),
   and trigonometric and chord-length formulas (`centeredVandermonde_branchSqrt_eq_sin_prod` and
   `centeredVandermonde_branchSqrt_eq_norm_sub_prod`, plus the general half-angle helpers
   `centeredVandermonde_eq_sin_prod` and `centeredVandermonde_eq_norm_sub_prod`) for ordered angles
   on the unit circle.

## Main declarations

* Vertical block-stacking matrices: `upperLowerBlock`, `blockStackMatrix`, `multiBlockMatrix`,
  together with `_def` and `@[simp, grind =]` entry evaluation lemmas.
* Generalized block Andréief identity: `integrable_det_blockStackMatrix_mul_det`,
  `det_blockStackMatrix_integral_eq`, `det_blockStackMatrix_integral_of_memLp`.
* Iterated multi-block Andréief identity: `integrable_det_multiBlockMatrix_mul_prod_det`,
  `det_multiBlockMatrix_integral_eq`, `det_multiBlockMatrix_integral_rev_eq`.
* Centered half-power Vandermonde determinant: `centeredVandermondeMatrix`, `centeredVandermonde`,
  `centeredVandermonde_eq_prod_mul_vandermonde`, `centeredVandermonde_comp_perm`,
  `centeredVandermonde_comp_revPerm`, `centeredVandermonde_sigmaPerm`,
  `centeredVandermonde_eq_sin_prod`, `centeredVandermonde_eq_norm_sub_prod`,
  `centeredVandermonde_branchSqrt_eq_sin_prod`, `centeredVandermonde_branchSqrt_eq_norm_sub_prod`.
* Upper-endpoint branch-cut counterexample witness: `centeredVandermonde_icoBranch_endpoint_ne`.

## Source correspondence

Corresponds to Section `\label{ss:andreief}` (`\label{eq:Andreief}`,
`\label{eq:andreief proof step 1}`--`\label{eq:andreief proof step 4}`) and the multi-block
determinantal
steps in Section `\label{ss:Angelesco}`.

## Formalization Notes

Under the half-open `[t₀, t₀ + 2π)` argument convention `\label{eq:sqrt}` (`branchSqrt t₀`), the
centered Vandermonde identities `\label{eq:vandEven2}` and `\label{eq:vandEven3}` require the strict
upper bound `θ_N < t₀ + 2π` (`centeredVandermonde_branchSqrt_eq_sin_prod`,
`centeredVandermonde_branchSqrt_eq_norm_sub_prod`): at the upper endpoint `θ_N = t₀ + 2π` (`N ≥ 2`),
wrapping `e^{i(t₀ + 2π)} = e^{i t₀}` back to angle `t₀` flips `branchSqrt t₀ z_N` by `-1` and
multiplies `V_N(z)` by `(-1)^{N - 1}` (`centeredVandermonde_icoBranch_endpoint_ne`). -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_2410_12094

/-! ### Vertical block-stacking matrices -/

/-- Vertical stacking of an $M \times N$ upper matrix `U` above a $K \times N$ lower matrix `A`,
producing an $(M + K) \times N$ matrix over `ℂ`. -/
def upperLowerBlock {M K N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin K) (Fin N) ℂ) : Matrix (Fin (M + K)) (Fin N) ℂ :=
  Matrix.of fun i k ↦ Fin.addCases (fun j ↦ U j k) (fun j ↦ A j k) i

theorem upperLowerBlock_def {M K N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin K) (Fin N) ℂ) :
    upperLowerBlock U A = Matrix.of fun i k ↦ Fin.addCases (fun j ↦ U j k) (fun j ↦ A j k) i :=
  rfl

@[simp, grind =]
theorem upperLowerBlock_apply {M K N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin K) (Fin N) ℂ) (i : Fin (M + K)) (k : Fin N) :
    upperLowerBlock U A i k = Fin.addCases (fun j ↦ U j k) (fun j ↦ A j k) i :=
  rfl

/-- Upper-block entry evaluation for `upperLowerBlock`. -/
theorem upperLowerBlock_castAdd {M K N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin K) (Fin N) ℂ) (j : Fin M) (k : Fin N) :
    upperLowerBlock U A (Fin.castAdd K j) k = U j k := by
  simp [upperLowerBlock]

/-- Lower-block entry evaluation for `upperLowerBlock`. -/
theorem upperLowerBlock_natAdd {M K N : ℕ} (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin K) (Fin N) ℂ) (j : Fin K) (k : Fin N) :
    upperLowerBlock U A (Fin.natAdd M j) k = A j k := by
  simp [upperLowerBlock]

/-- Square $N \times N$ matrix formed for $M \le N$ by stacking an $M \times N$ upper block `U`
above an $(N - M) \times N$ lower block `A`. -/
def blockStackMatrix {M N : ℕ} (hMN : M ≤ N) (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (upperLowerBlock U A).submatrix (finCongr (Nat.add_sub_of_le hMN)).symm id

theorem blockStackMatrix_def {M N : ℕ} (hMN : M ≤ N) (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) :
    blockStackMatrix hMN U A =
      (upperLowerBlock U A).submatrix (finCongr (Nat.add_sub_of_le hMN)).symm id :=
  rfl

@[simp, grind =]
theorem blockStackMatrix_apply {M N : ℕ} (hMN : M ≤ N) (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) (i k : Fin N) :
    blockStackMatrix hMN U A i k =
      upperLowerBlock U A ((finCongr (Nat.add_sub_of_le hMN)).symm i) k :=
  rfl

/-- Entry evaluation of `blockStackMatrix` in the upper $M$ rows (`i < M`). -/
theorem blockStackMatrix_apply_of_lt {M N : ℕ} (hMN : M ≤ N) (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) {i : Fin N} (hi : (i : ℕ) < M) (k : Fin N) :
    blockStackMatrix hMN U A i k = U ⟨i, hi⟩ k := by
  have hcast : (finCongr (Nat.add_sub_of_le hMN)).symm i = Fin.castAdd (N - M) ⟨i, hi⟩ := by
    ext; rfl
  rw [blockStackMatrix_apply, hcast, upperLowerBlock_castAdd]

/-- Entry evaluation of `blockStackMatrix` in the lower $N - M$ rows (`M ≤ i`). -/
theorem blockStackMatrix_apply_of_ge {M N : ℕ} (hMN : M ≤ N) (U : Matrix (Fin M) (Fin N) ℂ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) {i : Fin N} (hi : M ≤ (i : ℕ)) (k : Fin N) :
    blockStackMatrix hMN U A i k = A ⟨(i : ℕ) - M, Nat.sub_lt_left_of_lt_add hi
      (by rw [Nat.add_sub_of_le hMN]; exact i.isLt)⟩ k := by
  have hnat : (finCongr (Nat.add_sub_of_le hMN)).symm i =
      Fin.natAdd M ⟨(i : ℕ) - M, Nat.sub_lt_left_of_lt_add hi
        (by rw [Nat.add_sub_of_le hMN]; exact i.isLt)⟩ := by
    ext; simp [Nat.add_sub_of_le hi]
  rw [blockStackMatrix_apply, hnat, upperLowerBlock_natAdd]

/-- Multi-block vertical stacking of $r$ blocks `B l : Matrix (Fin (n l)) (Fin K) ℂ` into a
$(\sum_l n_l) \times K$ matrix indexed via `finSigmaFinEquiv`. -/
def multiBlockMatrix {r K : ℕ} {n : Fin r → ℕ}
    (B : ∀ l : Fin r, Matrix (Fin (n l)) (Fin K) ℂ) :
    Matrix (Fin (∑ l : Fin r, n l)) (Fin K) ℂ :=
  Matrix.of fun p k ↦
    let q := finSigmaFinEquiv.symm p
    B q.1 q.2 k

theorem multiBlockMatrix_def {r K : ℕ} {n : Fin r → ℕ}
    (B : ∀ l : Fin r, Matrix (Fin (n l)) (Fin K) ℂ) :
    multiBlockMatrix B = Matrix.of fun p k ↦
      let q := finSigmaFinEquiv.symm p
      B q.1 q.2 k :=
  rfl

@[simp, grind =]
theorem multiBlockMatrix_apply {r K : ℕ} {n : Fin r → ℕ}
    (B : ∀ l : Fin r, Matrix (Fin (n l)) (Fin K) ℂ) (p : Fin (∑ l : Fin r, n l)) (k : Fin K) :
    multiBlockMatrix B p k = B (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 k :=
  rfl

/-- Block-indexed entry evaluation for `multiBlockMatrix` along `finSigmaFinEquiv`. -/
theorem multiBlockMatrix_finSigmaFinEquiv {r K : ℕ} {n : Fin r → ℕ}
    (B : ∀ l : Fin r, Matrix (Fin (n l)) (Fin K) ℂ) (l : Fin r) (j : Fin (n l)) (k : Fin K) :
    multiBlockMatrix B (finSigmaFinEquiv ⟨l, j⟩) k = B l j k := by
  rw [multiBlockMatrix_apply, Equiv.symm_apply_apply]

/-! ### Generalized block Andréief identity -/

private lemma sign_cast_inv_eq_self {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (((Equiv.Perm.sign σ)⁻¹ : ℤˣ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma det_upperLowerBlock_mul_det_eq_perm_sum {X : Type*} {M K : ℕ}
    (f : Fin M → X → ℂ) (g : Fin (M + K) → X → ℂ) (A : Matrix (Fin K) (Fin (M + K)) ℂ)
    (x : Fin M → X) :
    (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ g k (x j)) A).det *
        (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det =
      ∑ σ : Equiv.Perm (Fin (M + K)), ∑ τ : Equiv.Perm (Fin M),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin K, A i (σ (Fin.natAdd M i))) *
          ∏ j : Fin M, (f (τ j) (x j) * g (σ (Fin.castAdd K j)) (x j)) := by
  rw [← Matrix.det_transpose (upperLowerBlock _ A), Matrix.det_apply, Matrix.det_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [Fin.prod_univ_add]
  simp only [upperLowerBlock_castAdd, upperLowerBlock_natAdd, Matrix.of_apply]
  have hprod : (∏ j : Fin M, g (σ (Fin.castAdd K j)) (x j)) * (∏ j : Fin M, f (τ j) (x j)) =
      ∏ j : Fin M, (f (τ j) (x j) * g (σ (Fin.castAdd K j)) (x j)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
  calc (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ j : Fin M, g (σ (Fin.castAdd K j)) (x j)) *
            ∏ i : Fin K, A i (σ (Fin.natAdd M i)))) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j : Fin M, f (τ j) (x j))
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin K, A i (σ (Fin.natAdd M i))) *
          ((∏ j : Fin M, g (σ (Fin.castAdd K j)) (x j)) * ∏ j : Fin M, f (τ j) (x j)) := by ring
    _ = _ := by rw [hprod]

private def embedUpperPerm {M K : ℕ} (τ : Equiv.Perm (Fin M)) : Equiv.Perm (Fin (M + K)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (Equiv.refl (Fin K)))

private lemma embedUpperPerm_castAdd {M K : ℕ} (τ : Equiv.Perm (Fin M)) (j : Fin M) :
    embedUpperPerm (K := K) τ (Fin.castAdd K j) = Fin.castAdd K (τ j) := by
  change finSumFinEquiv (Equiv.Perm.sumCongr τ (Equiv.refl (Fin K))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))) = finSumFinEquiv (Sum.inl (τ j))
  simp

private lemma embedUpperPerm_natAdd {M K : ℕ} (τ : Equiv.Perm (Fin M)) (i : Fin K) :
    embedUpperPerm (K := K) τ (Fin.natAdd M i) = Fin.natAdd M i := by
  change finSumFinEquiv (Equiv.Perm.sumCongr τ (Equiv.refl (Fin K))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))) = finSumFinEquiv (Sum.inr i)
  simp

private lemma sign_embedUpperPerm {M K : ℕ} (τ : Equiv.Perm (Fin M)) :
    Equiv.Perm.sign (embedUpperPerm (K := K) τ) = Equiv.Perm.sign τ := by
  simp [embedUpperPerm]

private lemma integrable_det_upperLowerBlock_mul_det {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {M K : ℕ} {f : Fin M → X → ℂ} {g : Fin (M + K) → X → ℂ}
    (hfg : ∀ (j : Fin M) (k : Fin (M + K)), Integrable (fun x ↦ f j x * g k x) μ)
    (A : Matrix (Fin K) (Fin (M + K)) ℂ) :
    Integrable (fun x : Fin M → X ↦
      (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ g k (x j)) A).det *
        (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det)
      (Measure.pi fun _ : Fin M ↦ μ) := by
  rw [show (fun x : Fin M → X ↦
      (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ g k (x j)) A).det *
        (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det) = _ from
      funext (det_upperLowerBlock_mul_det_eq_perm_sum f g A)]
  exact integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦
    (Integrable.fintype_prod fun j ↦ hfg (τ j) (σ (Fin.castAdd K j))).const_mul _

private lemma integral_det_upperLowerBlock_mul_det_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {M K : ℕ} {f : Fin M → X → ℂ} {g : Fin (M + K) → X → ℂ}
    (hfg : ∀ (j : Fin M) (k : Fin (M + K)), Integrable (fun x ↦ f j x * g k x) μ)
    (A : Matrix (Fin K) (Fin (M + K)) ℂ) :
    ∫ x : Fin M → X,
        (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ g k (x j)) A).det *
          (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det
        ∂(Measure.pi fun _ : Fin M ↦ μ) =
      (M.factorial : ℂ) *
        (upperLowerBlock
          (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ ∫ x, f j x * g k x ∂μ) A).det := by
  have hint (σ : Equiv.Perm (Fin (M + K))) (τ : Equiv.Perm (Fin M)) :
      Integrable (fun x : Fin M → X ↦
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin K, A i (σ (Fin.natAdd M i))) *
          ∏ j : Fin M, (f (τ j) (x j) * g (σ (Fin.castAdd K j)) (x j)))
        (Measure.pi fun _ : Fin M ↦ μ) :=
    (Integrable.fintype_prod (μ := fun _ : Fin M ↦ μ)
      fun j ↦ hfg (τ j) (σ (Fin.castAdd K j))).const_mul _
  rw [show (fun x : Fin M → X ↦
      (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ g k (x j)) A).det *
        (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det) = _ from
      funext (det_upperLowerBlock_mul_det_eq_perm_sum f g A),
    integral_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
    Finset.sum_congr rfl fun σ _ ↦ integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
    Finset.sum_comm]
  have hterm (τ : Equiv.Perm (Fin M)) :
      (∑ σ : Equiv.Perm (Fin (M + K)),
        ∫ x : Fin M → X,
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i : Fin K, A i (σ (Fin.natAdd M i))) *
            ∏ j : Fin M, (f (τ j) (x j) * g (σ (Fin.castAdd K j)) (x j))
          ∂(Measure.pi fun _ : Fin M ↦ μ)) =
      (upperLowerBlock
        (Matrix.of fun (j : Fin M) (k : Fin (M + K)) ↦ ∫ x, f j x * g k x ∂μ) A).det := by
    rw [Finset.sum_congr rfl fun σ _ ↦ by
      rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin M ↦ μ) (f := fun j x ↦ f (τ j) x * g (σ (Fin.castAdd K j)) x)],
      ← Matrix.det_transpose (upperLowerBlock _ A), Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight (embedUpperPerm (K := K) τ⁻¹)) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulRight, Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
    rw [Fin.prod_univ_add]
    simp only [upperLowerBlock_castAdd, upperLowerBlock_natAdd, Matrix.of_apply]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign (σ * embedUpperPerm (K := K) τ⁻¹) : ℤ) : ℂ) := by
      rw [Equiv.Perm.sign_mul, sign_embedUpperPerm, Equiv.Perm.sign_inv, Units.val_mul,
        Int.cast_mul]
    have hlow : (∏ i : Fin K, A i (σ (Fin.natAdd M i))) =
        ∏ i : Fin K, A i ((σ * embedUpperPerm (K := K) τ⁻¹) (Fin.natAdd M i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Equiv.Perm.mul_apply, embedUpperPerm_natAdd]
    have hup : (∏ j : Fin M, ∫ x, f (τ j) x * g (σ (Fin.castAdd K j)) x ∂μ) =
        ∏ j : Fin M, ∫ x, f j x *
          g ((σ * embedUpperPerm (K := K) τ⁻¹) (Fin.castAdd K j)) x ∂μ := by
      refine Fintype.prod_equiv τ _ _ fun j ↦ ?_
      rw [Equiv.Perm.mul_apply, embedUpperPerm_castAdd]
      simp
    rw [hsign, hlow, hup]
    ring
  simp [hterm, Fintype.card_perm, Fintype.card_fin]

/-- Integrability of the product of the upper-evaluated block determinant and the $M \times M$
determinant under the $M$-fold product measure `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_det_blockStackMatrix_mul_det {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {M N : ℕ} (hMN : M ≤ N)
    {f : Fin M → X → ℂ} {g : Fin N → X → ℂ}
    (hfg : ∀ (j : Fin M) (k : Fin N), Integrable (fun x ↦ f j x * g k x) μ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) :
    Integrable (fun x : Fin M → X ↦
      (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A).det *
        (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det)
      (Measure.pi fun _ : Fin M ↦ μ) := by
  let e : Fin (M + (N - M)) ≃ Fin N := finCongr (Nat.add_sub_of_le hMN)
  have hdet (x : Fin M → X) :
      (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A).det =
        (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + (N - M))) ↦ g (e k) (x j))
          (A.submatrix id e)).det := by
    have hsub : blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A =
        (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + (N - M))) ↦ g (e k) (x j))
          (A.submatrix id e)).submatrix e.symm e.symm := by
      ext i k
      simp only [blockStackMatrix_apply, Matrix.submatrix_apply]
      cases e.symm i using Fin.addCases with
      | left j => simp
      | right j => simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  simp_rw [hdet]
  exact integrable_det_upperLowerBlock_mul_det (fun j k ↦ hfg j (e k)) (A.submatrix id e)

/-- **Generalized block Andréief identity** on a $\sigma$-finite measure space $(X, \mu)$: for
$M \le N$, integrable pairings $f_j g_k \in L^1(\mu)$, and any $(N - M) \times N$ lower block $A$,
the determinant of the stacked $N \times N$ matrix with upper block
$\left(\int_X f_j(x) g_k(x)\,d\mu(x)\right)$ equals $(M!)^{-1}$ times the $M$-fold product integral
of $\det\binom{g_k(x_j)}{A} \det(f_l(x_j))$. -/
theorem det_blockStackMatrix_integral_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {M N : ℕ} (hMN : M ≤ N)
    {f : Fin M → X → ℂ} {g : Fin N → X → ℂ}
    (hfg : ∀ (j : Fin M) (k : Fin N), Integrable (fun x ↦ f j x * g k x) μ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) :
    (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ ∫ x, f j x * g k x ∂μ) A).det =
      (M.factorial : ℂ)⁻¹ *
        ∫ x : Fin M → X,
          (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A).det *
            (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det
          ∂(Measure.pi fun _ : Fin M ↦ μ) := by
  let e : Fin (M + (N - M)) ≃ Fin N := finCongr (Nat.add_sub_of_le hMN)
  have hsub_lhs :
      blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ ∫ x, f j x * g k x ∂μ) A =
        (upperLowerBlock
          (Matrix.of fun (j : Fin M) (k : Fin (M + (N - M))) ↦ ∫ x, f j x * g (e k) x ∂μ)
          (A.submatrix id e)).submatrix e.symm e.symm := by
    ext i k
    simp only [blockStackMatrix_apply, Matrix.submatrix_apply]
    cases e.symm i using Fin.addCases with
    | left j => simp
    | right j => simp
  have hsub_rhs (x : Fin M → X) :
      blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A =
        (upperLowerBlock (Matrix.of fun (j : Fin M) (k : Fin (M + (N - M))) ↦ g (e k) (x j))
          (A.submatrix id e)).submatrix e.symm e.symm := by
    ext i k
    simp only [blockStackMatrix_apply, Matrix.submatrix_apply]
    cases e.symm i using Fin.addCases with
    | left j => simp
    | right j => simp
  rw [hsub_lhs, Matrix.det_submatrix_equiv_self]
  simp_rw [hsub_rhs, Matrix.det_submatrix_equiv_self]
  rw [integral_det_upperLowerBlock_mul_det_eq (fun j k ↦ hfg j (e k)) (A.submatrix id e),
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), one_mul]

/-- Probability-measure $L^2(\mu)$ specialization of the generalized block Andréief identity:
when $f_j \in L^2(\mu)$ and $g_k \in L^2(\mu)$ on a probability space $(X, \mu)$ and
$M \le N$, Cauchy--Schwarz supplies integrability of all products $f_j g_k$ and yields the
block determinantal formula. -/
theorem det_blockStackMatrix_integral_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {M N : ℕ} (hMN : M ≤ N)
    {f : Fin M → X → ℂ} {g : Fin N → X → ℂ}
    (hf : ∀ j : Fin M, MemLp (f j) 2 μ) (hg : ∀ k : Fin N, MemLp (g k) 2 μ)
    (A : Matrix (Fin (N - M)) (Fin N) ℂ) :
    (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ ∫ x, f j x * g k x ∂μ) A).det =
      (M.factorial : ℂ)⁻¹ *
        ∫ x : Fin M → X,
          (blockStackMatrix hMN (Matrix.of fun (j : Fin M) (k : Fin N) ↦ g k (x j)) A).det *
            (Matrix.of fun (l j : Fin M) ↦ f l (x j)).det
          ∂(Measure.pi fun _ : Fin M ↦ μ) :=
  det_blockStackMatrix_integral_eq hMN (fun j k ↦ (hf j).integrable_mul (hg k)) A

/-! ### Iterated multi-block Andréief identity -/

private def embedSigmaPerm {r : ℕ} {n : Fin r → ℕ} (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) :
    Equiv.Perm (Fin (∑ l : Fin r, n l)) :=
  finSigmaFinEquiv.permCongr (Equiv.Perm.sigmaCongrRight τ)

private lemma embedSigmaPerm_finSigmaFinEquiv {r : ℕ} {n : Fin r → ℕ}
    (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) (l : Fin r) (j : Fin (n l)) :
    embedSigmaPerm τ (finSigmaFinEquiv ⟨l, j⟩) = finSigmaFinEquiv ⟨l, τ l j⟩ := by
  change finSigmaFinEquiv (Equiv.Perm.sigmaCongrRight τ
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩))) = finSigmaFinEquiv ⟨l, τ l j⟩
  rw [Equiv.symm_apply_apply]
  rfl

private def sigmaFinSuccEquiv {r : ℕ} (n : Fin (r + 1) → ℕ) :
    (Σ l : Fin (r + 1), Fin (n l)) ≃
      (Σ l : Fin r, Fin (n l.castSucc)) ⊕ Fin (n (Fin.last r)) where
  toFun p :=
    if h : (p.1 : ℕ) < r then Sum.inl ⟨⟨p.1, h⟩, p.2⟩
    else Sum.inr ((Fin.cast (by
      congr 1; ext; simp only [Fin.val_last]; have := p.1.isLt; omega)) p.2)
  invFun
    | Sum.inl ⟨l, j⟩ => ⟨l.castSucc, j⟩
    | Sum.inr j => ⟨Fin.last r, j⟩
  left_inv p := by
    rcases p with ⟨⟨l, hl⟩, j⟩
    by_cases h : l < r
    · simp [h]
    · have hle : l = r := by omega
      subst hle
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      apply Sigma.ext
      · exact Fin.ext rfl
      · simp
  right_inv x := by
    rcases x with ⟨⟨l, hl⟩, j⟩ | j
    · simp [hl]
    · simp

private lemma sign_sigmaCongrRight :
    ∀ {r : ℕ} {n : Fin r → ℕ} (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))),
      Equiv.Perm.sign (Equiv.Perm.sigmaCongrRight τ) = ∏ l : Fin r, Equiv.Perm.sign (τ l)
  | 0, _, τ => by
    have h1 : Equiv.Perm.sigmaCongrRight τ = 1 :=
      Equiv.ext fun ⟨l, _⟩ ↦ l.elim0
    rw [h1, Equiv.Perm.sign_one, Fin.prod_univ_zero]
  | r + 1, n, τ => by
    let e := sigmaFinSuccEquiv n
    have hconj : e.permCongr (Equiv.Perm.sigmaCongrRight τ) =
        Equiv.Perm.sumCongr (Equiv.Perm.sigmaCongrRight fun l : Fin r ↦ τ l.castSucc)
          (τ (Fin.last r)) := by
      ext x
      rcases x with ⟨⟨l, hl⟩, j⟩ | j
      · change e (Equiv.Perm.sigmaCongrRight τ (e.symm (Sum.inl ⟨⟨l, hl⟩, j⟩))) =
          Sum.inl ⟨⟨l, hl⟩, τ ⟨l, by omega⟩ j⟩
        have hs : e.symm (Sum.inl ⟨⟨l, hl⟩, j⟩) = ⟨⟨l, by omega⟩, j⟩ := rfl
        rw [hs]
        change e ⟨⟨l, by omega⟩, τ ⟨l, by omega⟩ j⟩ = Sum.inl ⟨⟨l, hl⟩, τ ⟨l, by omega⟩ j⟩
        simp [e, sigmaFinSuccEquiv, hl]
      · change e (Equiv.Perm.sigmaCongrRight τ (e.symm (Sum.inr j))) =
          Sum.inr (τ (Fin.last r) j)
        have hs : e.symm (Sum.inr j) = ⟨Fin.last r, j⟩ := rfl
        rw [hs]
        change e ⟨Fin.last r, τ (Fin.last r) j⟩ = Sum.inr (τ (Fin.last r) j)
        simp [e, sigmaFinSuccEquiv]
    rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr,
      sign_sigmaCongrRight (fun l : Fin r ↦ τ l.castSucc), Fin.prod_univ_castSucc]

private lemma sign_embedSigmaPerm {r : ℕ} {n : Fin r → ℕ}
    (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) :
    Equiv.Perm.sign (embedSigmaPerm τ) = ∏ l : Fin r, Equiv.Perm.sign (τ l) := by
  rw [embedSigmaPerm, Equiv.Perm.sign_permCongr, sign_sigmaCongrRight]

private lemma det_multiBlockMatrix_mul_prod_det_eq_perm_sum {X : Type*} {r : ℕ} {n : Fin r → ℕ}
    (f : ∀ l : Fin r, Fin (n l) → X → ℂ) (g : Fin (∑ l : Fin r, n l) → X → ℂ)
    (z : ∀ l : Fin r, Fin (n l) → X) :
    (multiBlockMatrix fun l ↦
        Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
        (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det) =
      ∑ σ : Equiv.Perm (Fin (∑ l : Fin r, n l)),
        ∑ τ : ∀ l : Fin r, Equiv.Perm (Fin (n l)),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
            ∏ l : Fin r, ∏ j : Fin (n l),
              (f l (τ l j) (z l j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) := by
  have hprod_det : (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det) =
      ∑ τ : ∀ l : Fin r, Equiv.Perm (Fin (n l)),
        (∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
          ∏ l : Fin r, ∏ j : Fin (n l), f l (τ l j) (z l j) := by
    simp_rw [Matrix.det_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
  have hbig_det :
      (multiBlockMatrix fun l ↦
          Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det =
        ∑ σ : Equiv.Perm (Fin (∑ l : Fin r, n l)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ l : Fin r, ∏ j : Fin (n l), g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [multiBlockMatrix_finSigmaFinEquiv, Matrix.of_apply]
  rw [hbig_det, hprod_det, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hmerge :
      (∏ l : Fin r, ∏ j : Fin (n l), g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) *
          (∏ l : Fin r, ∏ j : Fin (n l), f l (τ l j) (z l j)) =
        ∏ l : Fin r, ∏ j : Fin (n l),
          (f l (τ l j) (z l j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_comm _ _
  calc (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ l : Fin r, ∏ j : Fin (n l), g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) *
        ((∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
          ∏ l : Fin r, ∏ j : Fin (n l), f l (τ l j) (z l j))
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
          ((∏ l : Fin r, ∏ j : Fin (n l), g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) *
            ∏ l : Fin r, ∏ j : Fin (n l), f l (τ l j) (z l j)) := by ring
    _ = _ := by rw [hmerge]

/-- Integrability of the multi-block Andréief integrand under the iterated product measure
`Measure.pi fun l ↦ Measure.pi fun _ : Fin (n l) ↦ μ l`. -/
theorem integrable_det_multiBlockMatrix_mul_prod_det {X : Type*} [MeasurableSpace X] {r : ℕ}
    {n : Fin r → ℕ} {μ : Fin r → Measure X} [∀ l, SigmaFinite (μ l)]
    {f : ∀ l : Fin r, Fin (n l) → X → ℂ} {g : Fin (∑ l : Fin r, n l) → X → ℂ}
    (hfg : ∀ (l : Fin r) (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)),
      Integrable (fun x ↦ f l j x * g k x) (μ l)) :
    Integrable (fun z : ∀ l : Fin r, Fin (n l) → X ↦
      (multiBlockMatrix fun l ↦
          Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
        ∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
      (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) := by
  rw [show (fun z : ∀ l : Fin r, Fin (n l) → X ↦
      (multiBlockMatrix fun l ↦
          Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
        ∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det) = _ from
      funext (det_multiBlockMatrix_mul_prod_det_eq_perm_sum f g)]
  refine integrable_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ ?_
  refine (Integrable.fintype_prod_dep (f := fun (l : Fin r) (zl : Fin (n l) → X) ↦
      ∏ j : Fin (n l), (f l (τ l j) (zl j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (zl j)))
    fun l ↦ Integrable.fintype_prod fun j ↦ hfg l (τ l j) (σ (finSigmaFinEquiv ⟨l, j⟩))).const_mul _

/-- **Iterated multi-block Andréief identity**: for $r$ $\sigma$-finite measures $\mu_l$, block
sizes $n_l$ with $N = \sum_l n_l$, block row functions $f_{l, j}$, and common column functions
$g_k$ with $f_{l, j} g_k \in L^1(\mu_l)$, the determinant of the $N \times N$ stacked moment matrix
equals $(\prod_l n_l!)^{-1}$ times the product-measure integral of the big evaluation determinant
multiplied by $\prod_l \det(f_{l, a}(z_{l, b}))$. -/
theorem det_multiBlockMatrix_integral_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    {n : Fin r → ℕ} {μ : Fin r → Measure X} [∀ l, SigmaFinite (μ l)]
    {f : ∀ l : Fin r, Fin (n l) → X → ℂ} {g : Fin (∑ l : Fin r, n l) → X → ℂ}
    (hfg : ∀ (l : Fin r) (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)),
      Integrable (fun x ↦ f l j x * g k x) (μ l)) :
    (multiBlockMatrix fun l ↦
        Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ x, f l j x * g k x ∂(μ l)).det =
      (∏ l : Fin r, ((n l).factorial : ℂ))⁻¹ *
        ∫ z : ∀ l : Fin r, Fin (n l) → X,
          (multiBlockMatrix fun l ↦
              Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
            (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
          ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) := by
  let ν : Measure (∀ l : Fin r, Fin (n l) → X) :=
    Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l
  have hint (σ : Equiv.Perm (Fin (∑ l : Fin r, n l)))
      (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) :
      Integrable (fun z : ∀ l : Fin r, Fin (n l) → X ↦
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
          ∏ l : Fin r, ∏ j : Fin (n l),
            (f l (τ l j) (z l j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j))) ν :=
    (Integrable.fintype_prod_dep (f := fun (l : Fin r) (zl : Fin (n l) → X) ↦
        ∏ j : Fin (n l), (f l (τ l j) (zl j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (zl j)))
      fun l ↦ Integrable.fintype_prod fun j ↦
        hfg l (τ l j) (σ (finSigmaFinEquiv ⟨l, j⟩))).const_mul _
  have hint_eq :
      ∫ z : ∀ l : Fin r, Fin (n l) → X,
          (multiBlockMatrix fun l ↦
              Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
            (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det) ∂ν =
        (∏ l : Fin r, ((n l).factorial : ℂ)) *
          (multiBlockMatrix fun l ↦
            Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
              ∫ x, f l j x * g k x ∂(μ l)).det := by
    rw [show (fun z : ∀ l : Fin r, Fin (n l) → X ↦
        (multiBlockMatrix fun l ↦
            Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
          ∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det) = _ from
        funext (det_multiBlockMatrix_mul_prod_det_eq_perm_sum f g),
      integral_finsetSum Finset.univ fun σ _ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
      Finset.sum_congr rfl fun σ _ ↦ integral_finsetSum Finset.univ fun τ _ ↦ hint σ τ,
      Finset.sum_comm]
    have hterm (τ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) :
        (∑ σ : Equiv.Perm (Fin (∑ l : Fin r, n l)),
          ∫ z : ∀ l : Fin r, Fin (n l) → X,
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) *
              ∏ l : Fin r, ∏ j : Fin (n l),
                (f l (τ l j) (z l j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (z l j)) ∂ν) =
        (multiBlockMatrix fun l ↦
          Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
            ∫ x, f l j x * g k x ∂(μ l)).det := by
      rw [Finset.sum_congr rfl fun σ _ ↦ by
        rw [integral_const_mul,
          MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l)
            (f := fun (l : Fin r) (zl : Fin (n l) → X) ↦
              ∏ j : Fin (n l), (f l (τ l j) (zl j) * g (σ (finSigmaFinEquiv ⟨l, j⟩)) (zl j))),
          Finset.prod_congr rfl fun l _ ↦
            MeasureTheory.integral_fintype_prod_eq_prod
              (μ := fun _ : Fin (n l) ↦ μ l)
              (f := fun j x ↦ f l (τ l j) x * g (σ (finSigmaFinEquiv ⟨l, j⟩)) x)],
        ← Matrix.det_transpose, Matrix.det_apply]
      refine Fintype.sum_equiv (Equiv.mulRight (embedSigmaPerm fun l ↦ (τ l)⁻¹)) _ _ fun σ ↦ ?_
      simp only [Equiv.coe_mulRight, Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ l : Fin r, ((Equiv.Perm.sign (τ l) : ℤ) : ℂ)) =
          ((Equiv.Perm.sign (σ * embedSigmaPerm fun l ↦ (τ l)⁻¹) : ℤ) : ℂ) := by
        rw [Equiv.Perm.sign_mul, sign_embedSigmaPerm, Units.val_mul, Int.cast_mul]
        congr 1
        rw [Units.coe_prod, Int.cast_prod]
        exact Finset.prod_congr rfl fun l _ ↦ by rw [Equiv.Perm.sign_inv]
      rw [hsign]
      congr 1
      rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      refine Fintype.prod_equiv (τ l) _ _ fun j ↦ ?_
      change ∫ x, f l (τ l j) x * g (σ (finSigmaFinEquiv ⟨l, j⟩)) x ∂(μ l) =
        multiBlockMatrix (fun l ↦ Matrix.of fun j k ↦ ∫ x, f l j x * g k x ∂(μ l))
          (finSigmaFinEquiv ⟨l, τ l j⟩)
          ((σ * embedSigmaPerm fun l ↦ (τ l)⁻¹) (finSigmaFinEquiv ⟨l, τ l j⟩))
      rw [multiBlockMatrix_finSigmaFinEquiv, Matrix.of_apply, Equiv.Perm.mul_apply,
        embedSigmaPerm_finSigmaFinEquiv]
      simp
    simp [hterm, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  have hne : (∏ l : Fin r, ((n l).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n l))
  rw [hint_eq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma sum_Ioi_card_eq_mul_sub_div_two (N : ℕ) :
    ∑ j : Fin N, (Finset.Ioi j).card = N * (N - 1) / 2 := by
  have hsum : (∑ j : Fin N, (Finset.Ioi j).card) =
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ by simpa using hp)
      (fun p hp q hq hpq ↦ by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Prod.mk.injEq] at hpq
        exact Sigma.ext hpq.1 (heq_of_eq hpq.2))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩)
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion :
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) =
        Finset.offDiag (Finset.univ : Finset (Fin N)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hswap :
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
      (fun p _ q _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  have hoff := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hswap, ← two_mul, Finset.offDiag_card,
    Finset.card_fin] at hoff
  have hdiv : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = (N * N - N) / 2 := by
    omega
  rw [hsum, hdiv]
  cases N with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    rw [hmul, Nat.add_sub_cancel]

private lemma sign_revPerm (m : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : ℂ) =
      (-1 : ℂ) ^ (m * (m - 1) / 2) := by
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde (fun i : Fin m ↦ (i : ℂ))
  have hne : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hrev : (M.submatrix Fin.revPerm id).det = (-1 : ℂ) ^ (m * (m - 1) / 2) * M.det := by
    have hsub : M.submatrix Fin.revPerm id =
        Matrix.vandermonde (fun i : Fin m ↦ ((Fin.rev i : ℕ) : ℂ)) := by
      ext i j; rfl
    have h1 : (M.submatrix Fin.revPerm id).det =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((Fin.rev j : ℕ) : ℂ) - ((Fin.rev i : ℕ) : ℂ)) := by
      rw [hsub, Matrix.det_vandermonde]
    have h2 : M.det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) :=
      Matrix.det_vandermonde (fun i : Fin m ↦ (i : ℂ))
    rw [h1, h2]
    have hbij :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((Fin.rev j : ℕ) : ℂ) - ((Fin.rev i : ℕ) : ℂ))) =
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-(((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) := by
      have hsig1 :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((Fin.rev j : ℕ) : ℂ) - ((Fin.rev i : ℕ) : ℂ))) =
            ∏ p ∈ (Finset.univ : Finset (Fin m)).sigma Finset.Ioi,
              (((Fin.rev p.2 : ℕ) : ℂ) - ((Fin.rev p.1 : ℕ) : ℂ)) :=
        (Finset.prod_sigma' (Finset.univ : Finset (Fin m)) Finset.Ioi
          (fun i j ↦ (((Fin.rev j : ℕ) : ℂ) - ((Fin.rev i : ℕ) : ℂ))))
      have hsig2 :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-(((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)))) =
            ∏ p ∈ (Finset.univ : Finset (Fin m)).sigma Finset.Ioi,
              (-(((p.2 : ℕ) : ℂ) - ((p.1 : ℕ) : ℂ))) :=
        (Finset.prod_sigma' (Finset.univ : Finset (Fin m)) Finset.Ioi
          (fun i j ↦ (-(((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)))))
      rw [hsig1, hsig2]
      refine Finset.prod_bij (fun p _ ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩)
        (fun p hp ↦ ?_) (fun p _ q _ hpq ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp
      · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpq
        have h1' : _ = _ := Fin.rev_injective hpq.2
        have h2' : _ = _ := Fin.rev_injective hpq.1
        subst h1'; subst h2'; rfl
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        refine ⟨⟨Fin.rev p.2, Fin.rev p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
          exact Fin.rev_lt_rev.mpr hp
        · ext <;> simp
      · simp
    have hneg :
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-(((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)))) =
          (-1 : ℂ) ^ (m * (m - 1) / 2) *
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) := by
      have hrewrite :
          (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-(((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)))) =
            ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((-1 : ℂ) * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ))) := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_; ring
      rw [hrewrite]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [Finset.prod_pow_eq_pow_sum, sum_Ioi_card_eq_mul_sub_div_two]
    rw [hbij, hneg]
  rw [Matrix.det_permute] at hrev
  have hrev' : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : ℂ) * M.det =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * M.det := by
    simpa [Units.smul_def, zsmul_eq_mul] using hrev
  exact mul_right_cancel₀ hne hrev'

/-- Iterated multi-block Andréief identity with the $l$-th auxiliary block determinant written in
decreasing row order $a = 0, \dots, n_l - 1 \mapsto \mathrm{rev}(a)$, introducing the explicit sign
factor $(-1)^{\sum_l n_l(n_l - 1)/2}$ corresponding to the moment-matrix block convention. -/
theorem det_multiBlockMatrix_integral_rev_eq {X : Type*} [MeasurableSpace X] {r : ℕ}
    {n : Fin r → ℕ} {μ : Fin r → Measure X} [∀ l, SigmaFinite (μ l)]
    {f : ∀ l : Fin r, Fin (n l) → X → ℂ} {g : Fin (∑ l : Fin r, n l) → X → ℂ}
    (hfg : ∀ (l : Fin r) (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)),
      Integrable (fun x ↦ f l j x * g k x) (μ l)) :
    (multiBlockMatrix fun l ↦
        Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ x, f l j x * g k x ∂(μ l)).det =
      ((-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2)) *
          (∏ l : Fin r, ((n l).factorial : ℂ))⁻¹ *
        ∫ z : ∀ l : Fin r, Fin (n l) → X,
          (multiBlockMatrix fun l ↦
              Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
            (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (z l b)).det)
          ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) := by
  have hrev (l : Fin r) (zl : Fin (n l) → X) :
      (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (zl b)).det =
        (-1 : ℂ) ^ (n l * (n l - 1) / 2) *
          (Matrix.of fun (a b : Fin (n l)) ↦ f l a (zl b)).det := by
    have hmat :
        (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (zl b)) =
          (Matrix.of fun (a b : Fin (n l)) ↦ f l a (zl b)).submatrix Fin.revPerm id := by
      ext a b; rfl
    rw [hmat, Matrix.det_permute]
    congr 1
    simpa [Units.smul_def, zsmul_eq_mul] using sign_revPerm (n l)
  have hprod_rev (z : ∀ l : Fin r, Fin (n l) → X) :
      (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (z l b)).det) =
        (-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) *
          ∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det := by
    simp_rw [hrev, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [det_multiBlockMatrix_integral_eq hfg]
  simp_rw [hprod_rev]
  have hpull :
      ∫ z : ∀ l : Fin r, Fin (n l) → X,
          (multiBlockMatrix fun l ↦
              Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
            ((-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) *
              ∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
          ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) =
        (-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) *
          ∫ z : ∀ l : Fin r, Fin (n l) → X,
            (multiBlockMatrix fun l ↦
                Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
              (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
            ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring
  rw [hpull]
  have hsq : (-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) *
      (-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow]
  calc (∏ l : Fin r, ((n l).factorial : ℂ))⁻¹ *
        ∫ z : ∀ l : Fin r, Fin (n l) → X,
          (multiBlockMatrix fun l ↦
              Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
            (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
          ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l)
      = ((-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2) *
          (-1 : ℂ) ^ (∑ l : Fin r, n l * (n l - 1) / 2)) *
          ((∏ l : Fin r, ((n l).factorial : ℂ))⁻¹ *
            ∫ z : ∀ l : Fin r, Fin (n l) → X,
              (multiBlockMatrix fun l ↦
                  Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦ g k (z l j)).det *
                (∏ l : Fin r, (Matrix.of fun (a b : Fin (n l)) ↦ f l a (z l b)).det)
              ∂(Measure.pi fun l : Fin r ↦ Measure.pi fun _ : Fin (n l) ↦ μ l)) := by
        rw [hsq, one_mul]
    _ = _ := by ring

/-! ### Centered unit-circle Vandermonde determinant -/

/-- The $N \times N$ centered half-power Vandermonde matrix with $(j, k)$-entry
$(s(z_j))^{-(N - 1) + 2k}$ parameterized by $s : \mathbb{C} \to \mathbb{C}$. -/
def centeredVandermondeMatrix (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k : Fin N ↦ (s (z j)) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ))

theorem centeredVandermondeMatrix_def (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) :
    centeredVandermondeMatrix s N z =
      Matrix.of fun j k : Fin N ↦ (s (z j)) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ)) :=
  rfl

@[simp, grind =]
theorem centeredVandermondeMatrix_apply (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) (j k : Fin N) :
    centeredVandermondeMatrix s N z j k = (s (z j)) ^ (-((N : ℤ) - 1) + 2 * (k : ℤ)) :=
  rfl

/-- The centered half-power Vandermonde determinant
$V_N(\mathbf{z}) = \det\bigl(s(z_j)^{-(N-1)+2k}\bigr)$. -/
def centeredVandermonde (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) : ℂ :=
  (centeredVandermondeMatrix s N z).det

theorem centeredVandermonde_def (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) :
    centeredVandermonde s N z = (centeredVandermondeMatrix s N z).det :=
  rfl

/-- Factorization of the centered half-power Vandermonde determinant through the ordinary
Vandermonde product when $s(z_j)^2 = z_j$ and $s(z_j) \ne 0$ for all $j$. -/
theorem centeredVandermonde_eq_prod_mul_vandermonde (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ)
    (hs_sq : ∀ j : Fin N, s (z j) ^ 2 = z j) (hs_ne : ∀ j : Fin N, s (z j) ≠ 0) :
    centeredVandermonde s N z =
      (∏ j : Fin N, (s (z j)) ^ (-((N : ℤ) - 1))) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (z k - z j) := by
  have hmat : centeredVandermondeMatrix s N z =
      Matrix.of fun j k : Fin N ↦
        (s (z j)) ^ (-((N : ℤ) - 1)) * Matrix.vandermonde z j k := by
    ext j k
    rw [centeredVandermondeMatrix_apply, Matrix.of_apply, Matrix.vandermonde_apply,
      zpow_add₀ (hs_ne j)]
    congr 1
    rw [show (2 * (k : ℤ)) = ((2 * (k : ℕ) : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      pow_mul, hs_sq j]
  rw [centeredVandermonde_def, hmat, Matrix.det_mul_column, Matrix.det_vandermonde]

/-- Permutation antisymmetry of the centered Vandermonde determinant under permuting the nodes. -/
theorem centeredVandermonde_comp_perm (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ)
    (σ : Equiv.Perm (Fin N)) :
    centeredVandermonde s N (z ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * centeredVandermonde s N z := by
  have hmat : centeredVandermondeMatrix s N (z ∘ σ) =
      (centeredVandermondeMatrix s N z).submatrix σ id := by
    ext j k
    simp [centeredVandermondeMatrix_apply]
  rw [centeredVandermonde_def, hmat, Matrix.det_permute]
  simp [centeredVandermonde_def]

/-- Reversal symmetry of the centered Vandermonde determinant: reversing row order multiplies
$V_N(\mathbf{z})$ by $(-1)^{N(N-1)/2}$. -/
theorem centeredVandermonde_comp_revPerm (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) :
    centeredVandermonde s N (z ∘ Fin.revPerm) =
      (-1 : ℂ) ^ (N * (N - 1) / 2) * centeredVandermonde s N z := by
  rw [centeredVandermonde_comp_perm, sign_revPerm]

/-- Multi-block permutation antisymmetry: permuting each block $z_l$ of a stacked vector
$(\mathbf{z}_1, \dots, \mathbf{z}_r)$ by $\sigma_l \in S_{n_l}$ multiplies the total centered
Vandermonde determinant by $\prod_l \mathrm{sgn}(\sigma_l)$. -/
theorem centeredVandermonde_sigmaPerm (s : ℂ → ℂ) {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ l : Fin r, Fin (n l) → ℂ) (σ : ∀ l : Fin r, Equiv.Perm (Fin (n l))) :
    centeredVandermonde s (∑ l : Fin r, n l)
        (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 (σ q.1 q.2)) =
      (∏ l : Fin r, ((Equiv.Perm.sign (σ l) : ℤ) : ℂ)) *
        centeredVandermonde s (∑ l : Fin r, n l)
          (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 q.2) := by
  have hcomp :
      (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 (σ q.1 q.2)) =
        (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 q.2) ∘ embedSigmaPerm σ := by
    ext p
    obtain ⟨q, rfl⟩ := finSigmaFinEquiv.surjective p
    rcases q with ⟨l, j⟩
    simp only [Function.comp_apply]
    rw [embedSigmaPerm_finSigmaFinEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hcomp, centeredVandermonde_comp_perm, sign_embedSigmaPerm, Units.coe_prod, Int.cast_prod]

/-- General half-angle trigonometric helper for the centered unit-circle Vandermonde determinant:
for any function `s : ℂ → ℂ` taking prescribed half-angle values $s(z_j) = e^{i \theta_j / 2}$ on
$z_j = e^{i \theta_j}$,
$V_N(\mathbf{z}) = (2i)^{N(N-1)/2} \prod_{j < k} \sin\bigl((\theta_k - \theta_j)/2\bigr)$. -/
theorem centeredVandermonde_eq_sin_prod (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) (θ : Fin N → ℝ)
    (hz : ∀ j : Fin N, z j = Complex.exp (Complex.I * (θ j : ℂ)))
    (hs : ∀ j : Fin N, s (z j) = Complex.exp (Complex.I * (θ j : ℂ) / 2)) :
    centeredVandermonde s N z =
      (2 * Complex.I) ^ (N * (N - 1) / 2) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ) := by
  have hs_sq (j : Fin N) : s (z j) ^ 2 = z j := by
    rw [hs j, hz j, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hs_ne (j : Fin N) : s (z j) ≠ 0 := by
    rw [hs j]
    exact Complex.exp_ne_zero _
  rw [centeredVandermonde_eq_prod_mul_vandermonde s N z hs_sq hs_ne]
  have hchord (j k : Fin N) :
      z k - z j =
        2 * Complex.I * (Real.sin ((θ k - θ j) / 2) : ℂ) *
          (s (z j) * s (z k)) := by
    have hsj : s (z j) = Complex.exp (Complex.I * (θ j : ℂ) / 2) := hs j
    have hsk : s (z k) = Complex.exp (Complex.I * (θ k : ℂ) / 2) := hs k
    have hzj : z j = Complex.exp (Complex.I * (θ j : ℂ)) := hz j
    have hzk : z k = Complex.exp (Complex.I * (θ k : ℂ)) := hz k
    rw [hsj, hsk, hzk, hzj, ← Complex.exp_add]
    have hc := TauCeti.exp_mul_I_sub_exp_mul_I (θ k) (θ j)
    rw [mul_comm Complex.I (θ k : ℂ), mul_comm Complex.I (θ j : ℂ), hc]
    have hexp :
        Complex.exp ((((θ k + θ j) / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ↑(θ j) / 2 + Complex.I * ↑(θ k) / 2) := by
      congr 1; push_cast; ring
    rw [hexp]
    have hmul :
        Complex.exp (Complex.I * ↑(θ j) / 2 + Complex.I * ↑(θ k) / 2) =
          Complex.exp (↑(θ j) * Complex.I / 2 + ↑(θ k) * Complex.I / 2) := by
      congr 1; ring
    rw [hmul]
    ring
  have hpair_prod :
      (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (z k - z j)) =
        (∏ j : Fin N, ∏ k ∈ Finset.Ioi j,
            (2 * Complex.I * (Real.sin ((θ k - θ j) / 2) : ℂ))) *
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (s (z j) * s (z k))) := by
    simp_rw [hchord, Finset.prod_mul_distrib]
  have hconst_prod :
      (∏ j : Fin N, ∏ k ∈ Finset.Ioi j,
          (2 * Complex.I * (Real.sin ((θ k - θ j) / 2) : ℂ))) =
        (2 * Complex.I) ^ (N * (N - 1) / 2) *
          ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ) := by
    have hrew :
        (∏ j : Fin N, ∏ k ∈ Finset.Ioi j,
            (2 * Complex.I * (Real.sin ((θ k - θ j) / 2) : ℂ))) =
          (∏ j : Fin N, (2 * Complex.I) ^ (Finset.Ioi j).card) *
            ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ) := by
      have h1 :
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j,
              (2 * Complex.I * (Real.sin ((θ k - θ j) / 2) : ℂ))) =
            ∏ j : Fin N, ((2 * Complex.I) ^ (Finset.Ioi j).card *
              ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, Finset.prod_mul_distrib]
    rw [hrew, Finset.prod_pow_eq_pow_sum, sum_Ioi_card_eq_mul_sub_div_two]
  have hphase :
      (∏ j : Fin N, (s (z j)) ^ (-((N : ℤ) - 1))) *
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (s (z j) * s (z k))) = 1 := by
    have hsplit :
        (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (s (z j) * s (z k))) =
          (∏ j : Fin N, (s (z j)) ^ (Finset.Ioi j).card) *
            (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, s (z k)) := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcomm :
        (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, s (z k)) =
          ∏ k : Fin N, (s (z k)) ^ (Finset.Iio k).card := by
      have hleft :
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, s (z k)) =
            ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), s (z p.2) := by
        have hsig :
            (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, s (z k)) =
              ∏ p ∈ (Finset.univ : Finset (Fin N)).sigma Finset.Ioi, s (z p.2) :=
          Finset.prod_sigma' (Finset.univ : Finset (Fin N)) Finset.Ioi
            (fun _ k ↦ s (z k))
        rw [hsig]
        refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ by simpa using hp)
          (fun p _ q _ hpq ↦ by
            rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
            simp only [Prod.mk.injEq] at hpq
            exact Sigma.ext hpq.1 (heq_of_eq hpq.2))
          (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩)
          (fun _ _ ↦ rfl)
      have hright :
          (∏ k : Fin N, (s (z k)) ^ (Finset.Iio k).card) =
            ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), s (z p.2) := by
        have hp :
            (∏ k : Fin N, (s (z k)) ^ (Finset.Iio k).card) =
              ∏ k : Fin N, ∏ _j ∈ Finset.Iio k, s (z k) := by
          simp_rw [Finset.prod_const]
        have hsig :
            (∏ k : Fin N, ∏ _j ∈ Finset.Iio k, s (z k)) =
              ∏ p ∈ (Finset.univ : Finset (Fin N)).sigma Finset.Iio, s (z p.1) :=
          Finset.prod_sigma' (Finset.univ : Finset (Fin N)) Finset.Iio
            (fun k _ ↦ s (z k))
        rw [hp, hsig]
        refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
          (fun p _ q _ hpq ↦ by
            rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
            simp only [Prod.mk.injEq] at hpq
            exact Sigma.ext hpq.2 (heq_of_eq hpq.1))
          (fun p hp ↦ ⟨⟨p.2, p.1⟩, by simpa using hp, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hleft, hright]
    rw [hsplit, hcomm, ← mul_assoc]
    have hmerge :
        (∏ j : Fin N, (s (z j)) ^ (-((N : ℤ) - 1))) *
            (∏ j : Fin N, (s (z j)) ^ (Finset.Ioi j).card) *
            (∏ j : Fin N, (s (z j)) ^ (Finset.Iio j).card) = 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hcard_j : (Finset.Ioi j).card + (Finset.Iio j).card = N - 1 := by
        have hdisj : Disjoint (Finset.Ioi j) (Finset.Iio j) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Ioi, Finset.mem_Iio] at hk1 hk2
          exact lt_asymm hk1 hk2
        have hunion : Finset.Ioi j ∪ Finset.Iio j = Finset.univ.erase j := by
          ext k
          simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ne_iff_lt_or_gt.symm.trans (by tauto)
        have hcu := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_fin] at hcu
        exact hcu
      rw [mul_assoc, ← pow_add, hcard_j, ← zpow_natCast, ← zpow_add₀ (hs_ne j)]
      have hexp : -((N : ℤ) - 1) + ((N - 1 : ℕ) : ℤ) = 0 := by
        cases N with
        | zero => exact j.elim0
        | succ m => simp
      rw [hexp, zpow_zero]
    exact hmerge
  rw [hpair_prod, hconst_prod]
  calc (∏ j : Fin N, (s (z j)) ^ (-((N : ℤ) - 1))) *
        ((2 * Complex.I) ^ (N * (N - 1) / 2) *
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) *
          ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (s (z j) * s (z k)))
      = ((∏ j : Fin N, (s (z j)) ^ (-((N : ℤ) - 1))) *
          ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (s (z j) * s (z k))) *
          ((2 * Complex.I) ^ (N * (N - 1) / 2) *
            ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) := by ring
    _ = (2 * Complex.I) ^ (N * (N - 1) / 2) *
          ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ) := by
      rw [hphase, one_mul]

/-- General half-angle modulus helper for the centered unit-circle Vandermonde determinant: when
$z_j = e^{i \theta_j}$, $s(z_j) = e^{i \theta_j / 2}$, $\theta$ is monotone, and
$\theta_k - \theta_j \le 2\pi$ for all $j < k$, we have
$V_N(\mathbf{z}) = i^{N(N-1)/2} \prod_{j < k} \|z_k - z_j\|$. -/
theorem centeredVandermonde_eq_norm_sub_prod (s : ℂ → ℂ) (N : ℕ) (z : Fin N → ℂ) (θ : Fin N → ℝ)
    (hz : ∀ j : Fin N, z j = Complex.exp (Complex.I * (θ j : ℂ)))
    (hs : ∀ j : Fin N, s (z j) = Complex.exp (Complex.I * (θ j : ℂ) / 2))
    (hmono : Monotone θ) (hspan : ∀ j k : Fin N, j < k → θ k - θ j ≤ 2 * π) :
    centeredVandermonde s N z =
      Complex.I ^ (N * (N - 1) / 2) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ) := by
  rw [centeredVandermonde_eq_sin_prod s N z θ hz hs, mul_pow]
  have hnorm (j k : Fin N) (hjk : k ∈ Finset.Ioi j) :
      (2 : ℂ) * (Real.sin ((θ k - θ j) / 2) : ℂ) = (‖z k - z j‖ : ℂ) := by
    have hlt : j < k := Finset.mem_Ioi.mp hjk
    have h0 : 0 ≤ (θ k - θ j) / 2 := by
      have := hmono hlt.le
      linarith
    have hpi : (θ k - θ j) / 2 ≤ π := by
      have := hspan j k hlt
      linarith
    have hsin : 0 ≤ Real.sin ((θ k - θ j) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
    have hc : ‖z k - z j‖ = 2 * Real.sin ((θ k - θ j) / 2) := by
      rw [hz k, hz j, mul_comm Complex.I _, mul_comm Complex.I _, TauCeti.exp_mul_I_sub_exp_mul_I,
        norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one,
        show ‖Complex.exp ((((θ k + θ j) / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 from
          Complex.norm_exp_ofReal_mul_I _,
        mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, abs_of_nonneg hsin]
    rw [hc]
    push_cast
    rfl
  have htwo :
      (2 : ℂ) ^ (N * (N - 1) / 2) *
          (∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) =
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ) := by
    rw [← sum_Ioi_card_eq_mul_sub_div_two N, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦ hnorm j k hk
  calc (2 : ℂ) ^ (N * (N - 1) / 2) * Complex.I ^ (N * (N - 1) / 2) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)
      = Complex.I ^ (N * (N - 1) / 2) *
          ((2 : ℂ) ^ (N * (N - 1) / 2) *
            ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) := by ring
    _ = _ := by rw [htwo]

/-- Trigonometric form of the centered unit-circle Vandermonde determinant on the half-open
square-root branch `branchSqrt t₀`: when $z_j = e^{i \theta_j}$ with
$\theta_j \in [t_0, t_0 + 2\pi)$ for all $j$,
$V_N(\mathbf{z}) = (2i)^{N(N-1)/2} \prod_{j < k} \sin\bigl((\theta_k - \theta_j)/2\bigr)$. -/
theorem centeredVandermonde_branchSqrt_eq_sin_prod (t₀ : ℝ) (N : ℕ) {z : Fin N → ℂ}
    {θ : Fin N → ℝ} (hz : ∀ j : Fin N, z j = Complex.exp (Complex.I * (θ j : ℂ)))
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ico t₀ (t₀ + 2 * π)) :
    centeredVandermonde (branchSqrt t₀) N z =
      (2 * Complex.I) ^ (N * (N - 1) / 2) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ) := by
  refine centeredVandermonde_eq_sin_prod (branchSqrt t₀) N z θ hz fun j ↦ ?_
  have hzc : z j = (Circle.exp (θ j) : ℂ) := by
    rw [hz j, Circle.coe_exp, mul_comm]
  rw [hzc, branchSqrt_circleExp (hθ j)]

/-- Chord-modulus form of the centered unit-circle Vandermonde determinant on the half-open
square-root branch `branchSqrt t₀`: when $z_j = e^{i \theta_j}$ with monotone angles
$\theta_j \in [t_0, t_0 + 2\pi)$,
$V_N(\mathbf{z}) = i^{N(N-1)/2} \prod_{j < k} \|z_k - z_j\|$. -/
theorem centeredVandermonde_branchSqrt_eq_norm_sub_prod (t₀ : ℝ) (N : ℕ) {z : Fin N → ℂ}
    {θ : Fin N → ℝ} (hz : ∀ j : Fin N, z j = Complex.exp (Complex.I * (θ j : ℂ)))
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ico t₀ (t₀ + 2 * π)) (hmono : Monotone θ) :
    centeredVandermonde (branchSqrt t₀) N z =
      Complex.I ^ (N * (N - 1) / 2) *
        ∏ j : Fin N, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ) := by
  refine centeredVandermonde_eq_norm_sub_prod (branchSqrt t₀) N z θ hz (fun j ↦ ?_) hmono
    fun j k _ ↦ by linarith [(hθ j).1, (hθ k).2]
  have hzc : z j = (Circle.exp (θ j) : ℂ) := by
    rw [hz j, Circle.coe_exp, mul_comm]
  rw [hzc, branchSqrt_circleExp (hθ j)]

/-- Counterexample witness showing that under the `[0, 2π)` square-root branch `branchSqrt 0`,
the trigonometric and chord-modulus centered Vandermonde formulas fail at the upper endpoint
`θ = ![π, 2 * π]` (`N = 2`). -/
theorem centeredVandermonde_icoBranch_endpoint_ne :
    let θ : Fin 2 → ℝ := ![π, 2 * π]
    let z : Fin 2 → ℂ := fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
    centeredVandermonde (branchSqrt 0) 2 z = -(2 * Complex.I) ∧
      (2 * Complex.I) ^ (2 * (2 - 1) / 2) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) =
        2 * Complex.I ∧
      Complex.I ^ (2 * (2 - 1) / 2) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ)) =
        2 * Complex.I ∧
      centeredVandermonde (branchSqrt 0) 2 z ≠
        Complex.I ^ (2 * (2 - 1) / 2) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ)) := by
  intro θ z
  have hz0 : z 0 = -1 := by
    simp [z, θ, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  have hz1 : z 1 = 1 := by
    simp only [z, θ, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show Complex.I * ((2 * π : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp
  have hs0 : branchSqrt 0 (z 0) = Complex.I := by
    have hzc : z 0 = (Circle.exp π : ℂ) := by simp [z, θ, Circle.coe_exp, mul_comm]
    rw [hzc, branchSqrt_circleExp ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
      show Complex.I * (π : ℂ) / 2 = (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hs1 : branchSqrt 0 (z 1) = 1 := by
    rw [hz1, show (1 : ℂ) = (Circle.exp 0 : ℂ) by simp,
      branchSqrt_circleExp ⟨le_rfl, by linarith [Real.two_pi_pos]⟩]
    simp
  have hdet : centeredVandermonde (branchSqrt 0) 2 z = -(2 * Complex.I) := by
    rw [centeredVandermonde_def, Matrix.det_fin_two]
    simp only [centeredVandermondeMatrix_apply, Fin.isValue, Nat.cast_ofNat]
    rw [hs0, hs1]
    norm_num
    ring
  have hsin :
      (2 * Complex.I) ^ (2 * (2 - 1) / 2) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) =
        2 * Complex.I := by
    have hprod :
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (Real.sin ((θ k - θ j) / 2) : ℂ)) = 1 := by
      rw [Fin.prod_univ_two]
      have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
      have hpi : (θ 1 - θ 0) / 2 = π / 2 := by simp [θ]; ring
      rw [hpi, Real.sin_pi_div_two]
      norm_num
    rw [hprod]
    norm_num
  have hnorm_rhs :
      Complex.I ^ (2 * (2 - 1) / 2) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ)) =
        2 * Complex.I := by
    have hprod :
        (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (‖z k - z j‖ : ℂ)) = 2 := by
      rw [Fin.prod_univ_two]
      have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one, hz0, hz1]
      norm_num
    rw [hprod]
    ring
  refine ⟨hdet, hsin, hnorm_rhs, ?_⟩
  rw [hdet, hnorm_rhs]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

end Papers.arxiv_2410_12094
