module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.NoncanonicalPoisson
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Liouville Integrability and Separability from Planar Algebraic Curves

Under standard Lean axioms, this module formalizes Section 2 of Błaszak–Marciniak
(`arXiv:2401.04673v1`), constructing $n$-dimensional Liouville integrable and separable
Hamiltonian systems from $n$-parameter planar algebraic curves on $2n$-dimensional product
Poisson phase spaces (`Fin (n + n) → ℝ`), analyzing additive Hamilton–Jacobi separation, and
deriving Benenti–Stäckel systems together with their companion recursion operator.

## Main declarations

- **Product phase space & Poisson tensor**: `lamCoord`, `muCoord`, `pairCoord`,
  `productPoissonMatrix`, `canonicalPoissonMatrix`, `productPoissonMatrix_transpose`,
  `isSkewSymmetricOperatorField_productPoissonMatrix`, `noncanonicalBracket_productPoissonMatrix`,
  `isPoissonOperatorField_productPoissonMatrix_of_diag`,
  `isPoissonOperatorField_canonicalPoissonMatrix`.
- **Involution from algebraic curves**: `paramJacobian`, `partialDeriv_implicit_curve_lam`,
  `partialDeriv_implicit_curve_mu`, `involution_of_separation_curve`,
  `hamiltonianLieDeriv_eq_zero_of_separation_curve`.
- **Additive Hamilton–Jacobi separation & Benenti–Stäckel systems**:
  `additiveGeneratingFunction`, `partialDeriv_additiveGeneratingFunction`, `additive_hj_separation`,
  `hj_linearized_hamiltonianVec`, `vandermondeProd`, `elemSymm`, `partialElemSymm`,
  `lagrange_benenti_polynomial_identity`, `benenti_orthogonality_row`, `benenti_orthogonality_col`,
  `benentiMetric`, `benentiKillingTensor`, `benentiKillingTensor_zero`, `benentiPotential`,
  `benentiPotentialSigned`, `benentiHamiltonian`, `benentiHamiltonian_solves_curve`,
  `benentiHamiltonian_involution`, `benentiElementaryPotential`, `companionCoeff`,
  `companionMatrix`, `companionMatrixInv`, `companionMatrix_mul_inv`,
  `benentiElementaryPotential_zero`, `benentiElementaryPotential_succ`,
  `benentiElementaryPotential_eq_pow_mulVec`, `benentiPotential_poly_eq_sum`.

## Source correspondence

From `main.tex` (Section 2, lines 515–736):
- `\label{2.3}`, `\label{2.4}`: `lamCoord`, `muCoord`, `productPoissonMatrix`,
  `noncanonicalBracket_productPoissonMatrix`, `isPoissonOperatorField_productPoissonMatrix_of_diag`.
- Theorem 4: `paramJacobian`, `partialDeriv_implicit_curve_lam`,
  `partialDeriv_implicit_curve_mu`, `involution_of_separation_curve`,
  `hamiltonianLieDeriv_eq_zero_of_separation_curve`.
- Subsection 2.2 (`\label{s2.2}`, `\label{3.5}`–`\label{3.10}`): `additiveGeneratingFunction`,
  `partialDeriv_additiveGeneratingFunction`, `additive_hj_separation`,
  `hj_linearized_hamiltonianVec`.
- Benenti–Stäckel systems: `vandermondeProd`, `elemSymm`, `partialElemSymm`,
  `lagrange_benenti_polynomial_identity`, `benenti_orthogonality_row`, `benenti_orthogonality_col`,
  `benentiMetric`, `benentiKillingTensor`, `benentiKillingTensor_zero`, `benentiPotential`,
  `benentiPotentialSigned`, `benentiHamiltonian`, `benentiHamiltonian_solves_curve`,
  `benentiHamiltonian_involution`, `benentiElementaryPotential`, `companionCoeff`,
  `companionMatrix`, `companionMatrixInv`, `companionMatrix_mul_inv`,
  `benentiElementaryPotential_zero`, `benentiElementaryPotential_succ`,
  `benentiElementaryPotential_eq_pow_mulVec`, `benentiPotential_poly_eq_sum`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

/-! ### Product phase space coordinates and block-diagonal Poisson tensor -/

section ProductPoisson

variable {n : ℕ}

/-- The `i`-th position-like separation coordinate $\lambda_i$ on `Fin (n + n) → ℝ`. -/
def lamCoord (i : Fin n) (x : Fin (n + n) → ℝ) : ℝ := x (finSumFinEquiv (Sum.inl i))
theorem lamCoord_def (i : Fin n) :
    lamCoord i = fun x : Fin (n + n) → ℝ ↦ x (finSumFinEquiv (Sum.inl i)) := by unfold lamCoord; rfl
@[grind =] theorem lamCoord_apply (i : Fin n) (x : Fin (n + n) → ℝ) :
    lamCoord i x = x (finSumFinEquiv (Sum.inl i)) := by unfold lamCoord; rfl

/-- The `i`-th momentum-like separation coordinate $\mu_i$ on `Fin (n + n) → ℝ`. -/
def muCoord (i : Fin n) (x : Fin (n + n) → ℝ) : ℝ := x (finSumFinEquiv (Sum.inr i))
theorem muCoord_def (i : Fin n) :
    muCoord i = fun x : Fin (n + n) → ℝ ↦ x (finSumFinEquiv (Sum.inr i)) := by unfold muCoord; rfl
@[grind =] theorem muCoord_apply (i : Fin n) (x : Fin (n + n) → ℝ) :
    muCoord i x = x (finSumFinEquiv (Sum.inr i)) := by unfold muCoord; rfl

/-- Assemble a point in `Fin (n + n) → ℝ` from coordinate vectors `lam mu : Fin n → ℝ`. -/
def pairCoord (lam mu : Fin n → ℝ) : Fin (n + n) → ℝ :=
  fun idx ↦ Sum.elim lam mu (finSumFinEquiv.symm idx)
theorem pairCoord_def (lam mu : Fin n → ℝ) :
    pairCoord lam mu = fun idx ↦ Sum.elim lam mu (finSumFinEquiv.symm idx) := by
  unfold pairCoord; rfl
@[grind =] theorem pairCoord_apply (lam mu : Fin n → ℝ) (idx : Fin (n + n)) :
    pairCoord lam mu idx = Sum.elim lam mu (finSumFinEquiv.symm idx) := by
  unfold pairCoord; rfl

@[simp, grind =] theorem lamCoord_pairCoord (lam mu : Fin n → ℝ) (i : Fin n) :
    lamCoord i (pairCoord lam mu) = lam i := by
  rw [lamCoord_apply, pairCoord_apply, Equiv.symm_apply_apply]; rfl

@[simp, grind =] theorem muCoord_pairCoord (lam mu : Fin n → ℝ) (i : Fin n) :
    muCoord i (pairCoord lam mu) = mu i := by
  rw [muCoord_apply, pairCoord_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem pairCoord_lamCoord_muCoord (x : Fin (n + n) → ℝ) :
    pairCoord (fun i ↦ lamCoord i x) (fun i ↦ muCoord i x) = x := by
  ext idx; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s <;> rw [pairCoord_apply, Equiv.symm_apply_apply] <;> simp [lamCoord_apply, muCoord_apply]

private lemma partialDeriv_inl_lamCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inl j)) (lamCoord i) x = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji; rw [lamCoord_def]; simp only [↓reduceIte]
    exact partialDeriv_coord_self (finSumFinEquiv (Sum.inl j)) x
  · rw [lamCoord_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
    exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp [hji])) x

private lemma partialDeriv_inr_lamCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inr j)) (lamCoord i) x = 0 := by
  rw [lamCoord_def]; exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp)) x

private lemma partialDeriv_inl_muCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inl j)) (muCoord i) x = 0 := by
  rw [muCoord_def]; exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp)) x

private lemma partialDeriv_inr_muCoord (j i : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inr j)) (muCoord i) x = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji; rw [muCoord_def]; simp only [↓reduceIte]
    exact partialDeriv_coord_self (finSumFinEquiv (Sum.inr j)) x
  · rw [muCoord_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))]
    exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp [hji])) x

/-- Block skew-symmetric Poisson matrix $\begin{pmatrix} 0 & \mathrm{diag}(c_i(x)) \\
-\mathrm{diag}(c_i(x)) & 0 \end{pmatrix}$ on `Fin (n + n) → ℝ`. -/
def productPoissonMatrix (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
    | Sum.inl i, Sum.inr j => if i = j then c i x else 0
    | Sum.inr i, Sum.inl j => if i = j then -c i x else 0
    | _, _ => 0

theorem productPoissonMatrix_def (c : Fin n → (Fin (n + n) → ℝ) → ℝ) :
    productPoissonMatrix c = fun x ↦ Matrix.of fun idx₁ idx₂ ↦
      match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
      | Sum.inl i, Sum.inr j => if i = j then c i x else 0
      | Sum.inr i, Sum.inl j => if i = j then -c i x else 0
      | _, _ => 0 := by unfold productPoissonMatrix; rfl

@[simp, grind =] theorem productPoissonMatrix_apply (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) (idx₁ idx₂ : Fin (n + n)) :
    productPoissonMatrix c x idx₁ idx₂ =
      match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
      | Sum.inl i, Sum.inr j => if i = j then c i x else 0
      | Sum.inr i, Sum.inl j => if i = j then -c i x else 0
      | _, _ => 0 := by unfold productPoissonMatrix; rfl

/-- Canonical Darboux Poisson matrix on `Fin (n + n) → ℝ` with unit diagonal weights
$c_i \equiv 1$. -/
def canonicalPoissonMatrix (x : Fin (n + n) → ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  productPoissonMatrix (fun _ _ ↦ 1) x

@[simp, grind =] theorem canonicalPoissonMatrix_apply
    (x : Fin (n + n) → ℝ) (idx₁ idx₂ : Fin (n + n)) :
    canonicalPoissonMatrix x idx₁ idx₂ = productPoissonMatrix (fun _ _ ↦ 1) x idx₁ idx₂ := by
  unfold canonicalPoissonMatrix; rfl

/-- The block-diagonal Poisson matrix is pointwise skew-symmetric: $J(x)^\top = -J(x)$. -/
theorem productPoissonMatrix_transpose (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) :
    (productPoissonMatrix c x).transpose = -productPoissonMatrix c x := by
  ext idx₁ idx₂
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  simp only [Matrix.transpose_apply, Matrix.neg_apply, productPoissonMatrix_apply,
    Equiv.symm_apply_apply]
  cases s₁ with
  | inl i => cases s₂ with
    | inl j => simp
    | inr j => by_cases hij : i = j <;> simp [hij, eq_comm]
  | inr i => cases s₂ with
    | inl j => by_cases hij : i = j <;> simp [hij, eq_comm]
    | inr j => simp

/-- `productPoissonMatrix c` defines a skew-symmetric operator field on `Fin (n + n) → ℝ`. -/
theorem isSkewSymmetricOperatorField_productPoissonMatrix
    (c : Fin n → (Fin (n + n) → ℝ) → ℝ) :
    IsSkewSymmetricOperatorField (productPoissonMatrix c) :=
  fun x ↦ productPoissonMatrix_transpose c x

private lemma productPoissonMatrix_mulVec_inl (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) (v : Fin (n + n) → ℝ) (k : Fin n) :
    ((productPoissonMatrix c x).mulVec v) (finSumFinEquiv (Sum.inl k)) =
      c k x * v (finSumFinEquiv (Sum.inr k)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [productPoissonMatrix_apply, Equiv.symm_apply_apply, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma productPoissonMatrix_mulVec_inr (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (x : Fin (n + n) → ℝ) (v : Fin (n + n) → ℝ) (k : Fin n) :
    ((productPoissonMatrix c x).mulVec v) (finSumFinEquiv (Sum.inr k)) =
      -c k x * v (finSumFinEquiv (Sum.inl k)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [productPoissonMatrix_apply, Equiv.symm_apply_apply, zero_mul,
    Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Explicit coordinate formula for the non-canonical bracket of `productPoissonMatrix c`. -/
theorem noncanonicalBracket_productPoissonMatrix (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (f g : (Fin (n + n) → ℝ) → ℝ) (x : Fin (n + n) → ℝ) :
    noncanonicalBracket (productPoissonMatrix c) f g x =
      ∑ k : Fin n,
        (partialDeriv (finSumFinEquiv (Sum.inl k)) f x *
            partialDeriv (finSumFinEquiv (Sum.inr k)) g x -
          partialDeriv (finSumFinEquiv (Sum.inr k)) f x *
            partialDeriv (finSumFinEquiv (Sum.inl k)) g x) * c k x := by
  rw [noncanonicalBracket_apply, dotProduct,
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [productPoissonMatrix_mulVec_inl, productPoissonMatrix_mulVec_inr,
    grad_apply, grad_apply, grad_apply, grad_apply]
  ring

private lemma contDiff_coordPair_two (k : Fin n) :
    ContDiff ℝ 2 (fun y : Fin (n + n) → ℝ ↦ (![lamCoord k y, muCoord k y] : Fin 2 → ℝ)) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact (contDiff_pi.mp contDiff_id (finSumFinEquiv (Sum.inl k))).of_le le_top
  · exact (contDiff_pi.mp contDiff_id (finSumFinEquiv (Sum.inr k))).of_le le_top

private lemma partialDeriv_diagWeight_inl {c₂ : (Fin 2 → ℝ) → ℝ} (hc₂ : ContDiff ℝ 1 c₂)
    (k m : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inl m))
      (fun y ↦ c₂ ![lamCoord k y, muCoord k y]) x =
      if m = k then partialDeriv 0 c₂ ![lamCoord k x, muCoord k x] else 0 := by
  let φ : (Fin (n + n) → ℝ) → Fin 2 → ℝ := fun y ↦ ![lamCoord k y, muCoord k y]
  have hcomp := partialDeriv_comp_vec ((hc₂.differentiable one_ne_zero) (φ x))
    (((contDiff_coordPair_two k).of_le one_le_two).differentiable one_ne_zero x)
    (finSumFinEquiv (Sum.inl m))
  change partialDeriv (finSumFinEquiv (Sum.inl m)) (c₂ ∘ φ) x = _
  rw [hcomp, Fin.sum_univ_two]
  have h0 : (fun y ↦ φ y 0) = lamCoord k := rfl
  have h1 : (fun y ↦ φ y 1) = muCoord k := rfl
  rw [h0, h1, partialDeriv_inl_lamCoord, partialDeriv_inl_muCoord]
  by_cases hmk : m = k <;> simp [hmk, φ]

private lemma partialDeriv_diagWeight_inr {c₂ : (Fin 2 → ℝ) → ℝ} (hc₂ : ContDiff ℝ 1 c₂)
    (k m : Fin n) (x : Fin (n + n) → ℝ) :
    partialDeriv (finSumFinEquiv (Sum.inr m))
      (fun y ↦ c₂ ![lamCoord k y, muCoord k y]) x =
      if m = k then partialDeriv 1 c₂ ![lamCoord k x, muCoord k x] else 0 := by
  let φ : (Fin (n + n) → ℝ) → Fin 2 → ℝ := fun y ↦ ![lamCoord k y, muCoord k y]
  have hcomp := partialDeriv_comp_vec ((hc₂.differentiable one_ne_zero) (φ x))
    (((contDiff_coordPair_two k).of_le one_le_two).differentiable one_ne_zero x)
    (finSumFinEquiv (Sum.inr m))
  change partialDeriv (finSumFinEquiv (Sum.inr m)) (c₂ ∘ φ) x = _
  rw [hcomp, Fin.sum_univ_two]
  have h0 : (fun y ↦ φ y 0) = lamCoord k := rfl
  have h1 : (fun y ↦ φ y 1) = muCoord k := rfl
  rw [h0, h1, partialDeriv_inr_lamCoord, partialDeriv_inr_muCoord]
  by_cases hmk : m = k <;> simp [hmk, φ]

private lemma bracket_product_sub_const {c : Fin n → (Fin (n + n) → ℝ) → ℝ}
    {c₂ : (Fin 2 → ℝ) → ℝ} (hc₂ : ContDiff ℝ 1 c₂)
    (hc : ∀ k x, c k x = c₂ ![lamCoord k x, muCoord k x])
    {u v w : (Fin (n + n) → ℝ) → ℝ} {x : Fin (n + n) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    noncanonicalBracket (productPoissonMatrix c) u
        (noncanonicalBracket (productPoissonMatrix c) v w) x -
      noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) u
        (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w) x =
      ∑ k : Fin n,
        (partialDeriv (finSumFinEquiv (Sum.inl k)) u x *
            partialDeriv 1 c₂ ![lamCoord k x, muCoord k x] -
          partialDeriv (finSumFinEquiv (Sum.inr k)) u x *
            partialDeriv 0 c₂ ![lamCoord k x, muCoord k x]) *
          (partialDeriv (finSumFinEquiv (Sum.inl k)) v x *
              partialDeriv (finSumFinEquiv (Sum.inr k)) w x -
            partialDeriv (finSumFinEquiv (Sum.inr k)) v x *
              partialDeriv (finSumFinEquiv (Sum.inl k)) w x) * c k x := by
  let B : Fin n → (Fin (n + n) → ℝ) → ℝ := fun m y ↦
    partialDeriv (finSumFinEquiv (Sum.inl m)) v y *
        partialDeriv (finSumFinEquiv (Sum.inr m)) w y -
      partialDeriv (finSumFinEquiv (Sum.inr m)) v y *
        partialDeriv (finSumFinEquiv (Sum.inl m)) w y
  have hBdiff : ∀ m, DifferentiableAt ℝ (B m) x := fun m ↦
    ((differentiableAt_partialDeriv hv.contDiffAt _).fun_mul
      (differentiableAt_partialDeriv hw.contDiffAt _)).fun_sub
      ((differentiableAt_partialDeriv hv.contDiffAt _).fun_mul
        (differentiableAt_partialDeriv hw.contDiffAt _))
  have hcdiff : ∀ m, DifferentiableAt ℝ (c m) x := fun m ↦ by
    have hfun : c m = fun y ↦ c₂ ![lamCoord m y, muCoord m y] := funext (hc m)
    rw [hfun]
    exact (hc₂.differentiable one_ne_zero _).comp x
      (((contDiff_coordPair_two m).of_le one_le_two).differentiable one_ne_zero x)
  have hpd_var : ∀ idx : Fin (n + n),
      partialDeriv idx (noncanonicalBracket (productPoissonMatrix c) v w) x =
        ∑ m : Fin n, (partialDeriv idx (B m) x * c m x + B m x * partialDeriv idx (c m) x) := by
    intro idx
    have hfn : noncanonicalBracket (productPoissonMatrix c) v w = fun y ↦ ∑ m, B m y * c m y :=
      funext fun y ↦ noncanonicalBracket_productPoissonMatrix c v w y
    rw [hfn, partialDeriv_finset_sum Finset.univ idx fun m _ ↦ (hBdiff m).fun_mul (hcdiff m)]
    exact Finset.sum_congr rfl fun m _ ↦ partialDeriv_mul idx (hBdiff m) (hcdiff m)
  have hpd_const : ∀ idx : Fin (n + n),
      partialDeriv idx
          (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w) x =
        ∑ m : Fin n, partialDeriv idx (B m) x * c m x := by
    intro idx
    have hfn : noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w =
        fun y ↦ ∑ m, B m y * c m x :=
      funext fun y ↦ noncanonicalBracket_productPoissonMatrix (fun k _ ↦ c k x) v w y
    rw [hfn, partialDeriv_finset_sum Finset.univ idx fun m _ ↦
      (hBdiff m).mul_const (c m x)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (fun y ↦ B m y * c m x) = fun y ↦ c m x * B m y := funext fun y ↦ mul_comm _ _
    rw [hmul, partialDeriv_const_mul, mul_comm]
  have hconst_br :
      noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) u
        (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w) x =
      ∑ k : Fin n,
        (partialDeriv (finSumFinEquiv (Sum.inl k)) u x *
            partialDeriv (finSumFinEquiv (Sum.inr k))
              (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w) x -
          partialDeriv (finSumFinEquiv (Sum.inr k)) u x *
            partialDeriv (finSumFinEquiv (Sum.inl k))
              (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) v w) x) *
        c k x :=
    noncanonicalBracket_productPoissonMatrix (fun k _ ↦ c k x) u _ x
  rw [noncanonicalBracket_productPoissonMatrix c u, hconst_br, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpd_var, hpd_var, hpd_const, hpd_const]
  have hcinl : ∀ m, partialDeriv (finSumFinEquiv (Sum.inl k)) (c m) x =
      if k = m then partialDeriv 0 c₂ ![lamCoord m x, muCoord m x] else 0 := fun m ↦ by
    have hfun : c m = fun y ↦ c₂ ![lamCoord m y, muCoord m y] := funext (hc m)
    rw [hfun]; exact partialDeriv_diagWeight_inl hc₂ m k x
  have hcinr : ∀ m, partialDeriv (finSumFinEquiv (Sum.inr k)) (c m) x =
      if k = m then partialDeriv 1 c₂ ![lamCoord m x, muCoord m x] else 0 := fun m ↦ by
    have hfun : c m = fun y ↦ c₂ ![lamCoord m y, muCoord m y] := funext (hc m)
    rw [hfun]; exact partialDeriv_diagWeight_inr hc₂ m k x
  simp only [hcinl, hcinr, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  dsimp only [B]
  ring

/-- A diagonal product Poisson tensor with $c_k(x) = c_2(\lambda_k(x), \mu_k(x))$ and
$c_2 \in C^1(\mathbb{R}^2)$ satisfies the Jacobi identity and is a Poisson operator field. -/
theorem isPoissonOperatorField_productPoissonMatrix_of_diag
    {c : Fin n → (Fin (n + n) → ℝ) → ℝ} {c₂ : (Fin 2 → ℝ) → ℝ}
    (hc₂ : ContDiff ℝ 1 c₂) (hc : ∀ k x, c k x = c₂ ![lamCoord k x, muCoord k x]) :
    IsPoissonOperatorField (productPoissonMatrix c) := by
  refine ⟨isSkewSymmetricOperatorField_productPoissonMatrix c, ?_⟩
  intro f g h hf hg hh x
  have hjac0 : jacobiator (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f g h x = 0 :=
    satisfiesJacobiIdentity_const_of_transpose_eq_neg
      (productPoissonMatrix_transpose _ x) f g h hf hg hh x
  have hdiff : jacobiator (productPoissonMatrix c) f g h x -
      jacobiator (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f g h x = 0 := by
    rw [jacobiator_apply, jacobiator_apply]
    have h1 := bracket_product_sub_const hc₂ hc (u := f) (v := g) (w := h) (x := x) hg hh
    have h2 := bracket_product_sub_const hc₂ hc (u := g) (v := h) (w := f) (x := x) hh hf
    have h3 := bracket_product_sub_const hc₂ hc (u := h) (v := f) (w := g) (x := x) hf hg
    calc _ = (noncanonicalBracket (productPoissonMatrix c) f
              (noncanonicalBracket (productPoissonMatrix c) g h) x -
            noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f
              (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) g h) x) +
          (noncanonicalBracket (productPoissonMatrix c) g
              (noncanonicalBracket (productPoissonMatrix c) h f) x -
            noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) g
              (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) h f) x) +
          (noncanonicalBracket (productPoissonMatrix c) h
              (noncanonicalBracket (productPoissonMatrix c) f g) x -
            noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) h
              (noncanonicalBracket (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f g) x) := by
          ring
      _ = 0 := by rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  exact Finset.sum_eq_zero fun k _ ↦ by ring
  calc jacobiator (productPoissonMatrix c) f g h x
      = (jacobiator (productPoissonMatrix c) f g h x -
          jacobiator (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f g h x) +
        jacobiator (fun _ ↦ productPoissonMatrix (fun k _ ↦ c k x) x) f g h x := by ring
    _ = 0 := by rw [hdiff, hjac0, add_zero]

/-- The canonical Darboux Poisson matrix on `Fin (n + n) → ℝ` is a Poisson operator field. -/
theorem isPoissonOperatorField_canonicalPoissonMatrix :
    IsPoissonOperatorField (canonicalPoissonMatrix (n := n)) :=
  isPoissonOperatorField_productPoissonMatrix_of_diag
    (c₂ := fun _ ↦ 1) contDiff_const (fun _ _ ↦ rfl)

end ProductPoisson

/-! ### Involution of Hamiltonians defined by an algebraic separation curve -/

section SeparationInvolution

variable {n : ℕ}

/-- The $n \times n$ parameter Jacobian matrix $(\partial \varphi(\lambda_s, \mu_s, \cdot) /
\partial a_r)(h(x))$. -/
noncomputable def paramJacobian (φ : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : (Fin (n + n) → ℝ) → Fin n → ℝ) (x : Fin (n + n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s r ↦ partialDeriv r (fun a ↦ φ (lamCoord s x) (muCoord s x) a) (h x)

theorem paramJacobian_def (φ : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : (Fin (n + n) → ℝ) → Fin n → ℝ) (x : Fin (n + n) → ℝ) :
    paramJacobian φ h x =
      Matrix.of fun s r ↦ partialDeriv r (fun a ↦ φ (lamCoord s x) (muCoord s x) a) (h x) := by
  unfold paramJacobian; rfl

@[simp, grind =] theorem paramJacobian_apply (φ : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : (Fin (n + n) → ℝ) → Fin n → ℝ) (x : Fin (n + n) → ℝ) (s r : Fin n) :
    paramJacobian φ h x s r =
      partialDeriv r (fun a ↦ φ (lamCoord s x) (muCoord s x) a) (h x) := by
  unfold paramJacobian; rfl

private lemma partialDeriv_curve_chain {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hφ : ∀ s : Fin n, DifferentiableAt ℝ
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x))
    (hh : DifferentiableAt ℝ h x) (s : Fin n) (idx : Fin (n + n)) :
    partialDeriv idx (fun y ↦ φ (lamCoord s y) (muCoord s y) (h y)) x =
      deriv (fun t ↦ φ t (muCoord s x) (h x)) (lamCoord s x) *
          partialDeriv idx (lamCoord s) x +
        deriv (fun t ↦ φ (lamCoord s x) t (h x)) (muCoord s x) *
          partialDeriv idx (muCoord s) x +
        ∑ r : Fin n, paramJacobian φ h x s r *
          partialDeriv idx (fun y ↦ h y r) x := by
  let g : ℝ × ℝ × (Fin n → ℝ) → ℝ := fun p ↦ φ p.1 p.2.1 p.2.2
  let ψ : (Fin (n + n) → ℝ) → ℝ × ℝ × (Fin n → ℝ) := fun y ↦ (lamCoord s y, muCoord s y, h y)
  have hψ : DifferentiableAt ℝ ψ x :=
    ((differentiableAt_apply (finSumFinEquiv (Sum.inl s)) x).prodMk
      ((differentiableAt_apply (finSumFinEquiv (Sum.inr s)) x).prodMk hh))
  have hcomp := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ))) (fderiv_comp x (hφ s) hψ)
  change partialDeriv idx (g ∘ ψ) x = _
  rw [partialDeriv_apply, hcomp, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ ψ x (Pi.single idx 1) =
      (partialDeriv idx (lamCoord s) x, 0, 0) +
      ((0, partialDeriv idx (muCoord s) x, 0) +
       (0, 0, fun r ↦ partialDeriv idx (fun y ↦ h y r) x)) := by
    have h1 : (fderiv ℝ ψ x (Pi.single idx 1)).1 = partialDeriv idx (lamCoord s) x := by
      have hp := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ)))
        (((hasFDerivAt_fst (𝕜 := ℝ)).comp x hψ.hasFDerivAt).fderiv)
      rw [partialDeriv_apply, lamCoord_def]
      exact hp.symm
    have h2 : (fderiv ℝ ψ x (Pi.single idx 1)).2.1 = partialDeriv idx (muCoord s) x := by
      have hp := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ)))
        (((hasFDerivAt_fst (𝕜 := ℝ)).comp x
          ((hasFDerivAt_snd (𝕜 := ℝ)).comp x hψ.hasFDerivAt)).fderiv)
      rw [partialDeriv_apply, muCoord_def]
      exact hp.symm
    have h3 : ∀ r : Fin n,
        (fderiv ℝ ψ x (Pi.single idx 1)).2.2 r = partialDeriv idx (fun y ↦ h y r) x := by
      intro r
      have hr := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ)))
        (((hasFDerivAt_apply r (h x)).comp x hh.hasFDerivAt).fderiv)
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] at hr
      have hsnd2 := congrArg (fun L ↦ L (Pi.single idx (1 : ℝ)))
        (((hasFDerivAt_snd (𝕜 := ℝ)).comp x
          ((hasFDerivAt_snd (𝕜 := ℝ)).comp x hψ.hasFDerivAt)).fderiv)
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply] at hsnd2
      change (fderiv ℝ h x) (Pi.single idx 1) = ((fderiv ℝ ψ x) (Pi.single idx 1)).2.2 at hsnd2
      rw [partialDeriv_apply, ← hsnd2]
      exact hr.symm
    ext
    · simp [h1]
    · simp [h2]
    · simp [h3]
  rw [hv, map_add, map_add]
  have ht1 : fderiv ℝ g (ψ x) (partialDeriv idx (lamCoord s) x, 0, 0) =
      deriv (fun t ↦ φ t (muCoord s x) (h x)) (lamCoord s x) *
        partialDeriv idx (lamCoord s) x := by
    let emb₁ : ℝ →L[ℝ] ℝ × ℝ × (Fin n → ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] (Fin n → ℝ)))
    have hι₁ : HasFDerivAt (fun t : ℝ ↦ (t, muCoord s x, h x)) emb₁ (lamCoord s x) :=
      (hasFDerivAt_id (lamCoord s x)).prodMk
        ((hasFDerivAt_const (muCoord s x) (lamCoord s x)).prodMk
          (hasFDerivAt_const (h x) (lamCoord s x)))
    have hd := ((hφ s).hasFDerivAt.comp (lamCoord s x) hι₁).hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, emb₁,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] at hd
    have hscale : (partialDeriv idx (lamCoord s) x, (0 : ℝ), (0 : Fin n → ℝ)) =
        partialDeriv idx (lamCoord s) x • ((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ)) := by ext <;> simp
    change (fderiv ℝ (fun p ↦ φ p.1 p.2.1 p.2.2) (lamCoord s x, muCoord s x, h x))
      (partialDeriv idx (lamCoord s) x, 0, 0) = _
    rw [hscale, map_smul, smul_eq_mul, ← hd, mul_comm]
  have ht2 : fderiv ℝ g (ψ x) (0, partialDeriv idx (muCoord s) x, 0) =
      deriv (fun t ↦ φ (lamCoord s x) t (h x)) (muCoord s x) *
        partialDeriv idx (muCoord s) x := by
    let emb₂ : ℝ →L[ℝ] ℝ × ℝ × (Fin n → ℝ) :=
      (0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (Fin n → ℝ)))
    have hι₂ : HasFDerivAt (fun t : ℝ ↦ (lamCoord s x, t, h x)) emb₂ (muCoord s x) :=
      (hasFDerivAt_const (lamCoord s x) (muCoord s x)).prodMk
        ((hasFDerivAt_id (muCoord s x)).prodMk
          (hasFDerivAt_const (h x) (muCoord s x)))
    have hd := ((hφ s).hasFDerivAt.comp (muCoord s x) hι₂).hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, emb₂,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] at hd
    have hscale : ((0 : ℝ), partialDeriv idx (muCoord s) x, (0 : Fin n → ℝ)) =
        partialDeriv idx (muCoord s) x • ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ)) := by ext <;> simp
    change (fderiv ℝ (fun p ↦ φ p.1 p.2.1 p.2.2) (lamCoord s x, muCoord s x, h x))
      (0, partialDeriv idx (muCoord s) x, 0) = _
    rw [hscale, map_smul, smul_eq_mul, ← hd, mul_comm]
  have ht3 : fderiv ℝ g (ψ x) (0, 0, fun r ↦ partialDeriv idx (fun y ↦ h y r) x) =
      ∑ r : Fin n, paramJacobian φ h x s r * partialDeriv idx (fun y ↦ h y r) x := by
    let emb₃ : (Fin n → ℝ) →L[ℝ] ℝ × ℝ × (Fin n → ℝ) :=
      (0 : (Fin n → ℝ) →L[ℝ] ℝ).prod
        ((0 : (Fin n → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
    have hι₃ : HasFDerivAt (fun a : Fin n → ℝ ↦ (lamCoord s x, muCoord s x, a)) emb₃ (h x) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (h x)))
    have hclm := congrArg (fun L ↦ L (fun r ↦ partialDeriv idx (fun y ↦ h y r) x))
      ((hφ s).hasFDerivAt.comp (h x) hι₃).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, emb₃,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] at hclm
    change (fderiv ℝ (fun p ↦ φ p.1 p.2.1 p.2.2) (lamCoord s x, muCoord s x, h x))
      (0, 0, fun r ↦ partialDeriv idx (fun y ↦ h y r) x) = _
    rw [← hclm, fderiv_apply_eq_dotProduct_grad
      (fun a : Fin n → ℝ ↦ φ (lamCoord s x) (muCoord s x) a) (h x)
      (fun r ↦ partialDeriv idx (fun y ↦ h y r) x), dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [grad_apply, paramJacobian_apply]
  rw [ht1, ht2, ht3]; ring

private lemma partialDeriv_implicit_curve_aux {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hinv : IsUnit (paramJacobian φ h x).det)
    (idx : Fin (n + n)) (i r : Fin n) (dval : ℝ)
    (hrel : ∀ s : Fin n,
      (if i = s then dval else 0) +
        ∑ p : Fin n, paramJacobian φ h x s p * partialDeriv idx (fun y ↦ h y p) x = 0) :
    partialDeriv idx (fun y ↦ h y r) x = -(paramJacobian φ h x)⁻¹ r i * dval := by
  have hmul : ∑ s : Fin n, (paramJacobian φ h x)⁻¹ r s *
      ((if i = s then dval else 0) +
        ∑ p : Fin n, paramJacobian φ h x s p * partialDeriv idx (fun y ↦ h y p) x) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by rw [hrel s, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hmul
  have hswap : (∑ s : Fin n, (paramJacobian φ h x)⁻¹ r s *
      ∑ p : Fin n, paramJacobian φ h x s p * partialDeriv idx (fun y ↦ h y p) x) =
      partialDeriv idx (fun y ↦ h y r) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinv_mul := Matrix.nonsing_inv_mul (paramJacobian φ h x) hinv
    have hentry : ∀ p : Fin n,
        (∑ s : Fin n, (paramJacobian φ h x)⁻¹ r s * paramJacobian φ h x s p) =
          if r = p then 1 else 0 := fun p ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv_mul r) p
    simp only [← mul_assoc, ← Finset.sum_mul, hentry, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hswap] at hmul
  linarith

/-- Implicit differentiation formula for $\partial h_r / \partial \lambda_i$ along the separation
curve $\varphi(\lambda_s, \mu_s, h) = 0$. -/
theorem partialDeriv_implicit_curve_lam {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hφ : ∀ s : Fin n, DifferentiableAt ℝ
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x))
    (hh : DifferentiableAt ℝ h x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ s : Fin n, φ (lamCoord s y) (muCoord s y) (h y) = 0)
    (hinv : IsUnit (paramJacobian φ h x).det) (r i : Fin n) :
    partialDeriv (finSumFinEquiv (Sum.inl i)) (fun y ↦ h y r) x =
      -(paramJacobian φ h x)⁻¹ r i *
        deriv (fun t ↦ φ t (muCoord i x) (h x)) (lamCoord i x) := by
  refine partialDeriv_implicit_curve_aux hinv _ i r _ fun s ↦ ?_
  have hzero : partialDeriv (finSumFinEquiv (Sum.inl i))
      (fun y ↦ φ (lamCoord s y) (muCoord s y) (h y)) x = 0 := by
    rw [partialDeriv_congr_eventuallyEq _ (heq.mono fun _ hy ↦ hy s), partialDeriv_const]
  have hc := partialDeriv_curve_chain hφ hh s (finSumFinEquiv (Sum.inl i))
  rw [hzero, partialDeriv_inl_lamCoord, partialDeriv_inl_muCoord] at hc
  by_cases his : i = s
  · subst his; simpa using hc.symm
  · simpa [his] using hc.symm

/-- Implicit differentiation formula for $\partial h_r / \partial \mu_i$ along the separation
curve $\varphi(\lambda_s, \mu_s, h) = 0$. -/
theorem partialDeriv_implicit_curve_mu {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hφ : ∀ s : Fin n, DifferentiableAt ℝ
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x))
    (hh : DifferentiableAt ℝ h x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ s : Fin n, φ (lamCoord s y) (muCoord s y) (h y) = 0)
    (hinv : IsUnit (paramJacobian φ h x).det) (r i : Fin n) :
    partialDeriv (finSumFinEquiv (Sum.inr i)) (fun y ↦ h y r) x =
      -(paramJacobian φ h x)⁻¹ r i *
        deriv (fun t ↦ φ (lamCoord i x) t (h x)) (muCoord i x) := by
  refine partialDeriv_implicit_curve_aux hinv _ i r _ fun s ↦ ?_
  have hzero : partialDeriv (finSumFinEquiv (Sum.inr i))
      (fun y ↦ φ (lamCoord s y) (muCoord s y) (h y)) x = 0 := by
    rw [partialDeriv_congr_eventuallyEq _ (heq.mono fun _ hy ↦ hy s), partialDeriv_const]
  have hc := partialDeriv_curve_chain hφ hh s (finSumFinEquiv (Sum.inr i))
  rw [hzero, partialDeriv_inr_lamCoord, partialDeriv_inr_muCoord] at hc
  by_cases his : i = s
  · subst his; simpa using hc.symm
  · simpa [his] using hc.symm

/-- Hamiltonians $h_1, \dots, h_n$ solved from $n$ copies of a planar algebraic curve
$\varphi(\lambda_s, \mu_s, h) = 0$ pairwise Poisson-commute with respect to any product Poisson
tensor `productPoissonMatrix c`. -/
theorem involution_of_separation_curve (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hφ : ∀ s : Fin n, DifferentiableAt ℝ
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x))
    (hh : DifferentiableAt ℝ h x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ s : Fin n, φ (lamCoord s y) (muCoord s y) (h y) = 0)
    (hinv : IsUnit (paramJacobian φ h x).det) (i j : Fin n) :
    noncanonicalBracket (productPoissonMatrix c) (fun y ↦ h y i) (fun y ↦ h y j) x = 0 := by
  rw [noncanonicalBracket_productPoissonMatrix]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [partialDeriv_implicit_curve_lam hφ hh heq hinv i k,
    partialDeriv_implicit_curve_mu hφ hh heq hinv j k,
    partialDeriv_implicit_curve_mu hφ hh heq hinv i k,
    partialDeriv_implicit_curve_lam hφ hh heq hinv j k]
  ring

/-- Every Hamiltonian $h_j$ is conserved along the Hamiltonian vector field of $h_i$ for a
separation curve system. -/
theorem hamiltonianLieDeriv_eq_zero_of_separation_curve (c : Fin n → (Fin (n + n) → ℝ) → ℝ)
    {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ} {h : (Fin (n + n) → ℝ) → Fin n → ℝ} {x : Fin (n + n) → ℝ}
    (hφ : ∀ s : Fin n, DifferentiableAt ℝ
      (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x))
    (hh : DifferentiableAt ℝ h x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ s : Fin n, φ (lamCoord s y) (muCoord s y) (h y) = 0)
    (hinv : IsUnit (paramJacobian φ h x).det) (i j : Fin n) :
    hamiltonianLieDeriv (productPoissonMatrix c) (fun y ↦ h y i) (fun y ↦ h y j) x = 0 := by
  rw [hamiltonianLieDeriv_eq_noncanonicalBracket]
  exact involution_of_separation_curve c hφ hh heq hinv j i

end SeparationInvolution

/-! ### Additive Hamilton–Jacobi separation and Benenti–Stäckel systems -/

section SeparabilityAndBenenti

variable {n : ℕ}

/-- Additively separable Hamilton–Jacobi generating function
$W(\bm{\lambda}, \bm{\alpha}) = \sum_{i=1}^n W_i(\lambda_i, \bm{\alpha})$. -/
def additiveGeneratingFunction (W : Fin n → ℝ → (Fin n → ℝ) → ℝ)
    (lam alpha : Fin n → ℝ) : ℝ := ∑ i : Fin n, W i (lam i) alpha
theorem additiveGeneratingFunction_def (W : Fin n → ℝ → (Fin n → ℝ) → ℝ) :
    additiveGeneratingFunction W = fun lam alpha ↦ ∑ i : Fin n, W i (lam i) alpha := by
  unfold additiveGeneratingFunction; rfl
@[simp, grind =] theorem additiveGeneratingFunction_apply (W : Fin n → ℝ → (Fin n → ℝ) → ℝ)
    (lam alpha : Fin n → ℝ) :
    additiveGeneratingFunction W lam alpha = ∑ i : Fin n, W i (lam i) alpha := by
  unfold additiveGeneratingFunction; rfl

/-- The `i`-th coordinate partial derivative of an additively separable generating function
$W(\bm{\lambda}, \bm{\alpha}) = \sum_k W_k(\lambda_k, \bm{\alpha})$ equals $W_i'(\lambda_i,
\bm{\alpha})$. -/
theorem partialDeriv_additiveGeneratingFunction {W : Fin n → ℝ → (Fin n → ℝ) → ℝ}
    {lam alpha : Fin n → ℝ} (hW : ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ W i t alpha) (lam i))
    (i : Fin n) :
    partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam =
      deriv (fun t ↦ W i t alpha) (lam i) := by
  have hterm : ∀ k : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ W k (y k) alpha) lam :=
    fun k ↦ DifferentiableAt.comp (𝕜 := ℝ) (g := fun t ↦ W k t alpha)
      (f := fun y : Fin n → ℝ ↦ y k) lam (hW k) (differentiableAt_apply k lam)
  rw [additiveGeneratingFunction_def, partialDeriv_finset_sum Finset.univ i fun k _ ↦ hterm k]
  have hsingle : ∀ k : Fin n,
      partialDeriv i (fun y : Fin n → ℝ ↦ W k (y k) alpha) lam =
        if i = k then deriv (fun t ↦ W k t alpha) (lam k) else 0 := fun k ↦ by
    have hcomp := partialDeriv_comp_real (g := fun t ↦ W k t alpha) (f := fun y ↦ y k)
      i (hW k) (differentiableAt_apply k lam)
    change partialDeriv i (fun y : Fin n → ℝ ↦ W k (y k) alpha) lam = _ at hcomp
    rw [hcomp]
    by_cases hik : i = k
    · subst hik; rw [partialDeriv_coord_self, mul_one]; simp only [↓reduceIte]
    · rw [partialDeriv_coord_of_ne hik, mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hik h))]
  simp_rw [hsingle]
  simp

/-- Additive Hamilton–Jacobi separation: decoupled 1D ODE solutions $W_i$ yield momenta
$\mu_i = \partial W / \partial \lambda_i$ solving the separation relations and Hamilton–Jacobi
equations $h(\bm{\lambda}, \partial W / \partial \bm{\lambda}) = \bm{\alpha}$. -/
theorem additive_hj_separation {φ : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {W : Fin n → ℝ → (Fin n → ℝ) → ℝ} {h : (Fin (n + n) → ℝ) → Fin n → ℝ}
    {lam alpha : Fin n → ℝ}
    (hW : ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ W i t alpha) (lam i))
    (hode : ∀ i : Fin n, φ (lam i) (deriv (fun t ↦ W i t alpha) (lam i)) alpha = 0)
    (hunique : ∀ a : Fin n → ℝ,
      (∀ i : Fin n, φ (lam i)
        (partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam) a = 0) →
      h (pairCoord lam (fun i ↦
        partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam)) = a) :
    (∀ i : Fin n, φ (lam i)
      (partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam) alpha = 0) ∧
    h (pairCoord lam (fun i ↦
      partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam)) = alpha := by
  have hrel : ∀ i : Fin n,
      φ (lam i) (partialDeriv i (fun y ↦ additiveGeneratingFunction W y alpha) lam) alpha = 0 :=
    fun i ↦ by rw [partialDeriv_additiveGeneratingFunction hW i]; exact hode i
  exact ⟨hrel, hunique alpha hrel⟩

/-- Linearization of the canonical Hamilton equations in action–angle variables
$(\bm{\beta}, \bm{\alpha})$: for $h_i(\bm{\beta}, \bm{\alpha}) = \alpha_i$,
the Hamiltonian vector field has components $(\beta_j)_{t_i} = \delta_{ij}$ and
$(\alpha_j)_{t_i} = 0$. -/
theorem hj_linearized_hamiltonianVec (z : Fin (n + n) → ℝ) (i j : Fin n) :
    noncanonicalHamiltonianVec canonicalPoissonMatrix (muCoord i) z
        (finSumFinEquiv (Sum.inl j)) = (if i = j then 1 else 0) ∧
      noncanonicalHamiltonianVec canonicalPoissonMatrix (muCoord i) z
        (finSumFinEquiv (Sum.inr j)) = 0 := by
  have hc : ∀ (x : Fin (n + n) → ℝ) (k : Fin n),
      (canonicalPoissonMatrix x).mulVec (grad (muCoord i) x) (finSumFinEquiv (Sum.inl k)) =
        if i = k then 1 else 0 := fun x k ↦ by
    rw [canonicalPoissonMatrix, productPoissonMatrix_mulVec_inl, one_mul, grad_apply,
      muCoord_def]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]; exact partialDeriv_coord_self _ x
    · simp only [hik, ↓reduceIte]
      exact partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp [Ne.symm hik])) x
  have hd : ∀ (x : Fin (n + n) → ℝ) (k : Fin n),
      (canonicalPoissonMatrix x).mulVec (grad (muCoord i) x) (finSumFinEquiv (Sum.inr k)) =
        0 := fun x k ↦ by
    rw [canonicalPoissonMatrix, productPoissonMatrix_mulVec_inr, grad_apply, muCoord_def,
      partialDeriv_coord_of_ne (finSumFinEquiv.injective.ne (by simp)) x, mul_zero]
  rw [noncanonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply]
  exact ⟨hc z j, hd z j⟩

/-- Vandermonde spectral product $\Delta_i = \prod_{j \ne i} (\lambda_i - \lambda_j)$. -/
def vandermondeProd (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (lam i - lam j)
theorem vandermondeProd_def (lam : Fin n → ℝ) (i : Fin n) :
    vandermondeProd lam i = ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  unfold vandermondeProd; rfl
@[simp, grind =] theorem vandermondeProd_apply (lam : Fin n → ℝ) (i : Fin n) :
    vandermondeProd lam i = ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  unfold vandermondeProd; rfl

/-- Distinct spectral coordinates ensure $\Delta_i \ne 0$. -/
theorem vandermondeProd_ne_zero {lam : Fin n → ℝ} (hinj : Function.Injective lam) (i : Fin n) :
    vandermondeProd lam i ≠ 0 := by
  rw [vandermondeProd_apply, Finset.prod_ne_zero_iff]
  exact fun j hj ↦ sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hj).symm)

/-- The `k`-th elementary symmetric polynomial $s_k(\lambda_1, \dots, \lambda_n)$. -/
def elemSymm (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, lam i
theorem elemSymm_def (lam : Fin n → ℝ) (k : ℕ) :
    elemSymm lam k = ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, lam i := by
  unfold elemSymm; rfl
@[grind =] theorem elemSymm_apply (lam : Fin n → ℝ) (k : ℕ) :
    elemSymm lam k = ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, lam i := by
  unfold elemSymm; rfl

@[simp] theorem elemSymm_zero (lam : Fin n → ℝ) : elemSymm lam 0 = 1 := by simp [elemSymm_apply]

theorem elemSymm_of_gt {lam : Fin n → ℝ} {k : ℕ} (hk : n < k) : elemSymm lam k = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hk
  simp [elemSymm_apply, Finset.powersetCard_eq_empty.mpr hcard]

/-- Partial derivative $\partial s_k / \partial \lambda_i$ ($k \ge 1$), the $(k-1)$-th elementary
symmetric polynomial in $\{\lambda_j : j \ne i\}$. -/
def partialElemSymm (lam : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  ∑ t ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ t, lam j
theorem partialElemSymm_def (lam : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    partialElemSymm lam k i =
      ∑ t ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ t, lam j := by
  unfold partialElemSymm; rfl
@[grind =] theorem partialElemSymm_apply (lam : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    partialElemSymm lam k i =
      ∑ t ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ j ∈ t, lam j := by
  unfold partialElemSymm; rfl

@[simp] theorem partialElemSymm_one (lam : Fin n → ℝ) (i : Fin n) :
    partialElemSymm lam 1 i = 1 := by simp [partialElemSymm_apply]

theorem partialElemSymm_of_gt {lam : Fin n → ℝ} {k : ℕ} (hk : n < k) (i : Fin n) :
    partialElemSymm lam k i = 0 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hcard : (Finset.univ.erase i).card < k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  simp [partialElemSymm_apply, Finset.powersetCard_eq_empty.mpr hcard]

private lemma partialElemSymm_eq_erase_sum (lam : Fin n → ℝ) (r : ℕ) (i : Fin n) :
    partialElemSymm lam (r + 1) i =
      ∑ s ∈ (Finset.univ.erase i).powersetCard r, ∏ j ∈ s, lam j := by
  rw [partialElemSymm_apply, Nat.add_sub_cancel]

/-- Pascal-type recurrence $s_{k+1} = \lambda_i (\partial s_{k+1} / \partial \lambda_i) +
(\partial s_{k+2} / \partial \lambda_i)$ for elementary symmetric polynomials. -/
theorem elemSymm_succ_eq_mul_add (lam : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    elemSymm lam (k + 1) =
      lam i * partialElemSymm lam (k + 1) i + partialElemSymm lam (k + 2) i := by
  rw [elemSymm_apply, partialElemSymm_eq_erase_sum, partialElemSymm_eq_erase_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard (k + 1)) (fun t ↦ i ∈ t)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t ht ↦ t.erase i) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem ht.2, ht.1.2, Nat.add_sub_cancel]
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_filter] at ht₁ ht₂
      rw [← Finset.insert_erase ht₁.2, ← Finset.insert_erase ht₂.2, heq]
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      have hni : i ∉ s := fun hi ↦ (Finset.mem_erase.mp (hs.1 hi)).1 rfl
      refine ⟨insert i s, ?_, Finset.erase_insert hni⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hni, hs.2]⟩,
        Finset.mem_insert_self i s⟩
    · intro t ht; rw [Finset.mem_filter] at ht; rw [← Finset.mul_prod_erase t lam ht.2]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase,
      Finset.subset_univ, true_and]; tauto

private lemma vieta_polynomial_identity :
    ∀ (m : ℕ) (v : Fin m → ℝ) (t : ℝ),
      ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.1 * elemSymm v r.1 * t ^ (m - r.1) =
        ∏ j : Fin m, (t - v j)
  | 0, v, t => by simp
  | m + 1, v, t => by
    let w : Fin m → ℝ := fun j ↦ v j.succ
    have hsplit : ∀ r : ℕ, elemSymm v (r + 1) = v 0 * elemSymm w r + elemSymm w (r + 1) := by
      intro r
      have hpe : ∀ q : ℕ, partialElemSymm v (q + 1) 0 = elemSymm w q := by
        intro q; rw [partialElemSymm_apply, Nat.add_sub_cancel, elemSymm_apply]
        let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
        have himg : (Finset.univ : Finset (Fin m)).map emb = Finset.univ.erase 0 := by
          ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨Fin.succ_ne_zero j, trivial⟩
          · rintro ⟨hx, _⟩; exact ⟨x.pred hx, Fin.succ_pred x hx⟩
        rw [← himg, Finset.powersetCard_map, Finset.sum_map]
        exact Finset.sum_congr rfl fun s _ ↦ (Finset.prod_bij (fun i _ ↦ emb i)
          (fun i hi ↦ Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          (fun _ _ _ _ h ↦ emb.injective h)
          (fun j hj ↦ let ⟨i, hi, heq⟩ := Finset.mem_map.mp hj; ⟨i, hi, heq⟩)
          (fun _ _ ↦ rfl)).symm
      rw [elemSymm_succ_eq_mul_add v r 0, hpe r, hpe (r + 1)]
    have hsum :
        (∑ r : Fin (m + 2), (-1 : ℝ) ^ r.1 * elemSymm v r.1 * t ^ (m + 1 - r.1)) =
          (t - v 0) * ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.1 * elemSymm w r.1 * t ^ (m - r.1) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, elemSymm_zero, Nat.sub_zero, Fin.val_succ]
      have hterms : ∀ r : Fin (m + 1),
          (-1 : ℝ) ^ (r.1 + 1) * elemSymm v (r.1 + 1) * t ^ (m + 1 - (r.1 + 1)) =
            (-v 0 * ((-1 : ℝ) ^ r.1 * elemSymm w r.1 * t ^ (m - r.1))) +
            (-((-1 : ℝ) ^ r.1 * elemSymm w (r.1 + 1) * t ^ (m - r.1))) := fun r ↦ by
        rw [hsplit r.1, Nat.succ_sub_succ_eq_sub, pow_succ]; ring
      simp_rw [hterms, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hsum_w :
          (∑ r : Fin (m + 1), (-1 : ℝ) ^ r.1 * elemSymm w (r.1 + 1) * t ^ (m - r.1)) =
            -(t * ∑ r : Fin m,
              (-1 : ℝ) ^ (r.1 + 1) * elemSymm w (r.1 + 1) * t ^ (m - (r.1 + 1))) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, elemSymm_of_gt (Nat.lt_succ_self m),
          mul_zero, zero_mul, add_zero]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h1 : m - r.1 = (m - (r.1 + 1)) + 1 := by omega
        rw [h1, pow_succ', pow_succ]; ring
      rw [hsum_w, ← Finset.mul_sum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, elemSymm_zero, Nat.sub_zero, Fin.val_succ]
      ring
    rw [hsum, vieta_polynomial_identity m w t, Fin.prod_univ_succ]

/-- Fundamental Lagrange–Benenti polynomial identity:
$\sum_{k=0}^{n-1} (-1)^k \frac{\partial s_{k+1}}{\partial \lambda_i} t^{n-1-k} =
\prod_{j \ne i} (t - \lambda_j)$. -/
theorem lagrange_benenti_polynomial_identity (lam : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i * t ^ (n - 1 - k.1) =
      ∏ j ∈ Finset.univ.erase i, (t - lam j) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hcard : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by simp [Fintype.card_subtype_compl]
  let e : Fin (n - 1) ≃ {j : Fin n // j ≠ i} := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin (n - 1) → ℝ := fun r ↦ lam (e r).1
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hL : (∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
      t ^ (n - 1 - k.1)) =
      ∑ r : Fin (n - 1 + 1), (-1 : ℝ) ^ r.1 * elemSymm v r.1 * t ^ (n - 1 - r.1) := by
    refine Fintype.sum_equiv (finCongr hsub.symm) _ _ fun k ↦ ?_
    simp only [finCongr_apply, Fin.val_cast, partialElemSymm_apply, Nat.add_sub_cancel,
      elemSymm_apply]
    congr 2
    let emb : Fin (n - 1) ↪ Fin n := ⟨fun r ↦ (e r).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have himg : (Finset.univ : Finset (Fin (n - 1))).map emb = Finset.univ.erase i := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨(e r).2, trivial⟩
      · rintro ⟨hx, _⟩
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    rw [← himg, Finset.powersetCard_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.prod_bij (fun r _ ↦ emb r)
      (fun r hr ↦ Finset.mem_map.mpr ⟨r, hr, rfl⟩)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun j hj ↦ let ⟨r, hr, heq⟩ := Finset.mem_map.mp hj; ⟨r, hr, heq⟩)
      (fun _ _ ↦ rfl)).symm
  have hR : (∏ r : Fin (n - 1), (t - v r)) = ∏ j ∈ Finset.univ.erase i, (t - lam j) := by
    refine Finset.prod_bij (fun r _ ↦ (e r).1) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_erase.mpr ⟨(e r).2, Finset.mem_univ _⟩
    · intro _ _ _ _ heq; exact e.injective (Subtype.ext heq)
    · intro j hj; exact ⟨e.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩
    · intro _ _; rfl
  rw [hL, vieta_polynomial_identity (n - 1) v t, hR]

/-- First Benenti orthogonality relation:
$\sum_{k=0}^{n-1} (-1)^k \frac{\partial s_{k+1}}{\partial \lambda_i}
\frac{\lambda_j^{n-1-k}}{\Delta_i} = \delta_{ij}$ for distinct $\lambda_1, \dots, \lambda_n$. -/
theorem benenti_orthogonality_row {lam : Fin n → ℝ} (hinj : Function.Injective lam)
    (i j : Fin n) :
    ∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
      (lam j ^ (n - 1 - k.1) / vandermondeProd lam i) = if i = j then 1 else 0 := by
  have hpull :
      (∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
        (lam j ^ (n - 1 - k.1) / vandermondeProd lam i)) =
      (∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
        lam j ^ (n - 1 - k.1)) / vandermondeProd lam i := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, lagrange_benenti_polynomial_identity]
  by_cases hij : i = j
  · subst hij
    rw [← vandermondeProd_apply, div_self (vandermondeProd_ne_zero hinj i)]
    simp only [↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
        (sub_self (lam j)), zero_div]

/-- Dual Benenti orthogonality relation:
$\sum_{i=0}^{n-1} (-1)^k \frac{\partial s_{k+1}}{\partial \lambda_i}
\frac{\lambda_i^{n-1-m}}{\Delta_i} = \delta_{km}$ for distinct $\lambda_1, \dots, \lambda_n$. -/
theorem benenti_orthogonality_col {lam : Fin n → ℝ} (hinj : Function.Injective lam)
    (k m : Fin n) :
    ∑ i : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
      (lam i ^ (n - 1 - m.1) / vandermondeProd lam i) = if k = m then 1 else 0 := by
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    (-1 : ℝ) ^ a.1 * partialElemSymm lam (a.1 + 1) b / vandermondeProd lam b
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun b c ↦ lam b ^ (n - 1 - c.1)
  have hMN : M * N = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, N, M]
    have hrow := benenti_orthogonality_row hinj j i
    have hsum : (∑ r : Fin n, lam i ^ (n - 1 - r.1) *
        ((-1 : ℝ) ^ r.1 * partialElemSymm lam (r.1 + 1) j / vandermondeProd lam j)) =
        ∑ r : Fin n, (-1 : ℝ) ^ r.1 * partialElemSymm lam (r.1 + 1) j *
          (lam i ^ (n - 1 - r.1) / vandermondeProd lam j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hrow]
    simp only [eq_comm]
  have hNM_mat : N * M = 1 := mul_eq_one_comm.mp hMN
  have hNM := congrFun (congrFun hNM_mat k) m
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, N, M] at hNM
  convert hNM using 2 with i
  ring

/-- Contravariant Benenti metric $G_f = \mathrm{diag}(f(\lambda_1)/\Delta_1, \dots,
f(\lambda_n)/\Delta_n)$. -/
noncomputable def benentiMetric (f : ℝ → ℝ) (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ f (lam i) / vandermondeProd lam i
theorem benentiMetric_def (f : ℝ → ℝ) (lam : Fin n → ℝ) :
    benentiMetric f lam = Matrix.diagonal fun i ↦ f (lam i) / vandermondeProd lam i := by
  unfold benentiMetric; rfl
@[simp, grind =] theorem benentiMetric_apply (f : ℝ → ℝ) (lam : Fin n → ℝ) (i j : Fin n) :
    benentiMetric f lam i j =
      (Matrix.diagonal fun r ↦ f (lam r) / vandermondeProd lam r) i j := by
  unfold benentiMetric; rfl

/-- $(1,1)$-Killing tensor $A_{k+1} = (-1)^k \mathrm{diag}(\partial s_{k+1}/\partial \lambda_1,
\dots, \partial s_{k+1}/\partial \lambda_n)$ for $k \in \mathrm{Fin}\,n$. -/
def benentiKillingTensor (lam : Fin n → ℝ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i
theorem benentiKillingTensor_def (lam : Fin n → ℝ) (k : Fin n) :
    benentiKillingTensor lam k =
      Matrix.diagonal fun i ↦ (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i := by
  unfold benentiKillingTensor; rfl
@[simp, grind =] theorem benentiKillingTensor_apply (lam : Fin n → ℝ) (k i j : Fin n) :
    benentiKillingTensor lam k i j =
      (Matrix.diagonal fun r ↦ (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) r) i j := by
  unfold benentiKillingTensor; rfl

/-- Separable Benenti potential with sign $(-1)^k$ matching the curve expansion
$\sum_{k=0}^{n-1} h_k \lambda_i^{n-1-k} = \frac{1}{2} f(\lambda_i)\mu_i^2 - \sigma(\lambda_i)$. -/
noncomputable def benentiPotential (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
    (σ (lam i) / vandermondeProd lam i)
theorem benentiPotential_def (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    benentiPotential σ lam k =
      (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (σ (lam i) / vandermondeProd lam i) := by
  unfold benentiPotential; rfl
@[simp, grind =] theorem benentiPotential_apply (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    benentiPotential σ lam k =
      (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (σ (lam i) / vandermondeProd lam i) := by
  unfold benentiPotential; rfl

/-- Separable Benenti potential $V_{k+1}^{(\sigma)} = (-1)^{k+2} \sum_{i=1}^n
(\partial s_{k+1}/\partial \lambda_i)(\sigma(\lambda_i)/\Delta_i)$ as written with $(-1)^{k'+1}$
in 1-based indexing. -/
noncomputable def benentiPotentialSigned (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) : ℝ :=
  (-1 : ℝ) ^ (k.1 + 2) * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
    (σ (lam i) / vandermondeProd lam i)
theorem benentiPotentialSigned_def (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    benentiPotentialSigned σ lam k =
      (-1 : ℝ) ^ (k.1 + 2) * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (σ (lam i) / vandermondeProd lam i) := by
  unfold benentiPotentialSigned; rfl
@[simp, grind =] theorem benentiPotentialSigned_apply (σ : ℝ → ℝ) (lam : Fin n → ℝ) (k : Fin n) :
    benentiPotentialSigned σ lam k =
      (-1 : ℝ) ^ (k.1 + 2) * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (σ (lam i) / vandermondeProd lam i) := by
  unfold benentiPotentialSigned; rfl

/-- Benenti–Stäckel Hamiltonian $h_{k+1}(\bm{\lambda}, \bm{\mu}) =
\frac{1}{2} \bm{\mu}^\top A_{k+1} G_f \bm{\mu} - V_{k+1}^{(\sigma)}$. -/
noncomputable def benentiHamiltonian (f σ : ℝ → ℝ) (k : Fin n) (x : Fin (n + n) → ℝ) : ℝ :=
  let lam := fun i ↦ lamCoord i x
  let mu := fun i ↦ muCoord i x
  (1 / 2) * dotProduct mu ((benentiKillingTensor lam k * benentiMetric f lam).mulVec mu) -
    benentiPotentialSigned σ lam k
theorem benentiHamiltonian_def (f σ : ℝ → ℝ) (k : Fin n) :
    benentiHamiltonian f σ k = fun x ↦
      let lam := fun i ↦ lamCoord i x
      let mu := fun i ↦ muCoord i x
      (1 / 2) * dotProduct mu ((benentiKillingTensor lam k * benentiMetric f lam).mulVec mu) -
        benentiPotentialSigned σ lam k := by
  unfold benentiHamiltonian; rfl
@[simp, grind =] theorem benentiHamiltonian_apply (f σ : ℝ → ℝ) (k : Fin n)
    (x : Fin (n + n) → ℝ) :
    benentiHamiltonian f σ k x =
      let lam := fun i ↦ lamCoord i x
      let mu := fun i ↦ muCoord i x
      (1 / 2) * dotProduct mu ((benentiKillingTensor lam k * benentiMetric f lam).mulVec mu) -
        benentiPotentialSigned σ lam k := by
  unfold benentiHamiltonian; rfl

/-- The Benenti–Stäckel Hamiltonians $h_k$ solve the hyperelliptic separation curve
$\sigma(\lambda_s) + \sum_{k=0}^{n-1} h_k \lambda_s^{n-1-k} - \frac{1}{2} f(\lambda_s) \mu_s^2 = 0$
whenever $\lambda_1, \dots, \lambda_n$ are distinct. -/
theorem benentiHamiltonian_solves_curve (f σ : ℝ → ℝ) {x : Fin (n + n) → ℝ}
    (hinj : Function.Injective (fun i ↦ lamCoord i x)) (s : Fin n) :
    σ (lamCoord s x) +
      ∑ k : Fin n, benentiHamiltonian f σ k x * lamCoord s x ^ (n - 1 - k.1) -
      (1 / 2) * f (lamCoord s x) * muCoord s x ^ 2 = 0 := by
  let lam := fun i ↦ lamCoord i x
  let mu := fun i ↦ muCoord i x
  have hterm : ∀ k : Fin n,
      benentiHamiltonian f σ k x =
        ∑ i : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
          (((1 / 2) * f (lam i) * mu i ^ 2 - σ (lam i)) / vandermondeProd lam i) := by
    intro k
    rw [benentiHamiltonian_apply]
    dsimp only [lam, mu] at *
    rw [benentiKillingTensor_def, benentiMetric_def,
      benentiPotentialSigned_apply, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ, pow_succ]; ring
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ k : Fin n, (-1 : ℝ) ^ k.1 * partialElemSymm lam (k.1 + 1) i *
          (((1 / 2) * f (lam i) * mu i ^ 2 - σ (lam i)) / vandermondeProd lam i) *
        lam s ^ (n - 1 - k.1)) =
      ((1 / 2) * f (lam i) * mu i ^ 2 - σ (lam i)) * (if i = s then 1 else 0) := by
    intro i
    rw [← benenti_orthogonality_row hinj i s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [lam, mu] at hinner ⊢
  simp_rw [hinner]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The $m$-th elementary separable potential vector $\mathcal{V}^{(m)}$. -/
noncomputable def benentiElementaryPotential (lam : Fin n → ℝ) (m : ℕ) (k : Fin n) : ℝ :=
  (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
    (lam i ^ m / vandermondeProd lam i)
theorem benentiElementaryPotential_def (lam : Fin n → ℝ) (m : ℕ) :
    benentiElementaryPotential lam m = fun k ↦
      (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (lam i ^ m / vandermondeProd lam i) := by
  unfold benentiElementaryPotential; rfl
@[simp, grind =] theorem benentiElementaryPotential_apply (lam : Fin n → ℝ) (m : ℕ) (k : Fin n) :
    benentiElementaryPotential lam m k =
      (-1 : ℝ) ^ k.1 * ∑ i : Fin n, partialElemSymm lam (k.1 + 1) i *
        (lam i ^ m / vandermondeProd lam i) := by
  unfold benentiElementaryPotential; rfl

/-- Signed Vieta coefficient $q_r = (-1)^r s_r(\lambda_1, \dots, \lambda_n)$. -/
def companionCoeff (lam : Fin n → ℝ) (r : ℕ) : ℝ := (-1 : ℝ) ^ r * elemSymm lam r
theorem companionCoeff_def (lam : Fin n → ℝ) (r : ℕ) :
    companionCoeff lam r = (-1 : ℝ) ^ r * elemSymm lam r := by unfold companionCoeff; rfl
@[simp, grind =] theorem companionCoeff_apply (lam : Fin n → ℝ) (r : ℕ) :
    companionCoeff lam r = (-1 : ℝ) ^ r * elemSymm lam r := by unfold companionCoeff; rfl

/-- Companion recursion matrix $R$ generating elementary separable potentials
$\mathcal{V}^{(m+1)} = R \mathcal{V}^{(m)}$. -/
def companionMatrix (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦
    (if l.1 = 0 then -companionCoeff lam (k.1 + 1) else 0) +
      (if l.1 = k.1 + 1 then 1 else 0)
theorem companionMatrix_def (lam : Fin n → ℝ) :
    companionMatrix lam = Matrix.of fun k l ↦
      (if l.1 = 0 then -companionCoeff lam (k.1 + 1) else 0) +
        (if l.1 = k.1 + 1 then 1 else 0) := by unfold companionMatrix; rfl
@[simp, grind =] theorem companionMatrix_apply (lam : Fin n → ℝ) (k l : Fin n) :
    companionMatrix lam k l =
      (if l.1 = 0 then -companionCoeff lam (k.1 + 1) else 0) +
        (if l.1 = k.1 + 1 then 1 else 0) := by unfold companionMatrix; rfl

/-- Inverse companion recursion matrix $R^{-1}$ for $q_n \ne 0$. -/
noncomputable def companionMatrixInv (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦
    (if k.1 = l.1 + 1 then 1 else 0) +
      (if l.1 + 1 = n then -companionCoeff lam k.1 / companionCoeff lam n else 0)
theorem companionMatrixInv_def (lam : Fin n → ℝ) :
    companionMatrixInv lam = Matrix.of fun k l ↦
      (if k.1 = l.1 + 1 then 1 else 0) +
        (if l.1 + 1 = n then -companionCoeff lam k.1 / companionCoeff lam n else 0) := by
  unfold companionMatrixInv; rfl
@[simp, grind =] theorem companionMatrixInv_apply (lam : Fin n → ℝ) (k l : Fin n) :
    companionMatrixInv lam k l =
      (if k.1 = l.1 + 1 then 1 else 0) +
        (if l.1 + 1 = n then -companionCoeff lam k.1 / companionCoeff lam n else 0) := by
  unfold companionMatrixInv; rfl

/-- Two-sided inverse property $R R^{-1} = I_n$ and $R^{-1} R = I_n$ whenever
$q_n = (-1)^n s_n(\lambda_1, \dots, \lambda_n) \ne 0$. -/
theorem companionMatrix_mul_inv {lam : Fin n → ℝ} (hqn : companionCoeff lam n ≠ 0) :
    companionMatrix lam * companionMatrixInv lam = 1 ∧
    companionMatrixInv lam * companionMatrix lam = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j
    let zeroIdx : Fin n := ⟨0, i.pos⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [companionMatrix_apply, companionMatrixInv_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, one_mul]
    have h0 : (∑ m : Fin n, if m.1 = 0 then -companionCoeff lam (i.1 + 1) *
        ((if m.1 = j.1 + 1 then 1 else 0) +
          if j.1 + 1 = n then -companionCoeff lam m.1 / companionCoeff lam n else 0) else 0) =
        if j.1 + 1 = n then companionCoeff lam (i.1 + 1) / companionCoeff lam n else 0 := by
      rw [Finset.sum_eq_single zeroIdx]
      · have h0ne : (0 : ℕ) ≠ j.1 + 1 := by omega
        have hq0 : companionCoeff lam 0 = 1 := by simp [companionCoeff_apply]
        dsimp only [zeroIdx]
        simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (h0ne h).elim, hq0]
        split_ifs <;> ring
      · intro m _ hm; exact ite_eq_right_iff.mpr fun h ↦ (hm (Fin.ext h)).elim
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [h0]
    by_cases hi : i.1 + 1 < n
    · have h1 : (∑ m : Fin n, if m.1 = i.1 + 1 then
          ((if m.1 = j.1 + 1 then 1 else 0) +
            if j.1 + 1 = n then -companionCoeff lam m.1 / companionCoeff lam n else 0) else 0) =
          (if i.1 + 1 = j.1 + 1 then (1 : ℝ) else 0) +
            if j.1 + 1 = n then -companionCoeff lam (i.1 + 1) / companionCoeff lam n else 0 := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp only [↓reduceIte]
        · intro m _ hm; exact ite_eq_right_iff.mpr fun h ↦ (hm (Fin.ext h)).elim
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1]
      by_cases hij : i = j <;> by_cases hjn : j.1 + 1 = n
      · subst hij; omega
      · subst hij; simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hjn h).elim]; ring
      · have hi_ne_n : i.1 + 1 ≠ n := by omega
        simp only [hjn, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hi_ne_n h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim]; ring
      · have hne : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (by omega))
        simp only [ite_eq_right_iff.mpr fun h ↦ (hjn h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim, add_zero]
    · have hin : i.1 + 1 = n := by omega
      have h1 : (∑ m : Fin n, if m.1 = i.1 + 1 then
          ((if m.1 = j.1 + 1 then 1 else 0) +
            if j.1 + 1 = n then -companionCoeff lam m.1 / companionCoeff lam n else 0)
          else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦
          ite_eq_right_iff.mpr fun h ↦ (by omega : m.1 ≠ i.1 + 1) h |>.elim
      rw [h1, add_zero, hin]
      by_cases hij : i = j
      · subst hij; rw [hin]; simp only [↓reduceIte, div_self hqn]
      · have hjn : j.1 + 1 ≠ n := fun h ↦ hij (Fin.ext (by omega))
        simp only [ite_eq_right_iff.mpr fun h ↦ (hjn h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  · ext i j
    have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [companionMatrixInv_apply, companionMatrix_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, one_mul]
    have h2 : (∑ m : Fin n, if m.1 + 1 = n then
        (-companionCoeff lam i.1 / companionCoeff lam n) *
          ((if j.1 = 0 then -companionCoeff lam (m.1 + 1) else 0) +
            if j.1 = m.1 + 1 then 1 else 0) else 0) =
        if j.1 = 0 then companionCoeff lam i.1 else 0 := by
      rw [Finset.sum_eq_single lastIdx]
      · have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hjne : j.1 ≠ n := by omega
        dsimp only [lastIdx]
        simp only [hsub, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hjne h).elim]
        split_ifs with hj0
        · field_simp [hqn]; ring
        · ring
      · intro m _ hm
        exact ite_eq_right_iff.mpr fun h ↦ (hm (Fin.ext (by dsimp [lastIdx]; omega))).elim
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [h2]
    by_cases hi0 : 0 < i.1
    · have h1 : (∑ m : Fin n, if i.1 = m.1 + 1 then
          ((if j.1 = 0 then -companionCoeff lam (m.1 + 1) else 0) +
            if j.1 = m.1 + 1 then 1 else 0) else 0) =
          (if j.1 = 0 then -companionCoeff lam i.1 else 0) +
            if j.1 = i.1 then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp only [Nat.sub_add_cancel hi0, ↓reduceIte]
        · intro m _ hm
          exact ite_eq_right_iff.mpr fun h ↦ (hm (Fin.ext (by dsimp; omega))).elim
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1]
      by_cases hij : i = j <;> by_cases hj0 : j.1 = 0
      · subst hij; omega
      · subst hij
        simp only [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim, ↓reduceIte, zero_add, add_zero]
      · have h0_nei : (0 : ℕ) ≠ i.1 := by omega
        simp only [hj0, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (h0_nei h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim, add_zero, neg_add_cancel]
      · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
        simp only [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim, add_zero]
    · have hi_eq : i.1 = 0 := by omega
      have h1 : (∑ m : Fin n, if i.1 = m.1 + 1 then
          ((if j.1 = 0 then -companionCoeff lam (m.1 + 1) else 0) +
            if j.1 = m.1 + 1 then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦
          ite_eq_right_iff.mpr fun h ↦ (by omega : i.1 ≠ m.1 + 1) h |>.elim
      have hq0 : companionCoeff lam 0 = 1 := by simp [companionCoeff_apply]
      rw [h1, zero_add, hi_eq, hq0]
      by_cases hij : i = j
      · subst hij; simp only [hi_eq, ↓reduceIte]
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
        simp only [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- Base case $\mathcal{V}_k^{(0)} = \delta_{k, n-1}$ for elementary separable potentials. -/
theorem benentiElementaryPotential_zero {lam : Fin n → ℝ} (hinj : Function.Injective lam)
    (k : Fin n) :
    benentiElementaryPotential lam 0 k = if k.1 + 1 = n then 1 else 0 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt k.pos
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hcol := benenti_orthogonality_col hinj k last
  have hpow : ∀ i : Fin n, lam i ^ (n - 1 - last.1) = lam i ^ 0 := fun i ↦ by
    congr 1; dsimp [last]; omega
  simp_rw [hpow, mul_assoc] at hcol
  rw [← Finset.mul_sum] at hcol
  rw [benentiElementaryPotential_apply, hcol]
  by_cases hk : k.1 + 1 = n
  · have hkl : k = last := Fin.ext (by dsimp [last]; omega)
    subst hkl; rw [hk]; simp only [↓reduceIte]
  · have hkl : k ≠ last := fun h ↦ hk (by subst h; dsimp [last]; omega)
    simp [hk, hkl]

/-- Recursion law $\mathcal{V}^{(m+1)} = R \mathcal{V}^{(m)}$ for elementary separable
potentials. -/
theorem benentiElementaryPotential_succ (lam : Fin n → ℝ) (m : ℕ) (k : Fin n) :
    benentiElementaryPotential lam (m + 1) k =
      ((companionMatrix lam).mulVec (benentiElementaryPotential lam m)) k := by
  let zeroIdx : Fin n := ⟨0, k.pos⟩
  have hV0 : benentiElementaryPotential lam m zeroIdx =
      ∑ i : Fin n, lam i ^ m / vandermondeProd lam i := by
    simp [benentiElementaryPotential_apply, zeroIdx]
  have hRmul : ((companionMatrix lam).mulVec (benentiElementaryPotential lam m)) k =
      -companionCoeff lam (k.1 + 1) * benentiElementaryPotential lam m zeroIdx +
        (if hk : k.1 + 1 < n then benentiElementaryPotential lam m ⟨k.1 + 1, hk⟩ else 0) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [companionMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
    congr 1
    · rw [Finset.sum_eq_single zeroIdx]
      · dsimp only [zeroIdx]; simp only [↓reduceIte]
      · intro l _ hl; exact ite_eq_right_iff.mpr fun h ↦ (hl (Fin.ext h)).elim
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · split_ifs with hk
      · rw [Finset.sum_eq_single ⟨k.1 + 1, hk⟩]
        · simp only [↓reduceIte]
        · intro l _ hl; exact ite_eq_right_iff.mpr fun h ↦ (hl (Fin.ext h)).elim
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ (hk (h ▸ l.2)).elim
  rw [hRmul, hV0, benentiElementaryPotential_apply, companionCoeff_apply]
  have hrec_term : ∀ i : Fin n,
      (-1 : ℝ) ^ k.1 * (partialElemSymm lam (k.1 + 1) i *
        (lam i ^ (m + 1) / vandermondeProd lam i)) =
      -((-1 : ℝ) ^ (k.1 + 1) * elemSymm lam (k.1 + 1)) * (lam i ^ m / vandermondeProd lam i) +
        (-1 : ℝ) ^ (k.1 + 1) *
          (partialElemSymm lam (k.1 + 2) i * (lam i ^ m / vandermondeProd lam i)) := fun i ↦ by
    have hrec := elemSymm_succ_eq_mul_add lam k.1 i
    calc (-1 : ℝ) ^ k.1 * (partialElemSymm lam (k.1 + 1) i *
            (lam i ^ (m + 1) / vandermondeProd lam i))
        = (-1 : ℝ) ^ k.1 * (lam i * partialElemSymm lam (k.1 + 1) i) *
            (lam i ^ m / vandermondeProd lam i) := by rw [pow_succ']; ring
      _ = (-1 : ℝ) ^ k.1 * (elemSymm lam (k.1 + 1) - partialElemSymm lam (k.1 + 2) i) *
            (lam i ^ m / vandermondeProd lam i) := by rw [hrec]; ring
      _ = -((-1 : ℝ) ^ (k.1 + 1) * elemSymm lam (k.1 + 1)) *
            (lam i ^ m / vandermondeProd lam i) +
          (-1 : ℝ) ^ (k.1 + 1) *
            (partialElemSymm lam (k.1 + 2) i * (lam i ^ m / vandermondeProd lam i)) := by
          rw [pow_succ]; ring
  simp_rw [Finset.mul_sum, hrec_term, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  split_ifs with hk
  · rw [benentiElementaryPotential_apply, Finset.mul_sum]
  · simp only [partialElemSymm_of_gt (by omega : n < k.1 + 2), zero_mul,
      Finset.sum_const_zero, mul_zero]

/-- Iterated recursion law $\mathcal{V}^{(m)} = R^m \mathcal{V}^{(0)}$ for
elementary separable potentials. -/
theorem benentiElementaryPotential_eq_pow_mulVec (lam : Fin n → ℝ) (m : ℕ) :
    benentiElementaryPotential lam m =
      ((companionMatrix lam) ^ m).mulVec (benentiElementaryPotential lam 0) := by
  induction m with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    ext k
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    exact benentiElementaryPotential_succ lam m k

/-- Expansion $V_k^{(\sigma)} = \sum_{r} a_r \mathcal{V}_k^{(d_r)}$ of the Benenti potential
of a polynomial $\sigma(\lambda) = \sum_{r} a_r \lambda^{d_r}$ into elementary separable
potentials. -/
theorem benentiPotential_poly_eq_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (deg : ι → ℕ)
    (lam : Fin n → ℝ) (k : Fin n) :
    benentiPotential (fun t ↦ ∑ r ∈ S, a r * t ^ deg r) lam k =
      ∑ r ∈ S, a r * benentiElementaryPotential lam (deg r) k := by
  simp only [benentiPotential_apply, benentiElementaryPotential_apply, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The zeroth $(1,1)$-Killing tensor $A_1$ equals the identity matrix $I_n$. -/
theorem benentiKillingTensor_zero [NeZero n] (lam : Fin n → ℝ) :
    benentiKillingTensor lam 0 = 1 := by
  ext i j
  simp [benentiKillingTensor_apply, Matrix.one_apply, partialElemSymm_one]

private lemma differentiableAt_finset_prod {x : Fin (n + n) → ℝ}
    (S : Finset (Fin n)) (g : Fin n → (Fin (n + n) → ℝ) → ℝ)
    (hg : ∀ j ∈ S, DifferentiableAt ℝ (g j) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ j ∈ S, g j y) x := by
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact DifferentiableAt.mul (hg a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_benentiHamiltonian {f σ : ℝ → ℝ} {x : Fin (n + n) → ℝ}
    (hinj : Function.Injective (fun i ↦ lamCoord i x))
    (hf : ∀ i : Fin n, DifferentiableAt ℝ f (lamCoord i x))
    (hσ : ∀ i : Fin n, DifferentiableAt ℝ σ (lamCoord i x)) (k : Fin n) :
    DifferentiableAt ℝ (benentiHamiltonian f σ k) x := by
  have hlam : ∀ i : Fin n, DifferentiableAt ℝ (lamCoord i) x :=
    fun i ↦ differentiableAt_apply (finSumFinEquiv (Sum.inl i)) x
  have hmu : ∀ i : Fin n, DifferentiableAt ℝ (muCoord i) x :=
    fun i ↦ differentiableAt_apply (finSumFinEquiv (Sum.inr i)) x
  have hpes : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y ↦ partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i) x := fun i ↦ by
    simp_rw [partialElemSymm_def]
    exact DifferentiableAt.fun_sum fun _ _ ↦ differentiableAt_finset_prod _ _ fun j _ ↦ hlam j
  have hv : ∀ i : Fin n, DifferentiableAt ℝ
      (fun y ↦ (vandermondeProd (fun j ↦ lamCoord j y) i)⁻¹) x := fun i ↦ by
    have hv0 : DifferentiableAt ℝ (fun y ↦ vandermondeProd (fun j ↦ lamCoord j y) i) x := by
      simp_rw [vandermondeProd_def]
      exact differentiableAt_finset_prod _ _ fun j _ ↦ (hlam i).sub (hlam j)
    exact DifferentiableAt.fun_inv hv0 (vandermondeProd_ne_zero hinj i)
  have hfn : benentiHamiltonian f σ k = fun y ↦ (1 / 2) * ∑ i : Fin n,
      (-1 : ℝ) ^ k.1 * partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i *
        (f (lamCoord i y) / vandermondeProd (fun j ↦ lamCoord j y) i) * (muCoord i y) ^ 2 -
      (-1 : ℝ) ^ (k.1 + 2) * ∑ i : Fin n,
        partialElemSymm (fun j ↦ lamCoord j y) (k.1 + 1) i *
          (σ (lamCoord i y) / vandermondeProd (fun j ↦ lamCoord j y) i) := funext fun y ↦ by
    rw [benentiHamiltonian_apply]; dsimp only
    simp only [benentiKillingTensor_def, benentiMetric_def, benentiPotentialSigned_apply,
      Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
    congr 1; congr 1; funext i; ring
  rw [hfn]; simp_rw [div_eq_mul_inv]
  refine DifferentiableAt.sub
    (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _)
    (DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _)
  · exact (DifferentiableAt.mul (DifferentiableAt.const_mul (hpes i) _)
      (DifferentiableAt.mul ((hf i).comp x (hlam i)) (hv i))).mul
      (by have := hmu i; fun_prop)
  · exact DifferentiableAt.mul (hpes i) (DifferentiableAt.mul ((hσ i).comp x (hlam i)) (hv i))

/-- The Benenti–Stäckel Hamiltonians $h_k$ pairwise Poisson-commute with
respect to `canonicalPoissonMatrix` whenever $\lambda_1, \dots, \lambda_n$ are distinct and
$f, \sigma$ are differentiable at each $\lambda_i(x)$. -/
theorem benentiHamiltonian_involution {f σ : ℝ → ℝ} {x : Fin (n + n) → ℝ}
    (hinj : Function.Injective (fun i ↦ lamCoord i x))
    (hf : ∀ i : Fin n, DifferentiableAt ℝ f (lamCoord i x))
    (hσ : ∀ i : Fin n, DifferentiableAt ℝ σ (lamCoord i x)) (k l : Fin n) :
    noncanonicalBracket canonicalPoissonMatrix
      (benentiHamiltonian f σ k) (benentiHamiltonian f σ l) x = 0 := by
  let φ : ℝ → ℝ → (Fin n → ℝ) → ℝ := fun lam mu a ↦
    σ lam + ∑ r : Fin n, a r * lam ^ (n - 1 - r.1) - (1 / 2) * f lam * mu ^ 2
  let h : (Fin (n + n) → ℝ) → Fin n → ℝ := fun y r ↦ benentiHamiltonian f σ r y
  have hφ : ∀ s : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ φ p.1 p.2.1 p.2.2)
      (lamCoord s x, muCoord s x, h x) := fun s ↦ by
    let pt := (lamCoord s x, muCoord s x, h x)
    have hf1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ p.1) pt := differentiableAt_fst
    have hf2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ p.2.1) pt :=
      differentiableAt_fst.comp pt differentiableAt_snd
    have hfa : ∀ r : Fin n, DifferentiableAt ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ p.2.2 r) pt :=
      fun r ↦ differentiableAt_pi.mp (differentiableAt_snd.comp pt differentiableAt_snd) r
    have hpow2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ p.2.1 ^ 2) pt := by
      have := hf2; fun_prop
    exact (((hσ s).comp pt hf1).add (DifferentiableAt.fun_sum fun r _ ↦
      (hfa r).mul (by fun_prop))).sub ((((hf s).comp pt hf1).const_mul _).mul hpow2)
  have hh : DifferentiableAt ℝ h x :=
    differentiableAt_pi.mpr fun r ↦ differentiableAt_benentiHamiltonian hinj hf hσ r
  have heq : ∀ᶠ y in 𝓝 x, ∀ s : Fin n, φ (lamCoord s y) (muCoord s y) (h y) = 0 := by
    have hopen : ∀ i j : Fin n, i ≠ j → ∀ᶠ y in 𝓝 x, lamCoord i y ≠ lamCoord j y :=
      fun i j hij ↦ (isOpen_ne_fun (continuous_apply (finSumFinEquiv (Sum.inl i)))
        (continuous_apply (finSumFinEquiv (Sum.inl j)))).mem_nhds (hinj.ne hij)
    have hall : ∀ᶠ y in 𝓝 x, Function.Injective (fun i ↦ lamCoord i y) :=
      (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        if hij : i = j then Filter.Eventually.of_forall fun _ _ ↦ hij
        else (hopen i j hij).mono fun y hne heq ↦ False.elim (hne heq)).mono
        fun y hy i j heq ↦ hy i j heq
    filter_upwards [hall] with y hy s; exact benentiHamiltonian_solves_curve f σ hy s
  have hinv : IsUnit (paramJacobian φ h x).det := by
    have hM_entry : ∀ s r : Fin n, paramJacobian φ h x s r = lamCoord s x ^ (n - 1 - r.1) := by
      intro s r; rw [paramJacobian_apply]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℝ (fun a : Fin n → ℝ ↦ a j * lamCoord s x ^ (n - 1 - j.1)) (h x) :=
        fun j _ ↦ (differentiableAt_apply j (h x)).mul (differentiableAt_const _)
      have hsub := partialDeriv_sub
        (f := fun a : Fin n → ℝ ↦
          σ (lamCoord s x) + ∑ j : Fin n, a j * lamCoord s x ^ (n - 1 - j.1))
        (g := fun _ : Fin n → ℝ ↦ (1 / 2) * f (lamCoord s x) * muCoord s x ^ 2) r
        ((differentiableAt_const _).add (DifferentiableAt.fun_sum hterm))
        (differentiableAt_const _)
      dsimp only [φ]; rw [hsub, partialDeriv_const, sub_zero,
        partialDeriv_add r (differentiableAt_const _) (DifferentiableAt.fun_sum hterm),
        partialDeriv_const, zero_add, partialDeriv_finset_sum Finset.univ r hterm,
        Finset.sum_eq_single r (fun j _ hj ↦ by
          rw [partialDeriv_mul r (f := fun a : Fin n → ℝ ↦ a j)
            (g := fun _ ↦ lamCoord s x ^ (n - 1 - j.1))
            (differentiableAt_apply j _) (differentiableAt_const _),
            partialDeriv_coord_of_ne hj.symm, partialDeriv_const]; ring)
          (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        partialDeriv_mul r (f := fun a : Fin n → ℝ ↦ a r)
          (g := fun _ ↦ lamCoord s x ^ (n - 1 - r.1))
          (differentiableAt_apply r _) (differentiableAt_const _),
        partialDeriv_coord_self, partialDeriv_const]; ring
    let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ (-1 : ℝ) ^ a.1 *
      partialElemSymm (fun i ↦ lamCoord i x) (a.1 + 1) b / vandermondeProd (fun i ↦ lamCoord i x) b
    have hMN : paramJacobian φ h x * N = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [hM_entry]
      have hrow := benenti_orthogonality_row hinj j i
      rw [Finset.sum_congr rfl fun r _ ↦ show lamCoord i x ^ (n - 1 - r.1) * N r j =
          (-1 : ℝ) ^ r.1 * partialElemSymm (fun q ↦ lamCoord q x) (r.1 + 1) j *
            (lamCoord i x ^ (n - 1 - r.1) / vandermondeProd (fun q ↦ lamCoord q x) j) by
          dsimp only [N]; simp only [Matrix.of_apply]; ring, hrow]
      simp [@eq_comm _ i j]
    exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  exact involution_of_separation_curve (fun _ _ ↦ 1) hφ hh heq hinv k l

end SeparabilityAndBenenti

end Papers.arxiv_2401_04673
