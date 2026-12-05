module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAveraging.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2403_09378.Defs

import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Polynomial Bases and Generalized Vandermonde Matrices

Canonical monomial (`\mathfrak{M}`) and second-kind Chebyshev (`\mathfrak{U}`) bases of
`Polynomial.degreeLE ℝ (r - 1 : ℕ)`, normalized and non-normalized generalized Vandermonde matrices
for nodal-segmental supports, row-replaced Vandermonde matrices for Cramer's rule, and
change-of-basis determinant identities establishing basis-independence of Fekete maximization
problems in Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental polynomial
interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.monomialBasis`, `Papers.arxiv_2403_09378.chebyshevUBasis`:
  monomial basis `\{1, X, \ldots, X^{r-1}\}` and second-kind Chebyshev basis
  `\{U_0, U_1, \ldots, U_{r-1}\}` of `Polynomial.degreeLE ℝ (r - 1 : ℕ)`.
* `Papers.arxiv_2403_09378.vandermondeSupport`,
  `Papers.arxiv_2403_09378.vandermondeSupportReplace`,
  `Papers.arxiv_2403_09378.vandermondeSegment`,
  `Papers.arxiv_2403_09378.vandermondeSegmentReplace`: normalized and non-normalized generalized
  Vandermonde matrices and their row-replaced matrices.
* `Papers.arxiv_2403_09378.vandermondeSupport_basis_change`,
  `Papers.arxiv_2403_09378.vandermondeSegment_basis_change`,
  `Papers.arxiv_2403_09378.isUnisolvent_iff_det_vandermondeSupport_ne_zero`: change-of-basis
  factorization and determinant characterization of unisolvence.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Equations `\eqref{eq:NodalVandermonde}`, `\eqref{eq:VandermondeSegments}`,
  `\eqref{eq:VandermondeAveraged}` and `(A2)` scaling (`main.tex:174-264`): `vandermondeSupport`,
  `vandermondeSupportReplace`, `vandermondeSegment`, `vandermondeSegmentReplace`,
  `vandermondeSupport_eq_inv_diagonal_mul_vandermondeSegment`.
* Basis-independence of Fekete problems (`main.tex:450, 499, 607`):
  `vandermondeSupport_basis_change`, `vandermondeSegment_basis_change`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

private lemma sum_C_mul_X_pow_mem_degreeLE {r : ℕ} (hr : 1 ≤ r) (c : Fin r → ℝ) :
    (∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ∈
      Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [Polynomial.mem_degreeLE]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.degree_C_mul_X_pow_le j.1 (c j)).trans ?_
  have hj : (j : ℕ) ≤ r - 1 := by omega
  exact_mod_cast hj

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (k : ℕ) :
    (∑ j ∈ s, g j).coeff k = ∑ j ∈ s, (g j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Polynomial.coeff_add, ih, Finset.sum_insert hjs]

private def monomialEquiv {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.degreeLE ℝ (r - 1 : ℕ) ≃ₗ[ℝ] (Fin r → ℝ) where
  toFun p j := p.1.coeff j.1
  map_add' p q := by ext j; simp
  map_smul' a p := by ext j; simp
  invFun c := ⟨∑ j : Fin r, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ),
    sum_C_mul_X_pow_mem_degreeLE hr c⟩
  left_inv p := by
    apply Subtype.ext
    ext k
    change (∑ j : Fin r, Polynomial.C (p.1.coeff j.1) * Polynomial.X ^ (j : ℕ)).coeff k =
      p.1.coeff k
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < r
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : k ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hdeg : p.1.natDegree ≤ r - 1 :=
        Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp p.2)
      have hlt : p.1.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  right_inv c := by
    funext j
    change (∑ m : Fin r, Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)).coeff (j : ℕ) = c j
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      have hne : (j : ℕ) ≠ (m : ℕ) := Fin.val_ne_of_ne hmj.symm
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Monomial basis `\mathfrak{M} = \{1, X, \ldots, X^{r-1}\}` of `Polynomial.degreeLE ℝ (r - 1 : ℕ)`
for `1 ≤ r`. -/
def monomialBasis {r : ℕ} (hr : 1 ≤ r) :
    Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)) :=
  Module.Basis.ofEquivFun (monomialEquiv hr)

@[simp]
theorem monomialBasis_coe_apply {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    ((monomialBasis hr j : Polynomial.degreeLE ℝ (r - 1 : ℕ)) : ℝ[X]) =
      Polynomial.X ^ (j : ℕ) := by
  have hb := congrArg (fun p : Polynomial.degreeLE ℝ (r - 1 : ℕ) ↦ (p : ℝ[X]))
    (congrFun (Module.Basis.coe_ofEquivFun (monomialEquiv hr)) j)
  rw [monomialBasis, hb]
  change (∑ m : Fin r, Polynomial.C ((Pi.single j (1 : ℝ) : Fin r → ℝ) m) *
    Polynomial.X ^ (m : ℕ)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [Pi.single_eq_of_ne hmj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp]
theorem monomialBasis_repr_apply {r : ℕ} (hr : 1 ≤ r)
    (p : Polynomial.degreeLE ℝ (r - 1 : ℕ)) (j : Fin r) :
    (monomialBasis hr).repr p j = p.1.coeff (j : ℕ) := by rfl

private lemma sum_C_mul_U_mem_degreeLE {r : ℕ} (_hr : 1 ≤ r) (c : Fin r → ℝ) :
    (∑ j : Fin r, Polynomial.C (c j) * Polynomial.Chebyshev.U ℝ (j.1 : ℤ)) ∈
      Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le (c j) _).trans ?_
  have hU : (Polynomial.Chebyshev.U ℝ (j.1 : ℤ)).natDegree ≤ j.1 := by
    simp
  exact hU.trans (by omega)

private def chebyshevUEquiv {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.degreeLE ℝ (r - 1 : ℕ) ≃ₗ[ℝ] (Fin r → ℝ) where
  toFun p j := Approximation.chebyshevUCoeff p.1 j.1
  map_add' p q := by ext j; exact Approximation.chebyshevUCoeff_add p.1 q.1 j.1
  map_smul' a p := by ext j; exact Approximation.chebyshevUCoeff_smul a p.1 j.1
  invFun c := ⟨∑ j : Fin r, Polynomial.C (c j) * Polynomial.Chebyshev.U ℝ (j.1 : ℤ),
    sum_C_mul_U_mem_degreeLE hr c⟩
  left_inv p := by
    apply Subtype.ext
    have hdeg : p.1.natDegree ≤ r - 1 :=
      Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp p.2)
    have hsum := Approximation.poly_eq_sum_U hdeg
    have hr1 : r - 1 + 1 = r := by omega
    rw [hr1, ← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum.symm
  right_inv c := by
    funext k
    have hlin : ∀ s : Finset (Fin r),
        Approximation.chebyshevUCoeff
          (∑ j ∈ s, Polynomial.C (c j) * Polynomial.Chebyshev.U ℝ (j.1 : ℤ)) k.1 =
        ∑ j ∈ s, c j * Approximation.chebyshevUCoeff
          (Polynomial.Chebyshev.U ℝ (j.1 : ℤ)) k.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Approximation.chebyshevUCoeff_zero]
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Approximation.chebyshevUCoeff_add,
          Approximation.chebyshevUCoeff_C_mul, ih, Finset.sum_insert hjs]
    change Approximation.chebyshevUCoeff
      (∑ j : Fin r, Polynomial.C (c j) * Polynomial.Chebyshev.U ℝ (j.1 : ℤ)) k.1 = c k
    rw [hlin Finset.univ]
    simp_rw [Approximation.chebyshevUCoeff_U]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Second-kind Chebyshev basis `\mathfrak{U} = \{U_0, U_1, \ldots, U_{r-1}\}` of
`Polynomial.degreeLE ℝ (r - 1 : ℕ)` for `1 ≤ r`. -/
def chebyshevUBasis {r : ℕ} (hr : 1 ≤ r) :
    Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)) :=
  Module.Basis.ofEquivFun (chebyshevUEquiv hr)

@[simp]
theorem chebyshevUBasis_coe_apply {r : ℕ} (hr : 1 ≤ r) (j : Fin r) :
    ((chebyshevUBasis hr j : Polynomial.degreeLE ℝ (r - 1 : ℕ)) : ℝ[X]) =
      Polynomial.Chebyshev.U ℝ (j.1 : ℤ) := by
  have hb := congrArg (fun p : Polynomial.degreeLE ℝ (r - 1 : ℕ) ↦ (p : ℝ[X]))
    (congrFun (Module.Basis.coe_ofEquivFun (chebyshevUEquiv hr)) j)
  rw [chebyshevUBasis, hb]
  change (∑ m : Fin r, Polynomial.C ((Pi.single j (1 : ℝ) : Fin r → ℝ) m) *
    Polynomial.Chebyshev.U ℝ (m.1 : ℤ)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [Pi.single_eq_of_ne hmj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

@[simp]
theorem chebyshevUBasis_repr_apply {r : ℕ} (hr : 1 ≤ r)
    (p : Polynomial.degreeLE ℝ (r - 1 : ℕ)) (j : Fin r) :
    (chebyshevUBasis hr).repr p j = Approximation.chebyshevUCoeff p.1 (j : ℕ) := by rfl

/-- Normalized Vandermonde matrix
`V_{i,j}(\mathcal{A}) = \frac{1}{|a_i|} \int_{a_i} B_j(x)\,\mathrm{d}x` with respect to a basis `B`
of `Polynomial.degreeLE ℝ (r - 1 : ℕ)` and supports `A : Fin r → Support`. -/
def vandermondeSupport {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))

theorem vandermondeSupport_def {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (A : Fin r → Support) :
    vandermondeSupport B A =
      Matrix.of fun i j ↦ (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  rfl

@[simp]
theorem vandermondeSupport_apply {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (A : Fin r → Support)
    (i j : Fin r) :
    vandermondeSupport B A i j =
      (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by rfl

/-- Row-replaced normalized Vandermonde matrix `V_k(\mathcal{A})(x)` obtained by replacing row `k`
of `vandermondeSupport B A` with `(B_1(x), \ldots, B_r(x))`. -/
def vandermondeSupportReplace {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (A : Fin r → Support)
    (k : Fin r) (x : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = k then (B j : ℝ[X]).eval x
    else (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))

theorem vandermondeSupportReplace_def {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (A : Fin r → Support)
    (k : Fin r) (x : ℝ) :
    vandermondeSupportReplace B A k x = Matrix.of fun i j ↦
      if i = k then (B j : ℝ[X]).eval x
      else (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by rfl

@[simp]
theorem vandermondeSupportReplace_apply {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (A : Fin r → Support)
    (k : Fin r) (x : ℝ) (i j : Fin r) :
    vandermondeSupportReplace B A k x i j =
      if i = k then (B j : ℝ[X]).eval x
      else (A i).avg ((B j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by rfl

/-- Non-normalized segmental Vandermonde matrix
`\widehat{V}_{i,j}(\mathcal{S}) = \int_{s_i} B_j(x)\,\mathrm{d}x`. -/
def vandermondeSegment {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S : Fin r → Support) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (S i).left..(S i).right, (B j : ℝ[X]).eval x

theorem vandermondeSegment_def {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support) :
    vandermondeSegment B S =
      Matrix.of fun i j ↦ ∫ x in (S i).left..(S i).right, (B j : ℝ[X]).eval x := by rfl

@[simp]
theorem vandermondeSegment_apply {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support)
    (i j : Fin r) :
    vandermondeSegment B S i j = ∫ x in (S i).left..(S i).right, (B j : ℝ[X]).eval x := by rfl

/-- Row-replaced non-normalized segmental Vandermonde matrix `\widehat{V}_k(\mathcal{S})(x)`. -/
def vandermondeSegmentReplace {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support)
    (k : Fin r) (x : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = k then (B j : ℝ[X]).eval x
    else ∫ t in (S i).left..(S i).right, (B j : ℝ[X]).eval t

theorem vandermondeSegmentReplace_def {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support)
    (k : Fin r) (x : ℝ) :
    vandermondeSegmentReplace B S k x = Matrix.of fun i j ↦
      if i = k then (B j : ℝ[X]).eval x
      else ∫ t in (S i).left..(S i).right, (B j : ℝ[X]).eval t := by rfl

@[simp]
theorem vandermondeSegmentReplace_apply {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support)
    (k : Fin r) (x : ℝ) (i j : Fin r) :
    vandermondeSegmentReplace B S k x i j =
      if i = k then (B j : ℝ[X]).eval x
      else ∫ t in (S i).left..(S i).right, (B j : ℝ[X]).eval t := by rfl

/-- On pure nodes `\xi`, the monomial normalized Vandermonde matrix coincides with Mathlib's
`Matrix.vandermonde ξ`. -/
theorem vandermondeSupport_monomial_nodeSupports {r : ℕ} (hr : 1 ≤ r) (ξ : Fin r → ℝ)
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    vandermondeSupport (monomialBasis hr) (nodeSupports ξ hξ) = Matrix.vandermonde ξ := by
  ext i j
  simp [Matrix.vandermonde]

/-- Unnormalized Vandermonde matrix equals `diagonal(|s_i|) * V(\mathcal{S})` for every support
family `S`. -/
theorem vandermondeSegment_eq_diagonal_mul_vandermondeSupport {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support) :
    vandermondeSegment B S =
      Matrix.diagonal (fun i ↦ (S i).length) * vandermondeSupport B S := by
  ext i j
  rw [Matrix.diagonal_mul, vandermondeSegment_apply, vandermondeSupport_apply,
    ← (S i).rawIntegral_poly, (S i).rawIntegral_eq_length_mul_avg]

/-- Class `(A2)` matrix normalization identity
`V(\mathcal{S}) = \mathbf{N}^{-1} \widehat{V}(\mathcal{S})` when all segment lengths `|s_i|` are
strictly positive. -/
theorem vandermondeSupport_eq_inv_diagonal_mul_vandermondeSegment {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) {S : Fin r → Support}
    (hS : IsPureSegmental S) :
    vandermondeSupport B S =
      (Matrix.diagonal fun i ↦ (S i).length)⁻¹ * vandermondeSegment B S := by
  have hseg : ∀ i, (S i).IsSegment := (isPureSegmental_iff S).mp hS
  have hinv : (Matrix.diagonal fun i ↦ (S i).length)⁻¹ =
      Matrix.diagonal fun i ↦ ((S i).length)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) using 2
    ext i
    exact inv_mul_cancel₀ (((S i).isSegment_iff_length_pos).mp (hseg i)).ne'
  rw [hinv, vandermondeSegment_eq_diagonal_mul_vandermondeSupport, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have hone : (Matrix.diagonal fun i ↦ ((S i).length)⁻¹ * (S i).length) = 1 := by
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) using 2
    ext i
    exact inv_mul_cancel₀ (((S i).isSegment_iff_length_pos).mp (hseg i)).ne'
  rw [hone, Matrix.one_mul]

private lemma coe_sum_smul {r : ℕ} (s : Finset (Fin r))
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (c : Fin r → ℝ) :
    ((∑ m ∈ s, c m • B m : Polynomial.degreeLE ℝ (r - 1 : ℕ)) : ℝ[X]) =
      ∑ m ∈ s, c m • (B m : ℝ[X]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Submodule.coe_add, Submodule.coe_smul_of_tower, ih,
      Finset.sum_insert hjs]

private lemma toContinuousMapOn_sum_smul {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (c : Fin r → ℝ) :
    (∑ m : Fin r, c m • (B m : ℝ[X])).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      ∑ m : Fin r, c m • ((B m : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  ext x
  simp [Polynomial.eval_finsetSum]

/-- Change-of-basis factorization
`V^{B'}(\mathcal{A}) = V^B(\mathcal{A}) \cdot (B.\text{toMatrix } B')` for normalized Vandermonde
matrices; since `\det (B.\text{toMatrix } B') \ne 0` depends only on the two bases, Fekete
maximizers are independent of the polynomial basis. -/
theorem vandermondeSupport_basis_change {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) :
    vandermondeSupport B' A = vandermondeSupport B A * B.toMatrix B' := by
  ext i j
  rw [vandermondeSupport_apply, Matrix.mul_apply]
  have hsum : B' j = ∑ m : Fin r, B.toMatrix B' m j • B m := (B.sum_toMatrix_smul_self B' j).symm
  have hcoe : (B' j : ℝ[X]) = ∑ m : Fin r, B.toMatrix B' m j • (B m : ℝ[X]) := by
    rw [hsum, coe_sum_smul Finset.univ]
  rw [hcoe, toContinuousMapOn_sum_smul, (A i).avg_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(A i).avg_smul, vandermondeSupport_apply, mul_comm]

/-- Change-of-basis factorization
`\widehat{V}^{B'}(\mathcal{S}) = \widehat{V}^B(\mathcal{S}) \cdot (B.\text{toMatrix } B')`
for non-normalized segmental Vandermonde matrices. -/
theorem vandermondeSegment_basis_change {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S : Fin r → Support) :
    vandermondeSegment B' S = vandermondeSegment B S * B.toMatrix B' := by
  rw [vandermondeSegment_eq_diagonal_mul_vandermondeSupport,
    vandermondeSegment_eq_diagonal_mul_vandermondeSupport, vandermondeSupport_basis_change,
    Matrix.mul_assoc]

/-- Evaluating row-vector `(A i).avg` on a polynomial `p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ)`
equals matrix-vector multiplication `((vandermondeSupport B A).mulVec (B.repr p)) i`. -/
theorem vandermondeSupport_mulVec_repr {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) (p : Polynomial.degreeLE ℝ (r - 1 : ℕ)) (i : Fin r) :
    (vandermondeSupport B A).mulVec (B.repr p) i =
      (A i).avg (p.1.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
  rw [Matrix.mulVec, dotProduct]
  have hp : p = ∑ j : Fin r, B.repr p j • B j := (B.sum_repr p).symm
  have hcoe : p.1 = ∑ j : Fin r, B.repr p j • (B j : ℝ[X]) := by
    conv_lhs => rw [hp]
    exact coe_sum_smul Finset.univ B (B.repr p)
  rw [hcoe, toContinuousMapOn_sum_smul, (A i).avg_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(A i).avg_smul, vandermondeSupport_apply, mul_comm]

/-- A support family `A : Fin r → Support` is unisolvent for `Polynomial.degreeLE ℝ (r - 1 : ℕ)`
if and only if `\det V^B(\mathcal{A}) \ne 0` for any basis `B` of
`Polynomial.degreeLE ℝ (r - 1 : ℕ)`. -/
theorem isUnisolvent_iff_det_vandermondeSupport_ne_zero {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) :
    IsUnisolvent A ↔ (vandermondeSupport B A).det ≠ 0 := by
  rw [isUnisolvent_iff]
  have hdet : (vandermondeSupport B A).det ≠ 0 ↔
      ∀ c : Fin r → ℝ, (vandermondeSupport B A).mulVec c = 0 → c = 0 := by
    rw [← not_iff_not, not_ne_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨c, hc_ne, hc0⟩
      exact ⟨c, hc0, hc_ne⟩
    · rintro ⟨c, hc0, hc_ne⟩
      exact ⟨c, hc_ne, hc0⟩
  rw [hdet]
  constructor
  · intro hunis c hc
    let p : Polynomial.degreeLE ℝ (r - 1 : ℕ) := B.equivFun.symm c
    have hrepr : (fun j ↦ B.repr p j) = c := B.equivFun.apply_symm_apply c
    have hp0 : p.1 = 0 := by
      refine hunis p.1 p.2 fun i ↦ ?_
      rw [← vandermondeSupport_mulVec_repr B A p i]
      change (vandermondeSupport B A).mulVec (fun j ↦ B.repr p j) i = 0
      rw [hrepr]
      exact congrFun hc i
    have hp_sub : p = 0 := Subtype.ext hp0
    calc c = B.equivFun p := (B.equivFun.apply_symm_apply c).symm
      _ = 0 := by rw [hp_sub, map_zero]
  · intro hker p hp havg
    have hc : (vandermondeSupport B A).mulVec (B.equivFun ⟨p, hp⟩) = 0 := by
      ext i
      rw [Pi.zero_apply]
      exact (vandermondeSupport_mulVec_repr B A ⟨p, hp⟩ i).trans (havg i)
    have hrepr0 : B.equivFun ⟨p, hp⟩ = 0 := hker _ hc
    have hsub0 : (⟨p, hp⟩ : Polynomial.degreeLE ℝ (r - 1 : ℕ)) = 0 :=
      B.equivFun.injective (by simp [hrepr0])
    exact congrArg Subtype.val hsub0

end Papers.arxiv_2403_09378
