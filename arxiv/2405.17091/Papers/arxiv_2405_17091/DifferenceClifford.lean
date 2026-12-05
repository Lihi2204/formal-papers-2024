module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Difference Derivatives, Hyperbolic Clifford Algebra, and Shklyarov's Operator

This module formalizes the polynomial difference-derivative calculus, the hyperbolic Clifford
algebra $Cl_n$, its Fock-module realizations $\mathbb{C}[\partial_\theta] =
Cl_n / Cl_n\langle \theta_0, \dots, \theta_{n-1}\rangle$ and $\mathbb{C}[\theta] =
Cl_n / Cl_n\langle \partial_{\theta_0}, \dots, \partial_{\theta_{n-1}}\rangle$, and Shklyarov's
Koszul-signed pairing operator $\Upsilon$ from Section 8 of Anton Rarovskii, *Non-invertible
quasihomogeneous singularities and their Landau-Ginzburg orbifolds* (`arXiv:2405.17091v2`, updated
2025-07-18), under standard Lean axioms.

## Main declarations

- `diffDeriv`, `diffDeriv_monomial`, `diffDeriv_identity`, `diffDeriv_unique`, `diffDeriv_C`,
  `diffDeriv_X_self`, `diffDeriv_X_of_ne`, `diffDeriv_X_pow`, `diffDeriv_mul`,
  `aeval_diag_diffDeriv`, `diffDeriv_eq_zero_of_forall_zero`: polynomial difference derivatives
  $\nabla_i^{\mathbf{x}\to(\mathbf{x},\mathbf{y})}$ and specialization to `MvPolynomial.pderiv`.
- `doubleDiffDeriv`, `shklyarovHessianCoeff`, `shklyarovHessianCoeff_monomial_even`,
  `two_mul_X_mul_shklyarovHessianCoeff_self`, `shklyarovHessianCoeff_eq_zero_of_notMem`:
  double difference derivatives and Shklyarov Hessian coefficients $A_{i,j}(\mathbf{x})$.
- `cliffordQuad`, `cliffordTheta`, `cliffordDTheta`, `cliffordTheta_mul_add_swap`,
  `cliffordDTheta_mul_add_swap`, `cliffordDTheta_mul_cliffordTheta`, `cliffordFockAction`,
  `cliffordTheta_fock_one`, `cliffordThetaIdeal`, `cliffordDThetaIdeal`,
  `cliffordFockQuotientEquiv`, `cliffordThetaQuotientEquiv`, `thetaAction`: Clifford algebra
  $Cl_n$, defining relations, Fock action, and left-ideal quotient identifications.
- `exteriorSet`, `ExteriorSuperTensor`, `shklyarovUpsilon`, `shklyarovUpsilon_tmul_of_mem`,
  `thetaAction_pair_exteriorSet_pair`: exterior basis elements, graded tensor square, and
  Shklyarov's pairing map $\Upsilon$.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial
open scoped TensorProduct DirectSum

/-! ### Difference derivatives and double difference derivatives -/

section DifferenceDerivatives

variable {R : Type*} [CommRing R] {n : ℕ}

private noncomputable def diffDerivMonomial (i : Fin n) (d : Fin n →₀ ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  (∏ j ∈ Finset.Iio i, X (Sum.inr j) ^ d j) *
    (∑ k ∈ Finset.range (d i), X (Sum.inl i) ^ k * X (Sum.inr i) ^ (d i - 1 - k)) *
    (∏ j ∈ Finset.Ioi i, X (Sum.inl j) ^ d j)

private lemma sub_mul_sum_range_pow {A : Type*} [CommRing A] (x y : A) (m : ℕ) :
    (x - y) * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) = x ^ m - y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ k ∈ Finset.range m, x ^ k * y ^ (m - k) =
        y * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < m := Finset.mem_range.mp hk
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']; ring
    rw [hsplit, mul_add, mul_left_comm, ih]; ring

/-- Splitting a finite product over `Fin n` around a pivot index `i` into `Iio i`, `i`, and
`Ioi i`. -/
theorem prod_univ_split_lt_gt {A : Type*} [CommMonoid A] (i : Fin n) (g : Fin n → A) :
    (∏ j : Fin n, g j) =
      (∏ j ∈ Finset.Iio i, g j) * g i * (∏ j ∈ Finset.Ioi i, g j) := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.Iic i ∪ Finset.Ioi i := by
    ext j; simp [le_or_gt]
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioi i) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      not_le_of_gt (Finset.mem_Ioi.mp h2) (Finset.mem_Iic.mp h1)
  have hic : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp [Finset.mem_Iic, le_iff_lt_or_eq, eq_comm]
  rw [huniv, Finset.prod_union hdisj, hic, Finset.prod_insert (by simp), mul_comm (g i)]

/-- Splitting a monomial around a pivot variable `X i` into factors before, at, and after `i`. -/
theorem monomial_split_lt_gt (d : Fin n →₀ ℕ) (i : Fin n) (c : R) :
    monomial d c =
      C c * (∏ k ∈ Finset.Iio i, X k ^ d k) * X i ^ d i * (∏ k ∈ Finset.Ioi i, X k ^ d k) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    prod_univ_split_lt_gt i (fun k ↦ X k ^ d k)]
  ring

/-- The $i$-th polynomial difference derivative
$\nabla_i^{\mathbf{x}\to(\mathbf{x},\mathbf{y})} : R[x_0, \dots, x_{n-1}] \to
R[x_0, \dots, x_{n-1}, y_0, \dots, y_{n-1}]$. -/
noncomputable def diffDeriv (i : Fin n) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n ⊕ Fin n) R where
  toFun f := ∑ d ∈ f.support, C (f.coeff d) * diffDerivMonomial i d
  map_add' f g := by
    classical
    have hsub (p : MvPolynomial (Fin n) R) (S : Finset (Fin n →₀ ℕ)) (hS : p.support ⊆ S) :
        ∑ d ∈ S, C (p.coeff d) * diffDerivMonomial i d =
          ∑ d ∈ p.support, C (p.coeff d) * diffDerivMonomial i d :=
      (Finset.sum_subset hS fun d _ hd ↦ by
        rw [notMem_support_iff.mp hd, map_zero, zero_mul]).symm
    rw [← hsub (f + g) (f.support ∪ g.support) support_add,
      ← hsub f _ Finset.subset_union_left, ← hsub g _ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_add, add_mul]
  map_smul' r f := by
    classical
    have hsub : ∑ d ∈ (r • f).support, C ((r • f).coeff d) * diffDerivMonomial i d =
        ∑ d ∈ f.support, C ((r • f).coeff d) * diffDerivMonomial i d :=
      Finset.sum_subset (s₁ := (r • f).support) (s₂ := f.support)
        MvPolynomial.support_smul fun d _ hd ↦ by
          rw [notMem_support_iff.mp hd, map_zero, zero_mul]
    rw [RingHom.id_apply, hsub, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_C_mul, mul_assoc]

/-- Explicit monomial formula for the $i$-th difference derivative. -/
theorem diffDeriv_monomial (i : Fin n) (d : Fin n →₀ ℕ) (c : R) :
    diffDeriv i (monomial d c) =
      C c * (∏ j ∈ Finset.Iio i, X (Sum.inr j) ^ d j) *
        (∑ k ∈ Finset.range (d i), X (Sum.inl i) ^ k * X (Sum.inr i) ^ (d i - 1 - k)) *
        (∏ j ∈ Finset.Ioi i, X (Sum.inl j) ^ d j) := by
  classical
  change ∑ e ∈ (monomial d c).support, C ((monomial d c).coeff e) * diffDerivMonomial i e = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp only [diffDerivMonomial, mul_assoc]

/-- Defining telescoping identity characterizing `diffDeriv`. -/
theorem diffDeriv_identity (i : Fin n) (f : MvPolynomial (Fin n) R) :
    (X (Sum.inl i) - X (Sum.inr i)) * diffDeriv i f =
      aeval (fun j ↦ if j < i then X (Sum.inr j) else X (Sum.inl j)) f -
        aeval (fun j ↦ if j ≤ i then X (Sum.inr j) else X (Sum.inl j)) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, mul_add, hf, hg]; abel
  | monomial d c =>
    rw [diffDeriv_monomial, aeval_monomial, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      prod_univ_split_lt_gt i (fun j ↦ (if j < i then X (Sum.inr j) else X (Sum.inl j)) ^ d j),
      prod_univ_split_lt_gt i (fun j ↦ (if j ≤ i then X (Sum.inr j) else X (Sum.inl j)) ^ d j)]
    have hIio (p : Fin n → Prop) [DecidablePred p] (hp : ∀ j < i, p j) :
        ∏ j ∈ Finset.Iio i, (if p j then X (Sum.inr j) else X (Sum.inl j) :
          MvPolynomial _ R) ^ d j = ∏ j ∈ Finset.Iio i, X (Sum.inr j) ^ d j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hp j (Finset.mem_Iio.mp hj)]
    have hIoi (p : Fin n → Prop) [DecidablePred p] (hp : ∀ j > i, ¬p j) :
        ∏ j ∈ Finset.Ioi i, (if p j then X (Sum.inr j) else X (Sum.inl j) :
          MvPolynomial _ R) ^ d j = ∏ j ∈ Finset.Ioi i, X (Sum.inl j) ^ d j :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hp j (Finset.mem_Ioi.mp hj)]
    rw [hIio (· < i) (fun _ h ↦ h), hIio (· ≤ i) (fun _ h ↦ h.le),
      hIoi (· < i) (fun _ ↦ not_lt_of_gt), hIoi (· ≤ i) (fun _ ↦ not_le_of_gt)]
    simp only [lt_self_iff_false, ↓reduceIte, le_refl]
    set P₁ : MvPolynomial (Fin n ⊕ Fin n) R := ∏ j ∈ Finset.Iio i, X (Sum.inr j) ^ d j
    set P₂ : MvPolynomial (Fin n ⊕ Fin n) R := ∏ j ∈ Finset.Ioi i, X (Sum.inl j) ^ d j
    set S : MvPolynomial (Fin n ⊕ Fin n) R :=
      ∑ k ∈ Finset.range (d i), X (Sum.inl i) ^ k * X (Sum.inr i) ^ (d i - 1 - k)
    calc (X (Sum.inl i) - X (Sum.inr i)) * (C c * P₁ * S * P₂)
        = C c * P₁ * ((X (Sum.inl i) - X (Sum.inr i)) * S) * P₂ := by ring
      _ = _ := by rw [sub_mul_sum_range_pow]; ring

private lemma isRegular_X_sub_X {τ : Type*} {a b : τ} (hab : a ≠ b) :
    IsRegular (X a - X b : MvPolynomial τ R) := by
  classical
  let e : τ ≃ Option {x : τ // x ≠ a} :=
    { toFun := fun x ↦ if h : x = a then none else some ⟨x, h⟩
      invFun := fun o ↦ o.elim a Subtype.val
      left_inv := fun x ↦ by by_cases h : x = a <;> simp [h]
      right_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2] }
  let φ : MvPolynomial τ R ≃ₐ[R] Polynomial (MvPolynomial {x : τ // x ≠ a} R) :=
    (renameEquiv R e).trans (optionEquivLeft R {x : τ // x ≠ a})
  have hreg : IsRegular (φ (X a - X b)) := by
    rw [show φ (X a - X b) = Polynomial.X - Polynomial.C (X ⟨b, hab.symm⟩) by
      simp [φ, e, hab.symm]]
    exact (Polynomial.monic_X_sub_C _).isRegular
  exact ⟨fun _ _ h ↦ φ.injective (hreg.left (by simpa [map_mul] using congrArg φ h)),
    fun _ _ h ↦ φ.injective (hreg.right (by simpa [map_mul] using congrArg φ h))⟩

/-- Uniqueness of the difference derivative from its telescoping identity. -/
theorem diffDeriv_unique (i : Fin n) (f : MvPolynomial (Fin n) R)
    (g : MvPolynomial (Fin n ⊕ Fin n) R)
    (hg : (X (Sum.inl i) - X (Sum.inr i)) * g =
      aeval (fun j ↦ if j < i then X (Sum.inr j) else X (Sum.inl j)) f -
        aeval (fun j ↦ if j ≤ i then X (Sum.inr j) else X (Sum.inl j)) f) :
    g = diffDeriv i f :=
  (isRegular_X_sub_X (Sum.inl_ne_inr : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr i)).left
    (hg.trans (diffDeriv_identity i f).symm)

/-- The difference derivative of a constant polynomial is zero. -/
@[simp]
theorem diffDeriv_C (i : Fin n) (c : R) : diffDeriv i (C c) = 0 :=
  (diffDeriv_unique i (C c) 0 (by simp)).symm

/-- The $i$-th difference derivative of $X_i$ is $1$. -/
@[simp]
theorem diffDeriv_X_self (i : Fin n) : diffDeriv i (X i : MvPolynomial (Fin n) R) = 1 :=
  (diffDeriv_unique i (X i) 1 (by simp)).symm

/-- The $i$-th difference derivative of $X_j$ vanishes for $j \ne i$. -/
@[simp]
theorem diffDeriv_X_of_ne {i j : Fin n} (h : j ≠ i) :
    diffDeriv i (X j : MvPolynomial (Fin n) R) = 0 := by
  refine (diffDeriv_unique i (X j) 0 ?_).symm
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, hlt.le]
  · simp [not_lt_of_gt hgt, not_le_of_gt hgt]

/-- Difference derivative of a pure variable power $X_i^m$. -/
theorem diffDeriv_X_pow (i : Fin n) (m : ℕ) :
    diffDeriv i (X i ^ m : MvPolynomial (Fin n) R) =
      ∑ k ∈ Finset.range m, X (Sum.inl i) ^ k * X (Sum.inr i) ^ (m - 1 - k) := by
  refine (diffDeriv_unique i (X i ^ m) _ ?_).symm
  simp only [sub_mul_sum_range_pow, map_pow, aeval_X, lt_self_iff_false, ↓reduceIte, le_refl]

/-- Twisted Leibniz rule for polynomial difference derivatives. -/
theorem diffDeriv_mul (i : Fin n) (f g : MvPolynomial (Fin n) R) :
    diffDeriv i (f * g) =
      diffDeriv i f * aeval (fun j ↦ if j < i then X (Sum.inr j) else X (Sum.inl j)) g +
        aeval (fun j ↦ if j ≤ i then X (Sum.inr j) else X (Sum.inl j)) f * diffDeriv i g := by
  refine (diffDeriv_unique i (f * g) _ ?_).symm
  have hf := diffDeriv_identity i f
  have hg := diffDeriv_identity i g
  simp only [map_mul]
  rw [mul_add, ← mul_assoc, hf, mul_left_comm, hg]; ring

/-- Diagonal specialization: evaluating $\nabla_i^{\mathbf{x}\to(\mathbf{x},\mathbf{y})}(f)$ at
$\mathbf{y} = \mathbf{x}$ yields the coordinate partial derivative $\partial_{X_i} f$. -/
theorem aeval_diag_diffDeriv (i : Fin n) (f : MvPolynomial (Fin n) R) :
    aeval (Sum.elim X X) (diffDeriv i f) = pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hf hg => simp [hf, hg]
  | mul_X f j hf =>
    rw [diffDeriv_mul, map_add, map_mul, map_mul, hf]
    have hdiag (p : Fin n → Prop) [DecidablePred p] (q : MvPolynomial (Fin n) R) :
        aeval (Sum.elim X X : Fin n ⊕ Fin n → MvPolynomial (Fin n) R)
          (aeval (fun m ↦ if p m then (X (Sum.inr m) : MvPolynomial (Fin n ⊕ Fin n) R)
            else X (Sum.inl m)) q) = q := by
      rw [← AlgHom.comp_apply]
      have hcomp : (aeval (Sum.elim X X : Fin n ⊕ Fin n → MvPolynomial (Fin n) R)).comp
          (aeval fun m ↦ if p m then (X (Sum.inr m) : MvPolynomial (Fin n ⊕ Fin n) R)
            else X (Sum.inl m)) = AlgHom.id R _ :=
        algHom_ext fun m ↦ by
          simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]; split_ifs <;> simp
      rw [hcomp, AlgHom.id_apply]
    rw [hdiag (· < i), hdiag (· ≤ i), pderiv_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]

/-- If no monomial in the support of $f$ involves variable $X_i$, then the $i$-th difference
derivative of $f$ vanishes. -/
theorem diffDeriv_eq_zero_of_forall_zero (i : Fin n) {f : MvPolynomial (Fin n) R}
    (hf : ∀ d ∈ f.support, d i = 0) : diffDeriv i f = 0 := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [diffDeriv_monomial, hf d hd, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]

/-- Double difference derivative $\nabla_j^{\mathbf{y}\to(\mathbf{y},\mathbf{z})}
\nabla_i^{\mathbf{x}\to(\mathbf{x},\mathbf{y})}(f) \in R[\mathbf{x}, \mathbf{y}, \mathbf{z}]$,
with `Sum.inl` = $x$, `Sum.inr (Sum.inl _)` = $y$, and `Sum.inr (Sum.inr _)` = $z$. -/
noncomputable def doubleDiffDeriv (j i : Fin n) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n ⊕ Fin n ⊕ Fin n) R :=
  ((rename (Equiv.sumComm (Fin n ⊕ Fin n) (Fin n))).toLinearMap.comp
    ((sumAlgEquiv R (Fin n ⊕ Fin n) (Fin n)).symm.toLinearMap)).comp
      (((diffDeriv (R := MvPolynomial (Fin n) R) j).restrictScalars R).comp
        (((sumAlgEquiv R (Fin n) (Fin n)).toLinearMap.comp
          (rename (Equiv.sumComm (Fin n) (Fin n))).toLinearMap).comp (diffDeriv i)))

/-- The Shklyarov Hessian matrix coefficient $A_{i,j}(\mathbf{x}) =
(\nabla_j^{\mathbf{y}\to(\mathbf{y},\mathbf{z})}
\nabla_i^{\mathbf{x}\to(\mathbf{x},\mathbf{y})} f)|_{\mathbf{y}=g(\mathbf{x}),\mathbf{z}=
\mathbf{x}}$. -/
noncomputable def shklyarovHessianCoeff (g : Fin n → R) (f : MvPolynomial (Fin n) R)
    (j i : Fin n) : MvPolynomial (Fin n) R :=
  aeval (Sum.elim X (Sum.elim (fun k ↦ C (g k) * X k) X)) (doubleDiffDeriv j i f)

/-- Unfolding identity for `shklyarovHessianCoeff`. -/
theorem shklyarovHessianCoeff_def (g : Fin n → R) (f : MvPolynomial (Fin n) R) (j i : Fin n) :
    shklyarovHessianCoeff g f j i =
      aeval (Sum.elim X (Sum.elim (fun k ↦ C (g k) * X k) X)) (doubleDiffDeriv j i f) := by rfl

/-- The Shklyarov Hessian coefficient of `0` vanishes. -/
@[simp]
theorem shklyarovHessianCoeff_zero (g : Fin n → R) (j i : Fin n) :
    shklyarovHessianCoeff g (0 : MvPolynomial (Fin n) R) j i = 0 := by
  simp [shklyarovHessianCoeff]

/-- Additivity of `shklyarovHessianCoeff` in the polynomial argument. -/
@[simp]
theorem shklyarovHessianCoeff_add (g : Fin n → R) (f₁ f₂ : MvPolynomial (Fin n) R)
    (j i : Fin n) :
    shklyarovHessianCoeff g (f₁ + f₂) j i =
      shklyarovHessianCoeff g f₁ j i + shklyarovHessianCoeff g f₂ j i := by
  simp [shklyarovHessianCoeff, map_add]

/-- Scalar homogeneity of `shklyarovHessianCoeff` in the polynomial argument. -/
@[simp]
theorem shklyarovHessianCoeff_smul (g : Fin n → R) (r : R) (f : MvPolynomial (Fin n) R)
    (j i : Fin n) :
    shklyarovHessianCoeff g (r • f) j i = r • shklyarovHessianCoeff g f j i := by
  simp [shklyarovHessianCoeff, map_smul]

/-- Finite-sum linearity of `shklyarovHessianCoeff` in the polynomial argument. -/
theorem shklyarovHessianCoeff_sum {ι : Type*} (g : Fin n → R) (s : Finset ι)
    (F : ι → MvPolynomial (Fin n) R) (j i : Fin n) :
    shklyarovHessianCoeff g (∑ a ∈ s, F a) j i = ∑ a ∈ s, shklyarovHessianCoeff g (F a) j i := by
  simp [shklyarovHessianCoeff, map_sum]

private lemma shklyarovHessianCoeff_eq_inner (g : Fin n → R) (f : MvPolynomial (Fin n) R)
    (j i : Fin n) :
    shklyarovHessianCoeff g f j i =
      aeval (R := MvPolynomial (Fin n) R) (Sum.elim (fun k ↦ C (g k) * X k) X)
        (diffDeriv (R := MvPolynomial (Fin n) R) j
          (sumAlgEquiv R (Fin n) (Fin n)
            (rename (Equiv.sumComm (Fin n) (Fin n)) (diffDeriv i f)))) := by
  let L : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin n) R :=
    (aeval (Sum.elim X (Sum.elim (fun k ↦ C (g k) * X k) X))).toRingHom.comp
      ((rename (Equiv.sumComm (Fin n ⊕ Fin n) (Fin n))).toRingHom.comp
        (sumAlgEquiv R (Fin n ⊕ Fin n) (Fin n)).symm.toRingHom)
  let Rmap : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin n) R :=
    (aeval (R := MvPolynomial (Fin n) R) (Sum.elim (fun k ↦ C (g k) * X k) X)).toRingHom
  have hring : L = Rmap := by
    refine ringHom_ext (fun p ↦ ?_) (fun v ↦ ?_)
    · simp only [L, Rmap, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      induction p using MvPolynomial.induction_on with
      | C a =>
        change aeval _ ((rename _) ((sumAlgEquiv R (Fin n ⊕ Fin n) (Fin n)).symm (C (C a)))) = _
        rw [sumAlgEquiv_symm_C_C R (Fin n ⊕ Fin n) (Fin n) a]; simp
      | add _ _ hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X _ k hp =>
        simp only [map_mul] at hp ⊢; rw [hp]; congr 1
        change aeval _ ((rename _) ((sumAlgEquiv R (Fin n ⊕ Fin n) (Fin n)).symm (C (X k)))) = _
        rw [sumAlgEquiv_symm_C_X R (Fin n ⊕ Fin n) (Fin n) k]; simp
    · simp only [L, Rmap, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      change aeval _ ((rename _) ((sumAlgEquiv R (Fin n ⊕ Fin n) (Fin n)).symm (X v))) = _
      rw [sumAlgEquiv_symm_X R (Fin n ⊕ Fin n) (Fin n) v]; cases v <;> simp
  exact RingHom.congr_fun hring _

private lemma neg_one_double_sum_even (m : ℕ) :
    (∑ a ∈ Finset.range (2 * m), ∑ b ∈ Finset.range (2 * m - 1 - a), (-1 : R) ^ b) = (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * m + 2 - 1 - (2 * m + 1) = 0 by omega, show 2 * m + 2 - 1 - (2 * m) = 1 by omega,
      Finset.range_zero, Finset.sum_empty, Finset.sum_range_one, pow_zero, add_zero]
    have hrest : ∑ a ∈ Finset.range (2 * m),
        ∑ b ∈ Finset.range (2 * m + 2 - 1 - a), (-1 : R) ^ b =
        ∑ a ∈ Finset.range (2 * m), ∑ b ∈ Finset.range (2 * m - 1 - a), (-1 : R) ^ b := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_lt : a < 2 * m := Finset.mem_range.mp ha
      rw [show 2 * m + 2 - 1 - a = (2 * m - 1 - a) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; ring
    rw [hrest, ih]; push_cast; ring

private lemma sumAlgEquiv_rename_swap_diffDeriv_monomial (i : Fin n) (d : Fin n →₀ ℕ) (c : R) :
    sumAlgEquiv R (Fin n) (Fin n)
        (rename (Equiv.sumComm (Fin n) (Fin n)) (diffDeriv i (monomial d c))) =
      ∑ a ∈ Finset.range (d i),
        C (C c * X i ^ a * ∏ k ∈ Finset.Ioi i, X k ^ d k) *
          ((∏ k ∈ Finset.Iio i, X k ^ d k) * X i ^ (d i - 1 - a)) := by
  let ψ := (sumAlgEquiv R (Fin n) (Fin n)).toRingHom.comp
    (rename (Equiv.sumComm (Fin n) (Fin n))).toRingHom
  change ψ (diffDeriv i (monomial d c)) = _
  rw [diffDeriv_monomial, map_mul, map_mul, map_mul, map_prod, map_prod, map_sum]
  have hC : ψ (C c) = C (C c) := by simp [ψ, sumAlgEquiv_C_inl]
  have h1 : ∏ j ∈ Finset.Iio i, ψ (X (Sum.inr j) ^ d j) = ∏ j ∈ Finset.Iio i, X j ^ d j :=
    Finset.prod_congr rfl fun _ _ ↦ by simp [ψ, map_pow, sumAlgEquiv_X_inl]
  have h2 : ∏ j ∈ Finset.Ioi i, ψ (X (Sum.inl j) ^ d j) = C (∏ j ∈ Finset.Ioi i, X j ^ d j) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [ψ, map_pow, sumAlgEquiv_X_inr]
  have h3 : ∑ a ∈ Finset.range (d i), ψ (X (Sum.inl i) ^ a * X (Sum.inr i) ^ (d i - 1 - a)) =
      ∑ a ∈ Finset.range (d i), C (X i ^ a) * X i ^ (d i - 1 - a) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp [ψ, map_mul, map_pow, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [hC, h1, h2, h3, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring

private lemma diffDeriv_prod_Iio_mul_X_pow (i : Fin n) (d : Fin n →₀ ℕ) (m : ℕ) :
    diffDeriv (R := MvPolynomial (Fin n) R) i
        ((∏ k ∈ Finset.Iio i, X k ^ d k) * X i ^ m) =
      (∏ k ∈ Finset.Iio i, X (Sum.inr k) ^ d k) *
        ∑ b ∈ Finset.range m, X (Sum.inl i) ^ b * X (Sum.inr i) ^ (m - 1 - b) := by
  let P := MvPolynomial (Fin n) R
  let e : Fin n →₀ ℕ := (d.filter (· < i)) + Finsupp.single i m
  have he_lt : ∀ k ∈ Finset.Iio i, e k = d k := fun k hk ↦ by
    have hklt : k < i := Finset.mem_Iio.mp hk; simp [e, hklt, hklt.ne]
  have he_gt : ∀ k ∈ Finset.Ioi i, e k = 0 := fun k hk ↦ by
    have hkgt : i < k := Finset.mem_Ioi.mp hk; simp [e, not_lt_of_gt hkgt, hkgt.ne']
  have hmon : (∏ k ∈ Finset.Iio i, (X k : MvPolynomial (Fin n) P) ^ d k) * X i ^ m =
      monomial e 1 := by
    rw [monomial_split_lt_gt e i 1, map_one, one_mul, show e i = m by simp [e],
      Finset.prod_congr (s₁ := Finset.Iio i) rfl fun k hk ↦ by rw [← he_lt k hk],
      Finset.prod_eq_one (s := Finset.Ioi i) fun k hk ↦ by rw [he_gt k hk, pow_zero], mul_one]
  rw [hmon, diffDeriv_monomial, map_one, one_mul, show e i = m by simp [e],
    Finset.prod_congr (s₁ := Finset.Iio i) rfl fun k hk ↦ by rw [he_lt k hk],
    Finset.prod_eq_one (s := Finset.Ioi i) fun k hk ↦ by rw [he_gt k hk, pow_zero], mul_one]

/-- Exact diagonal Hessian coefficient formula on a monomial with even exponent `2 * m` at
coordinate `i` where `g i = -1`. -/
theorem shklyarovHessianCoeff_monomial_even (g : Fin n → R) (i : Fin n) (hgi : g i = -1)
    (d : Fin n →₀ ℕ) (m : ℕ) (hd : d i = 2 * m) (c : R) :
    shklyarovHessianCoeff g (monomial d c) i i =
      monomial (d - Finsupp.single i 2) (c * (m : R)) := by
  let P := MvPolynomial (Fin n) R
  let P₁ : P := ∏ k ∈ Finset.Iio i, X k ^ d k
  let P₂ : P := ∏ k ∈ Finset.Ioi i, X k ^ d k
  rw [shklyarovHessianCoeff_eq_inner, sumAlgEquiv_rename_swap_diffDeriv_monomial, map_sum, map_sum]
  have hterm : ∀ a ∈ Finset.range (d i),
      aeval (R := P) (Sum.elim (fun k ↦ C (g k) * X k) X)
          (diffDeriv (R := P) i (C (C c * X i ^ a * P₂) *
            ((∏ k ∈ Finset.Iio i, X k ^ d k) * X i ^ (d i - 1 - a)))) =
        (C c * P₁ * P₂) * (X i ^ a * ∑ b ∈ Finset.range (d i - 1 - a),
          ((-1 : P) * X i) ^ b * X i ^ (d i - 1 - a - 1 - b)) := by
    intro a _
    rw [← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, diffDeriv_prod_Iio_mul_X_pow]
    simp only [map_mul, map_prod, map_pow, map_sum, aeval_X, Sum.elim_inl, Sum.elim_inr,
      hgi, map_neg, map_one, P₁, P₂]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rcases m with _ | m
  · simp [hd]
  · have hsplit : monomial (d - Finsupp.single i 2) (c * ((m + 1 : ℕ) : R)) =
        C (c * ((m + 1 : ℕ) : R)) * P₁ * X i ^ (2 * (m + 1) - 2) * P₂ := by
      rw [monomial_split_lt_gt (d - Finsupp.single i 2) i (c * ((m + 1 : ℕ) : R))]
      have hne (S : Finset (Fin n)) (hS : ∀ k ∈ S, k ≠ i) :
          ∏ k ∈ S, (X k : P) ^ ((d - Finsupp.single i 2 : Fin n →₀ ℕ) k) =
            ∏ k ∈ S, X k ^ d k := Finset.prod_congr rfl fun k hk ↦ by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (hS k hk), Nat.sub_zero]
      rw [hne _ (fun _ h ↦ (Finset.mem_Iio.mp h).ne), hne _ (fun _ h ↦ (Finset.mem_Ioi.mp h).ne'),
        Finsupp.tsub_apply, Finsupp.single_eq_same, hd]
    rw [hsplit]
    have hinner : ∀ a ∈ Finset.range (d i),
        X i ^ a * ∑ b ∈ Finset.range (d i - 1 - a),
          ((-1 : P) * X i) ^ b * X i ^ (d i - 1 - a - 1 - b) =
        (X i : P) ^ (2 * (m + 1) - 2) *
          ∑ b ∈ Finset.range (d i - 1 - a), (-1 : P) ^ b := by
      intro a ha
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have ha_lt : a < 2 * (m + 1) := hd ▸ Finset.mem_range.mp ha
      have hb_lt : b < 2 * (m + 1) - 1 - a := hd ▸ Finset.mem_range.mp hb
      have htot : a + (b + (d i - 1 - a - 1 - b)) = 2 * (m + 1) - 2 := by omega
      rw [mul_pow, ← htot, pow_add, pow_add]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hd,
      neg_one_double_sum_even (R := P) (m + 1), map_mul, C_eq_natCast]; ring

/-- When every monomial of $f$ has even exponent in $X_i$ and $g_i = -1$,
$2 X_i \cdot A_{i,i}(x) = \partial_{X_i} f$. -/
theorem two_mul_X_mul_shklyarovHessianCoeff_self (g : Fin n → R) (i : Fin n) (hgi : g i = -1)
    {f : MvPolynomial (Fin n) R} (hf : ∀ d ∈ f.support, Even (d i)) :
    2 * X i * shklyarovHessianCoeff g f i i = pderiv i f := by
  classical
  conv_lhs => rw [f.as_sum, shklyarovHessianCoeff_sum, Finset.mul_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨m, hm⟩ := hf d (Finset.mem_coe.mp hd)
  rw [shklyarovHessianCoeff_monomial_even g i hgi d m (by omega), pderiv_monomial]
  rcases m with _ | m
  · simp [hm]
  · rw [show (X i : MvPolynomial (Fin n) R) = monomial (Finsupp.single i 1) 1 from rfl,
      show (2 : MvPolynomial (Fin n) R) = C 2 from rfl, C_mul_monomial, mul_one,
      monomial_mul_monomial]
    have hexp : Finsupp.single i 1 + (d - Finsupp.single i 2) = d - Finsupp.single i 1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hm]; omega
      · simp [hj]
    rw [hexp]; congr 1; push_cast [hm]; ring

/-- If no monomial of $f$ involves $X_i$, then every difference-Hessian coefficient
$A_{i,j}$ vanishes identically. -/
theorem shklyarovHessianCoeff_eq_zero_of_notMem (g : Fin n → R) (j i : Fin n)
    {f : MvPolynomial (Fin n) R} (hf : ∀ d ∈ f.support, d i = 0) :
    shklyarovHessianCoeff g f j i = 0 := by
  rw [shklyarovHessianCoeff, doubleDiffDeriv]
  simp [diffDeriv_eq_zero_of_forall_zero i hf]

end DifferenceDerivatives

/-! ### Clifford algebra $Cl_n$, Fock action, and Shklyarov's operator $\Upsilon$ -/

section CliffordFock

variable (R : Type*) [CommRing R]

private def cliffordBilin (n : ℕ) : LinearMap.BilinForm R ((Fin n → R) × (Fin n → R)) :=
  LinearMap.mk₂ R (fun p q ↦ ∑ i : Fin n, p.1 i * q.2 i)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])

/-- The hyperbolic quadratic form $Q(u, v) = \sum_{i=0}^{n-1} u_i v_i$ on $R^n \times R^n$
defining the Clifford algebra $Cl_n$. -/
def cliffordQuad (n : ℕ) : QuadraticForm R ((Fin n → R) × (Fin n → R)) :=
  (cliffordBilin R n).toQuadraticMap

/-- Pointwise evaluation of the hyperbolic quadratic form `cliffordQuad`. -/
@[simp]
theorem cliffordQuad_apply (n : ℕ) (p : (Fin n → R) × (Fin n → R)) :
    cliffordQuad R n p = ∑ i : Fin n, p.1 i * p.2 i := by
  simp [cliffordQuad, cliffordBilin]

/-- The Grassmann generator $\theta_i \in Cl_n$. -/
def cliffordTheta {n : ℕ} (i : Fin n) : CliffordAlgebra (cliffordQuad R n) :=
  CliffordAlgebra.ι (cliffordQuad R n) (Pi.single i 1, 0)

/-- The contraction generator $\partial_{\theta_i} \in Cl_n$. -/
def cliffordDTheta {n : ℕ} (i : Fin n) : CliffordAlgebra (cliffordQuad R n) :=
  CliffordAlgebra.ι (cliffordQuad R n) (0, Pi.single i 1)

private lemma cliffordQuad_polar {n : ℕ} (p q : (Fin n → R) × (Fin n → R)) :
    QuadraticMap.polar (cliffordQuad R n) p q =
      ∑ i : Fin n, (p.1 i * q.2 i + q.1 i * p.2 i) := by
  simp only [QuadraticMap.polar, cliffordQuad_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nilpotence of $\theta$-generators in $Cl_n$: $\theta_i^2 = 0$. -/
@[simp]
theorem cliffordTheta_sq {n : ℕ} (i : Fin n) :
    cliffordTheta R i * cliffordTheta R i = 0 := by
  rw [cliffordTheta, CliffordAlgebra.ι_sq_scalar]; simp

/-- Nilpotence of $\partial_\theta$-generators in $Cl_n$: $\partial_{\theta_i}^2 = 0$. -/
@[simp]
theorem cliffordDTheta_sq {n : ℕ} (i : Fin n) :
    cliffordDTheta R i * cliffordDTheta R i = 0 := by
  rw [cliffordDTheta, CliffordAlgebra.ι_sq_scalar]; simp

/-- Anticommutation of $\theta$-generators in $Cl_n$: $\theta_i \theta_j + \theta_j \theta_i = 0$.
-/
theorem cliffordTheta_mul_add_swap {n : ℕ} (i j : Fin n) :
    cliffordTheta R i * cliffordTheta R j + cliffordTheta R j * cliffordTheta R i = 0 := by
  rw [cliffordTheta, cliffordTheta, CliffordAlgebra.ι_mul_ι_add_swap, cliffordQuad_polar]; simp

/-- Anticommutation of $\partial_\theta$-generators in $Cl_n$:
$\partial_{\theta_i} \partial_{\theta_j} + \partial_{\theta_j} \partial_{\theta_i} = 0$. -/
theorem cliffordDTheta_mul_add_swap {n : ℕ} (i j : Fin n) :
    cliffordDTheta R i * cliffordDTheta R j + cliffordDTheta R j * cliffordDTheta R i = 0 := by
  rw [cliffordDTheta, cliffordDTheta, CliffordAlgebra.ι_mul_ι_add_swap, cliffordQuad_polar]; simp

/-- Canonical Clifford relation
$\partial_{\theta_i} \theta_j = \delta_{ij} - \theta_j \partial_{\theta_i}$ in $Cl_n$. -/
theorem cliffordDTheta_mul_cliffordTheta {n : ℕ} (i j : Fin n) :
    cliffordDTheta R i * cliffordTheta R j =
      (if i = j then 1 else 0) - cliffordTheta R j * cliffordDTheta R i := by
  classical
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := cliffordQuad R n)
    (0, (Pi.single i 1 : Fin n → R)) ((Pi.single j 1 : Fin n → R), 0)
  rw [cliffordQuad_polar] at h
  simp only [Pi.zero_apply, zero_mul, zero_add] at h
  have hsum : ∑ k : Fin n,
      (Pi.single j (1 : R) : Fin n → R) k * (Pi.single i (1 : R) : Fin n → R) k =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      exact Finset.sum_eq_zero fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj, hij]
  rw [hsum, show algebraMap R (CliffordAlgebra (cliffordQuad R n)) (if i = j then 1 else 0) =
      if i = j then 1 else 0 by split_ifs <;> simp] at h
  exact eq_sub_of_add_eq h

private def dotDual {n : ℕ} : (Fin n → R) →ₗ[R] Module.Dual R (Fin n → R) where
  toFun u :=
    { toFun := fun v ↦ ∑ i : Fin n, u i * v i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  map_add' _ _ := by ext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext v; simp [Finset.mul_sum, mul_assoc]

private lemma dotDual_single {n : ℕ} (i : Fin n) :
    dotDual R (Pi.single i (1 : R)) = (Pi.basisFun R (Fin n)).coord i := by
  classical ext v; simp [dotDual, Pi.single_apply]

private lemma cliffordActionAux_sq (n : ℕ) (p : (Fin n → R) × (Fin n → R)) :
    let L : ((Fin n → R) × (Fin n → R)) →ₗ[R] Module.End R (ExteriorAlgebra R (Fin n → R)) :=
      LinearMap.coprod
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) ∘ₗ dotDual R)
        ((Algebra.lmul R (ExteriorAlgebra R (Fin n → R))).toLinearMap ∘ₗ ExteriorAlgebra.ι R)
    L p * L p = algebraMap R _ (cliffordQuad R n p) := by
  intro L
  refine LinearMap.ext fun x ↦ ?_
  let c := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (dotDual R p.1)
  change c (c x + CliffordAlgebra.ι (0 : QuadraticForm R (Fin n → R)) p.2 * x) +
    ExteriorAlgebra.ι R p.2 * (c x + ExteriorAlgebra.ι R p.2 * x) = cliffordQuad R n p • x
  rw [map_add, CliffordAlgebra.contractLeft_contractLeft, zero_add,
    CliffordAlgebra.contractLeft_ι_mul, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
    add_zero]
  simp only [cliffordQuad_apply, dotDual, LinearMap.coe_mk, AddHom.coe_mk]
  change _ • x - ExteriorAlgebra.ι R p.2 * c x + ExteriorAlgebra.ι R p.2 * c x = _
  abel

/-- Canonical Fock representation of $Cl_n$ on $\Lambda(R^n) \cong \mathbb{C}[\partial_\theta]$,
where $\partial_{\theta_i}$ acts by left exterior multiplication and $\theta_i$ acts by
left interior contraction. -/
noncomputable def cliffordFockAction (n : ℕ) :
    CliffordAlgebra (cliffordQuad R n) →ₐ[R] Module.End R (ExteriorAlgebra R (Fin n → R)) :=
  CliffordAlgebra.lift (cliffordQuad R n)
    ⟨LinearMap.coprod
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) ∘ₗ dotDual R)
      ((Algebra.lmul R (ExteriorAlgebra R (Fin n → R))).toLinearMap ∘ₗ ExteriorAlgebra.ι R),
    cliffordActionAux_sq R n⟩

/-- Action of $\theta_i \in Cl_n$ in the Fock representation by left contraction. -/
@[simp]
theorem cliffordFockAction_theta {n : ℕ} (i : Fin n) (q : ExteriorAlgebra R (Fin n → R)) :
    cliffordFockAction R n (cliffordTheta R i) q =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R)))
        ((Pi.basisFun R (Fin n)).coord i) q := by
  simp [cliffordFockAction, cliffordTheta, dotDual_single]

/-- Action of $\partial_{\theta_i} \in Cl_n$ in the Fock representation by left exterior
multiplication. -/
@[simp]
theorem cliffordFockAction_dTheta {n : ℕ} (i : Fin n) (q : ExteriorAlgebra R (Fin n → R)) :
    cliffordFockAction R n (cliffordDTheta R i) q =
      ExteriorAlgebra.ι R (Pi.single i 1) * q := by
  simp [cliffordFockAction, cliffordDTheta]

/-- Vacuum annihilation in the Fock module $\mathbb{C}[\partial_\theta]$:
$\theta_i \cdot 1 = 0$. -/
theorem cliffordTheta_fock_one {n : ℕ} (i : Fin n) :
    cliffordFockAction R n (cliffordTheta R i) 1 = 0 := by
  rw [cliffordFockAction_theta, CliffordAlgebra.contractLeft_one]

/-- Left contraction action of $\Lambda(R^n) \cong \mathbb{C}[\theta]$ on
$\Lambda(R^n) \cong \mathbb{C}[\partial_\theta]$. -/
noncomputable def thetaAction (n : ℕ) :
    ExteriorAlgebra R (Fin n → R) →ₐ[R] Module.End R (ExteriorAlgebra R (Fin n → R)) :=
  ExteriorAlgebra.lift R
    ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) ∘ₗ dotDual R,
      fun u ↦ LinearMap.ext fun x ↦ by
        change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (dotDual R u)
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (dotDual R u) x) =
          0
        exact CliffordAlgebra.contractLeft_contractLeft _ _⟩

/-- Action of a standard generator `Pi.single i 1` under `thetaAction` by left contraction. -/
@[simp]
theorem thetaAction_ι_single {n : ℕ} (i : Fin n) (q : ExteriorAlgebra R (Fin n → R)) :
    thetaAction R n (ExteriorAlgebra.ι R (Pi.single i 1)) q =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R)))
        ((Pi.basisFun R (Fin n)).coord i) q := by
  simp [thetaAction, dotDual_single]

/-- Action of a basis generator $\theta_i$ under `thetaAction` by left interior contraction. -/
theorem thetaAction_ι_basis {n : ℕ} (i : Fin n) (q : ExteriorAlgebra R (Fin n → R)) :
    thetaAction R n (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) q =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R)))
        ((Pi.basisFun R (Fin n)).coord i) q := by
  simp

/-- Canonical algebra embedding $\Lambda(R^n) \hookrightarrow Cl_n$ sending $u \mapsto (u, 0)$. -/
noncomputable def embedTheta (n : ℕ) :
    ExteriorAlgebra R (Fin n → R) →ₐ[R] CliffordAlgebra (cliffordQuad R n) :=
  ExteriorAlgebra.lift R
    ⟨(CliffordAlgebra.ι (cliffordQuad R n)).comp (LinearMap.inl R (Fin n → R) (Fin n → R)),
      fun _ ↦ by simp [CliffordAlgebra.ι_sq_scalar]⟩

/-- Canonical algebra embedding $\Lambda(R^n) \hookrightarrow Cl_n$ sending $v \mapsto (0, v)$. -/
noncomputable def embedDTheta (n : ℕ) :
    ExteriorAlgebra R (Fin n → R) →ₐ[R] CliffordAlgebra (cliffordQuad R n) :=
  ExteriorAlgebra.lift R
    ⟨(CliffordAlgebra.ι (cliffordQuad R n)).comp (LinearMap.inr R (Fin n → R) (Fin n → R)),
      fun _ ↦ by simp [CliffordAlgebra.ι_sq_scalar]⟩

/-- Compatibility between `cliffordFockAction` on the $\theta$-subalgebra and `thetaAction`. -/
theorem cliffordFockAction_embedTheta {n : ℕ} (p : ExteriorAlgebra R (Fin n → R)) :
    cliffordFockAction R n (embedTheta R n p) = thetaAction R n p := by
  have h : (cliffordFockAction R n).comp (embedTheta R n) = thetaAction R n :=
    ExteriorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by
      simp [cliffordFockAction, embedTheta, thetaAction]
  exact AlgHom.congr_fun h p

/-- Compatibility between `cliffordFockAction` on the $\partial_\theta$-subalgebra and left
multiplication on $\Lambda(R^n)$. -/
theorem cliffordFockAction_embedDTheta {n : ℕ} (q : ExteriorAlgebra R (Fin n → R)) :
    cliffordFockAction R n (embedDTheta R n q) =
      Algebra.lmul R (ExteriorAlgebra R (Fin n → R)) q := by
  have h : (cliffordFockAction R n).comp (embedDTheta R n) =
      Algebra.lmul R (ExteriorAlgebra R (Fin n → R)) :=
    ExteriorAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by
      simp [cliffordFockAction, embedDTheta]
  exact AlgHom.congr_fun h q

/-- Left ideal $Cl_n \langle \theta_0, \dots, \theta_{n-1} \rangle \subseteq Cl_n$ defining
the Fock module $\mathbb{C}[\partial_\theta] = Cl_n / Cl_n \langle \theta_0, \dots, \theta_{n-1}
\rangle$. -/
def cliffordThetaIdeal (n : ℕ) :
    Submodule (CliffordAlgebra (cliffordQuad R n)) (CliffordAlgebra (cliffordQuad R n)) :=
  Submodule.span _ (Set.range (cliffordTheta R (n := n)))

/-- Left ideal $Cl_n \langle \partial_{\theta_0}, \dots, \partial_{\theta_{n-1}} \rangle
\subseteq Cl_n$ defining the Fock module $\mathbb{C}[\theta] = Cl_n / Cl_n \langle
\partial_{\theta_0}, \dots, \partial_{\theta_{n-1}} \rangle$. -/
def cliffordDThetaIdeal (n : ℕ) :
    Submodule (CliffordAlgebra (cliffordQuad R n)) (CliffordAlgebra (cliffordQuad R n)) :=
  Submodule.span _ (Set.range (cliffordDTheta R (n := n)))

private lemma ι_fst_mem_cliffordThetaIdeal {n : ℕ} (u : Fin n → R) :
    CliffordAlgebra.ι (cliffordQuad R n) (u, 0) ∈ cliffordThetaIdeal R n := by
  classical
  have hu : (u, (0 : Fin n → R)) = ∑ i : Fin n, u i • (Pi.single i (1 : R), (0 : Fin n → R)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  rw [hu, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma ι_fst_mul_embedDTheta_sub_mem {n : ℕ} (u : Fin n → R)
    (q : ExteriorAlgebra R (Fin n → R)) :
    CliffordAlgebra.ι (cliffordQuad R n) (u, 0) * embedDTheta R n q -
        embedDTheta R n
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (dotDual R u) q) ∈
      cliffordThetaIdeal R n := by
  let ιC := CliffordAlgebra.ι (cliffordQuad R n)
  induction q using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero, sub_zero,
      ← Algebra.commutes]
    exact Submodule.smul_mem _ _ (ι_fst_mem_cliffordThetaIdeal R u)
  | add _ _ hx hy =>
    rw [map_add, mul_add, map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
  | ι_mul x v hx =>
    have hcomm : ιC (u, 0) * ιC (0, v) = algebraMap R _ (dotDual R u v) - ιC (0, v) * ιC (u, 0) :=
      by have hp := CliffordAlgebra.ι_mul_ι_comm (Q := cliffordQuad R n) (u, 0) (0, v)
         rw [cliffordQuad_polar] at hp; simpa [ιC, dotDual] using hp
    have hι : embedDTheta R n (CliffordAlgebra.ι (0 : QuadraticForm R (Fin n → R)) v) =
        ιC (0, v) := by change embedDTheta R n (ExteriorAlgebra.ι R v) = _; simp [embedDTheta, ιC]
    rw [map_mul, ← mul_assoc, hι, hcomm, sub_mul, CliffordAlgebra.contractLeft_ι_mul, map_sub,
      map_smul, map_mul, hι, Algebra.smul_def, mul_assoc, sub_sub_sub_cancel_left,
      ← neg_sub, ← mul_sub]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hx)

private lemma sub_embedDTheta_fock_one_mem {n : ℕ} (x : CliffordAlgebra (cliffordQuad R n)) :
    x - embedDTheta R n (cliffordFockAction R n x 1) ∈ cliffordThetaIdeal R n := by
  let ιC := CliffordAlgebra.ι (cliffordQuad R n)
  induction x using CliffordAlgebra.left_induction with
  | algebraMap _ => simp [Algebra.algebraMap_eq_smul_one]
  | add _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hx hy
  | ι_mul x p hx =>
    let y := cliffordFockAction R n x 1
    let c := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin n → R))) (dotDual R p.1)
    have hact : cliffordFockAction R n (ιC p * x) 1 = c y + ExteriorAlgebra.ι R p.2 * y := by
      rw [map_mul, mul_apply_eq_comp]; simp [cliffordFockAction, ιC, c, y]
    have hι2 : embedDTheta R n (ExteriorAlgebra.ι R p.2) = ιC (0, p.2) := by
      simp [embedDTheta, ιC]
    have hιp : ιC p = ιC (p.1, 0) + ιC (0, p.2) := by rw [← map_add]; congr 1; ext <;> simp
    rw [hact, map_add, map_mul, hι2]
    have hsplit : ιC p * x - (embedDTheta R n (c y) + ιC (0, p.2) * embedDTheta R n y) =
        ιC p * (x - embedDTheta R n y) + (ιC (p.1, 0) * embedDTheta R n y -
          embedDTheta R n (c y)) := by rw [hιp, mul_sub, add_mul, add_mul]; abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (ι_fst_mul_embedDTheta_sub_mem R p.1 y)

/-- Evaluation of the Fock action on the vacuum vector $1 \in \Lambda(R^n)$,
$x \mapsto x \cdot 1$. -/
noncomputable def cliffordFockEvalOne (n : ℕ) :
    CliffordAlgebra (cliffordQuad R n) →ₗ[R] ExteriorAlgebra R (Fin n → R) where
  toFun x := cliffordFockAction R n x 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The kernel of $x \mapsto x \cdot 1$ is precisely the left ideal
$Cl_n \langle \theta_0, \dots, \theta_{n-1} \rangle$. -/
theorem cliffordFockEvalOne_ker (n : ℕ) :
    LinearMap.ker (cliffordFockEvalOne R n) = (cliffordThetaIdeal R n).restrictScalars R := by
  ext x
  change cliffordFockAction R n x 1 = 0 ↔ x ∈ cliffordThetaIdeal R n
  constructor
  · intro hx; simpa [hx] using sub_embedDTheta_fock_one_mem R x
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ cliffordFockAction R n y 1 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; exact cliffordTheta_fock_one R i
    · simp
    · intro _ _ _ _ ha hb; simp [ha, hb]
    · intro a b _ hb; change cliffordFockAction R n (a * b) 1 = 0
      rw [map_mul, mul_apply_eq_comp, hb, map_zero]

/-- Canonical $R$-linear isomorphism
$Cl_n / Cl_n \langle \theta_0, \dots, \theta_{n-1} \rangle \simeq_R \Lambda(R^n)$
identifying the Fock quotient $\mathbb{C}[\partial_\theta]$ with the exterior algebra. -/
noncomputable def cliffordFockQuotientEquiv (n : ℕ) :
    (CliffordAlgebra (cliffordQuad R n) ⧸ (cliffordThetaIdeal R n).restrictScalars R) ≃ₗ[R]
      ExteriorAlgebra R (Fin n → R) :=
  LinearEquiv.ofBijective
    ((cliffordThetaIdeal R n |>.restrictScalars R).liftQ (cliffordFockEvalOne R n)
      (cliffordFockEvalOne_ker R n).ge)
    ⟨LinearMap.ker_eq_bot.mp <| by
        rw [Submodule.ker_liftQ, cliffordFockEvalOne_ker, Submodule.mkQ_map_self],
      fun q ↦ ⟨Submodule.Quotient.mk (embedDTheta R n q), by
        simp [cliffordFockEvalOne, cliffordFockAction_embedDTheta]⟩⟩

/-- Left $Cl_n$-equivariance of `cliffordFockQuotientEquiv`. -/
theorem cliffordFockQuotientEquiv_mul {n : ℕ} (a x : CliffordAlgebra (cliffordQuad R n)) :
    cliffordFockQuotientEquiv R n (Submodule.Quotient.mk (a * x)) =
      cliffordFockAction R n a (cliffordFockQuotientEquiv R n (Submodule.Quotient.mk x)) := by
  simp [cliffordFockQuotientEquiv, cliffordFockEvalOne]

/-- Involution of $Cl_n$ exchanging $\theta_i \leftrightarrow \partial_{\theta_i}$. -/
noncomputable def cliffordSwap (n : ℕ) :
    CliffordAlgebra (cliffordQuad R n) ≃ₐ[R] CliffordAlgebra (cliffordQuad R n) :=
  CliffordAlgebra.equivOfIsometry
    { toLinearEquiv := LinearEquiv.prodComm R (Fin n → R) (Fin n → R)
      map_app' := fun _ ↦ by
        simp only [cliffordQuad_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _ }

private lemma cliffordSwap_involutive (n : ℕ) (x : CliffordAlgebra (cliffordQuad R n)) :
    cliffordSwap R n (cliffordSwap R n x) = x := by
  have h : (cliffordSwap R n).toAlgHom.comp (cliffordSwap R n).toAlgHom = AlgHom.id R _ :=
    CliffordAlgebra.hom_ext <| LinearMap.ext fun _ ↦ by
      simp [cliffordSwap, CliffordAlgebra.equivOfIsometry]; rfl
  exact AlgHom.congr_fun h x

/-- Canonical $R$-linear isomorphism
$Cl_n / Cl_n \langle \partial_{\theta_0}, \dots, \partial_{\theta_{n-1}} \rangle \simeq_R
\Lambda(R^n)$ identifying $\mathbb{C}[\theta]$ with the exterior algebra. -/
noncomputable def cliffordThetaQuotientEquiv (n : ℕ) :
    (CliffordAlgebra (cliffordQuad R n) ⧸ (cliffordDThetaIdeal R n).restrictScalars R) ≃ₗ[R]
      ExteriorAlgebra R (Fin n → R) := by
  let sw := cliffordSwap R n
  let f := (cliffordFockEvalOne R n).comp sw.toLinearMap
  have hmap (S₁ S₂ : Fin n → CliffordAlgebra (cliffordQuad R n))
      (hS : ∀ i, sw (S₁ i) = S₂ i) {y}
      (hy : y ∈ Submodule.span (CliffordAlgebra (cliffordQuad R n)) (Set.range S₁)) :
      sw y ∈ Submodule.span (CliffordAlgebra (cliffordQuad R n)) (Set.range S₂) := by
    refine Submodule.span_induction (p := fun z _ ↦ sw z ∈ _) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩; rw [hS i]; exact Submodule.subset_span ⟨i, rfl⟩
    · simp
    · intro _ _ _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb; change sw (a * b) ∈ _; rw [map_mul]; exact Submodule.smul_mem _ _ hb
  have hker : LinearMap.ker f = (cliffordDThetaIdeal R n).restrictScalars R := by
    ext x
    change sw x ∈ LinearMap.ker (cliffordFockEvalOne R n) ↔ x ∈ cliffordDThetaIdeal R n
    rw [cliffordFockEvalOne_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hmap (cliffordDTheta R) (cliffordTheta R) (fun _ ↦ by
      change CliffordAlgebra.map _ (CliffordAlgebra.ι _ _) = _
      rw [CliffordAlgebra.map_apply_ι]; rfl) hx⟩
    rw [← cliffordSwap_involutive R n x]
    exact hmap (cliffordTheta R) (cliffordDTheta R) (fun _ ↦ by
      change CliffordAlgebra.map _ (CliffordAlgebra.ι _ _) = _
      rw [CliffordAlgebra.map_apply_ι]; rfl) hx
  exact LinearEquiv.ofBijective ((cliffordDThetaIdeal R n |>.restrictScalars R).liftQ f hker.ge)
    ⟨LinearMap.ker_eq_bot.mp <| by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self],
      fun q ↦ ⟨Submodule.Quotient.mk (sw (embedDTheta R n q)), by
        change cliffordFockAction R n (sw (sw (embedDTheta R n q))) 1 = q
        rw [cliffordSwap_involutive, cliffordFockAction_embedDTheta]; simp⟩⟩

/-- Ordered exterior basis vector $\partial_{\theta_I} = \prod_{i \in I} \partial_{\theta_i}$
for $I \subseteq \{0, \dots, n-1\}$. -/
noncomputable def exteriorSet {n : ℕ} (s : Finset (Fin n)) : ExteriorAlgebra R (Fin n → R) :=
  (Pi.basisFun R (Fin n)).ExteriorAlgebra s

/-- Unfolding identity for `exteriorSet`. -/
theorem exteriorSet_def {n : ℕ} (s : Finset (Fin n)) :
    exteriorSet R s = (Pi.basisFun R (Fin n)).ExteriorAlgebra s := by rfl

/-- Each ordered basis product `exteriorSet R s` lies in the `s.card`-th exterior power. -/
theorem exteriorSet_mem_exteriorPower {n : ℕ} (s : Finset (Fin n)) :
    exteriorSet R s ∈ ⋀[R]^s.card (Fin n → R) := by
  rw [exteriorSet, ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_range R s.card ⟨_, rfl⟩

/-- Koszul-signed graded tensor square $\Lambda(R^n) \mathbin{{}^g\otimes_R} \Lambda(R^n)$
modeling $\mathbb{C}[\theta]^{\otimes 2}$ in Shklyarov's cup-product formula. -/
abbrev ExteriorSuperTensor (n : ℕ) : Type _ :=
  GradedTensorProduct R
    (fun d : ℕ ↦ ⋀[R]^d (Fin n → R))
    (fun d : ℕ ↦ ⋀[R]^d (Fin n → R))

private noncomputable def upsilonOnPiece (n : ℕ) (dp dq : ℕ) :
    ⋀[R]^dp (Fin n → R) →ₗ[R] ⋀[R]^dq (Fin n → R) →ₗ[R]
      ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) →ₗ[R]
        ExteriorAlgebra R (Fin n → R) :=
  LinearMap.mk₂ R (fun p₂' q₁' ↦
    LinearMap.mk₂ R (fun p₁ q₂ ↦
        (-1 : R) ^ (dq * dp) • (thetaAction R n p₁ q₁'.1 * thetaAction R n p₂'.1 q₂))
      (fun _ _ _ ↦ by simp [map_add, add_mul, smul_add])
      (fun r _ _ ↦ by simp [map_smul, smul_comm r])
      (fun _ _ _ ↦ by simp [map_add, mul_add, smul_add])
      (fun r _ _ ↦ by simp [map_smul, Algebra.mul_smul_comm, smul_comm r]))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, mul_add, smul_add])
    (fun r _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp [map_smul, Algebra.mul_smul_comm, smul_comm r])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul, smul_add])
    (fun r _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_comm r])

private noncomputable def upsilonOnDirectSum (n : ℕ) :
    (⨁ d : ℕ, ⋀[R]^d (Fin n → R)) →ₗ[R] (⨁ d : ℕ, ⋀[R]^d (Fin n → R)) →ₗ[R]
      ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) →ₗ[R]
        ExteriorAlgebra R (Fin n → R) :=
  DirectSum.toModule R ℕ _ fun dp ↦
    { toFun := fun p₂' ↦ DirectSum.toModule R ℕ _ fun dq ↦ upsilonOnPiece R n dp dq p₂'
      map_add' := fun _ _ ↦ DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_add]
      map_smul' := fun _ _ ↦ DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_smul] }

/-- Shklyarov's Koszul-signed pairing map
$\Upsilon : (\Lambda(R^n) \mathbin{{}^g\otimes_R} \Lambda(R^n)) \to_R
(\Lambda(R^n) \otimes_R \Lambda(R^n) \to_R \Lambda(R^n))$, sending
$(p_1(\theta) \otimes p_2(\theta)) \otimes (q_1(\partial_\theta) \otimes q_2(\partial_\theta))
\mapsto (-1)^{|q_1||p_2|} p_1(q_1) \cdot p_2(q_2)$. -/
noncomputable def shklyarovUpsilon (n : ℕ) :
    ExteriorSuperTensor R n →ₗ[R]
      (ExteriorAlgebra R (Fin n → R) ⊗[R] ExteriorAlgebra R (Fin n → R)) →ₗ[R]
        ExteriorAlgebra R (Fin n → R) :=
  let dec := DirectSum.decomposeAlgEquiv (fun d : ℕ ↦ ⋀[R]^d (Fin n → R))
  let F : ExteriorAlgebra R (Fin n → R) →ₗ[R] ExteriorAlgebra R (Fin n → R) →ₗ[R]
      (ExteriorAlgebra R (Fin n → R) ⊗[R] ExteriorAlgebra R (Fin n → R)) →ₗ[R]
        ExteriorAlgebra R (Fin n → R) :=
    LinearMap.mk₂ R (fun p₁ p₂ ↦ TensorProduct.lift <|
      LinearMap.mk₂ R (fun q₁ q₂ ↦ upsilonOnDirectSum R n (dec p₂) (dec q₁) p₁ q₂)
        (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
        (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul]))
      (fun _ _ _ ↦ by ext q₁ q₂; simp [map_add]) (fun _ _ _ ↦ by ext q₁ q₂; simp [map_smul])
      (fun _ _ _ ↦ by ext q₁ q₂; simp [map_add]) (fun _ _ _ ↦ by ext q₁ q₂; simp [map_smul])
  (TensorProduct.lift F).comp
    (GradedTensorProduct.of R
      (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) (fun d : ℕ ↦ ⋀[R]^d (Fin n → R))).symm.toLinearMap

/-- Evaluation of `shklyarovUpsilon` on homogeneous pure tensors. -/
theorem shklyarovUpsilon_tmul_of_mem {n dq dp : ℕ}
    {p₁ p₂ q₁ q₂ : ExteriorAlgebra R (Fin n → R)}
    (hq₁ : q₁ ∈ ⋀[R]^dq (Fin n → R)) (hp₂ : p₂ ∈ ⋀[R]^dp (Fin n → R)) :
    shklyarovUpsilon R n (p₁ ᵍ⊗ₜ[R] p₂) (q₁ ⊗ₜ[R] q₂) =
      (-1 : R) ^ (dq * dp) • (thetaAction R n p₁ q₁ * thetaAction R n p₂ q₂) := by
  dsimp only [shklyarovUpsilon, GradedTensorProduct.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, GradedTensorProduct.of_symm_of, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]
  have hd1 : DirectSum.decomposeAlgEquiv (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) q₁ =
      DirectSum.lof R ℕ (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) dq ⟨q₁, hq₁⟩ :=
    DirectSum.decompose_of_mem (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) hq₁
  have hd2 : DirectSum.decomposeAlgEquiv (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) p₂ =
      DirectSum.lof R ℕ (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) dp ⟨p₂, hp₂⟩ :=
    DirectSum.decompose_of_mem (fun d : ℕ ↦ ⋀[R]^d (Fin n → R)) hp₂
  rw [hd1, hd2, upsilonOnDirectSum, DirectSum.toModule_lof]
  simp [upsilonOnPiece]

/-- Evaluation of the degree-2 contraction $\theta_a \theta_b$ on an ordered pair basis element
$\partial_{\theta_{\{i_0, i_1\}}}$ for $i_0 < i_1$. -/
theorem thetaAction_pair_exteriorSet_pair {n : ℕ} {i₀ i₁ a b : Fin n} (hi : i₀ < i₁) :
    thetaAction R n
        (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
          ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) b))
        (exteriorSet R {i₀, i₁}) =
      if a = i₀ ∧ b = i₁ then -1 else if a = i₁ ∧ b = i₀ then 1 else 0 := by
  classical
  let e := Pi.basisFun R (Fin n)
  rw [exteriorSet, TauCeti.ExteriorAlgebra.basis_pair e hi, map_mul (thetaAction R n),
    mul_apply_eq_comp, thetaAction_ι_basis, thetaAction_ι_basis,
    CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
    CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_mul_algebraMap, CliffordAlgebra.contractLeft_ι]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  by_cases ha0 : a = i₀ <;> by_cases ha1 : a = i₁ <;>
    by_cases hb0 : b = i₀ <;> by_cases hb1 : b = i₁ <;>
    simp [e, ha0, ha1, hb0, hb1, hi.ne, hi.ne']

end CliffordFock

end Papers.arxiv_2405_17091
